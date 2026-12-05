module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Linglong Yuan, "Kingman's model with random mutation probabilities: convergence and
condensation I", arXiv:2001.07033 (2020-01-20), https://arxiv.org/abs/2001.07033. Original
paper copyright (c) 2020 Linglong Yuan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2001_07033.KingmanEquilibrium

import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Subcritical and Critical Total-Variation Convergence in Kingman's Model (`Theorem 1`-1)

This module formalizes part 1 of `Theorem 1` of Linglong Yuan, *Kingman's model with
random mutation probabilities: convergence and condensation I* (`arXiv:2001.07033`, Section 2.2):

- `kingman_tv_convergence_of_ge`: `Theorem 1`-1 — in the subcritical/critical regime
  `\int (1 - x/h)^{-1} Q(dx) \ge b^{-1}`, `(P_n)` converges in total variation to
  `\mathcal{K}(dx) = \frac{b \theta_b}{\theta_b - (1 - b) x} Q(dx)`.

It also establishes the normalized moment-ratio asymptotics and discrete renewal bounds shared with
`Papers.arxiv_2001_07033.KingmanSupercriticalConvergence`.

## Main declarations

- `Papers.arxiv_2001_07033.kingman_tv_convergence_of_ge`: `Theorem 1`-1.

## Source correspondence

- Section 2.2 (`Theorem 1`, part 1): `kingman_tv_convergence_of_ge`.

-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology unitInterval
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2001_07033

/-! ### `Theorem 1`-1: Total-variation convergence in the subcritical/critical regime -/

/-- `Theorem 1` (part 1): in the subcritical/critical regime
`\int (1 - x/h)^{-1} Q(dx) \ge b^{-1}`, `(P_n)` converges in total variation to
`\mathcal{K}(dx) = \frac{b \theta_b}{\theta_b - (1 - b) x} Q(dx)`. -/
theorem kingman_tv_convergence_of_ge {b : Fitness} {Q P₀ : FitnessLaw} {h : Fitness} {θ : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h)
    (hP₀ : supSupport P₀ = h) (hcrit : (ENNReal.ofReal (b : ℝ))⁻¹ ≤ kingmanCriticalIntegral Q h)
    (hθ_ge : (1 - (b : ℝ)) * (h : ℝ) ≤ θ) (hθ_eq : kingmanThetaIntegral b Q θ = 1) :
    Tendsto (fun n ↦ tvDist (forwardSeq (fun _ ↦ b) Q P₀ n : Measure Fitness)
      (kingmanSubcriticalLaw b Q θ : Measure Fitness)) atTop (𝓝 0) := by
  have hb_pos : 0 < (b : ℝ) := unitInterval.coe_pos.mpr hb0
  have h1b_pos : 0 < 1 - (b : ℝ) := sub_pos.mpr (unitInterval.coe_lt_one.mpr hb1)
  have hh_pos : 0 < (h : ℝ) :=
    unitInterval.coe_pos.mpr
      (unitInterval.pos_iff_ne_zero.mpr (ne_zero_of_supSupport_le_kingman hQ0 hQh))
  let K := kingmanSubcriticalLaw b Q θ
  let P : ℕ → FitnessLaw := forwardSeq (fun _ ↦ b) Q P₀
  let P' : ℕ → FitnessLaw := forwardSeq (fun _ ↦ b) Q (diracLaw h)
  have hP'_tendsto : Tendsto (fun n ↦ tvDist (P' n : Measure Fitness) (K : Measure Fitness))
      atTop (𝓝 0) := by
    dsimp only [K]
    rw [← quenchedLimit_const_eq_kingmanSubcriticalLaw hb0 hb1 hQ0 hQh hθ_ge hθ_eq]
    have h := quenchedLimit_tendsto_tv (fun _ ↦ b) Q h hQ0 hQh (fun _ ↦ hb1) 0
    simpa only [P', forwardSeq_const_eq_backwardSeq, tvDist_comm] using h
  have hcomp : ∀ n, CompLtOrder h (P' n : Measure Fitness) (P n : Measure Fitness) :=
    fun n ↦ forwardSeq_const_compLtOrder hb1 hQ0 hQh hP₀.le
      (compLtOrder_diracLaw_self h P₀) n
  let d : ℕ → ℝ := fun n ↦
    (P' n : Measure Fitness).real {h} - (P n : Measure Fitness).real {h}
  have hd_nonneg : ∀ n, 0 ≤ d n := by
    intro n
    have htv := tvDist_eq_two_mul_singleton_sub_of_compLtOrder
      (supSupport_forwardSeq_const_le hb1 hQh hP₀.le n)
      (supSupport_forwardSeq_const_le hb1 hQh (by simp) n) (hcomp n)
    have hnn := tvDist_nonneg (μ := (P n : Measure Fitness)) (ν := (P' n : Measure Fitness))
    dsimp only [d]; linarith
  have hd_tendsto : Tendsto d atTop (𝓝 0) := by
    rcases eq_or_lt_of_le hθ_ge with hθ_bd | hθ_gt
    · have hK_atom : (K : Measure Fitness).real {h} = 0 := by
        have hQ_atom : (Q : Measure Fitness) {h} = 0 := by
          have hfin : kingmanCriticalIntegral Q h < ⊤ := by
            have h1 := hθ_eq
            rw [← hθ_bd, kingmanThetaIntegral_boundary hb0 hb1 hQ0 hQh] at h1
            have hlt_top : ENNReal.ofReal (b : ℝ) * kingmanCriticalIntegral Q h < ⊤ :=
              h1 ▸ ENNReal.one_lt_top
            rw [ENNReal.mul_lt_top_iff] at hlt_top
            rcases hlt_top with ⟨_, h2⟩ | h0 | h0
            · exact h2
            · exact absurd h0 (ENNReal.ofReal_pos.mpr hb_pos).ne'
            · exact absurd (h0 ▸ hcrit) (not_le.mpr (ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top))
          exact (ae_lt_of_kingmanCriticalIntegral_lt_top hQ0 hQh hfin).1
        rw [Measure.real, coe_kingmanSubcriticalLaw hb0 hb1 hQ0 hQh hθ_ge hθ_eq,
          withDensity_apply _ (measurableSet_singleton h),
          setLIntegral_measure_zero _ _ hQ_atom, ENNReal.toReal_zero]
      have hP'_atom : Tendsto (fun n ↦ (P' n : Measure Fitness).real {h}) atTop (𝓝 0) := by
        rw [← hK_atom, tendsto_iff_norm_sub_tendsto_zero]
        exact squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun _ ↦ abs_measureReal_sub_le_tvDist (measurableSet_singleton h)) hP'_tendsto
      exact squeeze_zero hd_nonneg (fun n ↦ by
        dsimp only [d]; linarith [measureReal_nonneg (μ := (P n : Measure Fitness)) (s := {h})])
        hP'_atom
    · have hmean_P' : Tendsto (fun n ↦ meanFitness (P' n)) atTop (𝓝 θ) := by
        rw [← meanFitness_kingmanSubcriticalLaw hb0 hb1 hQ0 hQh hθ_ge hθ_eq]
        exact tendsto_meanFitness_of_tendsto_tv hP'_tendsto
      have hθ_pos : 0 < θ := lt_of_lt_of_le (mul_pos h1b_pos hh_pos) hθ_ge
      let r : ℝ := ((1 - (b : ℝ)) * (h : ℝ) + θ) / (2 * θ)
      have hr0 : 0 < r := by dsimp only [r]; positivity
      have hr1 : r < 1 := by
        dsimp only [r]
        rw [div_lt_one (by linarith [lt_trans (mul_pos h1b_pos hh_pos) hθ_gt])]
        linarith
      have hm_lim_lt :
          (2 * ((1 - (b : ℝ)) * (h : ℝ)) * θ) / ((1 - (b : ℝ)) * (h : ℝ) + θ) < θ := by
        have hpos_den : 0 < (1 - (b : ℝ)) * (h : ℝ) + θ := by
          linarith [mul_pos h1b_pos hh_pos]
        rw [div_lt_iff₀ hpos_den]
        nlinarith [mul_pos h1b_pos hh_pos, hθ_gt]
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (hmean_P'.eventually (eventually_gt_nhds hm_lim_lt))
      have hstep_d : ∀ n ≥ N, d (n + 1) ≤ r * d n := by
        intro n hn
        have hm' : (2 * ((1 - (b : ℝ)) * (h : ℝ)) * θ) / ((1 - (b : ℝ)) * (h : ℝ) + θ) <
            meanFitness (P' n) := hN n hn
        have hm'_pos : 0 < meanFitness (P' n) :=
          lt_trans (by positivity [mul_pos h1b_pos hh_pos, lt_trans (mul_pos h1b_pos hh_pos) hθ_gt])
            hm'
        have hratio_le : (1 - (b : ℝ)) * (h : ℝ) / meanFitness (P' n) ≤ r := by
          rw [div_le_iff₀ hm'_pos]
          dsimp only [r]
          have hpos_den : 0 < (1 - (b : ℝ)) * (h : ℝ) + θ := by linarith [mul_pos h1b_pos hh_pos]
          have h1 : (1 - (b : ℝ)) * (h : ℝ) * (2 * θ) =
              ((2 * ((1 - (b : ℝ)) * (h : ℝ)) * θ) / ((1 - (b : ℝ)) * (h : ℝ) + θ)) *
                ((1 - (b : ℝ)) * (h : ℝ) + θ) := by field_simp [hpos_den.ne']
          have h2 := mul_le_mul_of_nonneg_right hm'.le hpos_den.le
          have h3 : ((1 - (b : ℝ)) * (h : ℝ) + θ) / (2 * θ) * meanFitness (P' n) * (2 * θ) =
              meanFitness (P' n) * ((1 - (b : ℝ)) * (h : ℝ) + θ) := by field_simp [hθ_pos.ne']
          nlinarith [mul_pos h1b_pos hh_pos, hθ_pos]
        have hrec_P' : (P' (n + 1) : Measure Fitness).real {h} =
            (1 - (b : ℝ)) * (h : ℝ) / meanFitness (P' n) * (P' n : Measure Fitness).real {h} +
              (b : ℝ) * (Q : Measure Fitness).real {h} := by
          have hs := congrArg (fun u : FitnessLaw ↦ (u : Measure Fitness) {h})
            (forwardSeq_succ (fun _ ↦ b) Q (diracLaw h) n)
          rw [coe_kingmanStep, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
            smul_eq_mul, smul_eq_mul, coe_sizeBiased_apply hm'_pos (measurableSet_singleton h),
            lintegral_singleton] at hs
          have hreal := congrArg ENNReal.toReal hs
          rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
              (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hm'_pos).ne')
                (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))))
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
            ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
            ENNReal.toReal_inv, ENNReal.toReal_ofReal h1b_pos.le, ENNReal.toReal_ofReal hm'_pos.le,
            ENNReal.toReal_ofReal hh_pos.le, ENNReal.toReal_ofReal hb_pos.le] at hreal
          simp only [Measure.real] at hreal ⊢
          dsimp only [P'] at hreal ⊢
          rw [hreal, div_eq_mul_inv]; ring
        have hrec_P : (P (n + 1) : Measure Fitness).real {h} =
            (if meanFitness (P n) = 0 then 0
             else (1 - (b : ℝ)) * (h : ℝ) / meanFitness (P n) * (P n : Measure Fitness).real {h}) +
              (b : ℝ) * (Q : Measure Fitness).real {h} := by
          have hs := congrArg (fun u : FitnessLaw ↦ (u : Measure Fitness) {h})
            (forwardSeq_succ (fun _ ↦ b) Q P₀ n)
          rw [coe_kingmanStep, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
            smul_eq_mul, smul_eq_mul] at hs
          split_ifs with hm0
          · dsimp only [P] at hm0
            rw [(meanFitness_eq_zero_iff _).mp hm0, sizeBiased_diracLaw_zero, coe_diracLaw,
              Measure.dirac_apply' _ (measurableSet_singleton h),
              Set.indicator_of_notMem fun h0 : (0 : Fitness) ∈ {h} ↦
                hh_pos.ne' (congrArg Subtype.val (Set.mem_singleton_iff.mp h0)).symm,
              mul_zero, zero_add] at hs
            have hreal := congrArg ENNReal.toReal hs
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hb_pos.le] at hreal
            simp only [Measure.real, zero_add] at hreal ⊢; exact hreal
          · have hm_pos : 0 < meanFitness (P n) :=
              lt_of_le_of_ne (meanFitness_nonneg (P n)) (Ne.symm hm0)
            rw [coe_sizeBiased_apply hm_pos (measurableSet_singleton h), lintegral_singleton]
              at hs
            have hreal := congrArg ENNReal.toReal hs
            rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
                (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hm_pos).ne')
                  (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))))
                (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
              ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
              ENNReal.toReal_inv, ENNReal.toReal_ofReal h1b_pos.le, ENNReal.toReal_ofReal hm_pos.le,
              ENNReal.toReal_ofReal hh_pos.le, ENNReal.toReal_ofReal hb_pos.le] at hreal
            simp only [Measure.real] at hreal ⊢
            dsimp only [P] at hreal ⊢
            rw [hreal, div_eq_mul_inv]; ring
        have hdiff_le : d (n + 1) ≤
            ((1 - (b : ℝ)) * (h : ℝ) / meanFitness (P' n)) * d n := by
          dsimp only [d]
          rw [hrec_P', hrec_P]
          split_ifs with hm0
          · have hP_sing0 : (P n : Measure Fitness).real {h} = 0 := by
              rw [(meanFitness_eq_zero_iff (P n)).mp hm0, Measure.real, coe_diracLaw,
                Measure.dirac_apply' _ (measurableSet_singleton h),
                Set.indicator_of_notMem fun h0 : (0 : Fitness) ∈ {h} ↦
                  hh_pos.ne' (congrArg Subtype.val (Set.mem_singleton_iff.mp h0)).symm,
                ENNReal.toReal_zero]
            rw [hP_sing0, sub_zero, zero_add]; ring_nf; exact le_rfl
          · have hm_pos : 0 < meanFitness (P n) :=
              lt_of_le_of_ne (meanFitness_nonneg (P n)) (Ne.symm hm0)
            have hm_le' : meanFitness (P n) ≤ meanFitness (P' n) :=
              ((hcomp n).stochOrder
                (supSupport_forwardSeq_const_le hb1 hQh hP₀.le n)).meanFitness_le
            have hinv_le : 1 / meanFitness (P' n) ≤ 1 / meanFitness (P n) :=
              one_div_le_one_div_of_le hm_pos hm_le'
            have hsing_nn : 0 ≤ (P n : Measure Fitness).real {h} := measureReal_nonneg
            have hterm_le : ((1 - (b : ℝ)) * (h : ℝ) / meanFitness (P' n)) *
                (P n : Measure Fitness).real {h} ≤
                ((1 - (b : ℝ)) * (h : ℝ) / meanFitness (P n)) *
                (P n : Measure Fitness).real {h} := by
              rw [div_eq_mul_one_div ((1 - (b : ℝ)) * (h : ℝ)),
                div_eq_mul_one_div ((1 - (b : ℝ)) * (h : ℝ))]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hinv_le (by positivity)) hsing_nn
            linarith
        exact hdiff_le.trans (mul_le_mul_of_nonneg_right hratio_le (hd_nonneg n))
      have hgeom : ∀ k : ℕ, d (N + k) ≤ r ^ k * d N := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [← Nat.add_assoc]
          calc d (N + k + 1)
              ≤ r * d (N + k) := hstep_d (N + k) (Nat.le_add_right N k)
            _ ≤ r * (r ^ k * d N) := mul_le_mul_of_nonneg_left ih hr0.le
            _ = r ^ (k + 1) * d N := by rw [pow_succ']; ring
      have hgeom_tendsto : Tendsto (fun k : ℕ ↦ r ^ k * d N) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).mul_const (d N)
      have hd_shift : Tendsto (fun k : ℕ ↦ d (N + k)) atTop (𝓝 0) :=
        squeeze_zero (fun k ↦ hd_nonneg (N + k)) hgeom hgeom_tendsto
      exact (tendsto_add_atTop_iff_nat N).mp (by simpa [Nat.add_comm] using hd_shift)
  have htv_diff : Tendsto (fun n ↦ tvDist (P n : Measure Fitness) (P' n : Measure Fitness))
      atTop (𝓝 0) := by
    have heq : (fun n ↦ tvDist (P n : Measure Fitness) (P' n : Measure Fitness)) =
        fun n ↦ 2 * d n := by
      ext n
      exact tvDist_eq_two_mul_singleton_sub_of_compLtOrder
        (supSupport_forwardSeq_const_le hb1 hQh hP₀.le n)
        (supSupport_forwardSeq_const_le hb1 hQh (by simp) n) (hcomp n)
    rw [heq]
    simpa using hd_tendsto.const_mul 2
  refine squeeze_zero (fun _ ↦ tvDist_nonneg) (fun n ↦ ?_)
    (by simpa using htv_diff.add hP'_tendsto)
  exact tvDist_triangle (P n : Measure Fitness) (P' n : Measure Fitness) (K : Measure Fitness)

/-! ### Auxiliary moment-ratio and discrete renewal lemmas for `Theorem 1`-2 -/

/-- Normalized `n`-th moment `m_n(u) / h^n` is strictly positive when `supSupport u = h` and
`0 < h`. -/
lemma moment_div_pow_pos {u : FitnessLaw} {h : Fitness}
    (hu : supSupport u = h) (hh : 0 < (h : ℝ)) (n : ℕ) :
    0 < moment n u / (h : ℝ) ^ n := by
  have hu0 : u ≠ diracLaw 0 := by
    intro h0
    have hs : supSupport u = 0 := by rw [h0]; simp
    exact hh.ne' (congrArg Subtype.val (hu.symm.trans hs))
  refine div_pos ?_ (pow_pos hh n)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [moment_zero]
  · exact (moment_pos_iff n hn u).mpr hu0

/-- Lower exponential bound `c * η^n ≤ m_n(u) / h^n` for any `0 < η < 1` when
`supSupport u = h`. -/
lemma moment_div_pow_ge_eta_pow {u : FitnessLaw} {h : Fitness}
    (hu : supSupport u = h) (hh : 0 < (h : ℝ)) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ c > 0, ∀ n : ℕ, c * η ^ n ≤ moment n u / (h : ℝ) ^ n := by
  have hy_mem : η * (h : ℝ) ∈ unitInterval :=
    ⟨mul_nonneg hη0.le hh.le, (mul_le_of_le_one_left h.2.1 hη1.le).trans h.2.2⟩
  let y : Fitness := ⟨η * (h : ℝ), hy_mem⟩
  have hy_lt : y < supSupport u := by
    rw [hu, ← Subtype.coe_lt_coe]
    change η * (h : ℝ) < (h : ℝ)
    nlinarith
  have hy_pos : 0 < (u : Measure Fitness) (Set.Ici y) :=
    ((lt_supSupport_iff (u := u) (a := y)).mp hy_lt).trans_le
      (measure_mono Set.Ioi_subset_Ici_self)
  refine ⟨(u : Measure Fitness).real (Set.Ici y),
    ENNReal.toReal_pos hy_pos.ne' (measure_ne_top _ _), fun n ↦ ?_⟩
  rw [moment_def, ← integral_div]
  have hint_eq : ∫ x : Fitness, (x : ℝ) ^ n / (h : ℝ) ^ n ∂(u : Measure Fitness) =
      ∫ x : Fitness, ((x : ℝ) / (h : ℝ)) ^ n ∂(u : Measure Fitness) := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [div_pow]
  rw [hint_eq]
  have hint_ge : ∫ x in Set.Ici y, η ^ n ∂(u : Measure Fitness) ≤
      ∫ x : Fitness, ((x : ℝ) / (h : ℝ)) ^ n ∂(u : Measure Fitness) := by
    refine le_trans (setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
      ((integrable_pow_fitness n u).div_const ((h : ℝ) ^ n) |>.congr
        (Eventually.of_forall fun x ↦ by dsimp only; rw [div_pow])).integrableOn
      measurableSet_Ici fun x hx ↦ ?_)
      (setIntegral_le_integral
        ((integrable_pow_fitness n u).div_const ((h : ℝ) ^ n) |>.congr
          (Eventually.of_forall fun x ↦ by dsimp only; rw [div_pow]))
        (Eventually.of_forall fun x ↦ pow_nonneg (div_nonneg x.2.1 hh.le) n))
    have hxy : η ≤ (x : ℝ) / (h : ℝ) := by
      rw [le_div_iff₀ hh]
      exact Subtype.coe_le_coe.mpr hx
    exact pow_le_pow_left₀ hη0.le hxy n
  rw [setIntegral_const, smul_eq_mul] at hint_ge
  exact hint_ge

/-- The consecutive normalized moment ratio `(m_{n+1}(u) / h^{n+1}) / (m_n(u) / h^n)` converges
to `1` when `supSupport u = h` and `0 < h`. -/
lemma tendsto_moment_div_pow_ratio {u : FitnessLaw} {h : Fitness}
    (hu : supSupport u = h) (hh : 0 < (h : ℝ)) :
    Tendsto (fun n : ℕ ↦ (moment (n + 1) u / (h : ℝ) ^ (n + 1)) /
      (moment n u / (h : ℝ) ^ n)) atTop (𝓝 1) := by
  let m : ℕ → ℝ := fun n ↦ moment n u / (h : ℝ) ^ n
  have hm_pos : ∀ n : ℕ, 0 < m n := moment_div_pow_pos hu hh
  have hratio_le1 : ∀ n : ℕ, m (n + 1) / m n ≤ 1 := by
    intro n
    rw [div_le_one (hm_pos n)]
    dsimp only [m]
    rw [div_le_div_iff₀ (pow_pos hh (n + 1)) (pow_pos hh n), pow_succ]
    have hmul_le : moment (n + 1) u ≤ (h : ℝ) * moment n u := by
      rw [moment_def, moment_def, ← integral_const_mul]
      refine integral_mono_ae (integrable_pow_fitness (n + 1) u)
        ((integrable_pow_fitness n u).const_mul (h : ℝ)) ?_
      filter_upwards [ae_le_supSupport u] with x hxh
      have hxh' : (x : ℝ) ≤ (h : ℝ) := Subtype.coe_le_coe.mpr (hxh.trans hu.le)
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right hxh' (pow_nonneg x.2.1 n)
    nlinarith [pow_pos hh n]
  rw [tendsto_order]
  refine ⟨fun c hc ↦ ?_, fun c hc ↦ Eventually.of_forall fun n ↦ (hratio_le1 n).trans_lt hc⟩
  by_cases hc0 : c ≤ 0
  · exact Eventually.of_forall fun n ↦ hc0.trans_lt (div_pos (hm_pos (n + 1)) (hm_pos n))
  push Not at hc0
  let η : ℝ := (1 + c) / 2
  have hη_gt_c : c < η := by dsimp only [η]; linarith
  have hη0 : 0 < η := lt_trans hc0 hη_gt_c
  have hη1 : η < 1 := by dsimp only [η]; linarith
  let η₂ : ℝ := (1 + η) / 2
  have hη₂_gt : η < η₂ := by dsimp only [η₂]; linarith
  have hη₂0 : 0 < η₂ := lt_trans hη0 hη₂_gt
  have hη₂1 : η₂ < 1 := by dsimp only [η₂]; linarith
  obtain ⟨c₂, hc₂_pos, hc₂_bound⟩ := moment_div_pow_ge_eta_pow hu hh hη₂0 hη₂1
  let y : Fitness := ⟨η * (h : ℝ),
    ⟨mul_nonneg hη0.le hh.le, (mul_le_of_le_one_left h.2.1 hη1.le).trans h.2.2⟩⟩
  have hlow_bound : ∀ n : ℕ, η * (1 - (1 / c₂) * (η / η₂) ^ n) ≤ m (n + 1) / m n := by
    intro n
    have hsplit : m n = (∫ x in Set.Iio y, ((x : ℝ) / (h : ℝ)) ^ n ∂(u : Measure Fitness)) +
        (∫ x in Set.Ici y, ((x : ℝ) / (h : ℝ)) ^ n ∂(u : Measure Fitness)) := by
      dsimp only [m]
      rw [moment_def, ← integral_div]
      have hcongr : ∫ x : Fitness, (x : ℝ) ^ n / (h : ℝ) ^ n ∂(u : Measure Fitness) =
          ∫ x : Fitness, ((x : ℝ) / (h : ℝ)) ^ n ∂(u : Measure Fitness) :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [div_pow])
      rw [hcongr, ← integral_add_compl measurableSet_Iio
        ((integrable_pow_fitness n u).div_const ((h : ℝ) ^ n) |>.congr
          (Eventually.of_forall fun x ↦ by dsimp only; rw [div_pow])), Set.compl_Iio]
    have hIio_le : (∫ x in Set.Iio y, ((x : ℝ) / (h : ℝ)) ^ n ∂(u : Measure Fitness)) ≤ η ^ n := by
      have h1 : (∫ x in Set.Iio y, ((x : ℝ) / (h : ℝ)) ^ n ∂(u : Measure Fitness)) ≤
          ∫ _ in Set.Iio y, η ^ n ∂(u : Measure Fitness) := by
        refine setIntegral_mono_on
          ((integrable_pow_fitness n u).div_const ((h : ℝ) ^ n) |>.congr
            (Eventually.of_forall fun x ↦ by dsimp only; rw [div_pow])).integrableOn
          (integrableOn_const (hs := measure_ne_top _ _)) measurableSet_Iio fun x hx ↦ ?_
        have hxy : (x : ℝ) / (h : ℝ) ≤ η := by
          rw [div_le_iff₀ hh]
          exact (Subtype.coe_lt_coe.mpr hx).le
        exact pow_le_pow_left₀ (div_nonneg x.2.1 hh.le) hxy n
      rw [setIntegral_const, smul_eq_mul] at h1
      exact h1.trans (mul_le_of_le_one_left (pow_nonneg hη0.le n) measureReal_le_one)
    have hm1_ge : η * (∫ x in Set.Ici y, ((x : ℝ) / (h : ℝ)) ^ n ∂(u : Measure Fitness)) ≤
        m (n + 1) := by
      dsimp only [m]
      rw [moment_def, ← integral_div]
      have hcongr : ∫ x : Fitness, (x : ℝ) ^ (n + 1) / (h : ℝ) ^ (n + 1) ∂(u : Measure Fitness) =
          ∫ x : Fitness, ((x : ℝ) / (h : ℝ)) ^ (n + 1) ∂(u : Measure Fitness) :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [div_pow])
      rw [hcongr, ← integral_const_mul]
      refine le_trans (setIntegral_mono_on
        (((integrable_pow_fitness n u).div_const ((h : ℝ) ^ n) |>.congr
          (Eventually.of_forall fun x ↦ by dsimp only; rw [div_pow])).integrableOn.const_mul η)
        ((integrable_pow_fitness (n + 1) u).div_const ((h : ℝ) ^ (n + 1)) |>.congr
          (Eventually.of_forall fun x ↦ by dsimp only; rw [div_pow])).integrableOn
        measurableSet_Ici fun x hx ↦ ?_)
        (setIntegral_le_integral
          ((integrable_pow_fitness (n + 1) u).div_const ((h : ℝ) ^ (n + 1)) |>.congr
            (Eventually.of_forall fun x ↦ by dsimp only; rw [div_pow]))
          (Eventually.of_forall fun x ↦ pow_nonneg (div_nonneg x.2.1 hh.le) (n + 1)))
      have hxy : η ≤ (x : ℝ) / (h : ℝ) := by
        rw [le_div_iff₀ hh]
        exact Subtype.coe_le_coe.mpr hx
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right hxy (pow_nonneg (div_nonneg x.2.1 hh.le) n)
    have hIci_ge :
        m n - η ^ n ≤ ∫ x in Set.Ici y, ((x : ℝ) / (h : ℝ)) ^ n ∂(u : Measure Fitness) := by
      linarith
    have hm1_ge' : η * (m n - η ^ n) ≤ m (n + 1) :=
      (mul_le_mul_of_nonneg_left hIci_ge hη0.le).trans hm1_ge
    have hdiv_ge : η * (1 - η ^ n / m n) ≤ m (n + 1) / m n := by
      rw [le_div_iff₀ (hm_pos n)]
      have heq : η * (1 - η ^ n / m n) * m n = η * (m n - η ^ n) := by
        field_simp [(hm_pos n).ne']
      linarith
    have hratio_pow : η ^ n / m n ≤ (1 / c₂) * (η / η₂) ^ n := by
      have h1 : η ^ n / m n ≤ η ^ n / (c₂ * η₂ ^ n) :=
        div_le_div_of_nonneg_left (pow_nonneg hη0.le n)
          (mul_pos hc₂_pos (pow_pos hη₂0 n)) (hc₂_bound n)
      refine h1.trans_eq ?_
      symm
      rw [div_pow, one_div_mul_eq_div, div_div, mul_comm (η₂ ^ n) c₂]
    have h1 : 1 - (1 / c₂) * (η / η₂) ^ n ≤ 1 - η ^ n / m n := by linarith
    exact (mul_le_mul_of_nonneg_left h1 hη0.le).trans hdiv_ge
  have ht_lim : Tendsto (fun n : ℕ ↦ η * (1 - (1 / c₂) * (η / η₂) ^ n)) atTop (𝓝 η) := by
    have hq0 : 0 ≤ η / η₂ := div_nonneg hη0.le hη₂0.le
    have hq1 : η / η₂ < 1 := (div_lt_one hη₂0).mpr hη₂_gt
    have hp := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (1 / c₂)).const_sub 1
    simpa using hp.const_mul η
  filter_upwards [ht_lim.eventually (eventually_gt_nhds hη_gt_c)] with n hn
  exact hn.trans_le (hlow_bound n)

/-- The consecutive normalized moment ratio `(m_{n+1}(u) / h^{n+1}) / (m_n(u) / h^n)` is
monotone nondecreasing in `n`. -/
lemma moment_div_pow_ratio_monotone {u : FitnessLaw} {h : Fitness}
    (hu : supSupport u = h) (hh : 0 < (h : ℝ)) :
    Monotone (fun n : ℕ ↦ (moment (n + 1) u / (h : ℝ) ^ (n + 1)) /
      (moment n u / (h : ℝ) ^ n)) := by
  have hu0 : u ≠ diracLaw 0 := by
    intro h0
    have hs : supSupport u = 0 := by rw [h0]; simp
    exact hh.ne' (congrArg Subtype.val (hu.symm.trans hs))
  refine monotone_nat_of_le_succ fun n ↦ ?_
  have hm_n : 0 < moment n u := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [moment_zero]
    · exact (moment_pos_iff n hn u).mpr hu0
  have hm_n1 : 0 < moment (n + 1) u := (moment_pos_iff (n + 1) (Nat.succ_pos _) u).mpr hu0
  have hmean_eq : ∀ k : ℕ, 0 < moment k u →
      meanFitness (powerTiltedLaw k u) = moment (k + 1) u / moment k u := by
    intro k hk
    rw [meanFitness_def, integral_powerTiltedLaw hk, smul_eq_mul, inv_mul_eq_div, moment_def]
    rfl
  have hratio_eq : ∀ k : ℕ, 0 < moment k u →
      (moment (k + 1) u / (h : ℝ) ^ (k + 1)) / (moment k u / (h : ℝ) ^ k) =
        meanFitness (powerTiltedLaw k u) / (h : ℝ) := by
    intro k hk
    rw [hmean_eq k hk, pow_succ]
    field_simp [hh.ne', hk.ne']
  rw [hratio_eq n hm_n, hratio_eq (n + 1) hm_n1]
  refine div_le_div_of_nonneg_right ?_ hh.le
  rw [← sizeBiased_powerTiltedLaw n u]
  exact (StochOrder.le_sizeBiased (powerTiltedLaw n u)).meanFitness_le

private def renewalResolventAux (a : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | _ + 1, 0 => 1
  | fuel + 1, m + 1 =>
    ∑ k ∈ Finset.Icc 1 (m + 1), a k * renewalResolventAux a fuel (m + 1 - k)

private def renewalResolvent (a : ℕ → ℝ) (m : ℕ) : ℝ :=
  renewalResolventAux a (m + 1) m

private lemma renewalResolventAux_eq (a : ℕ → ℝ) :
    ∀ fuel m : ℕ, m ≤ fuel → renewalResolventAux a (fuel + 1) m = renewalResolvent a m
  | _, 0, _ => rfl
  | 0, m + 1, hm => by omega
  | fuel + 1, m + 1, hm => by
    dsimp only [renewalResolvent, renewalResolventAux]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    congr 1
    exact (renewalResolventAux_eq a fuel (m + 1 - k) (by omega)).trans
      (renewalResolventAux_eq a m (m + 1 - k) (by omega)).symm

private lemma renewalResolvent_zero (a : ℕ → ℝ) : renewalResolvent a 0 = 1 := rfl

private lemma renewalResolvent_succ (a : ℕ → ℝ) (m : ℕ) :
    renewalResolvent a (m + 1) =
      ∑ k ∈ Finset.Icc 1 (m + 1), a k * renewalResolvent a (m + 1 - k) := by
  dsimp only [renewalResolvent, renewalResolventAux]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  congr 1
  exact renewalResolventAux_eq a m (m + 1 - k) (by omega)

private lemma renewalResolvent_nonneg {a : ℕ → ℝ} (ha : ∀ k ≥ 1, 0 ≤ a k) :
    ∀ m : ℕ, 0 ≤ renewalResolvent a m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | m
    · simp [renewalResolvent_zero]
    · rw [renewalResolvent_succ]
      refine Finset.sum_nonneg fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      exact mul_nonneg (ha k hk1) (ih (m + 1 - k) (by omega))

private lemma summable_renewalResolvent {a : ℕ → ℝ} (ha0 : a 0 = 0) (ha : ∀ k ≥ 1, 0 ≤ a k)
    (hasum : Summable a) (hρ : ∑' k, a k < 1) :
    Summable (renewalResolvent a) := by
  let ρ : ℝ := ∑' k, a k
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ
  refine summable_of_sum_range_le (renewalResolvent_nonneg ha) (c := (1 - ρ)⁻¹) fun N ↦ ?_
  rcases N with _ | N
  · simp [inv_nonneg.mpr h1ρ.le]
  have hsum_le : ∑ m ∈ Finset.range (N + 1), renewalResolvent a m ≤
      1 + ρ * ∑ m ∈ Finset.range (N + 1), renewalResolvent a m := by
    conv_lhs => rw [Finset.sum_range_succ', renewalResolvent_zero, add_comm]
    gcongr
    calc ∑ m ∈ Finset.range N, renewalResolvent a (m + 1)
        = ∑ m ∈ Finset.range N,
            ∑ k ∈ Finset.Icc 1 (m + 1), a k * renewalResolvent a (m + 1 - k) := by
          refine Finset.sum_congr rfl fun m _ ↦ renewalResolvent_succ a m
      _ ≤ ∑ m ∈ Finset.range N,
            ∑ k ∈ Finset.Icc 1 N,
              if k ≤ m + 1 then a k * renewalResolvent a (m + 1 - k) else 0 := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hmN : m < N := Finset.mem_range.mp hm
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun k hk _ ↦ ?_)
          · simp only [Finset.mem_Icc] at hk
            simp only [Finset.mem_filter, Finset.mem_Icc]
            exact ⟨⟨hk.1, hk.2.trans (by omega)⟩, hk.2⟩
          · exact mul_nonneg (ha k (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1)
              (renewalResolvent_nonneg ha _)
      _ = ∑ k ∈ Finset.Icc 1 N, a k *
            ∑ m ∈ Finset.range N, if k ≤ m + 1 then renewalResolvent a (m + 1 - k) else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          split_ifs <;> ring
      _ ≤ ∑ k ∈ Finset.Icc 1 N, a k * ∑ j ∈ Finset.range (N + 1), renewalResolvent a j := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          refine mul_le_mul_of_nonneg_left ?_ (ha k hk1)
          have h1 : (∑ m ∈ Finset.range N,
              if k ≤ m + 1 then renewalResolvent a (m + 1 - k) else 0) =
              ∑ m ∈ Finset.Ico (k - 1) N, renewalResolvent a (m + 1 - k) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr (by
              ext m
              simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
              constructor <;> intro hm <;> omega) fun m _ ↦ rfl
          rw [h1]
          have hinj : Set.InjOn (fun m ↦ m + 1 - k) (Finset.Ico (k - 1) N) :=
            fun m₁ hm₁ m₂ hm₂ heq ↦ by
              dsimp only at heq
              have := (Finset.mem_Ico.mp hm₁).1; have := (Finset.mem_Ico.mp hm₂).1; omega
          have hsub :
              (Finset.Ico (k - 1) N).image (fun m ↦ m + 1 - k) ⊆ Finset.range (N + 1) := by
            intro j hj
            obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hj
            have := Finset.mem_Ico.mp hm
            exact Finset.mem_range.mpr (by omega)
          rw [← Finset.sum_image hinj]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦
            renewalResolvent_nonneg ha j
      _ = (∑ k ∈ Finset.Icc 1 N, a k) * ∑ j ∈ Finset.range (N + 1), renewalResolvent a j := by
          rw [← Finset.sum_mul]
      _ ≤ ρ * ∑ j ∈ Finset.range (N + 1), renewalResolvent a j := by
          refine mul_le_mul_of_nonneg_right ?_
            (Finset.sum_nonneg fun j _ ↦ renewalResolvent_nonneg ha j)
          have hsub : Finset.Icc 1 N ⊆ Finset.range (N + 1) := fun k hk ↦ by
            simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ by
            rcases k with _ | k
            · simp [ha0]
            · exact ha (k + 1) (by omega)).trans
            (hasum.sum_le_tsum _ (fun k _ ↦ by
              rcases k with _ | k
              · simp [ha0]
              · exact ha (k + 1) (by omega)))
  rw [inv_eq_one_div, le_div_iff₀ h1ρ]
  nlinarith

private lemma renewal_eq_convolution {a v u : ℕ → ℝ}
    (hu : ∀ n : ℕ, u n = v n + ∑ k ∈ Finset.Icc 1 n, a k * u (n - k)) (n : ℕ) :
    u n = ∑ m ∈ Finset.range (n + 1), renewalResolvent a m * v (n - m) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [hu n]
    rcases n with _ | n
    · simp [renewalResolvent_zero]
    · have hsum_ih : ∑ k ∈ Finset.Icc 1 (n + 1), a k * u (n + 1 - k) =
          ∑ k ∈ Finset.Icc 1 (n + 1), a k *
            ∑ j ∈ Finset.range (n + 2 - k), renewalResolvent a j * v (n + 1 - k - j) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hk2 : k ≤ n + 1 := (Finset.mem_Icc.mp hk).2
        have hidx : n + 1 - k + 1 = n + 2 - k := by omega
        rw [ih (n + 1 - k) (by omega), hidx]
      rw [hsum_ih]
      conv_rhs => rw [Finset.sum_range_succ', renewalResolvent_zero, one_mul, add_comm]
      congr 1
      have hreidx :
          (∑ m ∈ Finset.range (n + 1), renewalResolvent a (m + 1) * v (n - m)) =
          ∑ m ∈ Finset.Icc 1 (n + 1),
            (∑ k ∈ Finset.Icc 1 m, a k * renewalResolvent a (m - k)) * v (n + 1 - m) := by
        refine Finset.sum_bij (fun m _ ↦ m + 1)
          (fun m hm ↦ by simp only [Finset.mem_range] at hm; simp only [Finset.mem_Icc]; omega)
          (fun _ _ _ _ h ↦ by omega)
          (fun m hm ↦ ⟨m - 1,
            by simp only [Finset.mem_Icc] at hm; simp only [Finset.mem_range]; omega,
            by simp only [Finset.mem_Icc] at hm; omega⟩)
          (fun m _ ↦ by
            rw [renewalResolvent_succ]
            have hsub : n + 1 - (m + 1) = n - m := by omega
            rw [hsub])
      have hsub_rhs : ∀ k : ℕ, n + 1 - (k + 1) = n - k := fun _ ↦ by omega
      simp_rw [hsub_rhs]
      rw [hreidx]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij
        (fun p _ ↦ ⟨p.1 + p.2, p.1⟩)
        (fun p hp ↦ by
          rcases p with ⟨k, j⟩
          simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp ⊢
          omega)
        (fun p₁ _ p₂ _ h ↦ by
          rcases p₁ with ⟨k₁, j₁⟩
          rcases p₂ with ⟨k₂, j₂⟩
          simp only [Sigma.mk.inj_iff] at h
          rcases h with ⟨h1, h2⟩
          obtain rfl : k₁ = k₂ := eq_of_heq h2
          congr; omega)
        (fun q hq ↦ by
          rcases q with ⟨m, k⟩
          simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
          refine ⟨⟨k, m - k⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range]; omega
          · have hmk : k + (m - k) = m := by omega
            simp [hmk])
        (fun p hp ↦ by
          rcases p with ⟨k, j⟩
          simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp
          have hsub : n + 1 - (k + j) = n + 1 - k - j := by omega
          have hsub2 : k + j - k = j := by omega
          rw [hsub, hsub2]; ring)

/-- Discrete renewal lower bound `(1 - ε) u_n ≤ u_{n+1}` when the renewal kernel `a_k` decays
exponentially (`a_k ≤ C q^k` with `0 ≤ q < 1`) and `∑' k, a_k < 1`. -/
lemma eventually_one_sub_mul_le_of_exp_decay {a v u : ℕ → ℝ}
    (ha0 : a 0 = 0) (ha : ∀ k ≥ 1, 0 ≤ a k) (hasum : Summable a) (hρ : ∑' k, a k < 1)
    (hv_pos : ∀ n : ℕ, 0 < v n) (hv_anti : ∀ n : ℕ, v (n + 1) ≤ v n)
    (hv_ratio_mono : Monotone (fun n : ℕ ↦ v (n + 1) / v n))
    (hv_ratio : Tendsto (fun n : ℕ ↦ v (n + 1) / v n) atTop (𝓝 1))
    (hv_eta : ∀ η : ℝ, 0 < η → η < 1 → ∃ c > 0, ∀ n : ℕ, c * η ^ n ≤ v n)
    {C q : ℝ} (hC : 0 ≤ C) (hq0 : 0 ≤ q) (hq1 : q < 1) (ha_exp : ∀ k ≥ 1, a k ≤ C * q ^ k)
    (hu : ∀ n : ℕ, u n = v n + ∑ k ∈ Finset.Icc 1 n, a k * u (n - k)) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, (1 - ε) * u n ≤ u (n + 1) := by
  intro ε hε
  by_cases hε1 : 1 ≤ ε
  · exact Eventually.of_forall fun n ↦ by
      have hu_nn : 0 ≤ u n := by
        rw [renewal_eq_convolution hu n]
        exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (renewalResolvent_nonneg ha m) (hv_pos _).le
      have hu1_nn : 0 ≤ u (n + 1) := by
        rw [renewal_eq_convolution hu (n + 1)]
        exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (renewalResolvent_nonneg ha m) (hv_pos _).le
      nlinarith
  push Not at hε1
  rcases eq_or_lt_of_le hq0 with rfl | hq_pos
  · have ha_zero : ∀ k ≥ 1, a k = 0 := fun k hk ↦
      le_antisymm (by simpa [Nat.ne_of_gt hk] using ha_exp k hk) (ha k hk)
    have hu_eq_v : ∀ n : ℕ, u n = v n := fun n ↦ by
      rw [hu n]
      have hsum0 : ∑ k ∈ Finset.Icc 1 n, a k * u (n - k) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [ha_zero k (Finset.mem_Icc.mp hk).1, zero_mul]
      rw [hsum0, add_zero]
    filter_upwards [hv_ratio.eventually (eventually_gt_nhds (show 1 - ε < 1 by linarith))] with n hn
    rw [hu_eq_v n, hu_eq_v (n + 1)]
    exact ((lt_div_iff₀ (hv_pos n)).mp hn).le
  let ρ : ℝ := ∑' k, a k
  have hρ_nn : 0 ≤ ρ := tsum_nonneg fun k ↦ by
    rcases k with _ | k
    · simp [ha0]
    · exact ha (k + 1) (by omega)
  let r₀ : ℝ := (1 + q) / 2
  have hr₀_gt : q < r₀ := by dsimp only [r₀]; linarith
  have hr₀0 : 0 < r₀ := lt_trans hq_pos hr₀_gt
  have hr₀1 : r₀ < 1 := by dsimp only [r₀]; linarith
  let s : ℝ := q / r₀
  have hs0 : 0 < s := div_pos hq_pos hr₀0
  have hs1 : s < 1 := (div_lt_one hr₀0).mpr hr₀_gt
  have htail_lim : Tendsto (fun K : ℕ ↦ C * s ^ (K + 1) / (1 - s)) atTop (𝓝 0) := by
    have h1 := ((tendsto_pow_atTop_nhds_zero_of_lt_one hs0.le hs1).comp
      (tendsto_add_atTop_nat 1)).const_mul C
    simpa using h1.div_const (1 - s)
  obtain ⟨K₀', hK₀'⟩ := eventually_atTop.mp
    (htail_lim.eventually (eventually_lt_nhds (show 0 < (1 - ρ) / 2 by linarith)))
  let K₀ : ℕ := max 1 K₀'
  have hK₀_pos : 1 ≤ K₀ := le_max_left _ _
  have hK₀_tail : C * s ^ (K₀ + 1) / (1 - s) ≤ (1 - ρ) / 2 :=
    (hK₀' K₀ (le_max_right _ _)).le
  let α : ℝ := (1 + ρ) / 2
  have hα0 : 0 < α := by dsimp only [α]; linarith
  have hα1 : α < 1 := by dsimp only [α]; linarith
  let q₁ : ℝ := max r₀ (α ^ (1 / (K₀ : ℝ)))
  have hq₁_ge_r₀ : r₀ ≤ q₁ := le_max_left _ _
  have hq₁_gt_q : q < q₁ := lt_of_lt_of_le hr₀_gt hq₁_ge_r₀
  have hq₁0 : 0 < q₁ := lt_trans hq_pos hq₁_gt_q
  have hq₁1 : q₁ < 1 :=
    max_lt hr₀1 (Real.rpow_lt_one hα0.le hα1 (by positivity))
  have hα_le_q₁ : α ≤ q₁ ^ K₀ := by
    have hK₀_ne : (K₀ : ℝ) ≠ 0 := by positivity
    calc α = (α ^ (1 / (K₀ : ℝ))) ^ (K₀ : ℝ) := by
          rw [← Real.rpow_mul hα0.le, one_div_mul_cancel hK₀_ne, Real.rpow_one]
      _ = (α ^ (1 / (K₀ : ℝ))) ^ K₀ := Real.rpow_natCast _ K₀
      _ ≤ q₁ ^ K₀ := pow_le_pow_left₀ (Real.rpow_nonneg hα0.le _) (le_max_right _ _) K₀
  have hR_le : ∀ m : ℕ, renewalResolvent a m ≤ q₁ ^ m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | m
      · simp [renewalResolvent_zero]
      · rw [renewalResolvent_succ]
        have hstep1 : ∑ k ∈ Finset.Icc 1 (m + 1), a k * renewalResolvent a (m + 1 - k) ≤
            q₁ ^ (m + 1) * ∑ k ∈ Finset.Icc 1 (m + 1), a k / q₁ ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hk2 : k ≤ m + 1 := (Finset.mem_Icc.mp hk).2
          have h1 := mul_le_mul_of_nonneg_left (ih (m + 1 - k) (by omega)) (ha k hk1)
          refine h1.trans_eq ?_
          have hpow : q₁ ^ (m + 1) = q₁ ^ (m + 1 - k) * q₁ ^ k := by
            rw [← pow_add, Nat.sub_add_cancel hk2]
          rw [hpow]
          field_simp [(pow_pos hq₁0 k).ne']
        have hsum_split : ∑ k ∈ Finset.Icc 1 (m + 1), a k / q₁ ^ k ≤ 1 := by
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (m + 1)) (· ≤ K₀)]
          have hS₁ : ∑ k ∈ (Finset.Icc 1 (m + 1)).filter (· ≤ K₀), a k / q₁ ^ k ≤ ρ / α := by
            calc ∑ k ∈ (Finset.Icc 1 (m + 1)).filter (· ≤ K₀), a k / q₁ ^ k
                ≤ ∑ k ∈ (Finset.Icc 1 (m + 1)).filter (· ≤ K₀), a k / α := by
                  refine Finset.sum_le_sum fun k hk ↦ ?_
                  simp only [Finset.mem_filter, Finset.mem_Icc] at hk
                  have hpow_ge : α ≤ q₁ ^ k :=
                    hα_le_q₁.trans (pow_le_pow_of_le_one hq₁0.le hq₁1.le hk.2)
                  exact div_le_div_of_nonneg_left (ha k hk.1.1) hα0 hpow_ge
              _ = (∑ k ∈ (Finset.Icc 1 (m + 1)).filter (· ≤ K₀), a k) / α := by
                  rw [← Finset.sum_div]
              _ ≤ ρ / α := by
                  refine div_le_div_of_nonneg_right ?_ hα0.le
                  exact hasum.sum_le_tsum _ fun k _ ↦ by
                    rcases k with _ | k
                    · simp [ha0]
                    · exact ha (k + 1) (by omega)
          have hS₂ : ∑ k ∈ (Finset.Icc 1 (m + 1)).filter (fun k ↦ ¬k ≤ K₀), a k / q₁ ^ k ≤
              (1 - ρ) / 2 := by
            by_cases hmK : m + 1 ≤ K₀
            · have hemp : (Finset.Icc 1 (m + 1)).filter (fun k ↦ ¬k ≤ K₀) = ∅ := by
                ext k
                simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
                omega
              rw [hemp, Finset.sum_empty]
              linarith
            · push Not at hmK
              have hsub : (Finset.Icc 1 (m + 1)).filter (fun k ↦ ¬k ≤ K₀) ⊆
                  Finset.Ico (K₀ + 1) (m + 2) := fun k hk ↦ by
                simp only [Finset.mem_filter, Finset.mem_Icc] at hk
                simp only [Finset.mem_Ico]
                omega
              calc ∑ k ∈ (Finset.Icc 1 (m + 1)).filter (fun k ↦ ¬k ≤ K₀), a k / q₁ ^ k
                  ≤ ∑ k ∈ Finset.Ico (K₀ + 1) (m + 2), a k / q₁ ^ k :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ ↦
                      div_nonneg (ha k (by simp only [Finset.mem_Ico] at hk; omega))
                        (pow_nonneg hq₁0.le _)
                _ ≤ ∑ k ∈ Finset.Ico (K₀ + 1) (m + 2), C * s ^ k := by
                    refine Finset.sum_le_sum fun k hk ↦ ?_
                    have hk1 : 1 ≤ k := by simp only [Finset.mem_Ico] at hk; omega
                    have hq_div : q / q₁ ≤ s :=
                      div_le_div_of_nonneg_left hq_pos.le hr₀0 hq₁_ge_r₀
                    calc a k / q₁ ^ k ≤ (C * q ^ k) / q₁ ^ k :=
                          div_le_div_of_nonneg_right (ha_exp k hk1) (pow_nonneg hq₁0.le _)
                      _ = C * (q / q₁) ^ k := by rw [div_pow, mul_div_assoc]
                      _ ≤ C * s ^ k := mul_le_mul_of_nonneg_left
                          (pow_le_pow_left₀ (div_nonneg hq_pos.le hq₁0.le) hq_div k) hC
                _ = C * s ^ (K₀ + 1) * ∑ j ∈ Finset.range (m + 1 - K₀), s ^ j := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_bij (fun k _ ↦ k - (K₀ + 1))
                      (fun k hk ↦ by
                        simp only [Finset.mem_Ico] at hk; simp only [Finset.mem_range]; omega)
                      (fun k₁ hk₁ k₂ hk₂ h ↦ by
                        simp only [Finset.mem_Ico] at hk₁ hk₂; omega)
                      (fun j hj ↦ ⟨j + (K₀ + 1),
                        by simp only [Finset.mem_range] at hj; simp only [Finset.mem_Ico]; omega,
                        by omega⟩)
                      (fun k hk ↦ by
                        simp only [Finset.mem_Ico] at hk
                        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hk.1])
                _ ≤ C * s ^ (K₀ + 1) / (1 - s) := by
                    rw [geom_sum_eq hs1.ne, ← neg_div_neg_eq, neg_sub (s ^ (m + 1 - K₀)) 1,
                      neg_sub s 1, mul_div_assoc']
                    refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hs1).le
                    have : 0 ≤ C * s ^ (K₀ + 1) * s ^ (m + 1 - K₀) := by positivity
                    linarith
                _ ≤ (1 - ρ) / 2 := hK₀_tail
          have hcomb : ρ / α + (1 - ρ) / 2 ≤ 1 := by
            dsimp only [α]
            have h1 : ρ / ((1 + ρ) / 2) = 2 * ρ / (1 + ρ) := by field_simp
            have h2 : (1 - ρ) / 2 ≤ (1 - ρ) / (1 + ρ) :=
              div_le_div_of_nonneg_left (sub_nonneg.mpr hρ.le) (by linarith) (by linarith)
            rw [h1]
            have h3 : 2 * ρ / (1 + ρ) + (1 - ρ) / (1 + ρ) = 1 := by
              rw [← add_div]
              field_simp [(show (1 + ρ) ≠ 0 by linarith)]
              ring
            linarith
          linarith
        exact hstep1.trans
          ((mul_le_mul_of_nonneg_left hsum_split (pow_nonneg hq₁0.le _)).trans (by simp))
  let q_half : ℝ := q₁ ^ (1 / 2 : ℝ)
  have hqh0 : 0 < q_half := Real.rpow_pos_of_pos hq₁0 _
  have hqh1 : q_half < 1 := Real.rpow_lt_one hq₁0.le hq₁1 (by norm_num)
  let η : ℝ := (1 + q_half) / 2
  have hη_gt : q_half < η := by dsimp only [η]; linarith
  have hη0 : 0 < η := lt_trans hqh0 hη_gt
  have hη1 : η < 1 := by dsimp only [η]; linarith
  obtain ⟨c, hc_pos, hc_v⟩ := hv_eta η hη0 hη1
  have hv_anti_le : ∀ i j : ℕ, i ≤ j → v j ≤ v i := by
    intro i j hij
    induction hij with
    | refl => exact le_rfl
    | step _ ih => exact (hv_anti _).trans ih
  have htail_tendsto :
      Tendsto (fun n : ℕ ↦ (v 0 / (1 - q₁)) * q₁ ^ (n / 2 + 1) / v n) atTop (𝓝 0) := by
    have hbound : ∀ n : ℕ,
        |(v 0 / (1 - q₁)) * q₁ ^ (n / 2 + 1) / v n| ≤
          (v 0 / ((1 - q₁) * c)) * (q_half / η) ^ n := by
      intro n
      have hnn : 0 ≤ (v 0 / (1 - q₁)) * q₁ ^ (n / 2 + 1) / v n := by
        positivity [hv_pos 0, sub_pos.mpr hq₁1, hv_pos n]
      rw [abs_of_nonneg hnn]
      have hq_le : q₁ ^ (n / 2 + 1) ≤ q_half ^ n := by
        dsimp only [q_half]
        rw [← Real.rpow_natCast q₁ (n / 2 + 1), ← Real.rpow_natCast (q₁ ^ (1 / 2 : ℝ)) n,
          ← Real.rpow_mul hq₁0.le]
        refine Real.rpow_le_rpow_of_exponent_ge hq₁0 hq₁1.le ?_
        have hnat : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) + 1) := by
          exact_mod_cast (show n ≤ 2 * (n / 2 + 1) by omega)
        have hhalf : (1 / 2 : ℝ) * (n : ℝ) ≤ (((n / 2 + 1 : ℕ) : ℝ)) := by push_cast; linarith
        exact hhalf
      calc (v 0 / (1 - q₁)) * q₁ ^ (n / 2 + 1) / v n
          ≤ (v 0 / (1 - q₁)) * q_half ^ n / (c * η ^ n) :=
            div_le_div₀ (by positivity [hv_pos 0, sub_pos.mpr hq₁1])
              (mul_le_mul_of_nonneg_left hq_le (by positivity [hv_pos 0, sub_pos.mpr hq₁1]))
              (by positivity) (hc_v n)
        _ = (v 0 / ((1 - q₁) * c)) * (q_half / η) ^ n := by
            rw [div_pow (a := q_half) (b := η)]
            field_simp [(sub_pos.mpr hq₁1).ne', hc_pos.ne', (pow_pos hη0 n).ne']
    exact squeeze_zero_norm hbound
      (by simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hqh0.le hη0.le)
        ((div_lt_one hη0).mpr hη_gt)).const_mul (v 0 / ((1 - q₁) * c))))
  have hr_half : Tendsto (fun n : ℕ ↦ v (n - n / 2 + 1) / v (n - n / 2)) atTop (𝓝 1) :=
    hv_ratio.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩)
  filter_upwards [htail_tendsto.eventually (eventually_lt_nhds (show 0 < ε / 4 by linarith)),
    hr_half.eventually (eventually_gt_nhds (show 1 - ε / 4 < 1 by linarith))] with
      n htail hr_n
  have hu_ge_v : v n ≤ u n := by
    rw [renewal_eq_convolution hu n, Finset.sum_range_succ', renewalResolvent_zero, one_mul,
      Nat.sub_zero]
    have hnn : 0 ≤ ∑ m ∈ Finset.range n, renewalResolvent a (m + 1) * v (n - (m + 1)) :=
      Finset.sum_nonneg fun m _ ↦ mul_nonneg (renewalResolvent_nonneg ha _) (hv_pos _).le
    linarith
  have htail_sum :
      ∑ m ∈ Finset.Ico (n / 2 + 1) (n + 1), renewalResolvent a m * v (n - m) ≤
        (ε / 4) * u n := by
    have h1 : ∑ m ∈ Finset.Ico (n / 2 + 1) (n + 1), renewalResolvent a m * v (n - m) ≤
        v 0 * ∑ m ∈ Finset.Ico (n / 2 + 1) (n + 1), q₁ ^ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      rw [mul_comm]
      exact mul_le_mul (hv_anti_le 0 (n - m) (Nat.zero_le _)) (hR_le m)
        (renewalResolvent_nonneg ha m) (hv_pos 0).le
    have h2 : ∑ m ∈ Finset.Ico (n / 2 + 1) (n + 1), q₁ ^ m ≤ q₁ ^ (n / 2 + 1) / (1 - q₁) := by
      have hshift : ∑ m ∈ Finset.Ico (n / 2 + 1) (n + 1), q₁ ^ m =
          q₁ ^ (n / 2 + 1) * ∑ j ∈ Finset.range (n - n / 2), q₁ ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun m _ ↦ m - (n / 2 + 1))
          (fun m hm ↦ by simp only [Finset.mem_Ico] at hm; simp only [Finset.mem_range]; omega)
          (fun m₁ hm₁ m₂ hm₂ h ↦ by simp only [Finset.mem_Ico] at hm₁ hm₂; omega)
          (fun j hj ↦ ⟨j + (n / 2 + 1),
            by simp only [Finset.mem_range] at hj; simp only [Finset.mem_Ico]; omega,
            by omega⟩)
          (fun m hm ↦ by
            simp only [Finset.mem_Ico] at hm
            rw [← pow_add, Nat.add_sub_of_le hm.1])
      rw [hshift, geom_sum_eq hq₁1.ne, ← neg_div_neg_eq, neg_sub (q₁ ^ (n - n / 2)) 1,
        neg_sub q₁ 1, mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hq₁1).le
      have : 0 ≤ q₁ ^ (n / 2 + 1) * q₁ ^ (n - n / 2) := by positivity
      linarith
    have h3 : v 0 * (q₁ ^ (n / 2 + 1) / (1 - q₁)) ≤ (ε / 4) * v n := by
      rw [← mul_div_assoc, ← div_mul_eq_mul_div, ← div_le_iff₀ (hv_pos n)]
      exact htail.le
    calc ∑ m ∈ Finset.Ico (n / 2 + 1) (n + 1), renewalResolvent a m * v (n - m)
        ≤ v 0 * (q₁ ^ (n / 2 + 1) / (1 - q₁)) := h1.trans
          (mul_le_mul_of_nonneg_left h2 (hv_pos 0).le)
      _ ≤ (ε / 4) * v n := h3
      _ ≤ (ε / 4) * u n := mul_le_mul_of_nonneg_left hu_ge_v (by positivity)
  have hhead_v : ∀ m ∈ Finset.range (n / 2 + 1), (1 - ε / 4) * v (n - m) ≤ v (n + 1 - m) := by
    intro m hm
    have hm_le : m ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hidx_ge : n - n / 2 ≤ n - m := by omega
    have hstep_eq : n + 1 - m = n - m + 1 := by omega
    rw [hstep_eq, ← le_div_iff₀ (hv_pos (n - m))]
    exact (hr_n.le).trans (hv_ratio_mono hidx_ge)
  have hsplit_u : u n =
      (∑ m ∈ Finset.range (n / 2 + 1), renewalResolvent a m * v (n - m)) +
      (∑ m ∈ Finset.Ico (n / 2 + 1) (n + 1), renewalResolvent a m * v (n - m)) := by
    rw [renewal_eq_convolution hu n,
      Finset.sum_range_add_sum_Ico _ (show n / 2 + 1 ≤ n + 1 by omega)]
  have hu1_ge : (1 - ε / 4) * (∑ m ∈ Finset.range (n / 2 + 1), renewalResolvent a m * v (n - m)) ≤
      u (n + 1) := by
    rw [renewal_eq_convolution hu (n + 1), Finset.mul_sum]
    have hsub : Finset.range (n / 2 + 1) ⊆ Finset.range (n + 2) := fun m hm ↦ by
      simp only [Finset.mem_range] at hm ⊢; omega
    refine (Finset.sum_le_sum fun m hm ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦
        mul_nonneg (renewalResolvent_nonneg ha m) (hv_pos _).le)
    calc (1 - ε / 4) * (renewalResolvent a m * v (n - m))
        = renewalResolvent a m * ((1 - ε / 4) * v (n - m)) := by ring
      _ ≤ renewalResolvent a m * v (n + 1 - m) :=
          mul_le_mul_of_nonneg_left (hhead_v m hm) (renewalResolvent_nonneg ha m)
  have hquad : (1 - ε / 4) * ((1 - ε / 4) * u n) ≤ u (n + 1) :=
    (mul_le_mul_of_nonneg_left (by linarith) (by linarith : 0 ≤ 1 - ε / 4)).trans hu1_ge
  have hu_nn : 0 ≤ u n := (hv_pos n).le.trans hu_ge_v
  have h1 : (1 - ε) * u n ≤ (1 - ε / 4) * ((1 - ε / 4) * u n) := by
    nlinarith [sq_nonneg ε]
  exact h1.trans hquad

private def renewalPathsAux : ℕ → ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | _ + 1, 0 => {[]}
  | fuel + 1, n + 1 =>
    insert [] ((Finset.Icc 1 (n + 1)).biUnion fun k ↦
      (renewalPathsAux fuel (n + 1 - k)).image (k :: ·))

private def renewalPaths (n : ℕ) : Finset (List ℕ) :=
  renewalPathsAux n n

private lemma renewalPathsAux_eq :
    ∀ fuel n : ℕ, n ≤ fuel → renewalPathsAux fuel n = renewalPaths n
  | 0, 0, _ => rfl
  | _ + 1, 0, _ => rfl
  | 0, n + 1, hn => by omega
  | fuel + 1, n + 1, hn => by
    dsimp only [renewalPaths, renewalPathsAux]
    congr 1
    refine Finset.biUnion_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    congr 1
    exact (renewalPathsAux_eq fuel (n + 1 - k) (by omega)).trans
      (renewalPathsAux_eq n (n + 1 - k) (by omega)).symm

private lemma renewalPaths_zero : renewalPaths 0 = {[]} := rfl

private lemma renewalPaths_succ (n : ℕ) :
    renewalPaths (n + 1) =
      insert [] ((Finset.Icc 1 (n + 1)).biUnion fun k ↦
        (renewalPaths (n + 1 - k)).image (k :: ·)) := by
  dsimp only [renewalPaths, renewalPathsAux]
  congr 1
  refine Finset.biUnion_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  congr 1
  exact renewalPathsAux_eq n (n + 1 - k) (by omega)

private lemma mem_renewalPaths_props :
    ∀ (n : ℕ) {l : List ℕ}, l ∈ renewalPaths n →
      (∀ k ∈ l, 1 ≤ k) ∧ l.sum ≤ n ∧ l.length ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l hl
    rcases n with _ | n
    · simp only [renewalPaths_zero, Finset.mem_singleton] at hl
      subst hl; simp
    · simp only [renewalPaths_succ, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_Icc,
        Finset.mem_image] at hl
      rcases hl with rfl | ⟨k, ⟨hk1, hk2⟩, l', hl', rfl⟩
      · simp
      · obtain ⟨hall, hsum, hlen⟩ := ih (n + 1 - k) (by omega) hl'
        refine ⟨?_, ?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact hk1
          · exact hall x hx'
        · simp only [List.sum_cons]; omega
        · simp only [List.length_cons]; omega

private lemma sum_renewalPaths_eq {a v u : ℕ → ℝ}
    (hu : ∀ n : ℕ, u n = v n + ∑ k ∈ Finset.Icc 1 n, a k * u (n - k)) (n : ℕ) :
    u n = ∑ l ∈ renewalPaths n, (l.map a).prod * v (n - l.sum) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [hu n]
    rcases n with _ | n
    · simp [renewalPaths_zero]
    · simp only [renewalPaths_succ]
      have hnot_mem : ([] : List ℕ) ∉
          (Finset.Icc 1 (n + 1)).biUnion fun k ↦ (renewalPaths (n + 1 - k)).image (k :: ·) := by
        simp
      rw [Finset.sum_insert hnot_mem, List.map_nil, List.prod_nil, one_mul, List.sum_nil,
        Nat.sub_zero]
      congr 1
      have hdisj : ((Finset.Icc 1 (n + 1) : Set ℕ)).PairwiseDisjoint
          fun k ↦ (renewalPaths (n + 1 - k)).image (k :: ·) := by
        intro k₁ _ k₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro l hl₁ hl₂
        simp only [Finset.mem_image] at hl₁ hl₂
        rcases hl₁ with ⟨l₁, _, rfl⟩
        rcases hl₂ with ⟨l₂, _, heq⟩
        exact hne (List.cons.inj heq).1.symm
      rw [Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk2 : k ≤ n + 1 := (Finset.mem_Icc.mp hk).2
      rw [Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2), ih (n + 1 - k) (by omega),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      have hsub : n + 1 - (k + l.sum) = n + 1 - k - l.sum := by omega
      rw [hsub]; ring

private lemma sum_renewalPaths_length_eq_le {a : ℕ → ℝ} (ha0 : a 0 = 0) (ha : ∀ k ≥ 1, 0 ≤ a k)
    (hasum : Summable a) :
    ∀ (r n : ℕ), ∑ l ∈ (renewalPaths n).filter (fun l ↦ l.length = r), (l.map a).prod ≤
      (∑' k, a k) ^ r := by
  intro r
  induction r with
  | zero =>
    intro n
    have hsub : (renewalPaths n).filter (fun l ↦ l.length = 0) ⊆ {[]} := by
      intro l hl
      simp only [Finset.mem_filter, List.length_eq_zero_iff] at hl
      simp [hl.2]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun l _ _ ↦
      List.prod_nonneg fun y hy ↦ by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        rcases x with _ | x
        · simp [ha0]
        · exact ha (x + 1) (by omega)).trans (by simp)
  | succ r ih =>
    intro n
    rcases n with _ | n
    · have hρ_nn : 0 ≤ ∑' j, a j := tsum_nonneg fun j ↦ by
        rcases j with _ | j
        · simp [ha0]
        · exact ha (j + 1) (by omega)
      simp [renewalPaths_zero, Finset.filter_singleton, pow_nonneg hρ_nn]
    · simp only [renewalPaths_succ, Finset.filter_insert, List.length_nil,
        Nat.zero_ne_add_one, ite_false]
      have hdisj : ((Finset.Icc 1 (n + 1) : Set ℕ)).PairwiseDisjoint
          fun k ↦ (renewalPaths (n + 1 - k)).image (k :: ·) := by
        intro k₁ _ k₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro l hl₁ hl₂
        simp only [Finset.mem_image] at hl₁ hl₂
        rcases hl₁ with ⟨l₁, _, rfl⟩
        rcases hl₂ with ⟨l₂, _, heq⟩
        exact hne (List.cons.inj heq).1.symm
      rw [Finset.filter_biUnion, Finset.sum_biUnion]
      · calc ∑ k ∈ Finset.Icc 1 (n + 1),
              ∑ l ∈ ((renewalPaths (n + 1 - k)).image (k :: ·)).filter (fun l ↦ l.length = r + 1),
                (l.map a).prod
            = ∑ k ∈ Finset.Icc 1 (n + 1), a k *
                ∑ l' ∈ (renewalPaths (n + 1 - k)).filter (fun l' ↦ l'.length = r),
                  (l'.map a).prod := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hfilt : ((renewalPaths (n + 1 - k)).image (k :: ·)).filter
                  (fun l ↦ l.length = r + 1) =
                  ((renewalPaths (n + 1 - k)).filter (fun l' ↦ l'.length = r)).image (k :: ·) := by
                ext l
                simp only [Finset.mem_filter, Finset.mem_image]
                constructor
                · rintro ⟨⟨l', hl', rfl⟩, hlen⟩
                  exact ⟨l', ⟨hl', by simpa using hlen⟩, rfl⟩
                · rintro ⟨l', ⟨hl', hlen⟩, rfl⟩
                  exact ⟨⟨l', hl', rfl⟩, by simp [hlen]⟩
              rw [hfilt, Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2), Finset.mul_sum]
              refine Finset.sum_congr rfl fun l' _ ↦ ?_
              simp
          _ ≤ ∑ k ∈ Finset.Icc 1 (n + 1), a k * (∑' j, a j) ^ r := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              exact mul_le_mul_of_nonneg_left (ih (n + 1 - k))
                (ha k (Finset.mem_Icc.mp hk).1)
          _ = (∑ k ∈ Finset.Icc 1 (n + 1), a k) * (∑' j, a j) ^ r := by rw [← Finset.sum_mul]
          _ ≤ (∑' j, a j) * (∑' j, a j) ^ r := by
              have hρ_nn : 0 ≤ ∑' j, a j := tsum_nonneg fun j ↦ by
                rcases j with _ | j
                · simp [ha0]
                · exact ha (j + 1) (by omega)
              refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ_nn r)
              exact hasum.sum_le_tsum _ fun j _ ↦ by
                rcases j with _ | j
                · simp [ha0]
                · exact ha (j + 1) (by omega)
          _ = (∑' j, a j) ^ (r + 1) := by rw [pow_succ']
      · intro k₁ hk₁ k₂ hk₂ hne
        exact (hdisj hk₁ hk₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

private def bumpFirstGe (K₀ : ℕ) : List ℕ → List ℕ
  | [] => []
  | k :: l => if K₀ ≤ k then (k + 1) :: l else k :: bumpFirstGe K₀ l

private lemma bumpFirstGe_props {K₀ : ℕ} :
    ∀ {l : List ℕ}, (∃ k ∈ l, K₀ ≤ k) →
      (bumpFirstGe K₀ l).sum = l.sum + 1 ∧
      ((∀ x ∈ l, 1 ≤ x) → ∀ x ∈ bumpFirstGe K₀ l, 1 ≤ x) := by
  intro l hex
  induction l with
  | nil => simp at hex
  | cons hd t ih =>
    dsimp only [bumpFirstGe]
    split_ifs with hk
    · refine ⟨by simp; omega, fun hall x hx ↦ ?_⟩
      simp only [List.mem_cons] at hx
      rcases hx with hx_eq | hx'
      · subst hx_eq; have := hall hd (by simp); omega
      · exact hall x (by simp [hx'])
    · have hex' : ∃ y ∈ t, K₀ ≤ y := by
        rcases hex with ⟨y, hy, hyk⟩
        simp only [List.mem_cons] at hy
        rcases hy with hy_eq | hy'
        · rw [hy_eq] at hyk; exact absurd hyk hk
        · exact ⟨y, hy', hyk⟩
      obtain ⟨hsum, hpos⟩ := ih hex'
      refine ⟨by simp [hsum]; omega, fun hall x hx ↦ ?_⟩
      simp only [List.mem_cons] at hx
      rcases hx with hx_eq | hx'
      · rw [hx_eq]; exact hall hd (by simp)
      · exact hpos (fun y hy ↦ hall y (by simp [hy])) x hx'

private lemma bumpFirstGe_mem_renewalPaths {K₀ : ℕ} :
    ∀ {n : ℕ} {l : List ℕ}, l ∈ renewalPaths n → (∃ k ∈ l, K₀ ≤ k) →
      bumpFirstGe K₀ l ∈ renewalPaths (n + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l hl hex
    rcases n with _ | n
    · simp only [renewalPaths_zero, Finset.mem_singleton] at hl
      subst hl; simp at hex
    · simp only [renewalPaths_succ, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_Icc,
        Finset.mem_image] at hl
      rcases hl with rfl | ⟨k, ⟨hk1, hk2⟩, l', hl', rfl⟩
      · simp at hex
      · dsimp only [bumpFirstGe]
        split_ifs with hk
        · simp only [renewalPaths_succ, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_Icc,
            Finset.mem_image]
          right
          refine ⟨k + 1, ⟨by omega, by omega⟩, l', ?_, rfl⟩
          have heq : n + 1 + 1 - (k + 1) = n + 1 - k := by omega
          rwa [heq]
        · have hex' : ∃ x ∈ l', K₀ ≤ x := by
            rcases hex with ⟨x, hx, hxk⟩
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx'
            · exact absurd hxk hk
            · exact ⟨x, hx', hxk⟩
          simp only [renewalPaths_succ, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_Icc,
            Finset.mem_image]
          right
          refine ⟨k, ⟨hk1, by omega⟩, bumpFirstGe K₀ l', ?_, rfl⟩
          have heq : n + 1 + 1 - k = n + 1 - k + 1 := by omega
          rw [heq]
          exact ih (n + 1 - k) (by omega) hl' hex'

private lemma bumpFirstGe_injOn {K₀ : ℕ} :
    Set.InjOn (bumpFirstGe K₀) {l : List ℕ | ∃ k ∈ l, K₀ ≤ k} := by
  intro l₁ hl₁ l₂ hl₂ heq
  induction l₁ generalizing l₂ with
  | nil => simp at hl₁
  | cons k₁ t₁ ih =>
    rcases l₂ with _ | ⟨k₂, t₂⟩
    · simp at hl₂
    · dsimp only [bumpFirstGe] at heq
      by_cases hk₁ : K₀ ≤ k₁ <;> by_cases hk₂ : K₀ ≤ k₂
      · simp only [hk₁, hk₂, ↓reduceIte, List.cons.injEq] at heq
        rcases heq with ⟨hk_eq, rfl⟩
        congr; omega
      · simp only [hk₁, hk₂, ↓reduceIte, List.cons.injEq] at heq
        omega
      · simp only [hk₁, hk₂, ↓reduceIte, List.cons.injEq] at heq
        omega
      · simp only [hk₁, hk₂, ↓reduceIte, List.cons.injEq] at heq
        rcases heq with ⟨rfl, ht_eq⟩
        have ht₁ : ∃ x ∈ t₁, K₀ ≤ x := by
          rcases hl₁ with ⟨x, hx, hxk⟩
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact absurd hxk hk₁
          · exact ⟨x, hx', hxk⟩
        have ht₂ : ∃ x ∈ t₂, K₀ ≤ x := by
          rcases hl₂ with ⟨x, hx, hxk⟩
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact absurd hxk hk₂
          · exact ⟨x, hx', hxk⟩
        rw [ih ht₁ ht₂ ht_eq]

private lemma bumpFirstGe_prod_ge {a : ℕ → ℝ} {K₀ : ℕ} {c : ℝ}
    (ha : ∀ k ≥ 1, 0 ≤ a k) (hc : ∀ k ≥ K₀, c * a k ≤ a (k + 1)) :
    ∀ {l : List ℕ}, (∀ x ∈ l, 1 ≤ x) → (∃ k ∈ l, K₀ ≤ k) →
      c * (l.map a).prod ≤ ((bumpFirstGe K₀ l).map a).prod := by
  intro l hall hex
  induction l with
  | nil => simp at hex
  | cons k t ih =>
    dsimp only [bumpFirstGe]
    split_ifs with hk
    · simp only [List.map_cons, List.prod_cons]
      have hprod_nn : 0 ≤ (t.map a).prod :=
        List.prod_nonneg fun y hy ↦ by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          have hx1 : 1 ≤ x := hall x (by simp [hx])
          exact ha x hx1
      calc c * (a k * (t.map a).prod)
          = (c * a k) * (t.map a).prod := by ring
        _ ≤ a (k + 1) * (t.map a).prod := mul_le_mul_of_nonneg_right (hc k hk) hprod_nn
    · have hex' : ∃ x ∈ t, K₀ ≤ x := by
        rcases hex with ⟨x, hx, hxk⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact absurd hxk hk
        · exact ⟨x, hx', hxk⟩
      simp only [List.map_cons, List.prod_cons]
      have hak_nn : 0 ≤ a k := ha k (hall k (by simp))
      calc c * (a k * (t.map a).prod)
          = a k * (c * (t.map a).prod) := by ring
        _ ≤ a k * ((bumpFirstGe K₀ t).map a).prod :=
            mul_le_mul_of_nonneg_left (ih (fun x hx ↦ hall x (by simp [hx])) hex') hak_nn

/-- Discrete renewal lower bound `(1 - ε) u_n ≤ u_{n+1}` when `∑ a_k < 1` and
`a_{k+1} / a_k → 1`. -/
lemma eventually_one_sub_mul_le_of_ratio_one {a v u : ℕ → ℝ}
    (ha0 : a 0 = 0) (ha : ∀ k ≥ 1, 0 < a k) (hasum : Summable a) (hρ : ∑' k, a k < 1)
    (ha_ratio : Tendsto (fun k : ℕ ↦ a (k + 1) / a k) atTop (𝓝 1))
    (hv_pos : ∀ n : ℕ, 0 < v n) (hv_anti : ∀ n : ℕ, v (n + 1) ≤ v n)
    (hv_ratio : Tendsto (fun n : ℕ ↦ v (n + 1) / v n) atTop (𝓝 1))
    (hv_eta : ∀ η : ℝ, 0 < η → η < 1 → ∃ c > 0, ∀ n : ℕ, c * η ^ n ≤ v n)
    (hu : ∀ n : ℕ, u n = v n + ∑ k ∈ Finset.Icc 1 n, a k * u (n - k)) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, (1 - ε) * u n ≤ u (n + 1) := by
  intro ε hε
  classical
  have hprod_nn : ∀ {m : ℕ} {l : List ℕ}, l ∈ renewalPaths m → 0 ≤ (l.map a).prod :=
    fun hl ↦ List.prod_nonneg fun y hy ↦ by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact (ha x ((mem_renewalPaths_props _ hl).1 x hx)).le
  have hu_nn : ∀ m : ℕ, 0 ≤ u m := fun m ↦ by
    rw [sum_renewalPaths_eq hu m]
    exact Finset.sum_nonneg fun l hl ↦ mul_nonneg (hprod_nn hl) (hv_pos _).le
  by_cases hε1 : 1 ≤ ε
  · exact Eventually.of_forall fun n ↦ by nlinarith [hu_nn n, hu_nn (n + 1)]
  push Not at hε1
  let ρ : ℝ := ∑' k, a k
  have hρ_pos : 0 < ρ := (ha 1 le_rfl).trans_le (hasum.le_tsum 1 fun j _ ↦ by
    rcases j with _ | j
    · simp [ha0]
    · exact (ha (j + 1) (by omega)).le)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hv_ratio.eventually (eventually_gt_nhds (show 1 - ε / 4 < 1 by linarith)))
  obtain ⟨K₀', hK₀'⟩ := eventually_atTop.mp
    (ha_ratio.eventually (eventually_gt_nhds (show 1 - ε / 4 < 1 by linarith)))
  let K₀ : ℕ := max 1 K₀'
  let δ : ℝ := 1 / (2 * (K₀ : ℝ))
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  let q : ℝ := ρ ^ δ
  have hq0 : 0 < q := Real.rpow_pos_of_pos hρ_pos δ
  have hq1 : q < 1 := Real.rpow_lt_one hρ_pos.le hρ hδ_pos
  let η : ℝ := (1 + q) / 2
  have hη_gt : q < η := by dsimp only [η]; linarith
  have hη0 : 0 < η := lt_trans hq0 hη_gt
  have hη1 : η < 1 := by dsimp only [η]; linarith
  obtain ⟨c, hc_pos, hc_v⟩ := hv_eta η hη0 hη1
  have hv_anti_le : ∀ i j : ℕ, i ≤ j → v j ≤ v i := fun i j hij ↦ by
    induction hij with | refl => exact le_rfl | step _ ih => exact (hv_anti _).trans ih
  have hbad_tendsto : Tendsto (fun n : ℕ ↦ (v 0 / (1 - ρ)) * q ^ n / v n) atTop (𝓝 0) := by
    have hbound : ∀ n : ℕ,
        |(v 0 / (1 - ρ)) * q ^ n / v n| ≤ (v 0 / ((1 - ρ) * c)) * (q / η) ^ n := by
      intro n
      rw [abs_of_nonneg (by positivity [hv_pos 0, sub_pos.mpr hρ, hq0, hv_pos n]), div_pow]
      calc (v 0 / (1 - ρ)) * q ^ n / v n
          ≤ (v 0 / (1 - ρ)) * q ^ n / (c * η ^ n) :=
            div_le_div_of_nonneg_left (by positivity [hv_pos 0, sub_pos.mpr hρ, hq0])
              (by positivity) (hc_v n)
        _ = (v 0 / ((1 - ρ) * c)) * (q ^ n / η ^ n) := by
            field_simp [(sub_pos.mpr hρ).ne', hc_pos.ne', (pow_pos hη0 n).ne']
    exact squeeze_zero_norm hbound
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hq0.le hη0.le)
        ((div_lt_one hη0).mpr hη_gt)).const_mul (v 0 / ((1 - ρ) * c)))
  filter_upwards [hbad_tendsto.eventually (eventually_lt_nhds (show 0 < ε / 4 by linarith)),
    eventually_ge_atTop (2 * N₀)] with n hbad hn2N₀
  let good : Finset (List ℕ) :=
    (renewalPaths n).filter fun l ↦ N₀ ≤ n - l.sum ∨ (l.length : ℝ) ≤ δ * (n : ℝ)
  let bad : Finset (List ℕ) :=
    (renewalPaths n).filter fun l ↦ ¬(N₀ ≤ n - l.sum ∨ (l.length : ℝ) ≤ δ * (n : ℝ))
  have hsplit : u n = (∑ l ∈ good, (l.map a).prod * v (n - l.sum)) +
      (∑ l ∈ bad, (l.map a).prod * v (n - l.sum)) := by
    rw [sum_renewalPaths_eq hu n]
    exact (Finset.sum_filter_add_sum_filter_not (renewalPaths n)
      (fun l ↦ N₀ ≤ n - l.sum ∨ (l.length : ℝ) ≤ δ * (n : ℝ))
      (fun l ↦ (l.map a).prod * v (n - l.sum))).symm
  have hu_ge_v : v n ≤ u n := by
    rw [sum_renewalPaths_eq hu n]
    have hnil : ([] : List ℕ) ∈ renewalPaths n := by
      rcases n with _ | n <;> simp [renewalPaths_zero, renewalPaths_succ]
    exact (by simp : v n ≤ (([] : List ℕ).map a).prod * v (n - ([] : List ℕ).sum)).trans
      (Finset.single_le_sum (f := fun l ↦ (l.map a).prod * v (n - l.sum))
        (fun _ hl ↦ mul_nonneg (hprod_nn hl) (hv_pos _).le) hnil)
  have hbad_le : ∑ l ∈ bad, (l.map a).prod * v (n - l.sum) ≤ (ε / 4) * u n := by
    let r₀ : ℕ := Nat.floor (δ * (n : ℝ)) + 1
    have hbad_sub : bad ⊆ (Finset.Icc r₀ n).biUnion
        fun r ↦ (renewalPaths n).filter (fun l ↦ l.length = r) := fun l hl ↦ by
      simp only [bad, Finset.mem_filter, not_or, not_le] at hl
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
      exact ⟨l.length, ⟨Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).mpr hl.2.2),
        (mem_renewalPaths_props n hl.1).2.2⟩, hl.1, rfl⟩
    have hstep1 : ∑ l ∈ bad, (l.map a).prod * v (n - l.sum) ≤
        ∑ r ∈ Finset.Icc r₀ n,
          ∑ l ∈ (renewalPaths n).filter (fun l ↦ l.length = r), (l.map a).prod * v (n - l.sum) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hbad_sub fun l hl _ ↦ ?_).trans_eq ?_
      · obtain ⟨r, _, hlr⟩ := Finset.mem_biUnion.mp hl
        exact mul_nonneg (hprod_nn (Finset.mem_filter.mp hlr).1) (hv_pos _).le
      · rw [Finset.sum_biUnion]
        intro r₁ _ r₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro l hl₁ hl₂
        exact hne ((Finset.mem_filter.mp hl₁).2.symm.trans (Finset.mem_filter.mp hl₂).2)
    have hstep2 : ∑ r ∈ Finset.Icc r₀ n,
        ∑ l ∈ (renewalPaths n).filter (fun l ↦ l.length = r), (l.map a).prod * v (n - l.sum) ≤
        v 0 * ∑ r ∈ Finset.Icc r₀ n, ρ ^ r := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      calc ∑ l ∈ (renewalPaths n).filter (fun l ↦ l.length = r), (l.map a).prod * v (n - l.sum)
          ≤ ∑ l ∈ (renewalPaths n).filter (fun l ↦ l.length = r), (l.map a).prod * v 0 :=
            Finset.sum_le_sum fun l hl ↦ mul_le_mul_of_nonneg_left
              (hv_anti_le 0 (n - l.sum) (Nat.zero_le _)) (hprod_nn (Finset.mem_filter.mp hl).1)
        _ = v 0 * ∑ l ∈ (renewalPaths n).filter (fun l ↦ l.length = r), (l.map a).prod := by
            rw [← Finset.sum_mul, mul_comm]
        _ ≤ v 0 * ρ ^ r := mul_le_mul_of_nonneg_left
            (sum_renewalPaths_length_eq_le ha0 (fun k hk ↦ (ha k hk).le) hasum r n)
            (hv_pos 0).le
    have hgeom : ∑ r ∈ Finset.Icc r₀ n, ρ ^ r ≤ q ^ n / (1 - ρ) := by
      have hsub_ge : ∑ r ∈ Finset.Icc r₀ n, ρ ^ r ≤ ρ ^ r₀ / (1 - ρ) := by
        by_cases hr0n : r₀ ≤ n
        · have hshift : ∑ r ∈ Finset.Icc r₀ n, ρ ^ r =
              ρ ^ r₀ * ∑ j ∈ Finset.range (n - r₀ + 1), ρ ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun r _ ↦ r - r₀)
              (fun r hr ↦ by simp only [Finset.mem_Icc] at hr; simp only [Finset.mem_range]; omega)
              (fun r₁ hr₁ r₂ hr₂ h ↦ by simp only [Finset.mem_Icc] at hr₁ hr₂; omega)
              (fun j hj ↦ ⟨j + r₀,
                by simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega,
                by omega⟩)
              (fun r hr ↦ by
                simp only [Finset.mem_Icc] at hr; rw [← pow_add, Nat.add_sub_of_le hr.1])
          rw [hshift, geom_sum_eq hρ.ne, ← neg_div_neg_eq, neg_sub (ρ ^ (n - r₀ + 1)) 1,
            neg_sub ρ 1, mul_div_assoc']
          refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hρ).le
          have : 0 ≤ ρ ^ r₀ * ρ ^ (n - r₀ + 1) := by positivity
          linarith
        · push Not at hr0n
          rw [Finset.Icc_eq_empty_of_lt hr0n, Finset.sum_empty]
          exact div_nonneg (pow_nonneg hρ_pos.le _) (sub_pos.mpr hρ).le
      have hpow_le : ρ ^ r₀ ≤ q ^ n := by
        dsimp only [q]
        rw [← Real.rpow_natCast ρ r₀, ← Real.rpow_natCast (ρ ^ δ) n, ← Real.rpow_mul hρ_pos.le]
        refine Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ.le ?_
        have hfl : δ * (n : ℝ) ≤ (r₀ : ℝ) := by
          dsimp only [r₀]; push_cast; exact (Nat.lt_floor_add_one _).le
        linarith
      exact hsub_ge.trans (div_le_div_of_nonneg_right hpow_le (sub_pos.mpr hρ).le)
    calc ∑ l ∈ bad, (l.map a).prod * v (n - l.sum)
        ≤ v 0 * (q ^ n / (1 - ρ)) := hstep1.trans (hstep2.trans
          (mul_le_mul_of_nonneg_left hgeom (hv_pos 0).le))
      _ = (v 0 / (1 - ρ)) * q ^ n := by ring
      _ ≤ (ε / 4) * v n := (div_le_iff₀ (hv_pos n)).mp hbad.le
      _ ≤ (ε / 4) * u n := mul_le_mul_of_nonneg_left hu_ge_v (by positivity)
  have hmem_succ : ∀ l ∈ renewalPaths n, l ∈ renewalPaths (n + 1) := by
    suffices ∀ m : ℕ, ∀ l ∈ renewalPaths m, l ∈ renewalPaths (m + 1) from this n
    intro m l
    induction m using Nat.strong_induction_on generalizing l with
    | ind m ih =>
      intro hl; rcases m with _ | m
      · simp only [renewalPaths_zero, Finset.mem_singleton] at hl
        subst hl; simp [renewalPaths_zero, renewalPaths_succ]
      · simp only [renewalPaths_succ, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_Icc,
          Finset.mem_image] at hl ⊢
        rcases hl with rfl | ⟨k, ⟨hk1, hk2⟩, l', hl', rfl⟩
        · exact Or.inl rfl
        · right; refine ⟨k, ⟨hk1, by omega⟩, l', ?_, rfl⟩
          rw [show m + 1 + 1 - k = m + 1 - k + 1 by omega]
          exact ih (m + 1 - k) (by omega) l' hl'
  have hgood_le : (1 - ε / 4) * ∑ l ∈ good, (l.map a).prod * v (n - l.sum) ≤ u (n + 1) := by
    let φ : List ℕ → List ℕ := fun l ↦ if N₀ ≤ n - l.sum then l else bumpFirstGe K₀ l
    have hex_K₀ : ∀ l ∈ good, ¬(N₀ ≤ n - l.sum) → ∃ k ∈ l, K₀ ≤ k := by
      intro l hl hnot
      have hlen_le : (l.length : ℝ) ≤ δ * (n : ℝ) := ((Finset.mem_filter.mp hl).2).resolve_left hnot
      by_contra hno; push Not at hno
      have hsum_lt : l.sum ≤ l.length * K₀ := by
        clear hlen_le hl hnot
        induction l with
        | nil => simp
        | cons x xs ih =>
          simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
          have hx : x ≤ K₀ := (hno x (by simp)).le
          have hxs := ih (fun y hy ↦ hno y (by simp [hy]))
          omega
      have hsum_gt : n - N₀ < l.sum := by omega
      have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := by have : 1 ≤ K₀ := le_max_left _ _; positivity
      have hcast_le : ((l.length * K₀ : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
        push_cast
        calc (l.length : ℝ) * (K₀ : ℝ)
            ≤ (δ * (n : ℝ)) * (K₀ : ℝ) := mul_le_mul_of_nonneg_right hlen_le hK₀_pos.le
          _ = (n : ℝ) / 2 := by dsimp only [δ]; field_simp [hK₀_pos.ne']
      have hnat_le : 2 * (l.length * K₀) ≤ n := by
        exact_mod_cast (show (2 : ℝ) * ((l.length * K₀ : ℕ) : ℝ) ≤ (n : ℝ) by linarith)
      omega
    have hφ_mem : ∀ l ∈ good, φ l ∈ renewalPaths (n + 1) := fun l hl ↦ by
      dsimp only [φ]; split_ifs with hN
      · exact hmem_succ l (Finset.mem_filter.mp hl).1
      · exact bumpFirstGe_mem_renewalPaths (Finset.mem_filter.mp hl).1 (hex_K₀ l hl hN)
    have hφ_inj : Set.InjOn φ (good : Set (List ℕ)) := fun l₁ hl₁ l₂ hl₂ heq ↦ by
      dsimp only [φ] at heq; split_ifs at heq with h1 h2 h3
      · exact heq
      · exfalso; have := (bumpFirstGe_props (hex_K₀ l₂ hl₂ h2)).1
        have := congrArg List.sum heq; omega
      · exfalso; have := (bumpFirstGe_props (hex_K₀ l₁ hl₁ h1)).1
        have := congrArg List.sum heq; omega
      · exact bumpFirstGe_injOn (hex_K₀ l₁ hl₁ h1) (hex_K₀ l₂ hl₂ h3) heq
    have hφ_term : ∀ l ∈ good,
        (1 - ε / 4) * ((l.map a).prod * v (n - l.sum)) ≤
          ((φ l).map a).prod * v (n + 1 - (φ l).sum) := by
      intro l hl
      have hl_rp := (Finset.mem_filter.mp hl).1
      dsimp only [φ]; split_ifs with hN
      · have hv_step : (1 - ε / 4) * v (n - l.sum) ≤ v (n + 1 - l.sum) := by
          have heq : n + 1 - l.sum = (n - l.sum) + 1 := by
            have := (mem_renewalPaths_props n hl_rp).2.1; omega
          rw [heq, ← le_div_iff₀ (hv_pos (n - l.sum))]
          exact (hN₀ (n - l.sum) hN).le
        exact (by ring : (1 - ε / 4) * ((l.map a).prod * v (n - l.sum)) =
          (l.map a).prod * ((1 - ε / 4) * v (n - l.sum))).trans_le
          (mul_le_mul_of_nonneg_left hv_step (hprod_nn hl_rp))
      · have hex := hex_K₀ l hl hN
        rw [show n + 1 - (bumpFirstGe K₀ l).sum = n - l.sum by
          rw [(bumpFirstGe_props hex).1]; omega]
        have ha_step : ∀ k ≥ K₀, (1 - ε / 4) * a k ≤ a (k + 1) := fun k hk ↦ by
          rw [← le_div_iff₀ (ha k (le_trans (le_max_left _ _) hk))]
          exact (hK₀' k (le_trans (le_max_right _ _) hk)).le
        have hprod_ge := bumpFirstGe_prod_ge (fun k hk ↦ (ha k hk).le) ha_step
          (mem_renewalPaths_props n hl_rp).1 hex
        exact (by ring : (1 - ε / 4) * ((l.map a).prod * v (n - l.sum)) =
          ((1 - ε / 4) * (l.map a).prod) * v (n - l.sum)).trans_le
          (mul_le_mul_of_nonneg_right hprod_ge (hv_pos _).le)
    rw [Finset.mul_sum, sum_renewalPaths_eq hu (n + 1)]
    exact (Finset.sum_le_sum hφ_term).trans
      (Finset.sum_le_sum_of_injOn φ hφ_inj (Finset.image_subset_iff.mpr hφ_mem)
        (fun _ _ ↦ le_rfl) fun _ hl' _ ↦ mul_nonneg (hprod_nn hl') (hv_pos _).le)
  have hgood_ge : (1 - ε / 4) * u n ≤ ∑ l ∈ good, (l.map a).prod * v (n - l.sum) := by
    linarith [hsplit, hbad_le]
  have h1 : (1 - ε) * u n ≤ (1 - ε / 4) * ((1 - ε / 4) * u n) := by
    nlinarith [sq_nonneg ε, hu_nn n]
  have h2 : (1 - ε / 4) * ((1 - ε / 4) * u n) ≤
      (1 - ε / 4) * ∑ l ∈ good, (l.map a).prod * v (n - l.sum) :=
    mul_le_mul_of_nonneg_left hgood_ge (by linarith)
  exact (h1.trans h2).trans hgood_le

end Papers.arxiv_2001_07033
