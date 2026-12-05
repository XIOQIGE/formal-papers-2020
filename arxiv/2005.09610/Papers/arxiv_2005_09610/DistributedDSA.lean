module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ranvir Rana, Sreeram Kannan, David Tse,
   Pramod Viswanath, "Free2Shard: Adaptive-adversary-resistant sharding via Dynamic Self
   Allocation", arXiv:2005.09610 (v1), https://arxiv.org/abs/2005.09610. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_09610.Defs
public import Papers.arxiv_2005_09610.StrategySpace
public import Papers.arxiv_2005_09610.StochasticProcess
public import Papers.arxiv_2005_09610.DistributedProcess
public import Papers.arxiv_2005_09610.DistributedBlackwell

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Distributed Dynamic Self-Allocation (`F2S-dist`) Main Guarantee and Scaling Corollaries

Building on the Ionescu–Tulcea trajectory process (`DistributedProcess`) and the Blackwell
martingale and Azuma–Hoeffding concentration machinery (`DistributedBlackwell`), this module
formalizes the exact high-probability worst-shard performance guarantee `thm:tfpproj`, its
unit-bounded variant, the minority-honest (`γ = 1 / 10`) and `N < K` (`O(γ^2 / log N)`) scaling
corollaries, Case-1 discrepancy witnesses, and a joint non-vacuity witness from Sections 3.4 and 5
and Appendix B.3 of `arXiv:2005.09610v1`, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2005_09610.thm_tfpproj`, `Papers.arxiv_2005_09610.thm_tfpproj_unit`:
  exact `h^2 * K / T` high-probability worst-shard performance guarantee (`thm:tfpproj`) and its
  `K / T` unit-bounded form.
- `Papers.arxiv_2005_09610.cor_small_minority_gamma_01`,
  `Papers.arxiv_2005_09610.cor_N_lt_K_regime`,
  `Papers.arxiv_2005_09610.cor_N_lt_K_regime_floor`: minority-honest (`γ = 1 / 10`) and
  node-limited `n ≤ N < K` (`O(γ^2 / log N)` multiplicative factor) scaling corollaries.
- `Papers.arxiv_2005_09610.erratum_proofs_line192_norm_sq_false`,
  `Papers.arxiv_2005_09610.erratum_thm_tfpproj_h_sq_bound_false`,
  `Papers.arxiv_2005_09610.erratum_dynamicSA_line242_typo`,
  `Papers.arxiv_2005_09610.erratum_dynamicSA_line260_s_too_large`: Case-1 discrepancy witnesses.
- `Papers.arxiv_2005_09610.distributedDSA_nonempty`: joint non-vacuity witness instantiating
  `thm_tfpproj` with a strictly positive lower bound.

## Source correspondence

- `dynamicSA.tex:205-211, 234-244`, `proofs.tex:163-218`: `thm_tfpproj`, `thm_tfpproj_unit`.
- `systemView.tex:24`: `cor_small_minority_gamma_01`.
- `dynamicSA.tex:247-261`: `cor_N_lt_K_regime`, `cor_N_lt_K_regime_floor`,
  `erratum_dynamicSA_line260_s_too_large`.

## Formalization notes

- Case 1 (`proofs.tex:192`): claims `‖r(t + 1) - π_{C_h}(t)‖^2 ≤ h^2 * K`, which fails already
  at `t = 0` when a shard attains fraction `1` (`|1 - h| = 1 - h > h` for `h < 1 / 2`) or when
  a shard is above `h`; repaired in `DistributedBlackwell` via `(max h (1 - h))^2 * K`
  (`distSq_step_bound`) and top-`s` support restriction `h^2 * K + s`
  (`distSq_step_bound_of_support`), witnessed by `erratum_proofs_line192_norm_sq_false`.
- Case 1 (`dynamicSA.tex:234, 241`, `proofs.tex:200, 217`): the intermediate `d_T^2` high-
  probability upper bound `d_T^2 ≤ h^2 * K / T + 4 * h * s * √((2 / T) * log(2 / δ))` fails
  when `s * T < K` (`erratum_thm_tfpproj_h_sq_bound_false`), whereas `thm:tfpproj` itself
  (`dynamicSA.tex:208`) holds verbatim (`thm_tfpproj`) using the sharp support-restricted bound
  and half-tail Azuma bound (`azuma_weightedMartDiff_half_tail_le`).
- Case 1 (`dynamicSA.tex:242-243`): writes `d_T ≥ (γ - min_i r̄_i(T))^+` and
  `min_i r̄_i(T) ≥ γ - d_T` instead of `h` (`erratum_dynamicSA_line242_typo`).
- Case 1 (`dynamicSA.tex:260`): sets `s = N / (4 * log N)`, which in the finite-node regime
  `n = γ * N` makes `hRepaired K s n γ q c < 0` when `γ = 1 / 4` and `N = 1024`
  (`erratum_dynamicSA_line260_s_too_large`). Setting `s = Nat.floor (γ * n / (24 * log N))`
  recovers the `N < K` bound `O(γ^3 * N / (K * log N))` genuinely for `n ≤ N < K`
  (`cor_N_lt_K_regime`, `cor_N_lt_K_regime_floor`).
-/

public section

namespace Papers.arxiv_2005_09610

open MeasureTheory ProbabilityTheory Preorder
open scoped BigOperators ProbabilityTheory

/-! ### Exact `thm:tfpproj` and Unit-Bounded Variant -/

private lemma log2_le_five_sixths : Real.log 2 ≤ 5 / 6 := by
  rw [show (2 : ℝ) = (4 / 3) * (3 / 2) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3),
    Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]

private lemma one_half_le_log2 : 1 / 2 ≤ Real.log 2 := by
  have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv] at h1
  linarith

private lemma klTerm_half_ge : 1 / 12 ≤ -(1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.log (1 / 2) + 1 := by
  rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
  linarith [log2_le_five_sixths]

/-- Exact Theorem 2 (`thm:tfpproj`, `dynamicSA.tex:205-211`): for any adaptive adversary
`a : RandAdvStrategy K β`, with probability at least `1 - δ`, the worst-shard time-averaged
honest fraction after `T` rounds is at least
`γ * (h / γ - (1 / γ) * √(h^2 * K / T + 4 * h * s * √((2 / T) * log(2 / δ))))`. -/
theorem thm_tfpproj {K s n T : ℕ}
    (hK : 0 < K) (hs : 0 < s) (hsK : s ≤ K) (hn : 0 < n) (hT : 0 < T)
    {γ β q c h δ : ℝ} (hγ : 0 < γ) (hβ : 0 ≤ β) (hγβ : γ + β ≤ 1) (hq : 0 ≤ q)
    (hc0 : 0 < c) (hc1 : c < 1) (hh0 : 0 ≤ h) (hh_rep : h ≤ hRepaired K s n γ q c)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (a : RandAdvStrategy K β) :
    1 - δ ≤ (distTrajMeasure s n hs hsK hγ hq h a).real
      {ω | γ * (h / γ - (1 / γ) * √(h ^ 2 * (K : ℝ) / (T : ℝ) +
          4 * h * (s : ℝ) * √((2 / (T : ℝ)) * Real.log (2 / δ)))) ≤
        trajWorstAvgFrac hK n γ a ω T} := by
  let μ := distTrajMeasure s n hs hsK hγ hq h a
  have hμ_prob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_distTrajMeasure s n hs hsK hγ hq h a
  let ε : ℝ := 4 * h * (s : ℝ) * √((2 / (T : ℝ)) * Real.log (2 / δ))
  let bound : ℝ := γ * (h / γ - (1 / γ) * √(h ^ 2 * (K : ℝ) / (T : ℝ) + ε))
  have hbound_eq : bound = h - √(h ^ 2 * (K : ℝ) / (T : ℝ) + ε) := by
    dsimp [bound]; field_simp [hγ.ne']
  rcases le_or_gt bound 0 with hle | hpos
  · have huniv : {ω | bound ≤ trajWorstAvgFrac hK n γ a ω T} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact hle.trans (trajWorstAvgFrac_nonneg hK n hγ.le a ω T)
    change 1 - δ ≤ μ.real {ω | bound ≤ trajWorstAvgFrac hK n γ a ω T}
    rw [huniv, measureReal_def, hμ_prob.measure_univ, ENNReal.toReal_one]; linarith
  · have hlog_ge : 1 / 2 ≤ Real.log (2 / δ) :=
      one_half_le_log2.trans (Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; linarith))
    have hε_nn : 0 ≤ ε := by dsimp [ε]; positivity
    have hrad_nn : 0 ≤ h ^ 2 * (K : ℝ) / (T : ℝ) + ε := by positivity
    have hsqrt_lt : √(h ^ 2 * (K : ℝ) / (T : ℝ) + ε) < h := by linarith
    have hh_pos : 0 < h := lt_of_le_of_lt (Real.sqrt_nonneg _) hsqrt_lt
    have hrad_lt : h ^ 2 * (K : ℝ) / (T : ℝ) + ε < h ^ 2 := by
      calc
        h ^ 2 * (K : ℝ) / (T : ℝ) + ε
          = √(h ^ 2 * (K : ℝ) / (T : ℝ) + ε) ^ 2 := (Real.sq_sqrt hrad_nn).symm
        _ < h ^ 2 := pow_lt_pow_left₀ hsqrt_lt (Real.sqrt_nonneg _) two_ne_zero
    have hε_lt : ε < h ^ 2 := by
      have hk_nn : 0 ≤ h ^ 2 * (K : ℝ) / (T : ℝ) := by positivity
      linarith
    let α : ℝ := 4 * (s : ℝ) * √((2 / (T : ℝ)) * Real.log (2 / δ))
    have hα_lt : α < h := by
      have hmul : h * α < h * h := by
        calc
          h * α = ε := by dsimp [α, ε]; ring
          _ < h ^ 2 := hε_lt
          _ = h * h := sq h
      exact (mul_lt_mul_iff_right₀ hh_pos).mp hmul
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have h16_le_αsq : 16 * (s : ℝ) / (T : ℝ) ≤ α ^ 2 := by
      have h1 : 16 * (s : ℝ) / (T : ℝ) = 16 * (s : ℝ) * ((2 / (T : ℝ)) * (1 / 2)) := by ring
      have h2 : 16 * (s : ℝ) * ((2 / (T : ℝ)) * (1 / 2)) ≤
          16 * (s : ℝ) ^ 2 * ((2 / (T : ℝ)) * Real.log (2 / δ)) := by
        have hs_le_sq : (s : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith
        gcongr
      have h3 : α ^ 2 = 16 * (s : ℝ) ^ 2 * ((2 / (T : ℝ)) * Real.log (2 / δ)) := by
        dsimp [α]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      linarith
    have hsT_le : (s : ℝ) / (T : ℝ) ≤ ε / 2 := by
      have hα_nn : 0 ≤ α := by dsimp [α]; positivity
      have hαsq_le : α ^ 2 ≤ ε := by
        calc
          α ^ 2 = α * α := sq α
          _ ≤ h * α := mul_le_mul_of_nonneg_right hα_lt.le hα_nn
          _ = ε := by dsimp [α, ε]; ring
      have h16_eq : 16 * ((s : ℝ) / (T : ℝ)) = 16 * (s : ℝ) / (T : ℝ) := by ring
      linarith [h16_le_αsq.trans hαsq_le, h16_eq]
    have hh1 : h ≤ 1 := hh_rep.trans
      ((hRepaired_le_target hs hsK hγ hq hc0.le hc1.le).trans (by linarith))
    let B : Set (Π i : ℕ, DistState K i) :=
      {ω | ε / 2 ≤ ∑ t ∈ Finset.range T, weightedMartDiff s n hs hsK hγ hq h a T t ω}
    have hB_meas : MeasurableSet B := measurableSet_le measurable_const
      (Finset.measurable_sum _ fun t _ ↦
        ((weightedMartDiff_stronglyMeasurable s n hs hsK hγ hq h a T t).mono
          (MeasureTheory.Filtration.piLE.le (t + 1))).measurable)
    have htail : μ.real B ≤ δ / 2 := by
      have hhalf := azuma_weightedMartDiff_half_tail_le (n := n) hs hsK hT hγ hq hh_pos hδ0 hδ1 a
      convert hhalf using 3
      ext ω; simp [ε]; ring_nf
    have hae_sub : ∀ᵐ ω ∂μ, ω ∈ Bᶜ → ω ∈ {ω | bound ≤ trajWorstAvgFrac hK n γ a ω T} := by
      filter_upwards [trajDistSq_ae_le_h_sq_add_s_div_T hs hsK hn hT hγ hβ hγβ hq hc0 hc1
        hh0 hh_rep a] with ω hdist hω
      simp only [B, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
      have hsqrt_le : √(trajDistSq n γ h a ω T) ≤
          √(h ^ 2 * (K : ℝ) / (T : ℝ) + ε) :=
        Real.sqrt_le_sqrt (by linarith)
      have hshort := shortfall_le_sqrt_distSq hK hh1 (trajAvgFracFull_le_one n hγ.le a ω T)
      rw [← trajDistSq_def, ← trajWorstAvgFrac_def] at hshort
      rw [hbound_eq]; linarith
    have hcompl_eq : μ.real Bᶜ = 1 - μ.real B := by
      rw [measureReal_compl hB_meas, measureReal_def, hμ_prob.measure_univ, ENNReal.toReal_one]
    have hmono : μ.real Bᶜ ≤ μ.real {ω | bound ≤ trajWorstAvgFrac hK n γ a ω T} :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hae_sub)
    change 1 - δ ≤ μ.real {ω | bound ≤ trajWorstAvgFrac hK n γ a ω T}
    linarith

/-- Unit-bounded `K / T` variant of `thm_tfpproj`, using `h^2 ≤ 1` for `0 ≤ h ≤ 1`. -/
theorem thm_tfpproj_unit {K s n T : ℕ}
    (hK : 0 < K) (hs : 0 < s) (hsK : s ≤ K) (hn : 0 < n) (hT : 0 < T)
    {γ β q c h δ : ℝ} (hγ : 0 < γ) (hβ : 0 ≤ β) (hγβ : γ + β ≤ 1) (hq : 0 ≤ q)
    (hc0 : 0 < c) (hc1 : c < 1) (hh0 : 0 ≤ h) (hh_rep : h ≤ hRepaired K s n γ q c)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (a : RandAdvStrategy K β) :
    1 - δ ≤ (distTrajMeasure s n hs hsK hγ hq h a).real
      {ω | γ * (h / γ - (1 / γ) * √((K : ℝ) / (T : ℝ) +
          4 * h * (s : ℝ) * √((2 / (T : ℝ)) * Real.log (2 / δ)))) ≤
        trajWorstAvgFrac hK n γ a ω T} := by
  have : IsProbabilityMeasure (distTrajMeasure s n hs hsK hγ hq h a) :=
    isProbabilityMeasure_distTrajMeasure s n hs hsK hγ hq h a
  have hh1 : h ≤ 1 := hh_rep.trans
    ((hRepaired_le_target hs hsK hγ hq hc0.le hc1.le).trans (by linarith))
  have hh_sq : h ^ 2 ≤ 1 := by nlinarith
  refine (thm_tfpproj hK hs hsK hn hT hγ hβ hγβ hq hc0 hc1 hh0 hh_rep hδ0 hδ1 a).trans
    (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _))
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hk_le : h ^ 2 * (K : ℝ) / (T : ℝ) ≤ (K : ℝ) / (T : ℝ) :=
    div_le_div_of_nonneg_right
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hh_sq (Nat.cast_nonneg K))
      (Nat.cast_nonneg T)
  have hsqrt := Real.sqrt_le_sqrt (by linarith :
    h ^ 2 * (K : ℝ) / (T : ℝ) + 4 * h * (s : ℝ) * √((2 / (T : ℝ)) * Real.log (2 / δ)) ≤
      (K : ℝ) / (T : ℝ) + 4 * h * (s : ℝ) * √((2 / (T : ℝ)) * Real.log (2 / δ)))
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (mul_le_mul_of_nonneg_left hsqrt
    (by positivity)) (h / γ)) hγ.le).trans hω

/-! ### Scaling Corollaries and Case-1 Discrepancy Witnesses -/

private lemma threshold_T_of_params {K s : ℕ} (hs : 0 < s) {h δ : ℝ} (hh : 0 < h) :
    ∃ T₀ : ℕ, 0 < T₀ ∧ ∀ {T : ℕ}, T₀ ≤ T →
      √((K : ℝ) / (T : ℝ) + 4 * h * (s : ℝ) * √((2 / (T : ℝ)) * Real.log (2 / δ))) ≤ h / 2 := by
  have hsr : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  let M : ℝ := max (8 * (K : ℝ) / h ^ 2)
    (2 * (32 * (s : ℝ) / h) ^ 2 * max (Real.log (2 / δ)) 1)
  obtain ⟨T₀, hT₀⟩ := exists_nat_ge (max M 1)
  have hT₀_pos : 0 < T₀ := by
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0, Nat.cast_zero] at hT₀; linarith [le_max_right M 1]
  refine ⟨T₀, hT₀_pos, fun {T} hTT₀ ↦ ?_⟩
  have hT : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hT₀_pos hTT₀)
  have hTM : M ≤ (T : ℝ) := (le_max_left M 1).trans (hT₀.trans (Nat.cast_le.mpr hTT₀))
  have hterm1 : (K : ℝ) / (T : ℝ) ≤ h ^ 2 / 8 := by
    rw [div_le_iff₀ hT]
    have hmul := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hTM)
      (by positivity : 0 ≤ h ^ 2 / 8)
    have heq : 8 * (K : ℝ) / h ^ 2 * (h ^ 2 / 8) = (K : ℝ) := by field_simp [hh.ne']
    linarith
  have hinner : (2 / (T : ℝ)) * Real.log (2 / δ) ≤ (h / (32 * (s : ℝ))) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hTM)
      (by positivity : 0 ≤ (h / (32 * (s : ℝ))) ^ 2)
    have heq : 2 * (32 * (s : ℝ) / h) ^ 2 * max (Real.log (2 / δ)) 1 *
        (h / (32 * (s : ℝ))) ^ 2 = 2 * max (Real.log (2 / δ)) 1 := by field_simp [hh.ne', hsr.ne']
    have h1 : 2 * Real.log (2 / δ) ≤ (T : ℝ) * (h / (32 * (s : ℝ))) ^ 2 := by
      linarith [le_max_left (Real.log (2 / δ)) 1]
    rw [div_mul_eq_mul_div, div_le_iff₀ hT]; linarith
  have hterm2 : 4 * h * (s : ℝ) * √((2 / (T : ℝ)) * Real.log (2 / δ)) ≤ h ^ 2 / 8 := by
    calc
      4 * h * (s : ℝ) * √((2 / (T : ℝ)) * Real.log (2 / δ))
        ≤ 4 * h * (s : ℝ) * (h / (32 * (s : ℝ))) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by positivity, hinner⟩) (by positivity)
      _ = h ^ 2 / 8 := by field_simp [hsr.ne']; norm_num
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by linarith [show (h / 2) ^ 2 = h ^ 2 / 4 by ring]⟩

private lemma thm_tfpproj_half_of_threshold {K s n T : ℕ}
    (hK : 0 < K) (hs : 0 < s) (hsK : s ≤ K) (hn : 0 < n) (hT : 0 < T)
    {γ β q c h δ : ℝ} (hγ : 0 < γ) (hβ : 0 ≤ β) (hγβ : γ + β ≤ 1) (hq : 0 ≤ q)
    (hc0 : 0 < c) (hc1 : c < 1) (hh0 : 0 ≤ h) (hh_rep : h ≤ hRepaired K s n γ q c)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hrad : √((K : ℝ) / (T : ℝ) + 4 * h * (s : ℝ) * √((2 / (T : ℝ)) * Real.log (2 / δ))) ≤ h / 2)
    (a : RandAdvStrategy K β) :
    1 - δ ≤ (distTrajMeasure s n hs hsK hγ hq h a).real
      {ω | h / 2 ≤ trajWorstAvgFrac hK n γ a ω T} := by
  have : IsProbabilityMeasure (distTrajMeasure s n hs hsK hγ hq h a) :=
    isProbabilityMeasure_distTrajMeasure s n hs hsK hγ hq h a
  refine (thm_tfpproj_unit hK hs hsK hn hT hγ hβ hγβ hq hc0 hc1 hh0 hh_rep hδ0 hδ1 a).trans
    (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _))
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have heq : γ * (h / γ - (1 / γ) * √((K : ℝ) / (T : ℝ) +
      4 * h * (s : ℝ) * √((2 / (T : ℝ)) * Real.log (2 / δ)))) =
      h - √((K : ℝ) / (T : ℝ) + 4 * h * (s : ℝ) * √((2 / (T : ℝ)) * Real.log (2 / δ))) := by
    field_simp [hγ.ne']
  linarith

/-- Small-minority honest corollary (`systemView.tex:24`): even when only `γ = 1 / 10` of total
power follows `F2S-dist` (and `β = 9 / 10` is adversarial), for sufficiently large `n` and `T`,
every adaptive adversary still suffers a positive worst-shard honest fraction
`(1 / 160) * (s / K)` with probability at least `1 - δ`. -/
theorem cor_small_minority_gamma_01 {K s : ℕ} (hs : 0 < s) (hsK : s ≤ K)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let γ : ℝ := 1 / 10
    let β : ℝ := 9 / 10
    let q : ℝ := 1 / 10
    let c : ℝ := 1 / 2
    let h : ℝ := (1 / 80) * ((s : ℝ) / (K : ℝ))
    ∃ n₀ T₀ : ℕ, 0 < n₀ ∧ 0 < T₀ ∧
      ∀ {n T : ℕ}, n₀ ≤ n → T₀ ≤ T →
        h ≤ hRepaired K s n γ q c ∧
          ∀ a : RandAdvStrategy K β,
            1 - δ ≤ (distTrajMeasure s n hs hsK (by norm_num : (0 : ℝ) < γ)
                (by norm_num : (0 : ℝ) ≤ q) h a).real
              {ω | (1 / 160) * ((s : ℝ) / (K : ℝ)) ≤
                trajWorstAvgFrac (lt_of_lt_of_le hs hsK) n γ a ω T} := by
  intro γ β q c h
  have hK : 0 < K := lt_of_lt_of_le hs hsK
  have hh_pos : 0 < h := by dsimp [h]; positivity
  obtain ⟨T₀, hT₀_pos, hT₀⟩ := threshold_T_of_params hs hh_pos
  refine ⟨480 * s * s, T₀, by positivity, hT₀_pos, fun {n T} hn hT ↦ ?_⟩
  have hsr : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hq_eff : q / (1 + q / γ) = 1 / 20 := by dsimp [q, γ]; norm_num
  have harg : 2 * (s : ℝ) ≤
      (n : ℝ) * ((q / (1 + q / γ)) / (s : ℝ)) * (-c + c * Real.log c + 1) := by
    have hn_r : 480 * (s : ℝ) * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hrate : 1 / 12 ≤ -c + c * Real.log c + 1 := klTerm_half_ge
    rw [hq_eff]
    calc
      2 * (s : ℝ) = (480 * (s : ℝ) * (s : ℝ)) * ((1 / 20 : ℝ) / (s : ℝ)) * (1 / 12 : ℝ) := by
        field_simp [hsr.ne']; ring
      _ ≤ (n : ℝ) * ((1 / 20 : ℝ) / (s : ℝ)) * (-c + c * Real.log c + 1) := by gcongr
  have hexp_inv : Real.exp (-(n : ℝ) * ((q / (1 + q / γ)) / (s : ℝ)) *
      (-c + c * Real.log c + 1)) ≤ 1 / (2 * (s : ℝ)) := by
    rw [show -(n : ℝ) * ((q / (1 + q / γ)) / (s : ℝ)) * (-c + c * Real.log c + 1) =
        -((n : ℝ) * ((q / (1 + q / γ)) / (s : ℝ)) * (-c + c * Real.log c + 1)) by ring,
      Real.exp_neg, one_div]
    exact (inv_anti₀ (by linarith) (Real.add_one_le_exp _)).trans
      (inv_anti₀ (by positivity) (by linarith))
  have hexp_le : (s : ℝ) * Real.exp (-(n : ℝ) * ((q / (1 + q / γ)) / (s : ℝ)) *
      (-c + c * Real.log c + 1)) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hexp_inv hsr.le).trans_eq (by field_simp [hsr.ne'])
  have hh_rep : h ≤ hRepaired K s n γ q c := by
    rw [hRepaired_def]
    have hprob : 1 / 2 ≤ 1 - (s : ℝ) * Real.exp (-(n : ℝ) * ((q / (1 + q / γ)) / (s : ℝ)) *
        (-c + c * Real.log c + 1)) := by linarith
    have hrest : c * (1 / (1 + q / γ)) * ((s : ℝ) / (K : ℝ)) * γ =
        (1 / 40) * ((s : ℝ) / (K : ℝ)) := by dsimp [c, q, γ]; ring
    have hfull := mul_le_mul_of_nonneg_right hprob
      (by positivity : 0 ≤ (1 / 40) * ((s : ℝ) / (K : ℝ)))
    rw [← hrest] at hfull; dsimp [h]; linarith
  refine ⟨hh_rep, fun a ↦ ?_⟩
  have hres := thm_tfpproj_half_of_threshold hK hs hsK (lt_of_lt_of_le (by positivity) hn)
    (lt_of_lt_of_le hT₀_pos hT) (by norm_num : (0 : ℝ) < γ) (by norm_num : (0 : ℝ) ≤ β)
    (by norm_num : γ + β ≤ 1) (by norm_num : (0 : ℝ) ≤ q) (by norm_num : (0 : ℝ) < c)
    (by norm_num : c < 1) hh_pos.le hh_rep hδ0 hδ1 (hT₀ hT) a
  convert hres using 3; dsimp [h]; ring

private lemma log_bounds_of_ge_sixteen {N : ℕ} (hN : 16 ≤ N) :
    8 ≤ 4 * Real.log (N : ℝ) ∧ 4 * Real.log (N : ℝ) ≤ (N : ℝ) := by
  have hNr : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog16_eq : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hlb : 8 ≤ 4 * Real.log (N : ℝ) := by
    linarith [Real.log_le_log (by norm_num) hNr, hlog16_eq, one_half_le_log2]
  have hub : 4 * Real.log (N : ℝ) ≤ (N : ℝ) := by
    have hlog_div : Real.log ((N : ℝ) / 16) ≤ (N : ℝ) / 16 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hlog_N : Real.log (N : ℝ) = Real.log 16 + Real.log ((N : ℝ) / 16) := by
      rw [← Real.log_mul (by norm_num) (by positivity), mul_div_cancel₀ _ (by norm_num)]
    linarith [hlog_N, hlog16_eq, log2_le_five_sixths, hlog_div, hNr]
  exact ⟨hlb, hub⟩

/-- Node-limited `N < K` regime (`dynamicSA.tex:247-261`, `n ≤ N < K`, `N ≥ 16`): choosing
`s = Nat.floor (γ * n / (24 * log N))`, `q = γ`, `c = 1 / 2` gives `1 ≤ s ≤ n ≤ N < K` and
achieves `hRepaired ≥ (1 / 768) * γ^3 * (N / (K * log N))` without any extra node surplus, so
`thm_tfpproj` achieves `(1 / 1536) * γ^3 * (N / (K * log N))` (within an `O(γ^2 / log N)`
factor of the finite-`N` upper bound `γ * N / K`) with probability at least `1 - δ` for all
sufficiently large `T`. -/
theorem cor_N_lt_K_regime {K N n : ℕ} (hN : 16 ≤ N) (hNK : N < K)
    {γ β δ : ℝ} (hγ : 0 < γ) (hβ : 0 ≤ β) (hγβ : γ + β ≤ 1)
    (hn_le : n ≤ N) (hn_ge : γ * (N : ℝ) / 2 ≤ (n : ℝ))
    (hlogN : (48 : ℝ) * Real.log (N : ℝ) ≤ γ ^ 2 * (N : ℝ))
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let s : ℕ := Nat.floor (γ * (n : ℝ) / (24 * Real.log (N : ℝ)))
    let q : ℝ := γ
    let c : ℝ := 1 / 2
    ∃ (hs : 0 < s) (hs_le : s ≤ n) (hsK : s ≤ K),
      (1 / 768) * γ ^ 3 * ((N : ℝ) / ((K : ℝ) * Real.log (N : ℝ))) ≤ hRepaired K s n γ q c ∧
      ∃ T₀ : ℕ, 0 < T₀ ∧ ∀ {T : ℕ}, T₀ ≤ T → ∀ a : RandAdvStrategy K β,
        1 - δ ≤ (distTrajMeasure s n hs hsK hγ hγ.le
            ((1 / 768) * γ ^ 3 * ((N : ℝ) / ((K : ℝ) * Real.log (N : ℝ)))) a).real
          {ω | (1 / 1536) * γ ^ 3 * ((N : ℝ) / ((K : ℝ) * Real.log (N : ℝ))) ≤
            trajWorstAvgFrac (lt_trans (by positivity) hNK) n γ a ω T} := by
  intro s q c
  obtain ⟨hlb, _hub⟩ := log_bounds_of_ge_sixteen hN
  have hlogN_ge2 : 2 ≤ Real.log (N : ℝ) := by linarith
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have h24log_pos : 0 < 24 * Real.log (N : ℝ) := by linarith
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hγ1 : γ ≤ 1 := by linarith
  have h1_le_div : 1 ≤ γ * (n : ℝ) / (24 * Real.log (N : ℝ)) := by
    rw [one_le_div h24log_pos]
    have hmul : γ ^ 2 * (N : ℝ) / 2 ≤ γ * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hn_ge hγ.le
      linarith [show γ * (γ * (N : ℝ) / 2) = γ ^ 2 * (N : ℝ) / 2 by ring]
    linarith
  have hs_pos : 0 < s := Nat.floor_pos.mpr h1_le_div
  have hsr : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
  have hs_le_div : (s : ℝ) ≤ γ * (n : ℝ) / (24 * Real.log (N : ℝ)) :=
    Nat.floor_le (by positivity)
  have hs_le_n : (s : ℝ) ≤ (n : ℝ) := by
    have h1 : γ * (n : ℝ) / (24 * Real.log (N : ℝ)) ≤ (n : ℝ) / 48 := by
      have hnum : γ * (n : ℝ) ≤ 1 * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hγ1 (Nat.cast_nonneg n)
      have hden : (48 : ℝ) ≤ 24 * Real.log (N : ℝ) := by linarith
      exact (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans
        (div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by norm_num) hden)
    exact (hs_le_div.trans h1).trans (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hs_le : s ≤ n := Nat.cast_le.mp hs_le_n
  have hsK : s ≤ K := hs_le.trans (hn_le.trans hNK.le)
  have hK : 0 < K := lt_trans (by positivity) hNK
  have hn_pos : 0 < n := lt_of_lt_of_le hs_pos hs_le
  have hs_ge_half : γ ^ 2 * (N : ℝ) / (96 * Real.log (N : ℝ)) ≤ (s : ℝ) := by
    have hlt := Nat.lt_floor_add_one (γ * (n : ℝ) / (24 * Real.log (N : ℝ)))
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
    have h2s : γ * (n : ℝ) / (24 * Real.log (N : ℝ)) ≤ 2 * (s : ℝ) := by linarith [hlt.le]
    have hdiv : γ * (n : ℝ) / (48 * Real.log (N : ℝ)) ≤ (s : ℝ) := by
      have := div_le_div_of_nonneg_right h2s (by norm_num : (0 : ℝ) ≤ 2)
      rwa [show γ * (n : ℝ) / (24 * Real.log (N : ℝ)) / 2 =
          γ * (n : ℝ) / (48 * Real.log (N : ℝ)) by ring,
        show 2 * (s : ℝ) / 2 = (s : ℝ) by ring] at this
    have hmul : γ ^ 2 * (N : ℝ) / 2 ≤ γ * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hn_ge hγ.le
      linarith [show γ * (γ * (N : ℝ) / 2) = γ ^ 2 * (N : ℝ) / 2 by ring]
    have hdiv2 : γ ^ 2 * (N : ℝ) / (96 * Real.log (N : ℝ)) ≤
        γ * (n : ℝ) / (48 * Real.log (N : ℝ)) := by
      rw [show γ ^ 2 * (N : ℝ) / (96 * Real.log (N : ℝ)) =
        (γ ^ 2 * (N : ℝ) / 2) / (48 * Real.log (N : ℝ)) by ring]
      exact div_le_div_of_nonneg_right hmul (by positivity)
    exact hdiv2.trans hdiv
  have hq_eff : q / (1 + q / γ) = γ / 2 := by dsimp [q]; field_simp [hγ.ne']; ring
  have hexp_arg : Real.log (N : ℝ) ≤
      (n : ℝ) * ((q / (1 + q / γ)) / (s : ℝ)) * (-c + c * Real.log c + 1) := by
    have hrate : 1 / 12 ≤ -c + c * Real.log c + 1 := klTerm_half_ge
    have hs_inv : 24 * Real.log (N : ℝ) ≤ γ * (n : ℝ) / (s : ℝ) := by
      rw [le_div_iff₀ hsr]
      have := (le_div_iff₀ h24log_pos).mp hs_le_div
      linarith
    calc
      Real.log (N : ℝ) = (24 * Real.log (N : ℝ)) * (1 / 24) := by ring
      _ ≤ (γ * (n : ℝ) / (s : ℝ)) * (1 / 24) :=
        mul_le_mul_of_nonneg_right hs_inv (by norm_num)
      _ = (n : ℝ) * ((γ / 2) / (s : ℝ)) * (1 / 12 : ℝ) := by ring
      _ ≤ (n : ℝ) * ((q / (1 + q / γ)) / (s : ℝ)) * (-c + c * Real.log c + 1) := by
        rw [hq_eff]; gcongr
  have hexp_le : (s : ℝ) * Real.exp (-(n : ℝ) * ((q / (1 + q / γ)) / (s : ℝ)) *
      (-c + c * Real.log c + 1)) ≤ 1 / 2 := by
    have hs_le_N2 : (s : ℝ) ≤ (N : ℝ) / 2 := by
      have h1 : γ * (n : ℝ) / (24 * Real.log (N : ℝ)) ≤ (N : ℝ) / 48 := by
        have hnum : γ * (n : ℝ) ≤ 1 * (N : ℝ) := by
          have : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn_le
          nlinarith
        have hden : (48 : ℝ) ≤ 24 * Real.log (N : ℝ) := by linarith
        exact (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans
          (div_le_div_of_nonneg_left hNr.le (by norm_num) hden)
      exact (hs_le_div.trans h1).trans (by linarith)
    have hexp1 : Real.exp (-(n : ℝ) * ((q / (1 + q / γ)) / (s : ℝ)) *
        (-c + c * Real.log c + 1)) ≤ 1 / (N : ℝ) := by
      calc
        Real.exp _ ≤ Real.exp (-Real.log (N : ℝ)) := Real.exp_le_exp.mpr (by linarith)
        _ = 1 / (N : ℝ) := by rw [Real.exp_neg, Real.exp_log hNr, one_div]
    calc
      (s : ℝ) * Real.exp _ ≤ ((N : ℝ) / 2) * (1 / (N : ℝ)) :=
        mul_le_mul hs_le_N2 hexp1 (Real.exp_pos _).le (by positivity)
      _ = 1 / 2 := by field_simp [hNr.ne']
  let hTarget : ℝ := (1 / 768) * γ ^ 3 * ((N : ℝ) / ((K : ℝ) * Real.log (N : ℝ)))
  have hh_rep : hTarget ≤ hRepaired K s n γ q c := by
    rw [hRepaired_def]
    have hprob : 1 / 2 ≤ 1 - (s : ℝ) * Real.exp (-(n : ℝ) * ((q / (1 + q / γ)) / (s : ℝ)) *
        (-c + c * Real.log c + 1)) := by linarith
    have hnorm : 1 / (1 + q / γ) = 1 / 2 := by dsimp [q]; field_simp [hγ.ne']; ring
    have hsK_ge : γ ^ 2 * (N : ℝ) / (96 * (K : ℝ) * Real.log (N : ℝ)) ≤ (s : ℝ) / (K : ℝ) := by
      rw [show γ ^ 2 * (N : ℝ) / (96 * (K : ℝ) * Real.log (N : ℝ)) =
          (γ ^ 2 * (N : ℝ) / (96 * Real.log (N : ℝ))) / (K : ℝ) by ring]
      exact div_le_div_of_nonneg_right hs_ge_half (Nat.cast_nonneg K)
    calc
      hTarget = (1 / 2 : ℝ) * (1 / 2 : ℝ) * (1 / 2 : ℝ) *
          (γ ^ 2 * (N : ℝ) / (96 * (K : ℝ) * Real.log (N : ℝ))) * γ := by dsimp [hTarget]; ring
      _ ≤ (1 - (s : ℝ) * Real.exp (-(n : ℝ) * ((q / (1 + q / γ)) / (s : ℝ)) *
          (-c + c * Real.log c + 1))) * c * (1 / (1 + q / γ)) * ((s : ℝ) / (K : ℝ)) * γ := by
        rw [hnorm]; dsimp [c]; gcongr
  have hh_pos : 0 < hTarget := by dsimp [hTarget]; positivity
  obtain ⟨T₀, hT₀_pos, hT₀⟩ := threshold_T_of_params hs_pos hh_pos
  refine ⟨hs_pos, hs_le, hsK, hh_rep, T₀, hT₀_pos, fun {T} hT a ↦ ?_⟩
  have hres := thm_tfpproj_half_of_threshold hK hs_pos hsK hn_pos (lt_of_lt_of_le hT₀_pos hT)
    hγ hβ hγβ hγ.le (by norm_num : (0 : ℝ) < c) (by norm_num : c < 1) hh_pos.le hh_rep hδ0 hδ1
    (hT₀ hT) a
  convert hres using 3; dsimp [hTarget]; ring

/-- Specialization of `cor_N_lt_K_regime` setting `n = Nat.floor (γ * N)` directly from the
node-limited hypotheses (`N ≥ 16`, `N < K`, and `48 * log N ≤ γ^2 * N`). -/
theorem cor_N_lt_K_regime_floor {K N : ℕ} (hN : 16 ≤ N) (hNK : N < K)
    {γ β δ : ℝ} (hγ : 0 < γ) (hβ : 0 ≤ β) (hγβ : γ + β ≤ 1)
    (hlogN : (48 : ℝ) * Real.log (N : ℝ) ≤ γ ^ 2 * (N : ℝ))
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let n : ℕ := Nat.floor (γ * (N : ℝ))
    let s : ℕ := Nat.floor (γ * (n : ℝ) / (24 * Real.log (N : ℝ)))
    let q : ℝ := γ
    let c : ℝ := 1 / 2
    ∃ (hs : 0 < s) (hs_le : s ≤ n) (hsK : s ≤ K),
      (1 / 768) * γ ^ 3 * ((N : ℝ) / ((K : ℝ) * Real.log (N : ℝ))) ≤ hRepaired K s n γ q c ∧
      ∃ T₀ : ℕ, 0 < T₀ ∧ ∀ {T : ℕ}, T₀ ≤ T → ∀ a : RandAdvStrategy K β,
        1 - δ ≤ (distTrajMeasure s n hs hsK hγ hγ.le
            ((1 / 768) * γ ^ 3 * ((N : ℝ) / ((K : ℝ) * Real.log (N : ℝ)))) a).real
          {ω | (1 / 1536) * γ ^ 3 * ((N : ℝ) / ((K : ℝ) * Real.log (N : ℝ))) ≤
            trajWorstAvgFrac (lt_trans (by positivity) hNK) n γ a ω T} := by
  intro n
  have hγ1 : γ ≤ 1 := by linarith
  have hn_le : n ≤ N := Nat.floor_le_of_le (by
    calc
      γ * (N : ℝ) ≤ 1 * (N : ℝ) := mul_le_mul_of_nonneg_right hγ1 (Nat.cast_nonneg N)
      _ = (N : ℝ) := one_mul _)
  obtain ⟨hlb, _⟩ := log_bounds_of_ge_sixteen hN
  have hlog2 : 2 ≤ Real.log (N : ℝ) := by linarith
  have h96 : (96 : ℝ) ≤ γ * (N : ℝ) := by
    have hγN : γ ^ 2 * (N : ℝ) ≤ γ * (N : ℝ) := by
      have : γ ^ 2 ≤ γ := by nlinarith
      exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg N)
    linarith
  have hn_ge : γ * (N : ℝ) / 2 ≤ (n : ℝ) := by
    have hlt := Nat.lt_floor_add_one (γ * (N : ℝ))
    change γ * (N : ℝ) < (n : ℝ) + 1 at hlt
    linarith
  exact cor_N_lt_K_regime hN hNK hγ hβ hγβ hn_le hn_ge hlogN hδ0 hδ1

/-- Case-1 discrepancy witness (`proofs.tex:192`): at `K = 10`, `s = 10`, `γ = 1 / 10`,
`β = 9 / 10`, and any `0 < h ≤ 1 / 10`, a valid realized round-`0` honest vector `g` (from a
node-count sample `k` summing to `n`) and adversarial vector `b` yield `r(1)` satisfying
`h^2 * K < ‖r(1) - π_{C_h}(0)‖^2`. -/
theorem erratum_proofs_line192_norm_sq_false {n : ℕ} (hn : 0 < n) {h : ℝ}
    (hh0 : 0 < h) (hh_le : h ≤ 1 / 10) :
    let K : ℕ := 10
    let γ : ℝ := 1 / 10
    let β : ℝ := 9 / 10
    let k : Option (Fin K) → ℕ := fun x ↦ if x = some 0 then n else 0
    let g : Fin K → ℝ := shardEmpPower n γ k
    let b : Fin K → ℝ := fun i ↦ if i = 0 then 0 else 1 / 10
    let r1 : Fin K → ℝ := honestFrac g b
    (∑ x : Option (Fin K), k x = n) ∧
      IsHonestAlloc K γ g ∧
      IsAdvAlloc K β b ∧
      h ^ 2 * (K : ℝ) <
        ‖WithLp.toLp 2 r1 - projTargetSet K h (WithLp.toLp 2 (fun _ ↦ 0))‖ ^ 2 := by
  intro K γ β k g b r1
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum_k : ∑ x : Option (Fin K), k x = n := by
    dsimp [K, k]; rw [Fintype.sum_option, Fin.sum_univ_succ]; simp
  have hg_eq : g = fun i : Fin K ↦ if i = 0 then (1 / 10 : ℝ) else 0 := by
    ext i; fin_cases i
    · simp [g, k, shardEmpPower_apply, γ]; field_simp [hnr]
    all_goals simp [g, k, shardEmpPower_apply, γ]
  have hg_alloc : IsHonestAlloc K γ g := by
    rw [isHonestAlloc_iff, hg_eq]
    refine ⟨fun i ↦ by dsimp only; split_ifs <;> norm_num, ?_⟩
    dsimp [K, γ]; rw [Fin.sum_univ_succ]; simp
  have hb_alloc : IsAdvAlloc K β b := by
    rw [isAdvAlloc_iff]
    refine ⟨fun i ↦ by dsimp [b]; split_ifs <;> norm_num, ?_⟩
    dsimp [K, b, β]; rw [Fin.sum_univ_succ]; simp; norm_num
  have hr1_eq : r1 = fun i : Fin K ↦ if i = 0 then (1 : ℝ) else 0 := by
    ext i; rw [show r1 i = honestFrac g b i from rfl, honestFrac_apply, hg_eq]
    fin_cases i <;> simp [b]
  have hnorm_sq : ‖WithLp.toLp 2 r1 - projTargetSet K h (WithLp.toLp 2 (fun _ ↦ 0))‖ ^ 2 =
      (1 - h) ^ 2 + 9 * h ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hproj : ∀ i : Fin K, projTargetSet K h (WithLp.toLp 2 (fun _ ↦ 0)) i = h := fun i ↦ by
      rw [projTargetSet_apply, max_eq_left hh0.le, min_eq_right (by linarith)]
    have hsum :
        ∑ i : Fin K, (r1 i - projTargetSet K h (WithLp.toLp 2 (fun _ ↦ 0)) i) ^ 2 =
          (1 - h) ^ 2 + ∑ _i ∈ Finset.univ.erase (0 : Fin K), (0 - h) ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin K))]
      congr 1
      · rw [hproj 0, hr1_eq]; simp
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [hproj i, hr1_eq]; dsimp only
        rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Finset.mem_erase.mp hi).1]
    dsimp [K] at hsum ⊢
    simpa [PiLp.sub_apply, Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin 10)),
      Finset.card_fin, nsmul_eq_mul] using hsum
  refine ⟨hsum_k, hg_alloc, hb_alloc, ?_⟩
  rw [hnorm_sq]; dsimp [K]; nlinarith

private lemma trajDistSq_ge_unvisited_of_topSSet {K s n T : ℕ} (hs : 0 < s) (hsK : s ≤ K)
    {γ q h β : ℝ} (hγ : 0 < γ) (hq : 0 ≤ q) (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (a : RandAdvStrategy K β) :
    ∀ᵐ ω ∂(distTrajMeasure s n hs hsK hγ hq h a),
      ((K - s * T : ℕ) : ℝ) * h ^ 2 ≤ trajDistSq n γ h a ω T := by
  filter_upwards [ae_not_mem_topSSet_eq_zero s n hs hsK hγ hq h a] with ω hω
  let S : Finset (Fin K) := (Finset.range T).biUnion fun t ↦
    topSSet s (trajShortfall n γ h a t (frestrictLe t ω))
  have hScard : S.card ≤ s * T := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun t _ ↦
      topSSet_card_le s _).trans_eq ?_)
    simp [Finset.sum_const, mul_comm]
  have hcompl_card : K - s * T ≤ Sᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]; omega
  have hzero_on_compl : ∀ i ∈ Sᶜ, trajAvgFracFull n γ a ω T i = 0 := by
    intro i hi; rw [trajAvgFracFull_apply, avgHonestFrac_apply]
    have hsum0 : ∑ t ∈ Finset.range T,
        honestFrac (trajEmpPower n γ ω t) (trajAdvAlloc n γ a ω t) i = 0 := by
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      have hnot : i ∉ topSSet s (trajShortfall n γ h a t (frestrictLe t ω)) :=
        fun hmem ↦ Finset.mem_compl.mp hi (Finset.mem_biUnion.mpr ⟨t, ht, hmem⟩)
      have hω_ti : (ω (t + 1) : Option (Fin K) → ℕ) (some i) = 0 := hω t i hnot
      have hg0 : trajEmpPower n γ ω t i = 0 :=
        (trajEmpPower_apply n γ ω t i).trans
          ((shardEmpPower_apply n γ (ω (t + 1)) i).trans (by rw [hω_ti]; simp))
      exact honestFrac_zero_left hg0
    rw [hsum0, zero_div]
  rw [trajDistSq_def,
    distSqTargetSet_eq_sum_sq_shortfall hh1 (trajAvgFracFull_le_one n hγ.le a ω T)]
  calc
    ((K - s * T : ℕ) : ℝ) * h ^ 2 ≤ (Sᶜ.card : ℝ) * h ^ 2 := by gcongr
    _ = ∑ _i ∈ Sᶜ, h ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ i ∈ Sᶜ, (shortfallVec h (trajAvgFracFull n γ a ω T) i) ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [shortfallVec_apply, hzero_on_compl i hi, sub_zero, max_eq_left hh0]
    _ ≤ ∑ i : Fin K, (shortfallVec h (trajAvgFracFull n γ a ω T) i) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Sᶜ) fun _ _ _ ↦ sq_nonneg _

/-- Case-1 discrepancy witness (`dynamicSA.tex:234, 241`, `proofs.tex:200, 217`): at the valid
parameter tuple `(K = 400000, s = 1, T = 200000, n = 100, γ = 1 / 2, q = 1 / 2, c = 1 / 2,
δ = 1 / 2, h = 1 / 6400000)` with `0 < h ≤ hRepaired K s n γ q c`, the intermediate `d_T^2`
upper bound `h^2 * K / T + 4 * h * s * √((2 / T) * log(2 / δ))` is strictly smaller than
`(K - s * T) * h^2`, while any `F2S-dist` trajectory leaves at least `K - s * T` shards unvisited
over `T` rounds and hence satisfies `(K - s * T) * h^2 ≤ trajDistSq n γ h a ω T` almost surely
(note that the final theorem `thm:tfpproj` at `dynamicSA.tex:208` still holds as stated via
`thm_tfpproj`). -/
theorem erratum_thm_tfpproj_h_sq_bound_false :
    let K : ℕ := 400000
    let s : ℕ := 1
    let T : ℕ := 200000
    let n : ℕ := 100
    let γ : ℝ := 1 / 2
    let q : ℝ := 1 / 2
    let c : ℝ := 1 / 2
    let δ : ℝ := 1 / 2
    let h : ℝ := 1 / 6400000
    0 < h ∧ h ≤ hRepaired K s n γ q c ∧
      h ^ 2 * (K : ℝ) / (T : ℝ) +
        4 * h * (s : ℝ) * √((2 / (T : ℝ)) * Real.log (2 / δ)) <
        ((K - s * T : ℕ) : ℝ) * h ^ 2 ∧
      ∀ {β : ℝ} (a : RandAdvStrategy K β),
        ∀ᵐ ω ∂(distTrajMeasure (K := K) s n (by decide) (by decide)
          (by norm_num : (0 : ℝ) < γ) (by norm_num : (0 : ℝ) ≤ q) h a),
          ((K - s * T : ℕ) : ℝ) * h ^ 2 ≤ trajDistSq n γ h a ω T := by
  intro K s T n γ q c δ h
  have hh0 : 0 < h := by dsimp [h]; norm_num
  have hexp2 : Real.exp (-2 : ℝ) ≤ 1 / 4 := by
    rw [Real.exp_neg, show Real.exp (2 : ℝ) = (Real.exp 1) ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith [pow_le_pow_left₀ (by norm_num) he1 2])
  have hh_rep : h ≤ hRepaired K s n γ q c := by
    rw [hRepaired_def]
    have hexp_eq :
        -(n : ℝ) * ((q / (1 + q / γ)) / (s : ℝ)) * (-c + c * Real.log c + 1) =
          -(25 : ℝ) * (-(1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.log (1 / 2) + 1) := by
      dsimp [n, q, γ, s, c]; norm_num
    have hexp_arg :
        -(n : ℝ) * ((q / (1 + q / γ)) / (s : ℝ)) * (-c + c * Real.log c + 1) ≤ -2 := by
      rw [hexp_eq]; linarith [klTerm_half_ge]
    have hprob : 3 / 4 ≤ 1 - (s : ℝ) * Real.exp
        (-(n : ℝ) * ((q / (1 + q / γ)) / (s : ℝ)) * (-c + c * Real.log c + 1)) := by
      rw [show (s : ℝ) = 1 by dsimp [s]; norm_num]
      linarith [(Real.exp_le_exp.mpr hexp_arg).trans hexp2]
    have hmul := mul_le_mul_of_nonneg_right hprob (by norm_num : (0 : ℝ) ≤ 1 / 3200000)
    rw [← show c * (1 / (1 + q / γ)) * ((s : ℝ) / (K : ℝ)) * γ = 1 / 3200000 by
      dsimp [c, q, γ, s, K]; norm_num] at hmul
    dsimp [h]; linarith
  have hlt : h ^ 2 * (K : ℝ) / (T : ℝ) +
      4 * h * (s : ℝ) * √((2 / (T : ℝ)) * Real.log (2 / δ)) <
      ((K - s * T : ℕ) : ℝ) * h ^ 2 := by
    have hlog4 : Real.log (2 / δ) ≤ 5 / 3 := by
      rw [show (2 / δ : ℝ) = (2 : ℝ) ^ (2 : ℕ) by dsimp [δ]; norm_num, Real.log_pow]
      push_cast; linarith [log2_le_five_sixths]
    have hsqrt_le : √((2 / (T : ℝ)) * Real.log (2 / δ)) ≤ 1 / 200 := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      dsimp [T]; linarith
    have hterm2 : 4 * h * (s : ℝ) * √((2 / (T : ℝ)) * Real.log (2 / δ)) ≤ h / 50 := by
      rw [show (s : ℝ) = 1 by dsimp [s]; norm_num]
      calc
        4 * h * 1 * √((2 / (T : ℝ)) * Real.log (2 / δ))
          ≤ 4 * h * 1 * (1 / 200) := by gcongr
        _ = h / 50 := by ring
    have hkmst : ((K - s * T : ℕ) : ℝ) = 200000 := by norm_num [K, s, T]
    have hnum : (1 / 6400000 : ℝ) ^ 2 * (400000 : ℝ) / (200000 : ℝ) +
        (1 / 6400000 : ℝ) / 50 < (200000 : ℝ) * (1 / 6400000 : ℝ) ^ 2 := by norm_num
    rw [hkmst]
    dsimp [K, T, h] at hterm2 ⊢
    linarith [hterm2, hnum]
  exact ⟨hh0, hh_rep, hlt, fun {β} a ↦
    trajDistSq_ge_unvisited_of_topSSet (by decide) (by decide) (by norm_num : (0 : ℝ) < γ)
      (by norm_num : (0 : ℝ) ≤ q) hh0.le (by dsimp [h]; norm_num) a⟩

/-- Case-1 discrepancy witness (`dynamicSA.tex:242-243`): at `h = 1 / 4`, `γ = 1 / 2`, and
`r̄ = fun _ ↦ 1 / 4`, `d_T = 0` whereas `max (γ - min_i r̄_i) 0 = 1 / 4 > d_T` and
`min_i r̄_i < γ - d_T`, showing the paper wrote `γ` where `h` is required. -/
theorem erratum_dynamicSA_line242_typo {K : ℕ} (hK : 0 < K) :
    let h : ℝ := 1 / 4
    let γ : ℝ := 1 / 2
    let rbar : Fin K → ℝ := fun _ ↦ 1 / 4
    let dT : ℝ := √(distSqTargetSet K h rbar)
    dT = 0 ∧ dT < max (γ - worstAvgFrac K hK rbar) 0 ∧
      worstAvgFrac K hK rbar < γ - dT ∧
      max (h - worstAvgFrac K hK rbar) 0 ≤ dT ∧ h - dT ≤ worstAvgFrac K hK rbar := by
  intro h γ rbar dT
  have hw : worstAvgFrac K hK rbar = 1 / 4 := by
    rw [worstAvgFrac_def,
      Finset.inf'_const (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hK))]
  have hd : dT = 0 := by
    dsimp [dT]; rw [distSqTargetSet_eq_sum_sq_shortfall (by norm_num) (fun _ ↦ by norm_num)]
    simp [shortfallVec_apply, h, rbar]
  refine ⟨hd, ?_, ?_, ?_, ?_⟩ <;> rw [hd, hw] <;> norm_num

/-- Case-1 discrepancy witness (`dynamicSA.tex:260`): in the finite-node regime `n = γ * N`,
setting `s = Nat.floor (N / (4 * log N))` is too large when `γ = 1 / 4` and `N = 1024`,
making `hRepaired K s n γ q c < 0` for all `q ≥ 0` and `0 < c < 1`. -/
theorem erratum_dynamicSA_line260_s_too_large {K : ℕ} (hK : 1024 < K) :
    let N : ℕ := 1024
    let γ : ℝ := 1 / 4
    let n : ℕ := 256
    let s : ℕ := Nat.floor ((N : ℝ) / (4 * Real.log (N : ℝ)))
    (n : ℝ) = γ * (N : ℝ) ∧ 0 < s ∧ s ≤ K ∧
      ∀ {q c : ℝ}, 0 ≤ q → 0 < c → c < 1 → hRepaired K s n γ q c < 0 := by
  intro N γ n s
  have hlog1024 : Real.log (N : ℝ) = 10 * Real.log 2 := by
    rw [show (N : ℝ) = (2 : ℝ) ^ (10 : ℕ) by dsimp [N]; norm_num, Real.log_pow]
    norm_num
  have h4log_lb : 20 ≤ 4 * Real.log (N : ℝ) := by
    rw [hlog1024]; linarith [one_half_le_log2]
  have h4log_ub : 4 * Real.log (N : ℝ) ≤ 100 / 3 := by
    rw [hlog1024]; linarith [log2_le_five_sixths]
  have hs_lb_r : (30 : ℝ) ≤ (N : ℝ) / (4 * Real.log (N : ℝ)) := by
    rw [le_div_iff₀ (by linarith)]
    dsimp [N]; linarith
  have hs_ge30 : 30 ≤ s := Nat.le_floor hs_lb_r
  have hs_pos : 0 < s := by omega
  have hs_ub_r : (s : ℝ) ≤ (N : ℝ) / (4 * Real.log (N : ℝ)) := Nat.floor_le (by positivity)
  have hs_le51 : (s : ℝ) ≤ 1024 / 20 := by
    refine hs_ub_r.trans ?_
    dsimp [N]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h4log_lb
  have hsK : s ≤ K := by
    have hsr_lt : (s : ℝ) < (K : ℝ) := by
      have hKr : (1024 : ℝ) < (K : ℝ) := by exact_mod_cast hK
      linarith
    exact ((Nat.cast_lt (α := ℝ)).mp hsr_lt).le
  refine ⟨by dsimp [n, γ, N]; norm_num, hs_pos, hsK, fun {q c} hq hc0 hc1 ↦ ?_⟩
  have hsr : (30 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge30
  have hq_eff_le : q / (1 + q / γ) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by dsimp [γ]; positivity)]
    dsimp [γ]; linarith
  have hkl_nn : 0 ≤ -c + c * Real.log c + 1 := klTerm_nonneg hc0
  have hkl_lt : -c + c * Real.log c + 1 < 1 := by
    have hlogc : Real.log c < 0 := Real.log_neg hc0 hc1
    have hmul : c * Real.log c < 0 := mul_neg_of_pos_of_neg hc0 hlogc
    linarith
  have harg_lt : (n : ℝ) * ((q / (1 + q / γ)) / (s : ℝ)) * (-c + c * Real.log c + 1) < 3 := by
    have hdiv_le : (q / (1 + q / γ)) / (s : ℝ) ≤ (1 / 4) / 30 := by
      calc
        (q / (1 + q / γ)) / (s : ℝ) ≤ (1 / 4) / (s : ℝ) :=
          div_le_div_of_nonneg_right hq_eff_le (by positivity)
        _ ≤ (1 / 4) / 30 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsr
    have h1 : (n : ℝ) * ((q / (1 + q / γ)) / (s : ℝ)) ≤ (256 : ℝ) * ((1 / 4) / 30) := by
      dsimp [n]
      exact mul_le_mul_of_nonneg_left hdiv_le (by norm_num)
    have h2 : (n : ℝ) * ((q / (1 + q / γ)) / (s : ℝ)) * (-c + c * Real.log c + 1) ≤
        ((256 : ℝ) * ((1 / 4) / 30)) * 1 :=
      mul_le_mul h1 hkl_lt.le hkl_nn (by positivity)
    linarith
  have hlog65 : 1 / 6 ≤ Real.log (6 / 5 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 6)
    rw [show (5 / 6 : ℝ) = (6 / 5)⁻¹ by norm_num, Real.log_inv] at h1
    linarith
  have hlog3 : 1 < Real.log (3 : ℝ) := by
    have hpow : (6 / 5 : ℝ) ^ (6 : ℕ) < 3 := by norm_num
    have h1 : (1 : ℝ) ≤ Real.log ((6 / 5 : ℝ) ^ (6 : ℕ)) := by
      rw [Real.log_pow]; push_cast; linarith
    exact h1.trans_lt (Real.log_lt_log (by positivity) hpow)
  have hexp1 : Real.exp 1 < 3 := by
    simpa [Real.exp_log (by norm_num : (0 : ℝ) < 3)] using Real.exp_lt_exp.mpr hlog3
  have hexp3 : Real.exp 3 < 27 := by
    have hpow : (Real.exp 1) ^ (3 : ℕ) < 3 ^ (3 : ℕ) :=
      pow_lt_pow_left₀ hexp1 (Real.exp_pos _).le (by norm_num)
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    exact hpow
  have hexp_neg3 : 1 / 27 < Real.exp (-3 : ℝ) := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (Real.exp_pos 3) hexp3
  have hexp_arg : 1 / 27 < Real.exp (-(n : ℝ) * ((q / (1 + q / γ)) / (s : ℝ)) *
      (-c + c * Real.log c + 1)) := by
    have hle : (-3 : ℝ) ≤ -(n : ℝ) * ((q / (1 + q / γ)) / (s : ℝ)) *
        (-c + c * Real.log c + 1) := by linarith
    exact hexp_neg3.trans_le (Real.exp_le_exp.mpr hle)
  have hprob_neg : 1 - (s : ℝ) * Real.exp (-(n : ℝ) * ((q / (1 + q / γ)) / (s : ℝ)) *
      (-c + c * Real.log c + 1)) < 0 := by
    have hmul : (30 : ℝ) * (1 / 27) < (s : ℝ) * Real.exp (-(n : ℝ) *
        ((q / (1 + q / γ)) / (s : ℝ)) * (-c + c * Real.log c + 1)) := by
      calc
        (30 : ℝ) * (1 / 27) ≤ (s : ℝ) * (1 / 27) := by linarith
        _ < (s : ℝ) * Real.exp (-(n : ℝ) * ((q / (1 + q / γ)) / (s : ℝ)) *
            (-c + c * Real.log c + 1)) := mul_lt_mul_of_pos_left hexp_arg (by linarith)
    linarith
  rw [hRepaired_def]
  have hrest_pos : 0 < c * (1 / (1 + q / γ)) * ((s : ℝ) / (K : ℝ)) * γ := by
    dsimp [γ]; positivity
  nlinarith

/-! ### Joint Non-Vacuity Witness -/

/-- Joint non-vacuity witness instantiating `thm_tfpproj` at `(K = 4, s = 2, n = 300, γ = 1 / 2,
β = 1 / 2, q = 1 / 2, c = 1 / 2, δ = 1 / 2, T = 1000000)` with a strictly positive lower bound.
-/
theorem distributedDSA_nonempty :
    ∃ (K s n T : ℕ) (hK : 0 < K) (hs : 0 < s) (hsK : s ≤ K)
      (γ β q c h δ : ℝ) (hγ : 0 < γ) (hq : 0 ≤ q) (a : RandAdvStrategy K β),
      0 < n ∧ 0 < T ∧ 0 ≤ β ∧ γ + β ≤ 1 ∧ 0 < c ∧ c < 1 ∧ 0 < h ∧ h ≤ hRepaired K s n γ q c ∧
      0 < δ ∧ δ ≤ 1 ∧
      0 < γ * (h / γ - (1 / γ) * √(h ^ 2 * (K : ℝ) / (T : ℝ) +
        4 * h * (s : ℝ) * √((2 / (T : ℝ)) * Real.log (2 / δ)))) ∧
      1 - δ ≤ (distTrajMeasure s n hs hsK hγ hq h a).real
        {ω | γ * (h / γ - (1 / γ) * √(h ^ 2 * (K : ℝ) / (T : ℝ) +
          4 * h * (s : ℝ) * √((2 / (T : ℝ)) * Real.log (2 / δ)))) ≤
          trajWorstAvgFrac hK n γ a ω T} := by
  have hK : (0 : ℕ) < 4 := by decide
  have hs : (0 : ℕ) < 2 := by decide
  have hsK : (2 : ℕ) ≤ 4 := by decide
  have hn : (0 : ℕ) < 300 := by decide
  have hT : (0 : ℕ) < 1000000 := by decide
  let γ : ℝ := 1 / 2; let β : ℝ := 1 / 2; let q : ℝ := 1 / 2; let c : ℝ := 1 / 2
  let h : ℝ := 3 / 64; let δ : ℝ := 1 / 2
  let a := uniformRandAdvStrategy 4 hK β (by norm_num)
  have hexp3 : Real.exp (-3 : ℝ) ≤ 1 / 8 := by
    rw [Real.exp_neg,
      show Real.exp (3 : ℝ) = (Real.exp 1) ^ 3 by rw [← Real.exp_nat_mul]; norm_num]
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith [pow_le_pow_left₀ (by norm_num) he1 3])
  have hexp_arg :
      -(300 : ℝ) * ((q / (1 + q / γ)) / (2 : ℝ)) * (-c + c * Real.log c + 1) ≤ -3 := by
    rw [show q / (1 + q / γ) = 1 / 4 by dsimp [q, γ]; norm_num]; linarith [klTerm_half_ge]
  have hh_rep : h ≤ hRepaired 4 2 300 γ q c := by
    rw [hRepaired_def]
    have hprob : 3 / 4 ≤ 1 - (2 : ℝ) * Real.exp (-(300 : ℝ) * ((q / (1 + q / γ)) / (2 : ℝ)) *
        (-c + c * Real.log c + 1)) := by
      linarith [(Real.exp_le_exp.mpr hexp_arg).trans hexp3]
    have hmul := mul_le_mul_of_nonneg_right hprob (by norm_num : (0 : ℝ) ≤ 1 / 16)
    rw [← show c * (1 / (1 + q / γ)) * ((2 : ℝ) / (4 : ℝ)) * γ = 1 / 16 by
      dsimp [c, q, γ]; norm_num] at hmul
    dsimp [h]; linarith
  have hlog4 : Real.log (2 / δ) ≤ 2 := by
    rw [show (2 / δ : ℝ) = (2 : ℝ) ^ (2 : ℕ) by dsimp [δ]; norm_num, Real.log_pow]
    push_cast; linarith [log2_le_five_sixths]
  have hsqrt_rad : √(h ^ 2 * (4 : ℝ) / (1000000 : ℝ) +
      4 * h * (2 : ℝ) * √((2 / (1000000 : ℝ)) * Real.log (2 / δ))) ≤ 3 / 100 := by
    have hsqrt_in : √((2 / (1000000 : ℝ)) * Real.log (2 / δ)) ≤ 1 / 500 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩; dsimp [h] at hsqrt_in ⊢; nlinarith
  have hpos_lb : 0 < γ * (h / γ - (1 / γ) * √(h ^ 2 * (4 : ℝ) / (1000000 : ℝ) +
      4 * h * (2 : ℝ) * √((2 / (1000000 : ℝ)) * Real.log (2 / δ)))) := by
    rw [show γ * (h / γ - (1 / γ) * √(h ^ 2 * (4 : ℝ) / (1000000 : ℝ) +
        4 * h * (2 : ℝ) * √((2 / (1000000 : ℝ)) * Real.log (2 / δ)))) =
        h - √(h ^ 2 * (4 : ℝ) / (1000000 : ℝ) +
          4 * h * (2 : ℝ) * √((2 / (1000000 : ℝ)) * Real.log (2 / δ))) by dsimp [γ]; ring]
    dsimp [h] at hsqrt_rad ⊢; linarith
  exact ⟨4, 2, 300, 1000000, hK, hs, hsK, γ, β, q, c, h, δ, by norm_num, by norm_num,
    a, hn, hT, by norm_num, by norm_num, by norm_num, by norm_num, by dsimp [h]; norm_num,
    hh_rep, by norm_num, by norm_num, hpos_lb,
    thm_tfpproj hK hs hsK hn hT (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by dsimp [h]; norm_num) hh_rep (by norm_num) (by norm_num) a⟩

end Papers.arxiv_2005_09610
