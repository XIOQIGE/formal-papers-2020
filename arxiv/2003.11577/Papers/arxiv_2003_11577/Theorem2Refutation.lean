module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ljuben Mutafchiev, "Large Parts of Random
   Plane Partitions: a Poisson Limit Theorem", arXiv:2003.11577,
   https://arxiv.org/abs/2003.11577. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_11577.Defs

import PaperLib.Combinatorics.PlanePartition.MacMahonSaddle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2003_11577.Combinatorics

/-!
# Refutation of Theorem 2 for `arxiv-2003.11577`

Proves under standard Lean axioms only that at Mutafchiev's threshold `mutafchievThreshold c n`
from Theorem 2 (`arXiv:2003.11577v1`), the large conjugate-trace part count $X_{m,n}$ degenerates
in probability to $0$:
$\mathbb{P}(X_{m,n} > 0) \to 0$, $\mathbb{P}(X_{m,n} = 0) \to 1$, and
$\mathbb{P}(X_{m,n} = k) \to 0$ for every $k > 0$.

Consequently, for every $c \in \mathbb{R}$, Theorem 2's claim that $X_{m,n}$ converges in
distribution to $\mathrm{Poisson}(\frac{2}{3} e^{-c})$ is refuted (both in terms of
`poissonPMFReal` and `ProbabilityTheory.poissonMeasure`), together with a non-vacuity witness
showing that all standing and local hypotheses of Theorem 2 are jointly inhabited on $\Omega(n)$.
-/

namespace Papers.arxiv_2003_11577

public section

open Filter
open scoped BigOperators Topology

/-! ### Elementary zeta(3) positivity and algebraic bounds -/

private lemma summable_inv_nat_add_one_cube :
    Summable fun m : ℕ ↦ (((m + 1 : ℝ) ^ 3)⁻¹ : ℝ) := by
  have h := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3)).comp_injective
    Nat.succ_injective
  exact h.congr fun m ↦ by simp [one_div]

private lemma re_riemannZeta_three_pos : 0 < (riemannZeta 3).re := by
  have h1 : (1 : ℝ) < (3 : ℂ).re := by norm_num
  have htsum : (riemannZeta 3).re = ∑' m : ℕ, ((m + 1 : ℝ) ^ 3)⁻¹ := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow h1]
    have hterm : ∀ m : ℕ, 1 / ((m : ℂ) + 1) ^ (3 : ℂ) = ((((m + 1 : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) := by
      intro m
      rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast, one_div]
      push_cast; rfl
    simp_rw [hterm]
    rw [Complex.re_tsum (Complex.summable_ofReal.mpr summable_inv_nat_add_one_cube)]
    simp only [Complex.ofReal_re]
  rw [htsum]
  have h0 : (0 : ℝ) < (((0 : ℕ) + 1 : ℝ) ^ 3)⁻¹ := by norm_num
  exact h0.trans_le (summable_inv_nat_add_one_cube.le_tsum 0 fun _ _ ↦ by positivity)

private lemma mul_sum_succ_mul_pow (r : ℝ) (N : ℕ) :
    (1 - r) * ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * r ^ k =
      (∑ k ∈ Finset.range N, r ^ k) - (N : ℝ) * r ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ]
    push_cast
    ring

private lemma sum_succ_mul_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * r ^ k ≤ 1 / (1 - r) ^ 2 := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rw [le_div_iff₀ (sq_pos_of_pos h1r), mul_comm]
  have h1 : (1 - r) ^ 2 * ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * r ^ k =
      (1 - r) * (∑ k ∈ Finset.range N, r ^ k) - (1 - r) * (N : ℝ) * r ^ N := by
    calc (1 - r) ^ 2 * ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * r ^ k
        = (1 - r) * ((1 - r) * ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * r ^ k) := by ring
      _ = (1 - r) * ((∑ k ∈ Finset.range N, r ^ k) - (N : ℝ) * r ^ N) := by
          rw [mul_sum_succ_mul_pow]
      _ = (1 - r) * (∑ k ∈ Finset.range N, r ^ k) - (1 - r) * (N : ℝ) * r ^ N := by ring
  have hgeom : (1 - r) * ∑ k ∈ Finset.range N, r ^ k = 1 - r ^ N := by
    have h := geom_sum_mul r N
    linarith
  rw [h1, hgeom]
  have hnn1 : 0 ≤ r ^ N := pow_nonneg hr0 N
  have hnn2 : 0 ≤ (1 - r) * (N : ℝ) * r ^ N := by positivity
  linarith

private lemma sum_Ioc_sub_mul_exp_neg_le {u : ℝ} (hu : 0 < u) (M n : ℕ) :
    ∑ j ∈ Finset.Ioc M n, ((j - M : ℕ) : ℝ) * Real.exp (-(j : ℝ) * u) ≤
      Real.exp (-((M + 1 : ℕ) : ℝ) * u) / (1 - Real.exp (-u)) ^ 2 := by
  set r := Real.exp (-u)
  have hr0 : 0 ≤ r := (Real.exp_pos (-u)).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)
  have hbij : ∑ j ∈ Finset.Ioc M n, ((j - M : ℕ) : ℝ) * Real.exp (-(j : ℝ) * u) =
      Real.exp (-((M + 1 : ℕ) : ℝ) * u) *
        ∑ k ∈ Finset.range (n - M), ((k + 1 : ℕ) : ℝ) * r ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ ↦ j - M - 1) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Ioc, Finset.mem_range] at hj ⊢
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_Ioc] at hj₁ hj₂
      omega
    · intro k hk
      simp only [Finset.mem_range] at hk
      refine ⟨M + k + 1, ?_, by omega⟩
      simp only [Finset.mem_Ioc]
      omega
    · intro j hj
      simp only [Finset.mem_Ioc] at hj
      have hj_eq : j - M - 1 + 1 = j - M := by omega
      have hsum_cast : ((M + 1 : ℕ) : ℝ) + ((j - M - 1 : ℕ) : ℝ) = (j : ℝ) := by
        exact_mod_cast (by omega : M + 1 + (j - M - 1) = j)
      rw [hj_eq]; dsimp only [r]; rw [← Real.exp_nat_mul]
      have hexp : -(j : ℝ) * u = -((M + 1 : ℕ) : ℝ) * u + ((j - M - 1 : ℕ) : ℝ) * -u := by
        rw [← hsum_cast]; ring
      rw [hexp, Real.exp_add]; ring
  rw [hbij]
  calc Real.exp (-((M + 1 : ℕ) : ℝ) * u) *
        ∑ k ∈ Finset.range (n - M), ((k + 1 : ℕ) : ℝ) * r ^ k
      ≤ Real.exp (-((M + 1 : ℕ) : ℝ) * u) * (1 / (1 - r) ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_succ_mul_pow_le hr0 hr1 (n - M)) (Real.exp_pos _).le
    _ = Real.exp (-((M + 1 : ℕ) : ℝ) * u) / (1 - Real.exp (-u)) ^ 2 := by ring

private lemma div_one_sub_exp_neg_le {u : ℝ} (hu : 0 < u) :
    u / (1 - Real.exp (-u)) ≤ 1 + u := by
  have h1e : 0 < 1 - Real.exp (-u) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))
  rw [div_le_iff₀ h1e]
  have hle : (1 + u) * Real.exp (-u) ≤ 1 := by
    calc (1 + u) * Real.exp (-u)
        ≤ Real.exp u * Real.exp (-u) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp u]) (Real.exp_pos (-u)).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linarith

/-! ### Asymptotics and validity of Mutafchiev's threshold -/

/-- Mutafchiev's threshold `mutafchievThreshold c n` tends to $+\infty$ as $n \to \infty$
for every real parameter $c$. -/
theorem tendsto_mutafchievThreshold_atTop (c : ℝ) :
    Tendsto (mutafchievThreshold c) atTop atTop := by
  have ha : 0 < 2 * (riemannZeta 3).re := by positivity [re_riemannZeta_three_pos]
  have hdiv : Tendsto (fun n : ℕ ↦ (n : ℝ) / (2 * (riemannZeta 3).re)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const ha
  have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) / (2 * (riemannZeta 3).re)) ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hdiv
  have h2a : Tendsto
      (fun n : ℕ ↦ Real.log (((n : ℝ) / (2 * (riemannZeta 3).re)) ^ (2 / 3 : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hdiv)
  have h2b : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun n : ℕ ↦
      Real.log (((n : ℝ) / (2 * (riemannZeta 3).re)) ^ (2 / 3 : ℝ)) +
        Real.log (Real.log (n : ℝ)) + c) atTop atTop :=
    (h2a.atTop_add_atTop h2b).atTop_add tendsto_const_nhds
  exact (h1.atTop_mul_atTop₀ h2).congr fun n ↦ (mutafchievThreshold_def c n).symm

private lemma tendsto_mutafchievThreshold_div_nat_zero (c : ℝ) :
    Tendsto (fun n : ℕ ↦ mutafchievThreshold c n / (n : ℝ)) atTop (𝓝 0) := by
  set a := 2 * (riemannZeta 3).re
  have ha : 0 < a := by positivity [re_riemannZeta_three_pos]
  set C := (1 / a) ^ (1 / 3 : ℝ)
  set K := |c| + (2 / 3 : ℝ) * |Real.log a|
  have hupper : Tendsto (fun n : ℕ ↦
      C * (5 / (n : ℝ) ^ (1 / 3 : ℝ) + K / (n : ℝ) ^ (2 / 3 : ℝ))) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun n : ℕ ↦ 5 / (n : ℝ) ^ (1 / 3 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop)
    have ht2 : Tendsto (fun n : ℕ ↦ K / (n : ℝ) ^ (2 / 3 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.mul (ht1.add ht2)
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [(tendsto_mutafchievThreshold_atTop c).eventually_ge_atTop 0] with n hn
    exact div_nonneg hn (Nat.cast_nonneg n)
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hpow_ne : (n : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    have hpow2_ne : (n : ℝ) ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    have hlog_le : Real.log (n : ℝ) ≤ 3 * (n : ℝ) ^ (1 / 3 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 3 : ℝ))
      rw [Real.log_rpow hn_pos] at h1; linarith
    have hloglog_le : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hlog_pos]
    have hfac1 : ((n : ℝ) / a) ^ (1 / 3 : ℝ) / (n : ℝ) = C / (n : ℝ) ^ (2 / 3 : ℝ) := by
      rw [Real.div_rpow hn_pos.le ha.le, div_div, show C = 1 / a ^ (1 / 3 : ℝ) by
        simp only [C, Real.div_rpow zero_le_one ha.le, Real.one_rpow]]
      have hnp : (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have ha_ne : a ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
      field_simp [ha_ne, hpow_ne, hpow2_ne, hn_pos.ne']; linarith
    have hbr_le :
        Real.log (((n : ℝ) / a) ^ (2 / 3 : ℝ)) + Real.log (Real.log (n : ℝ)) + c ≤
          5 * (n : ℝ) ^ (1 / 3 : ℝ) + K := by
      rw [Real.log_rpow (div_pos hn_pos ha), Real.log_div hn_pos.ne' ha.ne']
      dsimp only [K]
      linarith [le_abs_self c, neg_le_abs (Real.log a)]
    have hrhs_eq :
        (C / (n : ℝ) ^ (2 / 3 : ℝ)) * (5 * (n : ℝ) ^ (1 / 3 : ℝ) + K) =
          C * (5 / (n : ℝ) ^ (1 / 3 : ℝ) + K / (n : ℝ) ^ (2 / 3 : ℝ)) := by
      have hnp : (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      rw [hnp]; field_simp [hpow_ne]
    rw [mutafchievThreshold_def, mul_div_right_comm, hfac1, ← hrhs_eq]
    exact mul_le_mul_of_nonneg_left hbr_le (by positivity)

/-- Standing and local threshold validity: for every $c \in \mathbb{R}$, eventually
$0 \le m(n) < n$. -/
theorem eventually_mutafchievThreshold_nonneg_and_lt (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ mutafchievThreshold c n ∧ mutafchievThreshold c n < (n : ℝ) := by
  have h0 := (tendsto_mutafchievThreshold_atTop c).eventually_ge_atTop 0
  have h1 := (tendsto_mutafchievThreshold_div_nat_zero c).eventually (Iio_mem_nhds one_pos)
  filter_upwards [h0, h1, eventually_ge_atTop 1] with n hnn hlt hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  exact ⟨hnn, (div_lt_one hn_pos).mp hlt⟩

/-! ### Degeneration of $X_{m,n}$ at Mutafchiev's threshold -/

/-- At Mutafchiev's threshold $m = m(n)$, $\mathbb{P}(X_{m,n} > 0) \to 0$ as $n \to \infty$
for every real parameter $c$. -/
theorem tendsto_planeProb_largeConjugateTraceParts_pos_zero (c : ℝ) :
    Tendsto (fun n : ℕ ↦
      planeProb n (fun π ↦ 0 < largeConjugateTraceParts (mutafchievThreshold c n) π))
      atTop (𝓝 0) := by
  set a := 2 * (riemannZeta 3).re
  have ha : 0 < a := by positivity [re_riemannZeta_three_pos]
  let d : ℕ → ℝ := fun n ↦ (a / (n : ℝ)) ^ (1 / 3 : ℝ)
  have hd_zero : Tendsto d atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦ a / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hcont : Continuous (fun x : ℝ ↦ x ^ (1 / 3 : ℝ)) :=
      Real.continuous_rpow_const (by norm_num)
    simpa [d, Function.comp_def, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] using
      (hcont.tendsto 0).comp hdiv
  have hd : Tendsto d atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within d hd_zero ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    exact Real.rpow_pos_of_pos (div_pos ha hn_pos) _
  have hd_cube : ∀ n ≥ 1, (d n) ^ 3 = a / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    dsimp only [d]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg ha.le hn_pos.le)]
    norm_num
  have hquad : Tendsto
      (fun n ↦ (2 * (riemannZeta 3).re / (d n) ^ 3 - (n : ℝ)) ^ 2 * (d n) ^ 4)
      atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hdiv : a / (d n) ^ 3 = (n : ℝ) := by
      rw [hd_cube n hn]
      field_simp [ha.ne', hn_pos.ne']
    change (0 : ℝ) = (a / (d n) ^ 3 - (n : ℝ)) ^ 2 * (d n) ^ 4
    rw [hdiv, sub_self, zero_pow two_ne_zero, zero_mul]
  obtain ⟨C, hC, hC_ev⟩ := PlanePartition.eventually_natCard_volume_sub_div_le hd hquad
  have hbound_zero : Tendsto
      (fun n : ℕ ↦ C * (1 + d n) ^ 2 * (Real.exp (-c) / Real.log (n : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ C * (1 + d n) ^ 2) atTop (𝓝 (C * (1 + 0) ^ 2)) :=
      tendsto_const_nhds.mul (((tendsto_const_nhds.add hd_zero).pow 2))
    have h2 : Tendsto (fun n : ℕ ↦ Real.exp (-c) / Real.log (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using h1.mul h2
  refine squeeze_zero' ?_ ?_ hbound_zero
  · exact Eventually.of_forall fun n ↦ by
      rw [planeProb_def]
      positivity
  · filter_upwards [hC_ev, (tendsto_mutafchievThreshold_atTop c).eventually_ge_atTop 0,
      eventually_ge_atTop 3] with n hCn hm hn3
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hdn_pos : 0 < d n := Real.rpow_pos_of_pos (div_pos ha hn_pos) _
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    set m := mutafchievThreshold c n
    set M := ⌊m⌋₊
    have h1 : planeProb n (fun π ↦ 0 < largeConjugateTraceParts m π) ≤
        C * ∑ j ∈ Finset.Ioc M n, ((j - M : ℕ) : ℝ) * Real.exp (-(j : ℝ) * d n) := by
      calc planeProb n (fun π ↦ 0 < largeConjugateTraceParts m π)
          ≤ (∑ j ∈ Finset.Ioc M n,
              ((j - M : ℕ) : ℝ) * (planePartitionCount (n - j) : ℝ)) /
              (planePartitionCount n : ℝ) :=
            planeProb_largeConjugateTraceParts_pos_le hm
        _ = ∑ j ∈ Finset.Ioc M n,
              ((j - M : ℕ) : ℝ) *
                ((planePartitionCount (n - j) : ℝ) / (planePartitionCount n : ℝ)) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [mul_div_assoc]
        _ ≤ ∑ j ∈ Finset.Ioc M n, ((j - M : ℕ) : ℝ) * (C * Real.exp (-(j : ℝ) * d n)) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjn : j ≤ n := (Finset.mem_Ioc.mp hj).2
            have hratio : (planePartitionCount (n - j) : ℝ) / (planePartitionCount n : ℝ) ≤
                C * Real.exp (-(j : ℝ) * d n) := by
              rw [planePartitionCount_def, planePartitionCount_def]
              exact hCn j hjn
            exact mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _)
        _ = C * ∑ j ∈ Finset.Ioc M n, ((j - M : ℕ) : ℝ) * Real.exp (-(j : ℝ) * d n) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : ∑ j ∈ Finset.Ioc M n, ((j - M : ℕ) : ℝ) * Real.exp (-(j : ℝ) * d n) ≤
        Real.exp (-m * d n) / (1 - Real.exp (-d n)) ^ 2 := by
      have hm_lt : m < ((M + 1 : ℕ) : ℝ) := by
        simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one m
      have hexp_le : Real.exp (-((M + 1 : ℕ) : ℝ) * d n) ≤ Real.exp (-m * d n) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact (sum_Ioc_sub_mul_exp_neg_le hdn_pos M n).trans
        (div_le_div_of_nonneg_right hexp_le (sq_nonneg _))
    have hprod_one : ((n : ℝ) / a) ^ (1 / 3 : ℝ) * d n = 1 := by
      dsimp only [d]
      rw [← Real.mul_rpow (div_nonneg hn_pos.le ha.le) (div_nonneg ha.le hn_pos.le),
        div_mul_div_cancel₀ ha.ne', div_self hn_pos.ne', Real.one_rpow]
    have hmd : m * d n =
        Real.log (((n : ℝ) / a) ^ (2 / 3 : ℝ)) + Real.log (Real.log (n : ℝ)) + c := by
      dsimp only [m]
      rw [mutafchievThreshold_def, mul_comm (((n : ℝ) / a) ^ (1 / 3 : ℝ)), mul_assoc,
        hprod_one, mul_one]
    have hexp_md : Real.exp (-m * d n) = (d n) ^ 2 * (Real.exp (-c) / Real.log (n : ℝ)) := by
      have harg : -m * d n =
          -Real.log (((n : ℝ) / a) ^ (2 / 3 : ℝ)) + (-Real.log (Real.log (n : ℝ))) + (-c) := by
        linarith [hmd]
      have hpow_pos : 0 < ((n : ℝ) / a) ^ (2 / 3 : ℝ) :=
        Real.rpow_pos_of_pos (div_pos hn_pos ha) _
      have hinv_eq : (((n : ℝ) / a) ^ (2 / 3 : ℝ))⁻¹ = (d n) ^ 2 := by
        dsimp only [d]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg ha.le hn_pos.le),
          show (1 / 3 : ℝ) * (2 : ℕ) = (2 / 3 : ℝ) by norm_num,
          ← Real.inv_rpow (div_nonneg hn_pos.le ha.le), inv_div]
      rw [harg, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
        Real.exp_log hpow_pos, Real.exp_log hlog_pos, hinv_eq]
      ring
    have hratio_sq : (d n) ^ 2 / (1 - Real.exp (-d n)) ^ 2 ≤ (1 + d n) ^ 2 := by
      rw [← div_pow]
      have h1e : 0 < 1 - Real.exp (-d n) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hdn_pos))
      exact pow_le_pow_left₀ (div_nonneg hdn_pos.le h1e.le) (div_one_sub_exp_neg_le hdn_pos) 2
    calc planeProb n (fun π ↦ 0 < largeConjugateTraceParts m π)
        ≤ C * (Real.exp (-m * d n) / (1 - Real.exp (-d n)) ^ 2) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hC.le)
      _ = C * ((d n) ^ 2 / (1 - Real.exp (-d n)) ^ 2) * (Real.exp (-c) / Real.log (n : ℝ)) := by
          rw [hexp_md]; ring
      _ ≤ C * (1 + d n) ^ 2 * (Real.exp (-c) / Real.log (n : ℝ)) := by
          gcongr

/-- At Mutafchiev's threshold $m = m(n)$, $\mathbb{P}(X_{m,n} = 0) \to 1$ as $n \to \infty$
for every real parameter $c$. -/
theorem tendsto_planeProb_largeConjugateTraceParts_eq_zero (c : ℝ) :
    Tendsto (fun n : ℕ ↦
      planeProb n (fun π ↦ largeConjugateTraceParts (mutafchievThreshold c n) π = 0))
      atTop (𝓝 1) := by
  have hsub : Tendsto (fun n : ℕ ↦
      1 - planeProb n (fun π ↦ 0 < largeConjugateTraceParts (mutafchievThreshold c n) π))
      atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_planeProb_largeConjugateTraceParts_pos_zero c)
  rw [sub_zero] at hsub
  refine hsub.congr fun n ↦ ?_
  linarith [planeProb_largeConjugateTraceParts_eq_zero_add_pos (planePartitionCount_pos n)
    (mutafchievThreshold c n)]

/-- At Mutafchiev's threshold $m = m(n)$, $\mathbb{P}(X_{m,n} = k) \to 0$ as $n \to \infty$
for every real parameter $c$ and every positive integer $k > 0$. -/
theorem tendsto_planeProb_largeConjugateTraceParts_eq_of_pos (c : ℝ) {k : ℕ} (hk : 0 < k) :
    Tendsto (fun n : ℕ ↦
      planeProb n (fun π ↦ largeConjugateTraceParts (mutafchievThreshold c n) π = k))
      atTop (𝓝 0) := by
  refine squeeze_zero (fun n ↦ by rw [planeProb_def]; positivity) (fun n ↦ ?_)
    (tendsto_planeProb_largeConjugateTraceParts_pos_zero c)
  rw [planeProb_def, planeProb_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hinj : Function.Injective
      (fun x : {π : PlanePartitionOf n //
          largeConjugateTraceParts (mutafchievThreshold c n) π.1 = k} ↦
        (⟨x.1, x.2.symm ▸ hk⟩ :
          {π : PlanePartitionOf n //
            0 < largeConjugateTraceParts (mutafchievThreshold c n) π.1})) := by
    rintro ⟨π₁, _⟩ ⟨π₂, _⟩ h
    simp only [Subtype.mk.injEq] at h
    exact Subtype.ext h
  exact Nat.cast_le.mpr (Nat.card_le_card_of_injective _ hinj)

/-! ### Refutations of Theorem 2 and non-vacuity witness -/

/-- **Refutation of Theorem 2**: for every $c \in \mathbb{R}$, the claimed Poisson limit law
$\mathbb{P}(X_{m,n} = k) \to e^{-\lambda}\lambda^k / k!$ with $\lambda = \frac{2}{3} e^{-c}$
fails at $k = 0$, because $\mathbb{P}(X_{m,n} = 0) \to 1 > e^{-\lambda}$. -/
theorem refute_theorem2 (c : ℝ) :
    ¬ ∀ k : ℕ,
      Tendsto (fun n : ℕ ↦
        planeProb n (fun π ↦ largeConjugateTraceParts (mutafchievThreshold c n) π = k))
        atTop (𝓝 (poissonPMFReal ((2 / 3 : ℝ) * Real.exp (-c)) k)) := by
  intro h
  have heq : (1 : ℝ) = poissonPMFReal ((2 / 3 : ℝ) * Real.exp (-c)) 0 :=
    tendsto_nhds_unique (tendsto_planeProb_largeConjugateTraceParts_eq_zero c) (h 0)
  rw [poissonPMFReal_def] at heq
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one] at heq
  have hlt : Real.exp (-((2 / 3 : ℝ) * Real.exp (-c))) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  linarith

/-- **Refutation of Theorem 2 (via Mathlib's `ProbabilityTheory.poissonMeasure`)**: for every
$c \in \mathbb{R}$, the point masses of $X_{m,n}$ at Mutafchiev's threshold do not converge to
those of `ProbabilityTheory.poissonMeasure` with rate $\frac{2}{3} e^{-c}$. -/
theorem refute_theorem2_poissonMeasure (c : ℝ) :
    ¬ ∀ k : ℕ,
      Tendsto (fun n : ℕ ↦
        planeProb n (fun π ↦ largeConjugateTraceParts (mutafchievThreshold c n) π = k))
        atTop
        (𝓝 ((ProbabilityTheory.poissonMeasure
          ⟨(2 / 3 : ℝ) * Real.exp (-c), by positivity⟩) {k}).toReal) := by
  intro h
  refine refute_theorem2 c fun k ↦ ?_
  have hk := h k
  have hpm := ProbabilityTheory.poissonMeasure_real_singleton
    ⟨(2 / 3 : ℝ) * Real.exp (-c), by positivity⟩ k
  rw [MeasureTheory.measureReal_def] at hpm
  rw [poissonPMFReal_def]
  convert hk using 2
  exact hpm.symm

/-- Unconditional non-vacuity witness: all standing and local hypotheses of Theorem 2 are jointly
inhabited on genuine plane partitions for every $c \in \mathbb{R}$. -/
theorem theorem2_standing_hypotheses_nonvacuity (c : ℝ) :
    (∀ n : ℕ, 0 < planePartitionCount n) ∧
    (∃ N : ℕ, ∀ n ≥ N, 0 ≤ mutafchievThreshold c n ∧ mutafchievThreshold c n < (n : ℝ)) ∧
    examplePlanePartition.volume = 20 ∧
    0 < largeConjugateTraceParts 0 examplePlanePartition ∧
    largeConjugateTraceParts 3 examplePlanePartition = 2 := by
  refine ⟨planePartitionCount_pos,
    Filter.eventually_atTop.mp (eventually_mutafchievThreshold_nonneg_and_lt c),
    volume_examplePlanePartition, ?_,
    largeConjugateTraceParts_examplePlanePartition.2.2.2⟩
  rw [largeConjugateTraceParts_examplePlanePartition.1]
  decide

end

end Papers.arxiv_2003_11577
