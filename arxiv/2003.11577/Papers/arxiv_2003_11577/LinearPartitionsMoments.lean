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

import PaperLib.Combinatorics.Partition.EulerSaddle
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Hardy–Ramanujan Ratio and Multiplicity Estimates for Linear Partitions

This module develops the asymptotic estimates underlying Fristedt's Poisson limit theorem for
uniformly random linear integer partitions of $n$, under standard Lean axioms only.

Specifically, it establishes:
- uniform Hardy–Ramanujan ratio estimates for $p(n - s) / p(n)$ on $s \le n^{2/3}$ and global
  upper bounds for all $s \le n$;
- convergence of the truncated geometric sum $\sum_{a = \lfloor m(n) \rfloor + 1}^n e^{-\alpha_n a}$
  to $e^{-c}$; and
- asymptotic negligibility of repeated parts exceeding the Fristedt threshold.
-/

namespace Papers.arxiv_2003_11577

public section

open Filter Topology
open scoped BigOperators Nat

/-! ### Shared definitions and basic helpers -/

/-- Decay rate $\alpha_n = \pi / \sqrt{6n}$ in the Hardy–Ramanujan partition ratio. -/
noncomputable def alpha (n : ℕ) : ℝ :=
  Real.pi / Real.sqrt (6 * (n : ℝ))

/-- Definitional expansion of `alpha`. -/
theorem alpha_def (n : ℕ) : alpha n = Real.pi / Real.sqrt (6 * (n : ℝ)) := by rfl

/-- Cutoff $n^{2/3}$ separating the uniform Hardy–Ramanujan regime from the tail. -/
noncomputable def cutoff (n : ℕ) : ℝ :=
  (n : ℝ) ^ (2 / 3 : ℝ)

/-- Definitional expansion of `cutoff`. -/
theorem cutoff_def (n : ℕ) : cutoff n = (n : ℝ) ^ (2 / 3 : ℝ) := by rfl

/-- Integer floor $\lfloor m(n) \rfloor$ of Fristedt's scaling threshold. -/
noncomputable def thresholdFloor (c : ℝ) (n : ℕ) : ℕ :=
  ⌊fristedtThreshold c n⌋₊

/-- Definitional expansion of `thresholdFloor`. -/
theorem thresholdFloor_def (c : ℝ) (n : ℕ) :
    thresholdFloor c n = ⌊fristedtThreshold c n⌋₊ := by rfl

/-- Truncated geometric sum $\sum_{a = \lfloor m(n) \rfloor + 1}^n e^{-\alpha_n a}$. -/
noncomputable def geomSum (c : ℝ) (n : ℕ) : ℝ :=
  ∑ a ∈ Finset.Ioc (thresholdFloor c n) n, Real.exp (-(a : ℝ) * alpha n)

/-- Definitional expansion of `geomSum`. -/
theorem geomSum_def (c : ℝ) (n : ℕ) :
    geomSum c n = ∑ a ∈ Finset.Ioc (thresholdFloor c n) n, Real.exp (-(a : ℝ) * alpha n) := by rfl

/-- Number of distinct parts strictly exceeding `M` in a linear integer partition `p`. -/
noncomputable def distinctLargeParts {n : ℕ} (M : ℕ) (p : n.Partition) : ℕ :=
  (p.parts.toFinset.filter fun a ↦ M < a).card

/-- Definitional expansion of `distinctLargeParts`. -/
theorem distinctLargeParts_def {n : ℕ} (M : ℕ) (p : n.Partition) :
    distinctLargeParts M p = (p.parts.toFinset.filter fun a ↦ M < a).card := by rfl

/-- Rewrites `linearProb` using any `DecidablePred` instance for the event `P`. -/
theorem linearProb_eq_div_card {n : ℕ} (P : n.Partition → Prop) [DecidablePred P] :
    linearProb n P = ((Finset.univ.filter P).card : ℝ) / (Fintype.card n.Partition : ℝ) := by
  rw [linearProb_def]
  congr 1
  congr 1
  congr 1
  ext p
  simp

/-- Monotonicity of `Multiset.sum` with respect to multiset inclusion on `ℕ`. -/
theorem multiset_sum_le_of_le {s t : Multiset ℕ} (h : s ≤ t) : s.sum ≤ t.sum := by
  have hadd := congrArg Multiset.sum (Multiset.sub_add_cancel h)
  rw [Multiset.sum_add] at hadd
  omega

/-! ### Hardy–Ramanujan ratio estimates -/

/-- Positivity of `alpha n` for `1 ≤ n`. -/
theorem alpha_pos {n : ℕ} (hn : 1 ≤ n) : 0 < alpha n := by
  rw [alpha_def]
  have h6n : (0 : ℝ) < 6 * (n : ℝ) := by positivity
  exact div_pos Real.pi_pos (Real.sqrt_pos.mpr h6n)

private lemma tendsto_alpha_inv :
    Tendsto (fun n : ℕ ↦ (alpha n)⁻¹) atTop atTop := by
  have h1 : Tendsto (fun n : ℕ ↦ Real.sqrt (6 * (n : ℝ)) / Real.pi) atTop atTop := by
    have h6 : Tendsto (fun n : ℕ ↦ 6 * (n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
    have hsq : Tendsto (fun n : ℕ ↦ Real.sqrt (6 * (n : ℝ))) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp h6
        |>.congr (fun n ↦ (Real.sqrt_eq_rpow _).symm)
    exact Tendsto.atTop_div_const Real.pi_pos hsq
  refine h1.congr fun n ↦ ?_
  simp [alpha_def]

private lemma tendsto_alpha : Tendsto alpha atTop (𝓝 0) := by
  have h := tendsto_inv_atTop_zero.comp tendsto_alpha_inv
  exact h.congr fun n ↦ inv_inv (alpha n)

/-- Hardy–Ramanujan upper bound on $p(n - s) / p(n)$ for $s \le n / 2$. -/
theorem card_partition_div_le_half :
    ∀ᶠ n : ℕ in atTop, ∀ s ≤ n / 2,
      (Fintype.card (n - s).Partition : ℝ) / (Fintype.card n.Partition : ℝ) ≤
        8 * Real.exp (-(s : ℝ) * alpha n) := by
  filter_upwards [Nat.Partition.card_partition_div_le_two_mul_exp] with n hn s hs
  have h1 := hn s (le_trans hs (Nat.div_le_self n 2))
  rw [alpha_def]
  linarith [Real.exp_pos (-(s : ℝ) * (Real.pi / Real.sqrt (6 * (n : ℝ))))]

/-- Global Hardy–Ramanujan upper bound on $p(n - s) / p(n)$ valid for all $s \le n$. -/
theorem card_partition_div_le_all :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ s ≤ n,
      (Fintype.card (n - s).Partition : ℝ) / (Fintype.card n.Partition : ℝ) ≤
        C * (n : ℝ) * Real.exp (-(s : ℝ) * alpha n) := by
  obtain ⟨C, hC, h_ev⟩ := Nat.Partition.exists_card_partition_div_le_exp
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop 1, h_ev] with n hn h_all s hs
  have h1 := h_all s hs
  rw [alpha_def]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hle : C * Real.exp (-(s : ℝ) * (Real.pi / Real.sqrt (6 * (n : ℝ)))) ≤
      C * (n : ℝ) * Real.exp (-(s : ℝ) * (Real.pi / Real.sqrt (6 * (n : ℝ)))) :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC.le hn1) (Real.exp_pos _).le
  exact h1.trans hle

/-- Convergence of $n^{2/3} / n \to 0$. -/
theorem tendsto_cutoff_div_self :
    Tendsto (fun n : ℕ ↦ cutoff n / (n : ℝ)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
    tendsto_natCast_atTop_atTop
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnR : (0 : ℝ) < (n : ℝ) := by positivity
  simp only [Function.comp_apply, cutoff_def]
  rw [show (n : ℝ) ^ (2 / 3 : ℝ) / (n : ℝ) = (n : ℝ) ^ (2 / 3 : ℝ) / (n : ℝ) ^ (1 : ℝ) by
      rw [Real.rpow_one],
    ← Real.rpow_sub hnR]
  norm_num

/-- Exponential decay of $n^d e^{-n^{2/3} \alpha_n} \to 0$ for every $d \in \mathbb{N}$. -/
theorem tendsto_pow_mul_exp_neg_cutoff_alpha (d : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ d * Real.exp (-cutoff n * alpha n)) atTop (𝓝 0) := by
  set c₀ : ℝ := Real.pi / Real.sqrt 6
  have hc₀ : 0 < c₀ := by positivity
  have hx : Tendsto (fun n : ℕ ↦ c₀ * (n : ℝ) ^ (1 / 6 : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hc₀
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp tendsto_natCast_atTop_atTop)
  have h0 : Tendsto (fun n : ℕ ↦
      c₀⁻¹ ^ (6 * d) * ((c₀ * (n : ℝ) ^ (1 / 6 : ℝ)) ^ (6 * d) *
        Real.exp (-(c₀ * (n : ℝ) ^ (1 / 6 : ℝ))))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (6 * d)).comp hx).const_mul
      (c₀⁻¹ ^ (6 * d))
  refine h0.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnR : (0 : ℝ) < (n : ℝ) := by positivity
  simp only [cutoff_def, alpha_def]
  have hpow : c₀⁻¹ ^ (6 * d) * (c₀ * (n : ℝ) ^ (1 / 6 : ℝ)) ^ (6 * d) = (n : ℝ) ^ d := by
    rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc₀.ne', one_pow, one_mul,
      ← Real.rpow_natCast, ← Real.rpow_mul hnR.le]
    push_cast
    have h6 : (1 / 6 : ℝ) * (6 * (d : ℝ)) = (d : ℝ) := by ring
    rw [h6, Real.rpow_natCast]
  have hexp : -(c₀ * (n : ℝ) ^ (1 / 6 : ℝ)) =
      -(n : ℝ) ^ (2 / 3 : ℝ) * (Real.pi / Real.sqrt (6 * (n : ℝ))) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6), Real.sqrt_eq_rpow (n : ℝ)]
    have hsub : (n : ℝ) ^ (1 / 6 : ℝ) = (n : ℝ) ^ (2 / 3 : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_sub hnR]; norm_num
    rw [hsub]
    simp only [c₀]
    ring
  rw [← mul_assoc, hpow, hexp]

/-- Uniform ratio estimate $p(n - s) / p(n) = (1 + o(1)) e^{-\alpha_n s}$ on $s \le n^{2/3}$. -/
theorem card_partition_div_uniform_cutoff {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, (s : ℝ) ≤ cutoff n →
      (1 - ε) * Real.exp (-(s : ℝ) * alpha n) ≤
        (Fintype.card (n - s).Partition : ℝ) / (Fintype.card n.Partition : ℝ) ∧
      (Fintype.card (n - s).Partition : ℝ) / (Fintype.card n.Partition : ℝ) ≤
        (1 + ε) * Real.exp (-(s : ℝ) * alpha n) := by
  filter_upwards [Nat.Partition.card_partition_div_uniform_cutoff hε] with n hn s hs
  rw [cutoff_def] at hs
  rw [alpha_def]
  exact hn s hs

/-! ### Threshold and geometric sum asymptotics -/

/-- Fristedt's threshold `fristedtThreshold c n` is eventually nonnegative. -/
theorem eventually_fristedtThreshold_nonneg (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ fristedtThreshold c n := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log ((alpha n)⁻¹) + c) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_alpha_inv).atTop_add tendsto_const_nhds
  filter_upwards [eventually_ge_atTop 1, hlog.eventually (eventually_ge_atTop (0 : ℝ))]
    with n hn hlc
  rw [fristedtThreshold_def]
  have hu : Real.sqrt (6 * (n : ℝ)) / Real.pi = (alpha n)⁻¹ := by simp [alpha_def]
  rw [hu]
  exact mul_nonneg (inv_nonneg.mpr (alpha_pos hn).le) hlc

private lemma eventually_thresholdFloor_le_half (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, thresholdFloor c n ≤ n / 2 := by
  have hdiv : Tendsto (fun n : ℕ ↦ fristedtThreshold c n / (n : ℝ)) atTop (𝓝 0) := by
    have h_ub : Tendsto (fun n : ℕ ↦
        (6 / Real.pi ^ 2) * (2 / Real.sqrt ((alpha n)⁻¹) + |c| / (alpha n)⁻¹))
        atTop (𝓝 0) := by
      have hsq : Tendsto (fun n : ℕ ↦ Real.sqrt ((alpha n)⁻¹)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_alpha_inv
          |>.congr (fun n ↦ (Real.sqrt_eq_rpow _).symm)
      have h1 : Tendsto (fun n : ℕ ↦ 2 / Real.sqrt ((alpha n)⁻¹)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hsq
      have h2 : Tendsto (fun n : ℕ ↦ |c| / (alpha n)⁻¹) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_alpha_inv
      simpa using (h1.add h2).const_mul (6 / Real.pi ^ 2)
    refine squeeze_zero' ?_ ?_ h_ub
    · filter_upwards [eventually_fristedtThreshold_nonneg c] with n hn
      exact div_nonneg hn (Nat.cast_nonneg n)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      rw [fristedtThreshold_def]
      set u : ℝ := (alpha n)⁻¹
      have hu_eq : Real.sqrt (6 * (n : ℝ)) / Real.pi = u := by simp [u, alpha_def]
      have hu_pos : 0 < u := inv_pos.mpr (alpha_pos hn)
      have hu_sq : u ^ 2 / (n : ℝ) = 6 / Real.pi ^ 2 := by
        rw [← hu_eq, div_pow, Real.sq_sqrt (by positivity)]
        have hnR : (n : ℝ) ≠ 0 := by positivity
        field_simp
      have hlog : Real.log u ≤ 2 * Real.sqrt u := by
        have h1 : Real.log (Real.sqrt u) ≤ Real.sqrt u - 1 :=
          Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hu_pos)
        rw [Real.log_sqrt hu_pos.le] at h1
        linarith
      have hc_le : c ≤ |c| := le_abs_self c
      rw [hu_eq]
      calc u * (Real.log u + c) / (n : ℝ)
          ≤ u * (2 * Real.sqrt u + |c|) / (n : ℝ) := by gcongr
        _ = (u ^ 2 / (n : ℝ)) * (2 / Real.sqrt u + |c| / u) := by
            have hsq_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
            have hsq2 : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu_pos.le
            field_simp
            nlinarith
        _ = (6 / Real.pi ^ 2) * (2 / Real.sqrt u + |c| / u) := by rw [hu_sq]
  filter_upwards [eventually_ge_atTop 4, eventually_fristedtThreshold_nonneg c,
    hdiv.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with n hn h0 hlt
  have hlt' : fristedtThreshold c n < (n : ℝ) / 4 := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ))).mp hlt
    linarith
  have hfl : (thresholdFloor c n : ℝ) ≤ fristedtThreshold c n := by
    rw [thresholdFloor_def]
    exact Nat.floor_le h0
  have h4 : (thresholdFloor c n : ℝ) < (n : ℝ) / 4 := lt_of_le_of_lt hfl hlt'
  have h4nat : 4 * thresholdFloor c n < n := by
    have : ((4 * thresholdFloor c n : ℕ) : ℝ) < (n : ℝ) := by push_cast; linarith
    exact_mod_cast this
  omega

private lemma tendsto_exp_neg_thresholdFloor_div_alpha (c : ℝ) :
    Tendsto (fun n : ℕ ↦ Real.exp (-(thresholdFloor c n : ℝ) * alpha n) / alpha n)
      atTop (𝓝 (Real.exp (-c))) := by
  have hhi : Tendsto (fun n : ℕ ↦ Real.exp (-c) * Real.exp (alpha n))
      atTop (𝓝 (Real.exp (-c))) := by
    have hexp : Tendsto (fun n : ℕ ↦ Real.exp (alpha n)) atTop (𝓝 1) := by
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp tendsto_alpha
    simpa using hexp.const_mul (Real.exp (-c))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, eventually_fristedtThreshold_nonneg c] with n hn h0
    have ha : 0 < alpha n := alpha_pos hn
    have hfl : (thresholdFloor c n : ℝ) ≤ fristedtThreshold c n := by
      rw [thresholdFloor_def]
      exact Nat.floor_le h0
    have hmul : fristedtThreshold c n * alpha n = Real.log ((alpha n)⁻¹) + c := by
      rw [fristedtThreshold_def]
      have hu : Real.sqrt (6 * (n : ℝ)) / Real.pi = (alpha n)⁻¹ := by simp [alpha_def]
      rw [hu, mul_assoc, mul_comm (Real.log _ + c), ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
    have hexp_log : Real.exp (-Real.log ((alpha n)⁻¹)) = alpha n := by
      rw [Real.exp_neg, Real.exp_log (inv_pos.mpr ha), inv_inv]
    rw [le_div_iff₀ ha]
    calc Real.exp (-c) * alpha n
        = Real.exp (-c) * Real.exp (-Real.log ((alpha n)⁻¹)) := by rw [hexp_log]
      _ = Real.exp (-fristedtThreshold c n * alpha n) := by
          rw [← Real.exp_add]; congr 1; linarith
      _ ≤ Real.exp (-(thresholdFloor c n : ℝ) * alpha n) := by
          apply Real.exp_le_exp.mpr; nlinarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have ha : 0 < alpha n := alpha_pos hn
    have hfl : fristedtThreshold c n - 1 < (thresholdFloor c n : ℝ) := by
      rw [thresholdFloor_def]
      have := Nat.lt_floor_add_one (fristedtThreshold c n)
      linarith
    have hmul : fristedtThreshold c n * alpha n = Real.log ((alpha n)⁻¹) + c := by
      rw [fristedtThreshold_def]
      have hu : Real.sqrt (6 * (n : ℝ)) / Real.pi = (alpha n)⁻¹ := by simp [alpha_def]
      rw [hu, mul_assoc, mul_comm (Real.log _ + c), ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
    have hexp_log : Real.exp (-Real.log ((alpha n)⁻¹)) = alpha n := by
      rw [Real.exp_neg, Real.exp_log (inv_pos.mpr ha), inv_inv]
    rw [div_le_iff₀ ha]
    calc Real.exp (-(thresholdFloor c n : ℝ) * alpha n)
        ≤ Real.exp (-(fristedtThreshold c n - 1) * alpha n) := by
          apply Real.exp_le_exp.mpr; nlinarith
      _ = Real.exp (-fristedtThreshold c n * alpha n) * Real.exp (alpha n) := by
          rw [← Real.exp_add]; congr 1; ring
      _ = Real.exp (-c) * Real.exp (-Real.log ((alpha n)⁻¹)) * Real.exp (alpha n) := by
          congr 1; rw [← Real.exp_add]; congr 1; linarith
      _ = Real.exp (-c) * Real.exp (alpha n) * alpha n := by
          rw [hexp_log]; ring

/-- Decay of the threshold exponential weight $e^{-\lfloor m(n) \rfloor \alpha_n} \to 0$. -/
theorem tendsto_exp_neg_thresholdFloor_alpha (c : ℝ) :
    Tendsto (fun n : ℕ ↦ Real.exp (-(thresholdFloor c n : ℝ) * alpha n)) atTop (𝓝 0) := by
  have h := (tendsto_exp_neg_thresholdFloor_div_alpha c).mul tendsto_alpha
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact div_mul_cancel₀ _ (alpha_pos hn).ne'

private lemma tendsto_alpha_div_one_sub_exp :
    Tendsto (fun n : ℕ ↦ alpha n / (1 - Real.exp (-alpha n))) atTop (𝓝 1) := by
  have hhi : Tendsto (fun n : ℕ ↦ 1 + alpha n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add tendsto_alpha
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have ha : 0 < alpha n := alpha_pos hn
    have h1 : 1 - alpha n ≤ Real.exp (-alpha n) := by
      linarith [Real.add_one_le_exp (-alpha n)]
    have hpos : 0 < 1 - Real.exp (-alpha n) := by
      linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)]
    rw [one_le_div hpos]; linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have ha : 0 < alpha n := alpha_pos hn
    have hpos : 0 < 1 - Real.exp (-alpha n) := by
      linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)]
    have h1 : 1 + alpha n ≤ Real.exp (alpha n) := by linarith [Real.add_one_le_exp (alpha n)]
    have h2 : Real.exp (-alpha n) ≤ (1 + alpha n)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by linarith) h1
    rw [div_le_iff₀ hpos]
    have h3 : 1 - (1 + alpha n)⁻¹ ≤ 1 - Real.exp (-alpha n) := by linarith
    have h4 : (1 + alpha n) * (1 - (1 + alpha n)⁻¹) = alpha n := by
      have : (1 + alpha n) ≠ 0 := by linarith
      field_simp; ring
    nlinarith

/-- Convergence of the truncated geometric sum `geomSum c n` to `exp (-c)`. -/
theorem tendsto_geomSum (c : ℝ) :
    Tendsto (geomSum c) atTop (𝓝 (Real.exp (-c))) := by
  have h_tail : Tendsto (fun n : ℕ ↦
      Real.exp (-((n - thresholdFloor c n : ℕ) : ℝ) * alpha n)) atTop (𝓝 0) := by
    have hhalf : Tendsto (fun n : ℕ ↦ -((n : ℝ) / 2) * alpha n) atTop atBot := by
      have hsq : Tendsto (fun n : ℕ ↦ (Real.pi / (2 * Real.sqrt 6)) * Real.sqrt (n : ℝ))
          atTop atTop :=
        Tendsto.const_mul_atTop (by positivity)
          ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
            |>.congr (fun n ↦ (Real.sqrt_eq_rpow _).symm))
      refine (tendsto_neg_atTop_atBot.comp hsq).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp only [Function.comp_apply, alpha_def]
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
      have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg n)
      have hsqn0 : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hsq60 : Real.sqrt 6 ≠ 0 := by positivity
      field_simp
      nlinarith
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) ?_
      (Real.tendsto_exp_atBot.comp hhalf)
    filter_upwards [eventually_ge_atTop 1, eventually_thresholdFloor_le_half c] with n hn hle
    apply Real.exp_le_exp.mpr
    have ha : 0 < alpha n := alpha_pos hn
    have hns : (n : ℝ) / 2 ≤ ((n - thresholdFloor c n : ℕ) : ℝ) := by
      have hnat : n ≤ 2 * (n - thresholdFloor c n) := by omega
      have : (n : ℝ) ≤ 2 * ((n - thresholdFloor c n : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    nlinarith
  have h_prod : Tendsto (fun n : ℕ ↦
      (Real.exp (-(thresholdFloor c n : ℝ) * alpha n) / alpha n) *
        (alpha n / (1 - Real.exp (-alpha n))) *
        Real.exp (-alpha n) *
        (1 - Real.exp (-((n - thresholdFloor c n : ℕ) : ℝ) * alpha n)))
      atTop (𝓝 (Real.exp (-c))) := by
    have h1 := tendsto_exp_neg_thresholdFloor_div_alpha c
    have h2 := tendsto_alpha_div_one_sub_exp
    have h3 : Tendsto (fun n : ℕ ↦ Real.exp (-alpha n)) atTop (𝓝 1) := by
      have hneg : Tendsto (fun n : ℕ ↦ -alpha n) atTop (𝓝 (-0)) := tendsto_alpha.neg
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto (-0)).comp hneg
    have h4 : Tendsto (fun n : ℕ ↦
        1 - Real.exp (-((n - thresholdFloor c n : ℕ) : ℝ) * alpha n)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub h_tail
    simpa using ((h1.mul h2).mul h3).mul h4
  refine h_prod.congr' ?_
  filter_upwards [eventually_ge_atTop 1, eventually_thresholdFloor_le_half c] with n hn hle
  set M := thresholdFloor c n
  have hMn : M ≤ n := le_trans hle (Nat.div_le_self n 2)
  have ha : 0 < alpha n := alpha_pos hn
  have hsum : geomSum c n =
      Real.exp (-((M + 1 : ℕ) : ℝ) * alpha n) *
        ∑ j ∈ Finset.range (n - M), (Real.exp (-alpha n)) ^ j := by
    rw [geomSum_def, Finset.mul_sum]
    refine Finset.sum_bij (fun a _ ↦ a - (M + 1)) ?_ ?_ ?_ ?_
    · intro a ha'
      simp only [Finset.mem_Ioc] at ha'
      simp only [Finset.mem_range]
      omega
    · intro a₁ ha₁ a₂ ha₂ h
      simp only [Finset.mem_Ioc] at ha₁ ha₂
      omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      refine ⟨M + 1 + j, ?_, by omega⟩
      simp only [Finset.mem_Ioc]
      omega
    · intro a ha'
      simp only [Finset.mem_Ioc] at ha'
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      have hnat : M + 1 + (a - (M + 1)) = a := by omega
      have hreal : ((M + 1 : ℕ) : ℝ) + ((a - (M + 1) : ℕ) : ℝ) = (a : ℝ) := by
        exact_mod_cast hnat
      nlinarith
  rw [hsum, geom_sum_eq (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)).ne, ← Real.exp_nat_mul]
  have hne1 : 1 - Real.exp (-alpha n) ≠ 0 := by
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)]
  have hne2 : Real.exp (-alpha n) - 1 ≠ 0 := by
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)]
  have hexp_split : Real.exp (-((M + 1 : ℕ) : ℝ) * alpha n) =
      Real.exp (-(M : ℝ) * alpha n) * Real.exp (-alpha n) := by
    rw [← Real.exp_add]; push_cast; congr 1; ring
  rw [hexp_split]
  have hneg : ((n - M : ℕ) : ℝ) * -alpha n = -((n - M : ℕ) : ℝ) * alpha n := by ring
  rw [hneg]
  have ha0 : alpha n ≠ 0 := ha.ne'
  field_simp
  ring

/-! ### Distinct large parts vs. all large parts -/

/-- For a nonnegative real threshold `m`, `linearLargeParts m p` counts parts exceeding `⌊m⌋₊`. -/
theorem linearLargeParts_eq_filter_floor {n : ℕ} {m : ℝ} (hm : 0 ≤ m) (p : n.Partition) :
    linearLargeParts m p = (p.parts.filter fun a : ℕ ↦ ⌊m⌋₊ < a).card := by
  classical
  rw [linearLargeParts_def]
  congr 1
  refine Multiset.filter_congr fun a _ ↦ ?_
  exact (Nat.floor_lt hm).symm

private lemma pair_le_of_two_le_count {m : Multiset ℕ} {a : ℕ} (h : 2 ≤ m.count a) :
    ({a, a} : Multiset ℕ) ≤ m := by
  rw [Multiset.le_iff_count]
  intro x
  by_cases hx : x = a
  · subst hx
    simpa [Multiset.insert_eq_cons, Multiset.count_cons_self, Multiset.count_singleton_self]
      using h
  · simp [Multiset.insert_eq_cons, hx]

/-- Upper bound on the number of partitions of `n` with a repeated part strictly exceeding `M`. -/
theorem card_repeated_large_parts_le (n M : ℕ) :
    (Finset.univ.filter fun p : n.Partition ↦
      (p.parts.filter fun a ↦ M < a).card ≠ distinctLargeParts M p).card ≤
      ∑ a ∈ Finset.Ioc M (n / 2), Fintype.card (n - 2 * a).Partition := by
  classical
  have hsub :
      (Finset.univ.filter fun p : n.Partition ↦
        (p.parts.filter fun a ↦ M < a).card ≠ distinctLargeParts M p) ⊆
      (Finset.Ioc M (n / 2)).biUnion fun a ↦
        Finset.univ.filter fun p : n.Partition ↦ 2 ≤ p.parts.count a := by
    intro p hp
    have hp' : (p.parts.filter fun a ↦ M < a).card ≠ distinctLargeParts M p :=
      (Finset.mem_filter.mp hp).2
    rw [distinctLargeParts_def] at hp'
    have hto : p.parts.toFinset.filter (fun a ↦ M < a) =
        (p.parts.filter fun a ↦ M < a).toFinset := by
      ext a
      simp
    rw [hto] at hp'
    have hnot_nodup : ¬ (p.parts.filter fun a ↦ M < a).Nodup := by
      intro hnd
      exact hp' (Multiset.toFinset_card_of_nodup hnd).symm
    rw [Multiset.nodup_iff_count_le_one] at hnot_nodup
    push Not at hnot_nodup
    rcases hnot_nodup with ⟨a, ha⟩
    have ha_mem : a ∈ p.parts.filter fun b ↦ M < b :=
      Multiset.count_pos.mp (by omega)
    rw [Multiset.mem_filter] at ha_mem
    have hcnt : 2 ≤ p.parts.count a := by
      rwa [Multiset.count_filter_of_pos ha_mem.2] at ha
    have hle_ms : ({a, a} : Multiset ℕ) ≤ p.parts := pair_le_of_two_le_count hcnt
    have h2a : 2 * a ≤ n := by
      have hsum := multiset_sum_le_of_le hle_ms
      simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton,
        p.parts_sum] at hsum
      omega
    exact Finset.mem_biUnion.mpr
      ⟨a, Finset.mem_Ioc.mpr ⟨ha_mem.2, by omega⟩, by simp [hcnt]⟩
  calc (Finset.univ.filter fun p : n.Partition ↦
          (p.parts.filter fun a ↦ M < a).card ≠ distinctLargeParts M p).card
      ≤ ((Finset.Ioc M (n / 2)).biUnion fun a ↦
          Finset.univ.filter fun p : n.Partition ↦ 2 ≤ p.parts.count a).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ a ∈ Finset.Ioc M (n / 2),
          (Finset.univ.filter fun p : n.Partition ↦ 2 ≤ p.parts.count a).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ a ∈ Finset.Ioc M (n / 2), Fintype.card (n - 2 * a).Partition := by
        refine Finset.sum_le_sum fun a ha ↦ ?_
        have h2a : 2 * a ≤ n := by
          have := (Finset.mem_Ioc.mp ha).2
          omega
        refine (Fintype.card_subtype (fun p : n.Partition ↦ 2 ≤ p.parts.count a)).symm.trans_le ?_
        refine Fintype.card_le_of_injective
          (fun p : {p : n.Partition // 2 ≤ p.parts.count a} ↦
            ({ parts := p.1.parts - {a, a}
               parts_pos := fun h ↦
                 p.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) h)
               parts_sum := by
                 have hle : ({a, a} : Multiset ℕ) ≤ p.1.parts := pair_le_of_two_le_count p.2
                 have hpair : ({a, a} : Multiset ℕ).sum = 2 * a := by
                   simp [Multiset.insert_eq_cons]
                   omega
                 have hadd := congrArg Multiset.sum (Multiset.sub_add_cancel hle)
                 rw [Multiset.sum_add, hpair, p.1.parts_sum] at hadd
                 omega } : (n - 2 * a).Partition)) ?_
        intro p₁ p₂ h
        apply Subtype.ext
        apply Nat.Partition.ext
        have hparts : p₁.1.parts - {a, a} = p₂.1.parts - {a, a} :=
          congrArg Nat.Partition.parts h
        have hle₁ : ({a, a} : Multiset ℕ) ≤ p₁.1.parts := pair_le_of_two_le_count p₁.2
        have hle₂ : ({a, a} : Multiset ℕ) ≤ p₂.1.parts := pair_le_of_two_le_count p₂.2
        calc p₁.1.parts = p₁.1.parts - {a, a} + {a, a} := (Multiset.sub_add_cancel hle₁).symm
          _ = p₂.1.parts - {a, a} + {a, a} := by rw [hparts]
          _ = p₂.1.parts := Multiset.sub_add_cancel hle₂

end

end Papers.arxiv_2003_11577
