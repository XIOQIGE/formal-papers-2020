module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Chand Bhoria, Pramod Eyyunni,
   Bibekananda Maji, "Generalization of five q-series identities of Ramanujan and unexplored
   weighted partition identities", arXiv:2011.07767, https://arxiv.org/abs/2011.07767, DOI:
   https://doi.org/10.1007/s11139-021-00529-1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_07767.EntryTwoDeriv
public import Papers.arxiv_2011_07767.MultiplicityQSeries

import Papers.arxiv_2011_07767.RamanujanEntries
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.Normed.Ring.InfiniteSum

/-!
# Alternate Proof of Ramanujan's Entry 2, Generalized Uchimura Identity, and Full-Domain Entry 2

Formalizes Section 4.4 (`(4.8)`–`(4.12)`), Uchimura's identity `(1.7)`, and full-domain Entry 2
`(1.2)` of `arXiv:2011.07767` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), matching `main.tex` (`L811–895`, `L146–150`,
`L181–185`): `(4.8)`–`(4.10)` (`simplified_lhs_diff_c_at_one`, `simplified_rhs_diff_c_at_one`,
`simplified_lhs_eq_rhs_diff_c_at_one`), `(4.12)`–`(4.11)` (`gen_uchimura_identity`,
`gen_uchimura_form2`), `entry_2_proof2`, `uchimura_identity`, and full-domain `entry_2`.
-/

public section

namespace Papers.arxiv_2011_07767

private lemma nat_add_one_le_two_pow (n : ℕ) : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
  exact_mod_cast (Nat.lt_two_pow_self (n := n + 1)).le

private lemma tri_le_sq (n : ℕ) : n * (n + 1) / 2 ≤ n ^ 2 := Nat.div_le_of_le_mul (by nlinarith)

private lemma norm_le_of_mem_ball_zero {w : ℂ} {R : ℝ} (hw : w ∈ Metric.ball (0 : ℂ) R) :
    ‖w‖ ≤ R := (by simpa [dist_zero_right] using Metric.mem_ball.mp hw : ‖w‖ < R).le

private lemma one_sub_pow_ne_of_lt {z q : ℂ} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) {k : ℕ}
    (hk : 1 ≤ k) : 1 - z * q ^ k ≠ 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [pow_succ', ← mul_assoc]
  exact one_sub_mul_pow_ne_zero hq hzq j

private lemma norm_one_sub_pow_ge_of_le {w : ℂ} {r : ℝ} (hr : r < 1) (hw : ‖w‖ ≤ r) (n : ℕ) :
    1 - r ≤ ‖1 - w ^ (n + 1)‖ := by
  rw [pow_succ']; exact norm_one_sub_mul_pow_ge (hw.trans_lt hr) hw n

private lemma norm_qPochhammerInf_le_of_le {x q : ℂ} {A ρ : ℝ}
    (hq : ‖q‖ ≤ ρ) (hρ : ρ < 1) (hx : ‖x‖ ≤ A) :
    ‖TauCeti.qPochhammerInf x q‖ ≤ (1 + A) * Real.exp (ρ * A / (1 - ρ)) := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg q).trans hq; have hA0 : 0 ≤ A := (norm_nonneg x).trans hx
  exact (TauCeti.norm_qPochhammerInf_le (hq.trans_lt hρ) x).trans (mul_le_mul ((norm_sub_le 1
    _).trans (by rw [norm_one]; linarith)) (Real.exp_le_exp.mpr (div_le_div₀ (by positivity)
    (mul_le_mul hq hx (norm_nonneg _) hρ0) (sub_pos.mpr hρ) (by linarith)))
    (by positivity) (by positivity))

private lemma exists_pos_le_norm_qPochhammer_of_le {r s : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ∃ L : ℝ, 0 < L ∧ ∀ w u : ℂ, ‖w‖ ≤ r → ‖u‖ ≤ s →
      ∀ t : ℕ, L ≤ ‖TauCeti.qPochhammer w u t‖ := by
  have hrs : ∀ k : ℕ, (r : ℂ) * (s : ℂ) ^ k ≠ 1 := fun k hk ↦ by
    have hn := congrArg norm hk; simp only [norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hr0, Real.norm_of_nonneg hs0, norm_one] at hn
    linarith [mul_le_of_le_one_right hr0 (pow_le_one₀ (n := k) hs0 hs1.le)]
  obtain ⟨L, hLpos, hL⟩ := exists_pos_le_norm_qPochhammer
    (by simpa [Real.norm_of_nonneg hs0] using hs1) hrs
  refine ⟨L, hLpos, fun w u hw hu t ↦ (hL t).trans ?_⟩
  simp only [TauCeti.qPochhammer_def, norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
  have hsj : s ^ j ≤ 1 := pow_le_one₀ hs0 hs1.le
  have hlhs : ‖(1 : ℂ) - (r : ℂ) * (s : ℂ) ^ j‖ = 1 - r * s ^ j := by
    rw [show (1 : ℂ) - (r : ℂ) * (s : ℂ) ^ j = ((1 - r * s ^ j : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]
  have hmul : ‖w * u ^ j‖ ≤ r * s ^ j := by rw [norm_mul, norm_pow]; gcongr
  linarith [show 1 - ‖w * u ^ j‖ ≤ ‖(1 : ℂ) - w * u ^ j‖ by
    simpa using norm_sub_norm_le (1 : ℂ) (w * u ^ j)]

private lemma differentiable_qPochhammer_diag (k : ℕ) :
    Differentiable ℂ fun w : ℂ ↦ TauCeti.qPochhammer w w k := by
  induction k with
  | zero => simp [differentiable_const]
  | succ k ih =>
    simp only [TauCeti.qPochhammer_succ]
    exact ih.mul ((differentiable_const 1).sub (differentiable_id.mul (differentiable_id.pow k)))

private lemma summable_sq_div {q a b : ℂ} (hq : ‖q‖ < 1) (ha : ∀ k, a * q ^ k ≠ 1)
    (hb : ∀ k, b * q ^ k ≠ 1) (f : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ n, ‖f n‖ ≤ C * (2 : ℝ) ^ (n + 1)) (w : ℂ) :
    Summable fun n : ℕ ↦ f n * w ^ (n + 1) * q ^ ((n + 1) ^ 2) /
      (TauCeti.qPochhammer a q (n + 1) * TauCeti.qPochhammer b q (n + 1)) := by
  obtain ⟨La, hLa_pos, hLa⟩ := exists_pos_le_norm_qPochhammer hq ha
  obtain ⟨Lb, hLb_pos, hLb⟩ := exists_pos_le_norm_qPochhammer hq hb
  refine Summable.of_norm_bounded ((summable_pow_mul_tri (norm_nonneg q) hq (2 * ‖w‖)
    (by positivity)).mul_left (C / (La * Lb))) fun n ↦ ?_
  rw [norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
  have hnum : ‖f n‖ * ‖w‖ ^ (n + 1) * ‖q‖ ^ (n + 1) ^ 2 ≤
      (C * (2 : ℝ) ^ (n + 1)) * ‖w‖ ^ (n + 1) * ‖q‖ ^ ((n + 1) * (n + 2) / 2) :=
    mul_le_mul (mul_le_mul_of_nonneg_right (hf n) (by positivity))
      (pow_le_pow_of_le_one (norm_nonneg q) hq.le (tri_le_sq (n + 1))) (by positivity)
      (by positivity)
  exact (div_le_div₀ (by positivity) hnum (mul_pos hLa_pos hLb_pos) (mul_le_mul
    (hLa (n + 1)) (hLb (n + 1)) hLb_pos.le (norm_nonneg _))).trans_eq (by rw [mul_pow]; ring)

private lemma ball_one_mul_norm_le {q w : ℂ} (hq : ‖q‖ < 1)
    (hw : w ∈ Metric.ball (1 : ℂ) ((1 - ‖q‖) / (2 * (‖q‖ + 1)))) :
    ‖w‖ ≤ 2 ∧ ‖w * q‖ ≤ (1 + ‖q‖) / 2 := by
  set δ : ℝ := (1 - ‖q‖) / (2 * (‖q‖ + 1))
  have hw1 : ‖w - 1‖ < δ := by simpa only [dist_eq_norm] using Metric.mem_ball.mp hw
  have hw_le : ‖w‖ ≤ 1 + δ := ((norm_add_le 1 (w - 1)).trans' (by rw [add_sub_cancel])).trans
    (by rw [norm_one]; linarith)
  have hδ_le : δ ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [norm_nonneg q]
  have hδq : δ * ‖q‖ ≤ (1 - ‖q‖) / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [norm_nonneg q]
  exact ⟨by linarith, by rw [norm_mul]; exact (mul_le_mul_of_nonneg_right hw_le
    (norm_nonneg q)).trans (by linarith)⟩

private lemma norm_sum_q_div_one_sub_le_of_rho {q : ℂ} (w : ℂ) {ρ : ℝ} (hq : ‖q‖ < 1)
    (hρ : ρ < 1) (hwq : ‖w * q‖ ≤ ρ) (n : ℕ) :
    ‖∑ r ∈ Finset.Icc 1 (n + 1), q ^ r / (1 - w * q ^ r)‖ ≤ ((1 - ρ) * (1 - ‖q‖))⁻¹ := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ
  have hterm : ∀ r ∈ Finset.Icc 1 (n + 1), ‖q ^ r / (1 - w * q ^ r)‖ ≤ ‖q‖ ^ r / (1 - ρ) := by
    intro r hr; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hr).1
    rw [norm_div, norm_pow]
    refine div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg q) _) h1ρ ?_
    rw [pow_succ', ← mul_assoc]; exact norm_one_sub_mul_pow_ge hq hwq k
  have hgeom : (∑ r ∈ Finset.Icc 1 (n + 1), ‖q‖ ^ r) ≤ (1 - ‖q‖)⁻¹ := sum_le_hasSum _
    (fun _ _ ↦ pow_nonneg (norm_nonneg q) _) (hasSum_geometric_of_lt_one (norm_nonneg q) hq)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_); rw [← Finset.sum_div]
  exact (div_le_div_of_nonneg_right hgeom h1ρ.le).trans_eq
    (by rw [div_eq_mul_inv, mul_inv, mul_comm])

private lemma hasDerivAt_qPochhammer_mul (q w : ℂ) (n : ℕ)
    (hw : ∀ r ∈ Finset.Icc 1 n, 1 - w * q ^ r ≠ 0) :
    HasDerivAt (fun u ↦ TauCeti.qPochhammer (u * q) q n)
      (-TauCeti.qPochhammer (w * q) q n * ∑ r ∈ Finset.Icc 1 n, q ^ r / (1 - w * q ^ r)) w := by
  induction n with
  | zero => simp [hasDerivAt_const]
  | succ n ih =>
    have hwn : ∀ r ∈ Finset.Icc 1 n, 1 - w * q ^ r ≠ 0 := fun r hr ↦ hw r (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hr).1, (Finset.mem_Icc.mp hr).2.trans n.le_succ⟩)
    rw [show (fun u ↦ TauCeti.qPochhammer (u * q) q (n + 1)) =
        (fun u ↦ TauCeti.qPochhammer (u * q) q n) * fun u ↦ 1 - u * q ^ (n + 1) by
      ext u; dsimp; rw [TauCeti.qPochhammer_succ, mul_assoc, ← pow_succ']]
    convert (ih hwn).mul (by simpa using ((hasDerivAt_id' w).mul_const
      (q ^ (n + 1))).const_sub (1 : ℂ)) using 1
    rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), TauCeti.qPochhammer_succ, mul_assoc w q (q ^ n), ← pow_succ']
    field_simp [hw (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)]; ring

private lemma hasDerivAt_diff_c_lhs_term {z q w : ℂ} (n : ℕ)
    (hw_ne : ∀ r ∈ Finset.Icc 1 (n + 1), 1 - w * q ^ r ≠ 0)
    (hPw_ne : TauCeti.qPochhammer (w * q) q (n + 1) ≠ 0)
    (hzqn_ne : TauCeti.qPochhammer (z * q) q (n + 1) ≠ 0) :
    HasDerivAt (fun u : ℂ ↦ z ^ (n + 1) * u ^ (n + 1) * q ^ ((n + 1) ^ 2) /
        (TauCeti.qPochhammer (z * q) q (n + 1) * TauCeti.qPochhammer (u * q) q (n + 1)))
      (z ^ (n + 1) * w ^ n * q ^ ((n + 1) ^ 2) /
        (TauCeti.qPochhammer (z * q) q (n + 1) * TauCeti.qPochhammer (w * q) q (n + 1)) *
        ((n + 1 : ℂ) + ∑ r ∈ Finset.Icc 1 (n + 1), w * q ^ r / (1 - w * q ^ r))) w := by
  have hnum : HasDerivAt (fun u : ℂ ↦ u ^ (n + 1) * (z ^ (n + 1) * q ^ ((n + 1) ^ 2)))
      (((n + 1 : ℕ) : ℂ) * w ^ n * (z ^ (n + 1) * q ^ ((n + 1) ^ 2))) w := by
    simpa only [Nat.add_sub_cancel] using
      (hasDerivAt_pow (n + 1) w).mul_const (z ^ (n + 1) * q ^ ((n + 1) ^ 2))
  have hdiv := hnum.div ((hasDerivAt_qPochhammer_mul q w (n + 1) hw_ne).const_mul
    (TauCeti.qPochhammer (z * q) q (n + 1))) (mul_ne_zero hzqn_ne hPw_ne)
  rw [show ((fun u : ℂ ↦ u ^ (n + 1) * (z ^ (n + 1) * q ^ ((n + 1) ^ 2))) / fun u : ℂ ↦
      TauCeti.qPochhammer (z * q) q (n + 1) * TauCeti.qPochhammer (u * q) q (n + 1)) = fun u : ℂ ↦
      z ^ (n + 1) * u ^ (n + 1) * q ^ ((n + 1) ^ 2) / (TauCeti.qPochhammer (z * q) q (n + 1) *
        TauCeti.qPochhammer (u * q) q (n + 1)) by ext u; dsimp; ring] at hdiv
  convert hdiv using 1
  rw [← show w * (∑ r ∈ Finset.Icc 1 (n + 1), q ^ r / (1 - w * q ^ r)) =
      ∑ r ∈ Finset.Icc 1 (n + 1), w * q ^ r / (1 - w * q ^ r) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ mul_div_assoc' _ _ _]
  rw [Nat.cast_add_one, pow_succ w n]; field_simp [hzqn_ne, hPw_ne]; ring

/-! ### Section 4.4: Equations `(4.8)`–`(4.10)` (Differentiation with respect to `c`) -/

/-- **Equation `(4.8)`**: Termwise derivative of the LHS of `theorem_2_3` with respect to `c`
evaluated at `c = 1`. -/
theorem simplified_lhs_diff_c_at_one {z q : ℂ} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) :
    HasDerivAt (fun c : ℂ ↦
      ∑' n : ℕ, z ^ (n + 1) * c ^ (n + 1) * q ^ ((n + 1) ^ 2) /
        (TauCeti.qPochhammer (z * q) q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1)))
      ((∑' n : ℕ, (n + 1 : ℂ) * z ^ (n + 1) * q ^ ((n + 1) ^ 2) /
          (TauCeti.qPochhammer q q (n + 1) * TauCeti.qPochhammer (z * q) q (n + 1))) -
        (TauCeti.qPochhammerInf (z * q) q)⁻¹ *
          ∑' s : ℕ, (-z) ^ (s + 1) * q ^ ((s + 1) * (s + 2) / 2) / (1 - q ^ (s + 1)) *
            ((TauCeti.qPochhammer q q (s + 1))⁻¹ - 1)) 1 := by
  set δ : ℝ := (1 - ‖q‖) / (2 * (‖q‖ + 1)); set ρ : ℝ := (1 + ‖q‖) / 2
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  have h1U : (1 : ℂ) ∈ Metric.ball (1 : ℂ) δ :=
    Metric.mem_ball_self (div_pos (sub_pos.mpr hq) (by positivity))
  obtain ⟨Lρ, hLρ_pos, hLρ⟩ := exists_pos_le_norm_qPochhammer_of_le hρ0 hρ1 (norm_nonneg q) hq
  obtain ⟨Lzq, hLzq_pos, hLzq⟩ :=
    exists_pos_le_norm_qPochhammer hq (mul_pow_ne_one_of_norm_lt_one hq hzq)
  set CS : ℝ := 2 * ((1 - ρ) * (1 - ‖q‖))⁻¹
  have hCS : 0 ≤ CS := by dsimp [CS]; have := sub_pos.mpr hρ1; have := sub_pos.mpr hq; positivity
  let g' : ℕ → ℂ → ℂ := fun n w ↦ z ^ (n + 1) * w ^ n * q ^ ((n + 1) ^ 2) /
    (TauCeti.qPochhammer (z * q) q (n + 1) * TauCeti.qPochhammer (w * q) q (n + 1)) *
    ((n + 1 : ℂ) + ∑ r ∈ Finset.Icc 1 (n + 1), w * q ^ r / (1 - w * q ^ r))
  have hg'_bd : ∀ n w, w ∈ Metric.ball (1 : ℂ) δ → ‖g' n w‖ ≤
      ((1 + CS) / (Lzq * Lρ)) * ((4 * ‖z‖) ^ (n + 1) * ‖q‖ ^ ((n + 1) * (n + 2) / 2)) := by
    intro n w hw; dsimp only [g']
    rw [norm_mul, norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
    have hS : ‖∑ r ∈ Finset.Icc 1 (n + 1), w * q ^ r / (1 - w * q ^ r)‖ ≤ CS := by
      rw [show (∑ r ∈ Finset.Icc 1 (n + 1), w * q ^ r / (1 - w * q ^ r)) =
          w * ∑ r ∈ Finset.Icc 1 (n + 1), q ^ r / (1 - w * q ^ r) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ (mul_div_assoc' _ _ _).symm,
        norm_mul]
      exact mul_le_mul (ball_one_mul_norm_le hq hw).1 (norm_sum_q_div_one_sub_le_of_rho w hq hρ1
        (ball_one_mul_norm_le hq hw).2 n) (norm_nonneg _) (by norm_num)
    have hsum_bd : ‖(n + 1 : ℂ) + ∑ r ∈ Finset.Icc 1 (n + 1), w * q ^ r / (1 - w * q ^ r)‖ ≤
        (2 : ℝ) ^ (n + 1) * (1 + CS) := by
      refine (norm_add_le _ _).trans ?_; rw [← Nat.cast_add_one, Complex.norm_natCast]
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
      have := add_le_add (nat_add_one_le_two_pow n) hS; nlinarith
    have hnum : ‖z‖ ^ (n + 1) * ‖w‖ ^ n * ‖q‖ ^ ((n + 1) ^ 2) ≤
        ‖z‖ ^ (n + 1) * (2 : ℝ) ^ (n + 1) * ‖q‖ ^ ((n + 1) * (n + 2) / 2) := by
      have := (pow_le_pow_left₀ (norm_nonneg w) (ball_one_mul_norm_le hq hw).1 n).trans
        (pow_le_pow_right₀ (by norm_num) n.le_succ)
      have := pow_le_pow_of_le_one (norm_nonneg q) hq.le (tri_le_sq (n + 1)); gcongr
    have hden := mul_le_mul (hLzq (n + 1))
      (hLρ _ q (ball_one_mul_norm_le hq hw).2 le_rfl (n + 1)) hLρ_pos.le (norm_nonneg _)
    refine (mul_le_mul (div_le_div₀ (by positivity) hnum (mul_pos hLzq_pos hLρ_pos) hden)
      hsum_bd (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, mul_pow]; ring
  have hq_ne := mul_pow_ne_one_of_norm_lt_one hq hq
  have hzq_ne := mul_pow_ne_one_of_norm_lt_one hq hzq
  have hg_sum1 : Summable fun n : ℕ ↦ z ^ (n + 1) * 1 ^ (n + 1) * q ^ ((n + 1) ^ 2) /
      (TauCeti.qPochhammer (z * q) q (n + 1) * TauCeti.qPochhammer (1 * q) q (n + 1)) :=
    (summable_sq_div hq hzq_ne hq_ne (fun _ ↦ 1) 1 (by norm_num)
      (fun _ ↦ by simpa using one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) z).congr fun _ ↦ by simp
  have hd := hasDerivAt_tsum_of_isPreconnected ((summable_pow_mul_tri (norm_nonneg q) hq (4 * ‖z‖)
    (by positivity)).mul_left ((1 + CS) / (Lzq * Lρ))) Metric.isOpen_ball
    (convex_ball (1 : ℂ) δ).isPreconnected (fun n w hw ↦ hasDerivAt_diff_c_lhs_term n
      (fun r hr ↦ one_sub_pow_ne_of_lt hq ((ball_one_mul_norm_le hq hw).2.trans_lt hρ1)
        (Finset.mem_Icc.mp hr).1) (norm_pos_iff.mp (hLρ_pos.trans_le (hLρ _ q
          (ball_one_mul_norm_le hq hw).2 le_rfl (n + 1))))
      (qPochhammer_ne_zero_of_norm_lt_one hq hzq (n + 1))) hg'_bd h1U hg_sum1 h1U
  have hsum1 := summable_sq_div hq hq_ne hzq_ne (fun n ↦ (n + 1 : ℂ)) 1 (by norm_num) (fun n ↦ by
    rw [← Nat.cast_add_one, Complex.norm_natCast, one_mul]; exact nat_add_one_le_two_pow n) z
  have hsum2 : Summable fun n : ℕ ↦ z ^ (n + 1) * q ^ ((n + 1) ^ 2) /
      (TauCeti.qPochhammer q q (n + 1) * TauCeti.qPochhammer (z * q) q (n + 1)) *
      ∑ r ∈ Finset.Icc 1 (n + 1), q ^ r / (1 - q ^ r) :=
    (summable_sq_div hq hq_ne hzq_ne (fun n ↦ ∑ r ∈ Finset.Icc 1 (n + 1), q ^ r / (1 - q ^ r))
      ((1 - ‖q‖) * (1 - ‖q‖))⁻¹ (by positivity) (fun n ↦ by
        have hsb := norm_sum_q_div_one_sub_le_of_rho (1 : ℂ) hq hq (by simp) n
        simp only [one_mul] at hsb
        exact hsb.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))))
      z).congr fun n ↦ by ring
  have hsplit : (∑' n : ℕ, g' n 1) = (∑' n : ℕ, (n + 1 : ℂ) * z ^ (n + 1) * q ^ ((n + 1) ^ 2) /
        (TauCeti.qPochhammer q q (n + 1) * TauCeti.qPochhammer (z * q) q (n + 1))) +
      ∑' n : ℕ, z ^ (n + 1) * q ^ ((n + 1) ^ 2) /
        (TauCeti.qPochhammer q q (n + 1) * TauCeti.qPochhammer (z * q) q (n + 1)) *
        ∑ r ∈ Finset.Icc 1 (n + 1), q ^ r / (1 - q ^ r) := by
    rw [← hsum1.tsum_add hsum2]
    exact tsum_congr fun n ↦ by dsimp only [g']; simp only [one_pow, one_mul]; ring
  exact (hsplit.trans (simplified_lhs_diff_at_one hq hzq)) ▸ hd

/-- **Equation `(4.9)`**: Termwise derivative of the RHS of `theorem_2_3` with respect to `c`
evaluated at `c = 1`. -/
theorem simplified_rhs_diff_c_at_one {z q : ℂ} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) :
    HasDerivAt
      (fun c : ℂ ↦ z * ∑' n : ℕ, (c * q) ^ (n + 1) / TauCeti.qPochhammer (z * q) q (n + 1))
      (∑' n : ℕ, (n + 1 : ℂ) * z * q ^ (n + 1) / TauCeti.qPochhammer (z * q) q (n + 1)) 1 := by
  set δ : ℝ := (1 - ‖q‖) / (2 * (‖q‖ + 1)); set ρ : ℝ := (1 + ‖q‖) / 2
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  have h1U : (1 : ℂ) ∈ Metric.ball (1 : ℂ) δ :=
    Metric.mem_ball_self (div_pos (sub_pos.mpr hq) (by positivity))
  obtain ⟨Lzq, hLzq_pos, hLzq⟩ :=
    exists_pos_le_norm_qPochhammer hq (mul_pow_ne_one_of_norm_lt_one hq hzq)
  let h : ℕ → ℂ → ℂ := fun n c ↦ (c * q) ^ (n + 1) / TauCeti.qPochhammer (z * q) q (n + 1)
  let h' : ℕ → ℂ → ℂ := fun n c ↦
    (n + 1 : ℂ) * c ^ n * q ^ (n + 1) / TauCeti.qPochhammer (z * q) q (n + 1)
  have hh_deriv : ∀ n w, w ∈ Metric.ball (1 : ℂ) δ → HasDerivAt (h n) (h' n w) w := fun n w _ ↦ by
    rw [show h n = fun c ↦ c ^ (n + 1) * (q ^ (n + 1) / TauCeti.qPochhammer (z * q) q (n + 1)) by
      ext c; dsimp only [h]; rw [mul_pow]; ring]
    convert (hasDerivAt_pow (n + 1) w).mul_const
      (q ^ (n + 1) / TauCeti.qPochhammer (z * q) q (n + 1)) using 1
    dsimp only [h']; push_cast; ring
  have hh_bd : ∀ n w, w ∈ Metric.ball (1 : ℂ) δ →
      ‖h' n w‖ ≤ (‖q‖ / Lzq) * (((n : ℝ) + 1) * ρ ^ n) := fun n w hw ↦ by
    dsimp only [h']; rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow]
    rw [← Nat.cast_add_one, Complex.norm_natCast]
    have hwn : ‖w‖ ^ n * ‖q‖ ^ (n + 1) ≤ ‖q‖ * ρ ^ n := by
      rw [pow_succ', mul_left_comm, ← mul_pow, ← norm_mul]; exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (ball_one_mul_norm_le hq hw).2 n) (norm_nonneg q)
    rw [mul_assoc (((n + 1 : ℕ) : ℝ))]
    have hnum : ((n + 1 : ℕ) : ℝ) * (‖w‖ ^ n * ‖q‖ ^ (n + 1)) ≤ ((n : ℝ) + 1) * (‖q‖ * ρ ^ n) :=
      by push_cast; gcongr
    exact (div_le_div₀ (by positivity) hnum hLzq_pos (hLzq _)).trans_eq (by ring)
  have hM_sum : Summable fun n : ℕ ↦ (‖q‖ / Lzq) * (((n : ℝ) + 1) * ρ ^ n) :=
    ((summable_succ_mul_pow_norm (by rw [Real.norm_of_nonneg hρ0]; exact hρ1)).congr fun n ↦
      Real.norm_of_nonneg (by positivity)).mul_left _
  have hh_sum1 : Summable fun n : ℕ ↦ h n 1 := Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (‖q‖ / Lzq)) fun n ↦ by
      dsimp only [h]; rw [one_mul, norm_div, norm_pow, pow_succ']
      exact (div_le_div_of_nonneg_left (by positivity) hLzq_pos (hLzq _)).trans_eq (by ring)
  have hd := (hasDerivAt_tsum_of_isPreconnected hM_sum Metric.isOpen_ball
    (convex_ball (1 : ℂ) δ).isPreconnected hh_deriv hh_bd h1U hh_sum1 h1U).const_mul z
  have hval : z * (∑' n : ℕ, h' n 1) =
      ∑' n : ℕ, (n + 1 : ℂ) * z * q ^ (n + 1) / TauCeti.qPochhammer (z * q) q (n + 1) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun n ↦ by dsimp only [h']; simp only [one_pow, mul_one]; ring
  exact hval ▸ hd

/-- **Equation `(4.10)`**: Equating `simplified_lhs_diff_c_at_one` and
`simplified_rhs_diff_c_at_one` via `theorem_2_3`. -/
theorem simplified_lhs_eq_rhs_diff_c_at_one {z q : ℂ} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) :
    -(TauCeti.qPochhammerInf (z * q) q)⁻¹ *
          ∑' n : ℕ, (-z) ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) /
            (TauCeti.qPochhammer q q (n + 1) * (1 - q ^ (n + 1))) +
        (TauCeti.qPochhammerInf (z * q) q)⁻¹ *
          ∑' n : ℕ, (-z) ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) / (1 - q ^ (n + 1)) =
      (∑' n : ℕ, (n + 1 : ℂ) * z * q ^ (n + 1) / TauCeti.qPochhammer (z * q) q (n + 1)) -
        ∑' n : ℕ, (n + 1 : ℂ) * z ^ (n + 1) * q ^ ((n + 1) ^ 2) /
          (TauCeti.qPochhammer q q (n + 1) * TauCeti.qPochhammer (z * q) q (n + 1)) := by
  have heq := (simplified_lhs_diff_c_at_one hq hzq).unique ((simplified_rhs_diff_c_at_one hq hzq)
    |>.congr_of_eventuallyEq (Set.EqOn.eventuallyEq_of_mem (fun w hw ↦ theorem_2_3 hq
      ((ball_one_mul_norm_le hq hw).2.trans_lt (by linarith)) (fun _ ↦ one_sub_pow_ne_of_lt hq
        hzq)) (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (div_pos (sub_pos.mpr hq)
          (by positivity))))))
  let f1 : ℕ → ℂ := fun n ↦ (-z) ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) /
    (TauCeti.qPochhammer q q (n + 1) * (1 - q ^ (n + 1)))
  let f2 : ℕ → ℂ := fun n ↦ (-z) ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) / (1 - q ^ (n + 1))
  have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  obtain ⟨Lq, hLq_pos, hLq⟩ :=
    exists_pos_le_norm_qPochhammer hq (mul_pow_ne_one_of_norm_lt_one hq hq)
  have hf1 : Summable f1 := Summable.of_norm_bounded ((summable_pow_mul_tri (norm_nonneg q) hq ‖z‖
    (norm_nonneg z)).mul_left (Lq * (1 - ‖q‖))⁻¹) fun n ↦ by
      dsimp only [f1]; rw [norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_pow]
      exact (div_le_div_of_nonneg_left (by positivity) (mul_pos hLq_pos h1q)
        (mul_le_mul (hLq _) (norm_one_sub_pow_ge_of_le hq le_rfl n) h1q.le
          (norm_nonneg _))).trans_eq (by ring)
  have hf2 : Summable f2 := Summable.of_norm_bounded ((summable_pow_mul_tri (norm_nonneg q) hq ‖z‖
    (norm_nonneg z)).mul_left (1 - ‖q‖)⁻¹) fun n ↦ by
      dsimp only [f2]; rw [norm_div, norm_mul, norm_pow, norm_neg, norm_pow]
      exact (div_le_div_of_nonneg_left (by positivity) h1q
        (norm_one_sub_pow_ge_of_le hq le_rfl n)).trans_eq (by ring)
  have hsplit : (∑' s : ℕ, (-z) ^ (s + 1) * q ^ ((s + 1) * (s + 2) / 2) / (1 - q ^ (s + 1)) *
        ((TauCeti.qPochhammer q q (s + 1))⁻¹ - 1)) = (∑' n : ℕ, f1 n) - ∑' n : ℕ, f2 n := by
    rw [← hf1.tsum_sub hf2]; refine tsum_congr fun n ↦ ?_; dsimp only [f1, f2]
    have hqn := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (n + 1)
    have h1qn : 1 - q ^ (n + 1) ≠ 0 := by rw [pow_succ']; exact one_sub_mul_pow_ne_zero hq hq n
    field_simp [hqn, h1qn]
  rw [hsplit] at heq; linear_combination heq

/-! ### Section 4.4: Generalized Uchimura Identity `(4.12)` and Form 2 `(4.11)` -/

private def snocSigmaEquiv : (ℕ × Σ L : ℕ, (Fin L → ℕ)) ≃ (Σ L : ℕ, (Fin (L + 1) → ℕ)) where
  toFun x := ⟨x.2.1, Fin.snoc x.2.2 x.1⟩
  invFun t := (t.2 (Fin.last t.1), ⟨t.1, Fin.init t.2⟩)
  left_inv x := by rcases x with ⟨n, ⟨L, k⟩⟩; dsimp only; rw [Fin.snoc_last, Fin.init_snoc]
  right_inv t := by rcases t with ⟨L, f⟩; dsimp only; rw [Fin.snoc_init_self]

private lemma snoc_castSucc_nat {L : ℕ} (k : Fin L → ℕ) (n : ℕ) (j : Fin L) :
    (Fin.snoc k n : Fin (L + 1) → ℕ) j.castSucc = k j := by dsimp [Fin.snoc]; simp [j.isLt]

private lemma sum_fin_succ_eq_tri_zero (L : ℕ) : (∑ j : Fin L, (j.1 + 1)) = L * (L + 1) / 2 := by
  cases L with | zero => simp | succ m => exact sum_fin_succ_eq_tri m

private lemma qPochhammer_diag_eq_fin_prod (w : ℂ) (L : ℕ) :
    TauCeti.qPochhammer w w L = ∏ j : Fin L, (1 - w ^ (j.1 + 1)) := by
  rw [TauCeti.qPochhammer_def, ← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [pow_succ']

private lemma gen_uchimura_lhs_diffOn (z : ℂ) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    DifferentiableOn ℂ (fun w : ℂ ↦ ∑' n : ℕ, (-z) ^ n * w ^ ((n + 1) * (n + 2) / 2) /
      (TauCeti.qPochhammer w w (n + 1) * (1 - w ^ (n + 1)))) (Metric.ball 0 R) := by
  obtain ⟨LR, hLR_pos, hLR⟩ := exists_pos_le_norm_qPochhammer_of_le hR0 hR1 hR0 hR1
  have h1R : 0 < 1 - R := sub_pos.mpr hR1
  refine differentiableOn_tsum_of_dominated Metric.isOpen_ball
    ((summable_pow_mul_tri hR0 hR1 (‖z‖ + 1) (by positivity)).mul_left (1 / (LR * (1 - R))))
    (fun n w hw ↦ ?_) fun n w hw ↦ ?_
  · have hwR := norm_le_of_mem_ball_zero hw
    exact ((((differentiable_id.pow _).const_mul _).differentiableAt).div
      (((differentiable_qPochhammer_diag (n + 1)).mul ((differentiable_const 1).sub
        (differentiable_id.pow (n + 1)))).differentiableAt) (mul_ne_zero
      (norm_pos_iff.mp (hLR_pos.trans_le (hLR w w hwR hwR (n + 1)))) (norm_pos_iff.mp
        (h1R.trans_le (norm_one_sub_pow_ge_of_le hR1 hwR n))))).differentiableWithinAt
  · have hwR := norm_le_of_mem_ball_zero hw
    have hzn : ‖z‖ ^ n ≤ (‖z‖ + 1) ^ (n + 1) :=
      (pow_le_pow_left₀ (norm_nonneg z) (le_add_of_nonneg_right zero_le_one) n).trans
        (pow_le_pow_right₀ (by linarith [norm_nonneg z]) n.le_succ)
    have hnum : ‖z‖ ^ n * ‖w‖ ^ ((n + 1) * (n + 2) / 2) ≤
        (‖z‖ + 1) ^ (n + 1) * R ^ ((n + 1) * (n + 2) / 2) :=
      mul_le_mul hzn (pow_le_pow_left₀ (norm_nonneg w) hwR _) (by positivity) (by positivity)
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_pow]
    exact (div_le_div₀ (by positivity) hnum (mul_pos hLR_pos h1R) (mul_le_mul
      (hLR w w hwR hwR (n + 1)) (norm_one_sub_pow_ge_of_le hR1 hwR n)
      h1R.le (norm_nonneg _))).trans_eq (by ring)

private lemma gen_uchimura_rhs_diffOn (z : ℂ) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    DifferentiableOn ℂ (fun w : ℂ ↦
      ∑' n : ℕ, (n + 1 : ℂ) * w ^ (n + 1) * TauCeti.qPochhammerInf (z * w ^ (n + 2)) w)
      (Metric.ball 0 R) := by
  obtain ⟨LR, hLR_pos, hLR⟩ := exists_pos_le_norm_qPochhammer_of_le hR0 hR1 hR0 hR1
  have hinf_diff : ∀ n : ℕ, DifferentiableOn ℂ
      (fun w : ℂ ↦ TauCeti.qPochhammerInf (z * w ^ (n + 2)) w) (Metric.ball 0 R) := fun n ↦ by
    have hMe_sum : Summable fun k : ℕ ↦ R ^ (k.choose 2) * ‖z‖ ^ k / LR := by
      rw [← summable_nat_add_iff 2]
      refine ((summable_pow_mul_tri hR0 hR1 ‖z‖ (norm_nonneg z)).mul_left (‖z‖ / LR)).congr
        fun k ↦ ?_
      rw [Nat.choose_two_right (k + 2), show k + 2 - 1 = k + 1 by omega,
        Nat.mul_comm (k + 2) (k + 1), pow_succ' ‖z‖ (k + 1)]; ring
    refine (differentiableOn_tsum_of_dominated Metric.isOpen_ball hMe_sum (fun k w hw ↦ ?_)
      fun k w hw ↦ ?_).congr fun w hw ↦ (QCalculus.tsum_euler_qPochhammerInf
        ((by simpa [dist_zero_right] using Metric.mem_ball.mp hw : ‖w‖ < R).trans hR1)
        (z * w ^ (n + 2))).symm
    · have hwR := norm_le_of_mem_ball_zero hw
      exact (((((differentiable_id.pow _).const_mul _).mul (((differentiable_id.pow _).const_mul
        z).pow k)).differentiableAt).div (differentiable_qPochhammer_diag k).differentiableAt
        (norm_pos_iff.mp (hLR_pos.trans_le (hLR w w hwR hwR k)))).differentiableWithinAt
    · have hwR := norm_le_of_mem_ball_zero hw
      have hzk : (‖z‖ * ‖w‖ ^ (n + 2)) ^ k ≤ ‖z‖ ^ k := pow_le_pow_left₀ (by positivity)
        (mul_le_of_le_one_right (norm_nonneg z)
          (pow_le_one₀ (norm_nonneg w) (hwR.trans hR1.le))) k
      rw [norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        norm_pow, norm_pow, norm_mul, norm_pow]
      exact div_le_div₀ (by positivity) (by gcongr) hLR_pos (hLR w w hwR hwR k)
  set ER : ℝ := (1 + ‖z‖) * Real.exp (R * ‖z‖ / (1 - R))
  have hM_sum : Summable fun n : ℕ ↦ (R * ER) * (((n : ℝ) + 1) * R ^ n) :=
    ((summable_succ_mul_pow_norm (by simpa [Real.norm_of_nonneg hR0] using hR1)).congr fun n ↦
      Real.norm_of_nonneg (by positivity)).mul_left (R * ER)
  refine differentiableOn_tsum_of_dominated Metric.isOpen_ball hM_sum (fun n ↦
    (((differentiable_id.pow (n + 1)).const_mul (n + 1 : ℂ)).differentiableOn).mul
      (hinf_diff n)) fun n w hw ↦ ?_
  have hwR := norm_le_of_mem_ball_zero hw
  have hwz : ‖z * w ^ (n + 2)‖ ≤ ‖z‖ := by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg z) (pow_le_one₀ (norm_nonneg w) (hwR.trans hR1.le))
  rw [norm_mul, norm_mul, norm_pow, ← Nat.cast_add_one, Complex.norm_natCast]
  have hwn_bd : ((n + 1 : ℕ) : ℝ) * ‖w‖ ^ (n + 1) ≤ ((n : ℝ) + 1) * R ^ (n + 1) := by
    push_cast; gcongr
  exact (mul_le_mul hwn_bd (norm_qPochhammerInf_le_of_le hwR hR1 hwz) (norm_nonneg _)
    (by positivity)).trans_eq (by rw [pow_succ']; ring)

private def uchimuraTerm (z w : ℂ) (L : ℕ) (i : Fin (L + 1)) (k : ℕ) : ℂ :=
  (if i = Fin.last L then (k + 1 : ℂ) else -z) * w ^ ((i.1 + 1) * (k + 1))

private def uchimuraKernel (z w : ℂ) (t : Σ L : ℕ, (Fin (L + 1) → ℕ)) : ℂ :=
  (-z) ^ t.1 * (t.2 (Fin.last t.1) + 1 : ℂ) * w ^ (∑ i : Fin (t.1 + 1), (i.1 + 1) * (t.2 i + 1))

private lemma uchimuraTerm_last (z w : ℂ) (L k : ℕ) :
    uchimuraTerm z w L (Fin.last L) k = w ^ (L + 1) * (((k : ℂ) + 1) * (w ^ (L + 1)) ^ k) := by
  dsimp only [uchimuraTerm]
  simp only [↓reduceIte, Fin.val_last, mul_add, mul_one, add_comm ((L + 1) * k), pow_add, pow_mul]
  ring

private lemma uchimuraTerm_ne_last {z w : ℂ} {L : ℕ} {i : Fin (L + 1)} (hi : i ≠ Fin.last L)
    (k : ℕ) : uchimuraTerm z w L i k = (-z * w ^ (i.1 + 1)) * (w ^ (i.1 + 1)) ^ k := by
  dsimp only [uchimuraTerm]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, mul_add, mul_one,
    add_comm ((i.1 + 1) * k), pow_add, pow_mul]; ring

private lemma norm_uchimuraTerm_last (z w : ℂ) (L k : ℕ) :
    ‖uchimuraTerm z w L (Fin.last L) k‖ =
      ‖w‖ ^ (L + 1) * (((k : ℝ) + 1) * (‖w‖ ^ (L + 1)) ^ k) := by
  rw [uchimuraTerm_last, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow,
    show (k : ℂ) + 1 = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ (k : ℝ) + 1)]

private lemma norm_uchimuraTerm_ne_last {z w : ℂ} {L : ℕ} {i : Fin (L + 1)} (hi : i ≠ Fin.last L)
    (k : ℕ) : ‖uchimuraTerm z w L i k‖ = (‖z‖ * ‖w‖ ^ (i.1 + 1)) * (‖w‖ ^ (i.1 + 1)) ^ k := by
  rw [uchimuraTerm_ne_last hi, norm_mul, norm_mul, norm_neg, norm_pow, norm_pow, norm_pow]

private lemma uchimuraTerm_prod (z w : ℂ) (L : ℕ) (f : Fin (L + 1) → ℕ) :
    (∏ i : Fin (L + 1), uchimuraTerm z w L i (f i)) = uchimuraKernel z w ⟨L, f⟩ := by
  rw [Fin.prod_univ_castSucc]
  have hcast : ∀ j : Fin L, uchimuraTerm z w L j.castSucc (f j.castSucc) =
      (-z) * w ^ ((j.1 + 1) * (f j.castSucc + 1)) := fun j ↦ by
    dsimp [uchimuraTerm]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.castSucc_lt_last j).ne]
  rw [Finset.prod_congr rfl (fun j _ ↦ hcast j),
    show uchimuraTerm z w L (Fin.last L) (f (Fin.last L)) =
      (f (Fin.last L) + 1 : ℂ) * w ^ ((L + 1) * (f (Fin.last L) + 1)) by simp [uchimuraTerm],
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, Finset.prod_pow_eq_pow_sum]
  dsimp [uchimuraKernel]; rw [Fin.sum_univ_castSucc, Fin.val_last, pow_add]
  simp only [Fin.val_castSucc]; ring

private lemma uchimuraTerm_summable_norm {z w : ℂ} (hw1 : ‖w‖ < 1) (L : ℕ) (i : Fin (L + 1)) :
    Summable fun k : ℕ ↦ ‖uchimuraTerm z w L i k‖ := by
  have hpow : ∀ m : ℕ, ‖w‖ ^ (m + 1) < 1 := fun m ↦
    (pow_le_of_le_one (norm_nonneg w) hw1.le m.succ_ne_zero).trans_lt hw1
  by_cases hi : i = Fin.last L
  · subst hi; refine ((summable_succ_mul_pow_norm (𝕜 := ℝ) (by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg w) _)]; exact hpow L)).mul_left
      (‖w‖ ^ (L + 1))).congr fun k ↦ by
        rw [Real.norm_of_nonneg (by positivity), norm_uchimuraTerm_last]
  · simpa only [← norm_uchimuraTerm_ne_last hi] using
      (summable_geometric_of_lt_one (pow_nonneg (norm_nonneg w) _) (hpow i.1)).mul_left
        (‖z‖ * ‖w‖ ^ (i.1 + 1))

private lemma uchimuraKernel_summable {z w : ℂ}
    (hw : ‖w‖ < min (1 / 3 : ℝ) (1 / (2 * (‖z‖ + 2)))) : Summable (uchimuraKernel z w) := by
  have hw_r1 : ‖w‖ < 1 / 3 := hw.trans_le (min_le_left _ _)
  have hw_r2 : ‖w‖ < 1 / (2 * (‖z‖ + 2)) := hw.trans_le (min_le_right _ _)
  have hw1 : ‖w‖ < 1 := hw_r1.trans (by norm_num)
  have hT_bd : ∀ L : ℕ, (∏ i : Fin (L + 1), ∑' k : ℕ, ‖uchimuraTerm z w L i k‖) ≤
      (3 / 4 : ℝ) * (3 / 4 : ℝ) ^ L := fun L ↦ by
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
      fun i _ ↦ ?_).trans_eq (by rw [Finset.prod_const, Finset.card_fin, pow_succ'])
    by_cases hi : i = Fin.last L
    · subst hi
      have hwi1 : ‖w‖ ^ (L + 1) < 1 / 3 :=
        (pow_le_of_le_one (norm_nonneg w) hw1.le L.succ_ne_zero).trans_lt hw_r1
      have hwr : ‖‖w‖ ^ (L + 1)‖ < 1 := by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg w) _)]; exact hwi1.trans (by norm_num)
      simp_rw [norm_uchimuraTerm_last]; rw [tsum_mul_left, tsum_succ_mul_pow hwr, inv_pow,
        ← div_eq_mul_inv]
      exact (div_le_div₀ (by norm_num) hwi1.le (by norm_num) (by
        nlinarith [pow_nonneg (norm_nonneg w) (L + 1)] : (4 / 9 : ℝ) ≤ _)).trans_eq (by norm_num)
    · have hwi1 : ‖w‖ ^ (i.1 + 1) < 1 / 3 :=
        (pow_le_of_le_one (norm_nonneg w) hw1.le i.1.succ_ne_zero).trans_lt hw_r1
      simp_rw [norm_uchimuraTerm_ne_last hi]; rw [tsum_mul_left, tsum_geometric_of_lt_one
        (pow_nonneg (norm_nonneg w) _) (hwi1.trans (by norm_num)), ← div_eq_mul_inv]
      have hzw : ‖z‖ * ‖w‖ ^ (i.1 + 1) ≤ 1 / 2 := by
        refine ((mul_le_mul_of_nonneg_left (pow_le_of_le_one (norm_nonneg w) hw1.le
          i.1.succ_ne_zero) (norm_nonneg z)).trans (mul_le_mul_of_nonneg_left hw_r2.le
          (norm_nonneg z))).trans ?_
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [norm_nonneg z]
      exact (div_le_div₀ (by norm_num) hzw (by norm_num)
        (by linarith : (2 / 3 : ℝ) ≤ 1 - ‖w‖ ^ (i.1 + 1))).trans_eq (by norm_num)
  exact (summable_sigma_prod (fun _ ↦ 1) (uchimuraTerm z w) (3 / 4) (3 / 4) (by norm_num)
    (by norm_num) (fun _ ↦ by norm_num) (uchimuraTerm_summable_norm hw1) hT_bd).congr
    fun ⟨L, f⟩ ↦ by rw [one_mul, uchimuraTerm_prod]

private lemma gen_uchimura_lhs_small {z w : ℂ}
    (hw : ‖w‖ < min (1 / 3 : ℝ) (1 / (2 * (‖z‖ + 2)))) :
    (∑' n : ℕ, (-z) ^ n * w ^ ((n + 1) * (n + 2) / 2) /
        (TauCeti.qPochhammer w w (n + 1) * (1 - w ^ (n + 1)))) = ∑' t, uchimuraKernel z w t := by
  have hw1 : ‖w‖ < 1 := hw.trans_le ((min_le_left _ _).trans (by norm_num))
  have hK := uchimuraKernel_summable hw
  symm; rw [hK.tsum_sigma' fun L ↦ hK.comp_injective sigma_mk_injective]
  refine tsum_congr fun L ↦ ?_
  rw [tsum_congr fun f ↦ (uchimuraTerm_prod z w L f).symm,
    (TauCeti.prod_tsum_of_summable_norm fun i ↦ uchimuraTerm_summable_norm hw1 L i).symm,
    Fin.prod_univ_castSucc]
  have hpow1 : ∀ m : ℕ, ‖w ^ (m + 1)‖ < 1 := fun m ↦ by
    rw [norm_pow]; exact (pow_le_of_le_one (norm_nonneg w) hw1.le m.succ_ne_zero).trans_lt hw1
  have hfac : ∀ j : Fin L, (∑' k : ℕ, uchimuraTerm z w L j.castSucc k) =
      (-z) * (w ^ (j.1 + 1) / (1 - w ^ (j.1 + 1))) := fun j ↦ by
    simp_rw [uchimuraTerm_ne_last (Fin.castSucc_lt_last j).ne]
    rw [Fin.val_castSucc, tsum_mul_left, tsum_geometric_of_norm_lt_one (hpow1 j.1)]; ring
  rw [Finset.prod_congr rfl (fun j _ ↦ hfac j),
    show (∑' k : ℕ, uchimuraTerm z w L (Fin.last L) k) =
      w ^ (L + 1) / (1 - w ^ (L + 1)) ^ 2 by
    simp_rw [uchimuraTerm_last]
    rw [tsum_mul_left, tsum_succ_mul_pow (hpow1 L), inv_pow, ← div_eq_mul_inv],
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  have hpow_sum : (∏ j : Fin L, w ^ (j.1 + 1)) * w ^ (L + 1) = w ^ ((L + 1) * (L + 2) / 2) := by
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
    have hexp := sum_fin_succ_eq_tri L; rw [Fin.sum_univ_castSucc, Fin.val_last] at hexp
    simpa only [Fin.val_castSucc] using congrArg (w ^ ·) hexp
  have hden_prod : (∏ j : Fin L, (1 - w ^ (j.1 + 1))) * (1 - w ^ (L + 1)) ^ 2 =
      TauCeti.qPochhammer w w (L + 1) * (1 - w ^ (L + 1)) := by
    rw [qPochhammer_diag_eq_fin_prod, Fin.prod_univ_castSucc, Fin.val_last]
    simp only [Fin.val_castSucc]; ring
  rw [mul_assoc, Finset.prod_div_distrib, div_mul_div_comm, hpow_sum, hden_prod]; ring

private lemma gen_uchimura_rhs_small {z w : ℂ}
    (hw : ‖w‖ < min (1 / 3 : ℝ) (1 / (2 * (‖z‖ + 2)))) :
    (∑' n : ℕ, (n + 1 : ℂ) * w ^ (n + 1) * TauCeti.qPochhammerInf (z * w ^ (n + 2)) w) =
      ∑' t, uchimuraKernel z w t := by
  have hw1 : ‖w‖ < 1 := hw.trans_le ((min_le_left _ _).trans (by norm_num))
  have hG_sum : Summable fun x : ℕ × (Σ L : ℕ, (Fin L → ℕ)) ↦
      uchimuraKernel z w (snocSigmaEquiv x) :=
    snocSigmaEquiv.summable_iff.mpr (uchimuraKernel_summable hw)
  have hprod :
      (∑' x : ℕ × (Σ L : ℕ, (Fin L → ℕ)), uchimuraKernel z w (snocSigmaEquiv x)) =
        ∑' n : ℕ, ∑' p : (Σ L : ℕ, (Fin L → ℕ)), uchimuraKernel z w (snocSigmaEquiv (n, p)) :=
    hG_sum.tsum_prod' fun n ↦ hG_sum.comp_injective fun _ _ h ↦ (Prod.ext_iff.mp h).2
  symm; rw [← Equiv.tsum_eq snocSigmaEquiv (uchimuraKernel z w), hprod]
  refine tsum_congr fun n ↦ ?_
  have hGn : Summable fun p : Σ L : ℕ, (Fin L → ℕ) ↦
      uchimuraKernel z w (snocSigmaEquiv (n, p)) :=
    hG_sum.comp_injective fun _ _ h ↦ (Prod.ext_iff.mp h).2
  have hsigma :
      (∑' p : Σ L : ℕ, (Fin L → ℕ), uchimuraKernel z w (snocSigmaEquiv (n, p))) =
        ∑' L : ℕ, ∑' k : Fin L → ℕ, uchimuraKernel z w (snocSigmaEquiv (n, ⟨L, k⟩)) :=
    hGn.tsum_sigma' fun L ↦ hGn.comp_injective sigma_mk_injective
  have heul := euler_qPochhammerInf_alt (z * w ^ (n + 1)) hw1
  rw [mul_assoc, ← pow_succ] at heul; rw [hsigma, ← heul, ← tsum_mul_left]
  refine tsum_congr fun L ↦ ?_
  have hpowj : ∀ j : Fin L, ‖w‖ ^ (j.1 + 1) < 1 := fun j ↦
    (pow_le_of_le_one (norm_nonneg w) hw1.le j.1.succ_ne_zero).trans_lt hw1
  have hU_norm : ∀ j : Fin L, Summable fun m : ℕ ↦ ‖w ^ ((j.1 + 1) * m)‖ := fun j ↦ by
    simpa [norm_pow, pow_mul] using
      summable_geometric_of_lt_one (pow_nonneg (norm_nonneg w) _) (hpowj j)
  have hK_fac : ∀ k : Fin L → ℕ, uchimuraKernel z w (snocSigmaEquiv (n, ⟨L, k⟩)) =
      ((n + 1 : ℂ) * (-(z * w ^ (n + 1))) ^ L * w ^ (L * (L + 1) / 2) * w ^ (n + 1)) *
        ∏ j : Fin L, w ^ ((j.1 + 1) * k j) := fun k ↦ by
    have hsnoc : snocSigmaEquiv (n, ⟨L, k⟩) = ⟨L, Fin.snoc k n⟩ := rfl
    rw [hsnoc]; dsimp only [uchimuraKernel]
    rw [Fin.sum_univ_castSucc, Fin.snoc_last, Fin.val_last]
    simp_rw [Fin.val_castSucc, snoc_castSucc_nat, mul_add, mul_one]
    rw [Finset.sum_add_distrib, sum_fin_succ_eq_tri_zero L, Finset.prod_pow_eq_pow_sum,
      neg_eq_neg_one_mul z, neg_eq_neg_one_mul (z * w ^ (n + 1)), mul_pow, mul_pow, mul_pow,
      ← pow_mul]
    simp_rw [mul_assoc, ← pow_add]
    rw [show ∑ x : Fin L, (x.1 + 1) * k x + L * (L + 1) / 2 + ((L + 1) * n + (L + 1)) =
        (n + 1) * L + ((L * L + L) / 2 + ((n + 1) + ∑ j : Fin L, (j.1 + 1) * k j)) by
      rw [show L * L + L = L * (L + 1) by ring]; ring]
    ring
  simp_rw [hK_fac, tsum_mul_left, ← TauCeti.prod_tsum_of_summable_norm hU_norm]
  have hprod_U :
      (∏ j : Fin L, ∑' m : ℕ, w ^ ((j.1 + 1) * m)) = (TauCeti.qPochhammer w w L)⁻¹ := by
    have hfac : ∀ j : Fin L, (∑' m : ℕ, w ^ ((j.1 + 1) * m)) = (1 - w ^ (j.1 + 1))⁻¹ := fun j ↦ by
      have hwj : ‖w ^ (j.1 + 1)‖ < 1 := by rw [norm_pow]; exact hpowj j
      simpa [pow_mul] using tsum_geometric_of_norm_lt_one hwj
    rw [Finset.prod_congr rfl (fun j _ ↦ hfac j), Finset.prod_inv_distrib,
      qPochhammer_diag_eq_fin_prod]
  rw [hprod_U]; ring

/-- **Equation `(4.12)`**: One-variable generalization of Uchimura's identity for all `‖q‖ < 1`
and `z : ℂ`. -/
theorem gen_uchimura_identity {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    (∑' n : ℕ, (-z) ^ n * q ^ ((n + 1) * (n + 2) / 2) /
        (TauCeti.qPochhammer q q (n + 1) * (1 - q ^ (n + 1)))) =
      ∑' n : ℕ, (n + 1 : ℂ) * q ^ (n + 1) * TauCeti.qPochhammerInf (z * q ^ (n + 2)) q := by
  set r : ℝ := min (1 / 3 : ℝ) (1 / (2 * (‖z‖ + 2))); set R : ℝ := (1 + max ‖q‖ r) / 2
  have hmax1 : max ‖q‖ r < 1 := max_lt hq ((min_le_left _ _).trans_lt (by norm_num))
  have hR0 : 0 ≤ R := by dsimp only [R]; linarith [le_max_left ‖q‖ r, norm_nonneg q]
  have hR1 : R < 1 := by dsimp only [R]; linarith
  have hrR : r ≤ R := by dsimp only [R]; linarith [le_max_right ‖q‖ r]
  exact eqOn_ball_of_eqOn_small_ball (lt_min (by norm_num) (by positivity)) hrR
    (gen_uchimura_lhs_diffOn z hR0 hR1) (gen_uchimura_rhs_diffOn z hR0 hR1) (fun w hw ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hw
      exact (gen_uchimura_lhs_small hw).trans (gen_uchimura_rhs_small hw).symm)
    q (by rw [Metric.mem_ball, dist_zero_right]; dsimp only [R]; linarith [le_max_left ‖q‖ r])

/-- **Equation `(4.11)`**: Second form of the generalized Uchimura identity. -/
theorem gen_uchimura_form2 {z q : ℂ} (hq : ‖q‖ < 1)
    (hz : ∀ k : ℕ, 1 ≤ k → 1 - z * q ^ k ≠ 0) :
    -(TauCeti.qPochhammerInf (z * q) q)⁻¹ *
        ∑' n : ℕ, (-z) ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) /
          (TauCeti.qPochhammer q q (n + 1) * (1 - q ^ (n + 1))) =
      ∑' n : ℕ, (n + 1 : ℂ) * z * q ^ (n + 1) / TauCeti.qPochhammer (z * q) q (n + 1) := by
  have hz' : ∀ k : ℕ, (z * q) * q ^ k ≠ 1 := fun k hk ↦ by
    rw [mul_assoc, ← pow_succ'] at hk; exact hz (k + 1) (by omega) (by rw [hk, sub_self])
  have hinf_ne := TauCeti.qPochhammerInf_ne_zero hq hz'
  have hid :=
    congrArg ((z * (TauCeti.qPochhammerInf (z * q) q)⁻¹) * ·) (gen_uchimura_identity hq z)
  have hL : (z * (TauCeti.qPochhammerInf (z * q) q)⁻¹) *
      (∑' n : ℕ, (-z) ^ n * q ^ ((n + 1) * (n + 2) / 2) /
        (TauCeti.qPochhammer q q (n + 1) * (1 - q ^ (n + 1)))) =
      -(TauCeti.qPochhammerInf (z * q) q)⁻¹ *
        ∑' n : ℕ, (-z) ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) /
          (TauCeti.qPochhammer q q (n + 1) * (1 - q ^ (n + 1))) := by
    rw [← tsum_mul_left, ← tsum_mul_left]; exact tsum_congr fun n ↦ by rw [pow_succ' (-z) n]; ring
  have hR : (z * (TauCeti.qPochhammerInf (z * q) q)⁻¹) *
      (∑' n : ℕ, (n + 1 : ℂ) * q ^ (n + 1) * TauCeti.qPochhammerInf (z * q ^ (n + 2)) q) =
      ∑' n : ℕ, (n + 1 : ℂ) * z * q ^ (n + 1) / TauCeti.qPochhammer (z * q) q (n + 1) := by
    rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    have hdiv := qPochhammerInf_mul_div_qPochhammer hq (n + 1) fun k _ h1 ↦
      hz (k + 1) (by omega) (by rw [h1, sub_self])
    rw [show n + 1 + 1 = n + 2 by omega] at hdiv; rw [← hdiv]; field_simp [hinf_ne]
  exact hL.symm.trans (hid.trans hR)

/-! ### Alternate Proof of Entry 2, Uchimura's Identity `(1.7)`, and Full-Domain Entry 2
`(1.2)` -/

/-- **Entry 2 of Ramanujan (`(1.2)`) for `‖a * q‖ < 1`** (second proof via differentiation with
respect to `c` and `gen_uchimura_form2`). -/
theorem entry_2_proof2 {a q : ℂ} (hq : ‖q‖ < 1) (haq : ‖a * q‖ < 1) :
    TauCeti.qPochhammerInf (a * q) q *
        ∑' n : ℕ, (n + 1 : ℂ) * a ^ (n + 1) * q ^ ((n + 1) ^ 2) /
          (TauCeti.qPochhammer q q (n + 1) * TauCeti.qPochhammer (a * q) q (n + 1)) =
      ∑' n : ℕ, (-1 : ℂ) ^ n * a ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) / (1 - q ^ (n + 1)) := by
  have hS : (TauCeti.qPochhammerInf (a * q) q)⁻¹ *
      (∑' n : ℕ, (-a) ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) / (1 - q ^ (n + 1))) =
      -(∑' n : ℕ, (n + 1 : ℂ) * a ^ (n + 1) * q ^ ((n + 1) ^ 2) /
        (TauCeti.qPochhammer q q (n + 1) * TauCeti.qPochhammer (a * q) q (n + 1))) := by
    linear_combination simplified_lhs_eq_rhs_diff_c_at_one hq haq -
      gen_uchimura_form2 hq (fun _ ↦ one_sub_pow_ne_of_lt hq haq)
  have hmul := congrArg (TauCeti.qPochhammerInf (a * q) q * ·) hS
  rw [← mul_assoc, mul_inv_cancel₀ (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq haq),
    one_mul, mul_neg] at hmul
  rw [neg_eq_iff_eq_neg.mp hmul.symm, ← tsum_neg]; refine tsum_congr fun n ↦ ?_
  rw [← neg_div, neg_eq_neg_one_mul a, mul_pow, pow_succ (-1 : ℂ) n]; ring

/-- **Uchimura's identity (`(1.7)`)** for `‖q‖ < 1`. -/
theorem uchimura_identity {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (n + 1 : ℂ) * q ^ (n + 1) * TauCeti.qPochhammerInf (q ^ (n + 2)) q) =
        (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1) * (n + 2) / 2) /
          ((1 - q ^ (n + 1)) * TauCeti.qPochhammer q q (n + 1))) ∧
      (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1) * (n + 2) / 2) /
          ((1 - q ^ (n + 1)) * TauCeti.qPochhammer q q (n + 1))) =
        ∑' n : ℕ, q ^ (n + 1) / (1 - q ^ (n + 1)) :=
  ⟨by simpa only [one_mul, mul_comm (1 - q ^ _) (TauCeti.qPochhammer q q _)] using
      (gen_uchimura_identity hq 1).symm, kluyver_identity hq⟩

/-- **Entry 2 of Ramanujan (`(1.2)`)**: full-domain analytic continuation of `entry_2_proof2` to
all `a` satisfying `1 - a * q ^ k ≠ 0` for `1 ≤ k`. -/
theorem entry_2 {a q : ℂ} (hq : ‖q‖ < 1) (ha : ∀ k : ℕ, 1 ≤ k → 1 - a * q ^ k ≠ 0) :
    TauCeti.qPochhammerInf (a * q) q *
        ∑' n : ℕ, (n + 1 : ℂ) * a ^ (n + 1) * q ^ ((n + 1) ^ 2) /
          (TauCeti.qPochhammer q q (n + 1) * TauCeti.qPochhammer (a * q) q (n + 1)) =
      ∑' n : ℕ, (-1 : ℂ) ^ n * a ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) / (1 - q ^ (n + 1)) := by
  by_cases haq : ‖a * q‖ < 1
  · exact entry_2_proof2 hq haq
  have hqnorm_pos : 0 < ‖q‖ :=
    norm_pos_iff.mpr fun hq' ↦ by rw [hq', mul_zero, norm_zero] at haq; exact haq one_pos
  set R : ℝ := ‖a‖ + 1; set r : ℝ := min R (1 / (2 * ‖q‖))
  obtain ⟨Lq, hLq_pos, hLq⟩ :=
    exists_pos_le_norm_qPochhammer hq (mul_pow_ne_one_of_norm_lt_one hq hq)
  let f : ℕ → ℂ → ℂ := fun n w ↦ (n + 1 : ℂ) * w ^ (n + 1) * q ^ ((n + 1) ^ 2) /
    TauCeti.qPochhammer q q (n + 1) * TauCeti.qPochhammerInf (w * q ^ (n + 2)) q
  let g : ℕ → ℂ → ℂ := fun n w ↦
    (-1 : ℂ) ^ n * w ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) / (1 - q ^ (n + 1))
  set E2 : ℝ := (1 + R) * Real.exp (‖q‖ * R / (1 - ‖q‖))
  have hF_diff : DifferentiableOn ℂ (fun w ↦ ∑' n : ℕ, f n w) (Metric.ball 0 R) := by
    refine differentiableOn_tsum_of_dominated Metric.isOpen_ball
      ((summable_pow_mul_tri (norm_nonneg q) hq (2 * R) (by positivity)).mul_left (E2 / Lq))
      (fun n ↦ (((((differentiable_id.pow (n + 1)).const_mul (n + 1 : ℂ)).mul_const
        (q ^ ((n + 1) ^ 2))).div_const (TauCeti.qPochhammer q q (n + 1))).mul
        ((TauCeti.differentiable_qPochhammerInf_left hq).comp
          (differentiable_id.mul_const _))).differentiableOn) fun n w hw ↦ ?_
    have hwR := norm_le_of_mem_ball_zero hw
    have hwqn : ‖w * q ^ (n + 2)‖ ≤ R := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg w) (pow_le_one₀ (norm_nonneg q) hq.le)).trans hwR
    have hnum : ((n + 1 : ℕ) : ℝ) * ‖w‖ ^ (n + 1) * ‖q‖ ^ ((n + 1) ^ 2) ≤
        (2 : ℝ) ^ (n + 1) * R ^ (n + 1) * ‖q‖ ^ ((n + 1) * (n + 2) / 2) :=
      mul_le_mul (mul_le_mul (nat_add_one_le_two_pow n) (pow_le_pow_left₀ (norm_nonneg w) hwR _)
        (by positivity) (by positivity)) (pow_le_pow_of_le_one (norm_nonneg q) hq.le
        (tri_le_sq (n + 1))) (by positivity) (by positivity)
    dsimp only [f]; rw [norm_mul, norm_div, norm_mul, norm_mul, norm_pow, norm_pow,
      ← Nat.cast_add_one, Complex.norm_natCast]
    exact (mul_le_mul (div_le_div₀ (by positivity) hnum hLq_pos (hLq _))
      (norm_qPochhammerInf_le_of_le le_rfl hq hwqn) (norm_nonneg _)
      (by positivity)).trans_eq (by dsimp only [E2]; rw [mul_pow]; ring)
  have hG_diff : DifferentiableOn ℂ (fun w ↦ ∑' n : ℕ, g n w) (Metric.ball 0 R) := by
    refine differentiableOn_tsum_of_dominated Metric.isOpen_ball
      ((summable_pow_mul_tri (norm_nonneg q) hq R (by positivity)).mul_left (1 - ‖q‖)⁻¹)
      (fun n ↦ ((((differentiable_id.pow (n + 1)).const_mul ((-1 : ℂ) ^ n)).mul_const
        (q ^ ((n + 1) * (n + 2) / 2))).div_const (1 - q ^ (n + 1))).differentiableOn)
      fun n w hw ↦ ?_
    have hwR := norm_le_of_mem_ball_zero hw
    dsimp only [g]; rw [norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul, norm_pow, norm_pow]
    have hnum : ‖w‖ ^ (n + 1) * ‖q‖ ^ ((n + 1) * (n + 2) / 2) ≤
        R ^ (n + 1) * ‖q‖ ^ ((n + 1) * (n + 2) / 2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg w) hwR _) (by positivity)
    exact (div_le_div₀ (by positivity) hnum (sub_pos.mpr hq)
      (norm_one_sub_pow_ge_of_le hq le_rfl n)).trans_eq (by ring)
  have hfac : ∀ w : ℂ, (∀ k : ℕ, 1 ≤ k → 1 - w * q ^ k ≠ 0) →
      (∑' n : ℕ, f n w) = TauCeti.qPochhammerInf (w * q) q *
        ∑' n : ℕ, (n + 1 : ℂ) * w ^ (n + 1) * q ^ ((n + 1) ^ 2) /
          (TauCeti.qPochhammer q q (n + 1) * TauCeti.qPochhammer (w * q) q (n + 1)) :=
    fun w hw ↦ by
    rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    have hw_ne : ∀ k < n + 1, w * q ^ (k + 1) ≠ 1 := fun k _ h1 ↦
      hw (k + 1) (by omega) (by rw [h1, sub_self])
    have hwqn : TauCeti.qPochhammer (w * q) q (n + 1) ≠ 0 := TauCeti.qPochhammer_ne_zero_iff.mpr
      fun k hk ↦ by rw [mul_assoc, ← pow_succ']; exact hw_ne k hk
    have hdiv := qPochhammerInf_mul_div_qPochhammer hq (n + 1) hw_ne
    rw [show n + 1 + 1 = n + 2 by omega] at hdiv; dsimp only [f]; rw [← hdiv]; field_simp [hwqn]
  have heq_small : ∀ w ∈ Metric.ball (0 : ℂ) r, (∑' n : ℕ, f n w) = ∑' n : ℕ, g n w :=
    fun w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hwq : ‖w * q‖ < 1 := by
      rw [norm_mul]; exact (mul_lt_mul_of_pos_right (hw.trans_le (min_le_right _ _))
        hqnorm_pos).trans (by field_simp [hqnorm_pos.ne']; norm_num)
    rw [hfac w (fun _ ↦ one_sub_pow_ne_of_lt hq hwq)]; exact entry_2_proof2 hq hwq
  have heq_a := eqOn_ball_of_eqOn_small_ball (lt_min (by positivity) (by positivity))
    (min_le_left _ _) hF_diff hG_diff heq_small a
    (by rw [Metric.mem_ball, dist_zero_right]; linarith)
  rw [hfac a ha] at heq_a; exact heq_a

end Papers.arxiv_2011_07767
