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

public import Papers.arxiv_2011_07767.RankGenerating

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# First Proof of Ramanujan's Entry 2 for `‖a * q‖ < 1`

This module formalizes the first proof of Ramanujan's Entry 2 from Section 4.3 of
`arXiv:2011.07767` in the convergence region `‖a * q‖ < 1` under standard Lean axioms:

- **Termwise differentiation of Andrews's identity (`diff_thm_2_3_wrt_z`, `(4.1)`)**:
  Differentiates `theorem_2_3` with respect to `z` via `hasDerivAt_tsum_of_isPreconnected`
  on a small disk around `z`, and specializes `z = 1` in `diff_thm_2_3_at_one` (`(4.2)`).
- **LHS simplification (`simplified_lhs_post_vanHamme`, `(4.3)`, and
  `simplified_lhs_diff_at_one`, `(4.6)`)**:
  Applies `vanHamme_finite_sum` (`(3.3)`), interchanges summation, applies `madhya_heine_limit`
  (`(4.5)`), reindexes `r + t = s`, and evaluates the inner sum via `andrews_finite_durfee_sum`
  (`(3.6)`).
- **RHS simplification and Entry 2 (`simplified_rhs_diff_at_one`, `(4.7)`, and
  `entry_2_proof1`)**:
  Applies `qBinomial_tsum` (`(3.1)`) and `vanHamme_finite_sum`, equates both sides at `c = a`,
  cancels `(1 - q ^ (n + 1))`, and simplifies via `euler_qPochhammerInf_alt` (`(3.2)`).

## Main declarations

- `Papers.«arxiv-2011.07767».diff_thm_2_3_wrt_z`
- `Papers.«arxiv-2011.07767».diff_thm_2_3_at_one`
- `Papers.«arxiv-2011.07767».simplified_lhs_post_vanHamme`
- `Papers.«arxiv-2011.07767».simplified_lhs_diff_at_one`
- `Papers.«arxiv-2011.07767».simplified_rhs_diff_at_one`
- `Papers.«arxiv-2011.07767».entry_2_proof1`

## Source correspondence

Source file: `main.tex`:
- Section 4.3 (`L676–805`): eqs. `(4.1)`, `(4.2)`, `(4.3)`, `(4.6)`, `(4.7)`, and Entry 2
  (`(1.2)`).
-/

public section

namespace Papers.arxiv_2011_07767

/-! ### Auxiliary arithmetic, derivative, and summability helpers -/

private lemma nat_add_one_le_two_pow (n : ℕ) : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
    calc ((n + 1 + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      _ ≤ (2 : ℝ) ^ (n + 1) + (2 : ℝ) ^ (n + 1) := add_le_add ih h1
      _ = (2 : ℝ) ^ (n + 1 + 1) := by rw [pow_succ]; ring

private lemma tri_le_sq (n : ℕ) : n * (n + 1) / 2 ≤ n ^ 2 :=
  Nat.div_le_of_le_mul (by nlinarith)

private lemma tri_add_eq (r t : ℕ) :
    (r + 1) * (r + 2) / 2 + (r + 1) * t + t * (t + 1) / 2 =
      (r + t + 1) * (r + t + 2) / 2 := by
  have h1 : 2 ∣ (r + 1) * (r + 2) := (Nat.even_mul_succ_self (r + 1)).two_dvd
  have h2 : 2 ∣ t * (t + 1) := (Nat.even_mul_succ_self t).two_dvd
  refine Nat.eq_div_of_mul_eq_right (by norm_num) ?_
  have ha : 2 * ((r + 1) * (r + 2) / 2) = (r + 1) * (r + 2) := Nat.mul_div_cancel' h1
  have hb : 2 * (t * (t + 1) / 2) = t * (t + 1) := Nat.mul_div_cancel' h2
  calc 2 * ((r + 1) * (r + 2) / 2 + (r + 1) * t + t * (t + 1) / 2)
      = 2 * ((r + 1) * (r + 2) / 2) + 2 * ((r + 1) * t) + 2 * (t * (t + 1) / 2) := by ring
    _ = (r + 1) * (r + 2) + 2 * ((r + 1) * t) + t * (t + 1) := by rw [ha, hb]
    _ = (r + t + 1) * (r + t + 2) := by ring

private lemma norm_sum_q_div_one_sub_le {q w : ℂ} {L : ℝ} (hq : ‖q‖ < 1) (hL : 0 < L)
    (hw : ∀ k : ℕ, L ≤ ‖1 - w * q ^ (k + 1)‖) (n : ℕ) :
    ‖∑ r ∈ Finset.Icc 1 (n + 1), q ^ r / (1 - w * q ^ r)‖ ≤ (L * (1 - ‖q‖))⁻¹ := by
  have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  have hterm : ∀ r ∈ Finset.Icc 1 (n + 1), ‖q ^ r / (1 - w * q ^ r)‖ ≤ ‖q‖ ^ r / L := by
    intro r hr
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hr).1
    rw [norm_div, norm_pow]
    exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg q) _) hL (hw k)
  have hgeom : (∑ r ∈ Finset.Icc 1 (n + 1), ‖q‖ ^ r) ≤ (1 - ‖q‖)⁻¹ :=
    sum_le_hasSum (Finset.Icc 1 (n + 1)) (fun r _ ↦ pow_nonneg (norm_nonneg q) r)
      (hasSum_geometric_of_lt_one (norm_nonneg q) hq)
  calc ‖∑ r ∈ Finset.Icc 1 (n + 1), q ^ r / (1 - w * q ^ r)‖
      ≤ ∑ r ∈ Finset.Icc 1 (n + 1), ‖q ^ r / (1 - w * q ^ r)‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ Finset.Icc 1 (n + 1), ‖q‖ ^ r / L := Finset.sum_le_sum hterm
    _ = (∑ r ∈ Finset.Icc 1 (n + 1), ‖q‖ ^ r) / L := (Finset.sum_div _ _ _).symm
    _ ≤ (1 - ‖q‖)⁻¹ / L := div_le_div_of_nonneg_right hgeom hL.le
    _ = (L * (1 - ‖q‖))⁻¹ := by rw [div_eq_mul_inv, mul_inv, mul_comm]

private lemma qBinom_mul_one_sub_pow_div {K : Type*} [Field K] (q : K) (s r : ℕ)
    (hs : 1 - q ^ (s + 1) ≠ 0) (hr : 1 - q ^ (r + 1) ≠ 0) :
    QAnalogue.qBinom q s r / (1 - q ^ (r + 1)) =
      QAnalogue.qBinom q (s + 1) (r + 1) / (1 - q ^ (s + 1)) := by
  have hrel : QAnalogue.qBinom q (s + 1) (r + 1) * (1 - q ^ (r + 1)) =
      QAnalogue.qBinom q s r * (1 - q ^ (s + 1)) := by
    calc QAnalogue.qBinom q (s + 1) (r + 1) * (1 - q ^ (r + 1))
        = QAnalogue.qBinom q (s + 1) (r + 1) * ((1 - q) * QAnalogue.qInt q (r + 1)) := by
            rw [QAnalogue.one_sub_mul_qInt]
      _ = (1 - q) * (QAnalogue.qBinom q (s + 1) (r + 1) * QAnalogue.qInt q (r + 1)) := by ring
      _ = (1 - q) * (QAnalogue.qInt q (s + 1) * QAnalogue.qBinom q s r) := by
            rw [QAnalogue.qBinom_succ_mul_qInt]
      _ = QAnalogue.qBinom q s r * ((1 - q) * QAnalogue.qInt q (s + 1)) := by ring
      _ = QAnalogue.qBinom q s r * (1 - q ^ (s + 1)) := by rw [QAnalogue.one_sub_mul_qInt]
  rw [div_eq_div_iff hr hs]
  exact hrel.symm

private lemma hasDerivAt_qPochhammer_mul (q w : ℂ) (n : ℕ)
    (hw : ∀ r ∈ Finset.Icc 1 n, 1 - w * q ^ r ≠ 0) :
    HasDerivAt (fun u ↦ TauCeti.qPochhammer (u * q) q n)
      (-TauCeti.qPochhammer (w * q) q n *
        ∑ r ∈ Finset.Icc 1 n, q ^ r / (1 - w * q ^ r)) w := by
  induction n with
  | zero =>
    simp only [TauCeti.qPochhammer_zero, Finset.Icc_eq_empty_of_lt (by omega : 1 > 0),
      Finset.sum_empty, mul_zero]
    exact hasDerivAt_const w 1
  | succ n ih =>
    have hwn : ∀ r ∈ Finset.Icc 1 n, 1 - w * q ^ r ≠ 0 := fun r hr ↦
      hw r (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1,
        (Finset.mem_Icc.mp hr).2.trans (Nat.le_succ n)⟩)
    have hn1 : 1 - w * q ^ (n + 1) ≠ 0 :=
      hw (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hfac : HasDerivAt (fun u : ℂ ↦ 1 - u * q ^ (n + 1)) (-(q ^ (n + 1))) w := by
      have h0 := ((hasDerivAt_id' w).mul_const (q ^ (n + 1))).const_sub (1 : ℂ)
      rwa [one_mul] at h0
    have hprod := (ih hwn).mul hfac
    have hfun : (fun u ↦ TauCeti.qPochhammer (u * q) q (n + 1)) =
        (fun u ↦ TauCeti.qPochhammer (u * q) q n) * fun u ↦ 1 - u * q ^ (n + 1) := by
      ext u; dsimp; rw [TauCeti.qPochhammer_succ, mul_assoc, ← pow_succ']
    rw [hfun]
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
    have hderiv :
        (-TauCeti.qPochhammer (w * q) q n * ∑ r ∈ Finset.Icc 1 n, q ^ r / (1 - w * q ^ r)) *
            (1 - w * q ^ (n + 1)) +
          TauCeti.qPochhammer (w * q) q n * -(q ^ (n + 1)) =
          -TauCeti.qPochhammer (w * q) q (n + 1) *
            ∑ r ∈ Finset.Icc 1 (n + 1), q ^ r / (1 - w * q ^ r) := by
      rw [hIcc, Finset.sum_insert hnotmem, TauCeti.qPochhammer_succ, mul_assoc w q (q ^ n),
        ← pow_succ']
      field_simp [hn1]; ring
    exact hderiv ▸ hprod

private lemma exists_pos_le_norm_qPochhammer_ball {q z : ℂ} {L : ℝ} (hq : ‖q‖ < 1)
    (hL_pos : 0 < L) (hL : ∀ k : ℕ, L ≤ ‖1 - z * q * q ^ k‖) :
    ∃ Lw : ℝ, 0 < Lw ∧
      (∀ w ∈ Metric.ball z (L / 2), ∀ k : ℕ, L / 2 ≤ ‖1 - w * q ^ (k + 1)‖) ∧
      (∀ w ∈ Metric.ball z (L / 2), ∀ n : ℕ, Lw ≤ ‖TauCeti.qPochhammer (w * q) q (n + 1)‖) := by
  set R : ℝ := ‖z‖ + L / 2
  have hw_bd : ∀ w ∈ Metric.ball z (L / 2), ‖w‖ ≤ R := fun w hw ↦ by
    have hlt : ‖w - z‖ < L / 2 := by simpa only [dist_eq_norm] using Metric.mem_ball.mp hw
    calc ‖w‖ = ‖z + (w - z)‖ := by ring_nf
      _ ≤ ‖z‖ + ‖w - z‖ := norm_add_le _ _
      _ ≤ ‖z‖ + L / 2 := by gcongr
  have hw_fac : ∀ w ∈ Metric.ball z (L / 2), ∀ k : ℕ, L / 2 ≤ ‖1 - w * q ^ (k + 1)‖ := by
    intro w hw k
    have hlt : ‖w - z‖ < L / 2 := by simpa only [dist_eq_norm] using Metric.mem_ball.mp hw
    have hdiff : ‖(1 - z * q * q ^ k) - (1 - w * q ^ (k + 1))‖ < L / 2 := by
      rw [show (1 - z * q * q ^ k) - (1 - w * q ^ (k + 1)) = (w - z) * q ^ (k + 1) by
        rw [pow_succ']; ring, norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hlt
    have htri : ‖1 - z * q * q ^ k‖ - ‖1 - w * q ^ (k + 1)‖ ≤
        ‖(1 - z * q * q ^ k) - (1 - w * q ^ (k + 1))‖ :=
      norm_sub_norm_le _ _
    linarith [hL k]
  have htend_K : Filter.Tendsto (fun K : ℕ ↦ R * ‖q‖ ^ K) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).const_mul R
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    (htend_K.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  obtain ⟨Lh, hLh_pos, hLh⟩ := exists_pos_le_norm_qPochhammer_of_norm_le_half hq
  set mL : ℝ := min 1 (L / 2)
  have hmL_pos : 0 < mL := lt_min one_pos (half_pos hL_pos)
  have hmL_le1 : mL ≤ 1 := min_le_left _ _
  refine ⟨min (mL ^ K) (mL ^ K * Lh),
    lt_min (pow_pos hmL_pos K) (mul_pos (pow_pos hmL_pos K) hLh_pos), hw_fac, ?_⟩
  intro w hw n
  have hprod_le : ∀ M : ℕ, mL ^ M ≤ ‖TauCeti.qPochhammer (w * q) q M‖ := fun M ↦ by
    rw [TauCeti.qPochhammer_def, norm_prod]
    calc mL ^ M = ∏ _j ∈ Finset.range M, mL := by simp
      _ ≤ ∏ j ∈ Finset.range M, ‖1 - w * q * q ^ j‖ := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ hmL_pos.le) fun j _ ↦ ?_
        rw [mul_assoc, ← pow_succ']
        exact (min_le_right 1 (L / 2)).trans (hw_fac w hw j)
  by_cases hle : n + 1 ≤ K
  · exact (min_le_left _ _).trans
      ((pow_le_pow_of_le_one hmL_pos.le hmL_le1 hle).trans (hprod_le (n + 1)))
  · have hK_le : K ≤ n + 1 := Nat.le_of_not_ge hle
    have hadd := TauCeti.qPochhammer_add (w * q) q K (n + 1 - K)
    rw [Nat.add_sub_cancel' hK_le] at hadd
    rw [hadd, norm_mul]
    have htail_norm : ‖w * q * q ^ K‖ ≤ 1 / 2 := by
      rw [mul_assoc, ← pow_succ', norm_mul, norm_pow]
      calc ‖w‖ * ‖q‖ ^ (K + 1) ≤ R * ‖q‖ ^ (K + 1) :=
            mul_le_mul_of_nonneg_right (hw_bd w hw) (pow_nonneg (norm_nonneg q) _)
        _ ≤ 1 / 2 := hK (K + 1) (Nat.le_succ K)
    exact (min_le_right _ _).trans
      (mul_le_mul (hprod_le K) (hLh _ htail_norm _) hLh_pos.le (norm_nonneg _))

private lemma hasDerivAt_diff_lhs_term {c q w : ℂ} (n : ℕ)
    (hw_ne : ∀ r ∈ Finset.Icc 1 (n + 1), 1 - w * q ^ r ≠ 0)
    (hPw_ne : TauCeti.qPochhammer (w * q) q (n + 1) ≠ 0)
    (hcqn_ne : TauCeti.qPochhammer (c * q) q (n + 1) ≠ 0) :
    HasDerivAt (fun u : ℂ ↦ u ^ (n + 1) * c ^ (n + 1) * q ^ ((n + 1) ^ 2) /
        (TauCeti.qPochhammer (u * q) q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1)))
      (w ^ n * c ^ (n + 1) * q ^ ((n + 1) ^ 2) /
        (TauCeti.qPochhammer (w * q) q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1)) *
        ((n + 1 : ℂ) + ∑ r ∈ Finset.Icc 1 (n + 1), w * q ^ r / (1 - w * q ^ r))) w := by
  have hP := hasDerivAt_qPochhammer_mul q w (n + 1) hw_ne
  have hnum : HasDerivAt (fun u : ℂ ↦ u ^ (n + 1) * (c ^ (n + 1) * q ^ ((n + 1) ^ 2)))
      (((n + 1 : ℕ) : ℂ) * w ^ n * (c ^ (n + 1) * q ^ ((n + 1) ^ 2))) w := by
    simpa only [Nat.add_sub_cancel] using
      (hasDerivAt_pow (n + 1) w).mul_const (c ^ (n + 1) * q ^ ((n + 1) ^ 2))
  have hden := hP.mul_const (TauCeti.qPochhammer (c * q) q (n + 1))
  have hdiv := hnum.div hden (mul_ne_zero hPw_ne hcqn_ne)
  have hfun :
      ((fun u : ℂ ↦ u ^ (n + 1) * (c ^ (n + 1) * q ^ ((n + 1) ^ 2))) /
        fun u : ℂ ↦
          TauCeti.qPochhammer (u * q) q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1)) =
      fun u : ℂ ↦ u ^ (n + 1) * c ^ (n + 1) * q ^ ((n + 1) ^ 2) /
        (TauCeti.qPochhammer (u * q) q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1)) := by
    ext u; dsimp; ring
  rw [hfun] at hdiv
  have hmul_sum : w * (∑ r ∈ Finset.Icc 1 (n + 1), q ^ r / (1 - w * q ^ r)) =
      ∑ r ∈ Finset.Icc 1 (n + 1), w * q ^ r / (1 - w * q ^ r) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by rw [mul_div_assoc']
  have hval :
      (((n + 1 : ℕ) : ℂ) * w ^ n * (c ^ (n + 1) * q ^ ((n + 1) ^ 2)) *
          (TauCeti.qPochhammer (w * q) q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1)) -
        w ^ (n + 1) * (c ^ (n + 1) * q ^ ((n + 1) ^ 2)) *
          ((-TauCeti.qPochhammer (w * q) q (n + 1) *
            ∑ r ∈ Finset.Icc 1 (n + 1), q ^ r / (1 - w * q ^ r)) *
            TauCeti.qPochhammer (c * q) q (n + 1))) /
        (TauCeti.qPochhammer (w * q) q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1)) ^ 2 =
        w ^ n * c ^ (n + 1) * q ^ ((n + 1) ^ 2) /
          (TauCeti.qPochhammer (w * q) q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1)) *
          ((n + 1 : ℂ) + ∑ r ∈ Finset.Icc 1 (n + 1), w * q ^ r / (1 - w * q ^ r)) := by
    rw [← hmul_sum, Nat.cast_add_one, pow_succ w n]
    field_simp [hPw_ne, hcqn_ne]; ring
  exact hval ▸ hdiv

private lemma hasDerivAt_diff_rhs_term {c q w : ℂ} (n : ℕ)
    (hw_ne : ∀ r ∈ Finset.Icc 1 (n + 1), 1 - w * q ^ r ≠ 0)
    (hPw_ne : TauCeti.qPochhammer (w * q) q (n + 1) ≠ 0) :
    HasDerivAt (fun u : ℂ ↦ u * (c * q) ^ (n + 1) / TauCeti.qPochhammer (u * q) q (n + 1))
      ((c * q) ^ (n + 1) / TauCeti.qPochhammer (w * q) q (n + 1) *
        (1 + ∑ r ∈ Finset.Icc 1 (n + 1), w * q ^ r / (1 - w * q ^ r))) w := by
  have hP := hasDerivAt_qPochhammer_mul q w (n + 1) hw_ne
  have hnum : HasDerivAt (fun u : ℂ ↦ u * (c * q) ^ (n + 1)) ((c * q) ^ (n + 1)) w := by
    have h0 := (hasDerivAt_id' w).mul_const ((c * q) ^ (n + 1))
    rwa [one_mul] at h0
  have hdiv := hnum.div hP hPw_ne
  have hfun :
      ((fun u : ℂ ↦ u * (c * q) ^ (n + 1)) / fun u : ℂ ↦ TauCeti.qPochhammer (u * q) q (n + 1)) =
      fun u : ℂ ↦ u * (c * q) ^ (n + 1) / TauCeti.qPochhammer (u * q) q (n + 1) := rfl
  rw [hfun] at hdiv
  have hmul_sum : w * (∑ r ∈ Finset.Icc 1 (n + 1), q ^ r / (1 - w * q ^ r)) =
      ∑ r ∈ Finset.Icc 1 (n + 1), w * q ^ r / (1 - w * q ^ r) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by rw [mul_div_assoc']
  have hval :
      ((c * q) ^ (n + 1) * TauCeti.qPochhammer (w * q) q (n + 1) -
          w * (c * q) ^ (n + 1) *
            (-TauCeti.qPochhammer (w * q) q (n + 1) *
              ∑ r ∈ Finset.Icc 1 (n + 1), q ^ r / (1 - w * q ^ r))) /
        TauCeti.qPochhammer (w * q) q (n + 1) ^ 2 =
        (c * q) ^ (n + 1) / TauCeti.qPochhammer (w * q) q (n + 1) *
          (1 + ∑ r ∈ Finset.Icc 1 (n + 1), w * q ^ r / (1 - w * q ^ r)) := by
    rw [← hmul_sum]
    field_simp [hPw_ne]; ring
  exact hval ▸ hdiv

private lemma summable_diff_lhs_first {c q : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1) :
    Summable fun n : ℕ ↦ (n + 1 : ℂ) * c ^ (n + 1) * q ^ ((n + 1) ^ 2) /
      (TauCeti.qPochhammer q q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1)) := by
  obtain ⟨Lq, hLq_pos, hLq⟩ :=
    exists_pos_le_norm_qPochhammer hq (mul_pow_ne_one_of_norm_lt_one hq hq)
  obtain ⟨Lcq, hLcq_pos, hLcq⟩ :=
    exists_pos_le_norm_qPochhammer hq (mul_pow_ne_one_of_norm_lt_one hq hcq)
  refine Summable.of_norm_bounded
    ((summable_pow_mul_tri (norm_nonneg q) hq (2 * ‖c‖) (by positivity)).mul_left
      (1 / (Lq * Lcq))) fun n ↦ ?_
  rw [norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow,
    show (n + 1 : ℂ) = ((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
  have h1 : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n + 1) := nat_add_one_le_two_pow n
  have h2 : ‖q‖ ^ ((n + 1) ^ 2) ≤ ‖q‖ ^ ((n + 1) * (n + 2) / 2) :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (tri_le_sq (n + 1))
  have hden : Lq * Lcq ≤ ‖TauCeti.qPochhammer q q (n + 1)‖ *
      ‖TauCeti.qPochhammer (c * q) q (n + 1)‖ :=
    mul_le_mul (hLq _) (hLcq _) hLcq_pos.le (norm_nonneg _)
  calc ((n + 1 : ℕ) : ℝ) * ‖c‖ ^ (n + 1) * ‖q‖ ^ ((n + 1) ^ 2) /
          (‖TauCeti.qPochhammer q q (n + 1)‖ * ‖TauCeti.qPochhammer (c * q) q (n + 1)‖)
      ≤ ((2 : ℝ) ^ (n + 1) * ‖c‖ ^ (n + 1) * ‖q‖ ^ ((n + 1) * (n + 2) / 2)) / (Lq * Lcq) :=
        div_le_div₀ (by positivity) (by gcongr) (mul_pos hLq_pos hLcq_pos) hden
    _ = (1 / (Lq * Lcq)) * ((2 * ‖c‖) ^ (n + 1) * ‖q‖ ^ ((n + 1) * (n + 2) / 2)) := by
        rw [mul_pow]; ring

private lemma summable_diff_lhs_second {c q : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1) :
    Summable fun n : ℕ ↦ c ^ (n + 1) * q ^ ((n + 1) ^ 2) /
      (TauCeti.qPochhammer q q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1)) *
      ∑ r ∈ Finset.Icc 1 (n + 1), q ^ r / (1 - q ^ r) := by
  obtain ⟨Lq, hLq_pos, hLq⟩ :=
    exists_pos_le_norm_qPochhammer hq (mul_pow_ne_one_of_norm_lt_one hq hq)
  obtain ⟨Lcq, hLcq_pos, hLcq⟩ :=
    exists_pos_le_norm_qPochhammer hq (mul_pow_ne_one_of_norm_lt_one hq hcq)
  have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  have h1q_bd : ∀ k : ℕ, 1 - ‖q‖ ≤ ‖1 - (1 : ℂ) * q ^ (k + 1)‖ := fun k ↦ by
    rw [one_mul, pow_succ']; exact norm_one_sub_mul_pow_ge hq le_rfl k
  refine Summable.of_norm_bounded
    ((summable_pow_mul_tri (norm_nonneg q) hq ‖c‖ (norm_nonneg c)).mul_left
      (((1 - ‖q‖) * (1 - ‖q‖))⁻¹ / (Lq * Lcq))) fun n ↦ ?_
  rw [norm_mul, norm_div, norm_mul, norm_mul, norm_pow, norm_pow]
  have hsum_bd : ‖∑ r ∈ Finset.Icc 1 (n + 1), q ^ r / (1 - q ^ r)‖ ≤
      ((1 - ‖q‖) * (1 - ‖q‖))⁻¹ := by
    simpa only [one_mul] using norm_sum_q_div_one_sub_le hq h1q h1q_bd n
  have hq_tri : ‖q‖ ^ ((n + 1) ^ 2) ≤ ‖q‖ ^ ((n + 1) * (n + 2) / 2) :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (tri_le_sq (n + 1))
  have hden : Lq * Lcq ≤ ‖TauCeti.qPochhammer q q (n + 1)‖ *
      ‖TauCeti.qPochhammer (c * q) q (n + 1)‖ :=
    mul_le_mul (hLq _) (hLcq _) hLcq_pos.le (norm_nonneg _)
  calc ‖c‖ ^ (n + 1) * ‖q‖ ^ ((n + 1) ^ 2) /
          (‖TauCeti.qPochhammer q q (n + 1)‖ * ‖TauCeti.qPochhammer (c * q) q (n + 1)‖) *
          ‖∑ r ∈ Finset.Icc 1 (n + 1), q ^ r / (1 - q ^ r)‖
      ≤ (‖c‖ ^ (n + 1) * ‖q‖ ^ ((n + 1) * (n + 2) / 2) / (Lq * Lcq)) *
          ((1 - ‖q‖) * (1 - ‖q‖))⁻¹ :=
        mul_le_mul (div_le_div₀ (by positivity) (by gcongr) (mul_pos hLq_pos hLcq_pos) hden)
          hsum_bd (norm_nonneg _) (by positivity)
    _ = (((1 - ‖q‖) * (1 - ‖q‖))⁻¹ / (Lq * Lcq)) *
          (‖c‖ ^ (n + 1) * ‖q‖ ^ ((n + 1) * (n + 2) / 2)) := by ring

private lemma summable_diff_rhs_first {c q : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1) :
    Summable fun n : ℕ ↦ (c * q) ^ (n + 1) / TauCeti.qPochhammer q q (n + 1) := by
  obtain ⟨Lq, hLq_pos, hLq⟩ :=
    exists_pos_le_norm_qPochhammer hq (mul_pow_ne_one_of_norm_lt_one hq hq)
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg _) hcq).mul_left (‖c * q‖ / Lq)) fun n ↦ ?_
  rw [norm_div, norm_pow, pow_succ']
  calc ‖c * q‖ * ‖c * q‖ ^ n / ‖TauCeti.qPochhammer q q (n + 1)‖
      ≤ ‖c * q‖ * ‖c * q‖ ^ n / Lq := div_le_div_of_nonneg_left (by positivity) hLq_pos (hLq _)
    _ = ‖c * q‖ / Lq * ‖c * q‖ ^ n := by ring

private lemma summable_diff_rhs_second {c q : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1) :
    Summable fun n : ℕ ↦ (c * q) ^ (n + 1) / TauCeti.qPochhammer q q (n + 1) *
      ∑ r ∈ Finset.Icc 1 (n + 1), q ^ r / (1 - q ^ r) := by
  obtain ⟨Lq, hLq_pos, hLq⟩ :=
    exists_pos_le_norm_qPochhammer hq (mul_pow_ne_one_of_norm_lt_one hq hq)
  have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  have h1q_bd : ∀ k : ℕ, 1 - ‖q‖ ≤ ‖1 - (1 : ℂ) * q ^ (k + 1)‖ := fun k ↦ by
    rw [one_mul, pow_succ']; exact norm_one_sub_mul_pow_ge hq le_rfl k
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg _) hcq).mul_left
      (‖c * q‖ * ((1 - ‖q‖) * (1 - ‖q‖))⁻¹ / Lq)) fun n ↦ ?_
  rw [norm_mul, norm_div, norm_pow, pow_succ']
  have hsum_bd : ‖∑ r ∈ Finset.Icc 1 (n + 1), q ^ r / (1 - q ^ r)‖ ≤
      ((1 - ‖q‖) * (1 - ‖q‖))⁻¹ := by
    simpa only [one_mul] using norm_sum_q_div_one_sub_le hq h1q h1q_bd n
  calc ‖c * q‖ * ‖c * q‖ ^ n / ‖TauCeti.qPochhammer q q (n + 1)‖ *
          ‖∑ r ∈ Finset.Icc 1 (n + 1), q ^ r / (1 - q ^ r)‖
      ≤ (‖c * q‖ * ‖c * q‖ ^ n / Lq) * ((1 - ‖q‖) * (1 - ‖q‖))⁻¹ :=
        mul_le_mul (div_le_div_of_nonneg_left (by positivity) hLq_pos (hLq _))
          hsum_bd (norm_nonneg _) (by positivity)
    _ = ‖c * q‖ * ((1 - ‖q‖) * (1 - ‖q‖))⁻¹ / Lq * ‖c * q‖ ^ n := by ring

private lemma summable_neg_pow_tri_div_one_sub {a q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (-a) ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) / (1 - q ^ (n + 1)) := by
  have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  refine Summable.of_norm_bounded
    ((summable_pow_mul_tri (norm_nonneg q) hq ‖a‖ (norm_nonneg a)).mul_left (1 - ‖q‖)⁻¹)
    fun n ↦ ?_
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_pow]
  have h1 : 1 - ‖q‖ ≤ ‖1 - q ^ (n + 1)‖ := by
    rw [pow_succ']; exact norm_one_sub_mul_pow_ge hq le_rfl n
  calc ‖a‖ ^ (n + 1) * ‖q‖ ^ ((n + 1) * (n + 2) / 2) / ‖1 - q ^ (n + 1)‖
      ≤ ‖a‖ ^ (n + 1) * ‖q‖ ^ ((n + 1) * (n + 2) / 2) / (1 - ‖q‖) :=
        div_le_div_of_nonneg_left (by positivity) h1q h1
    _ = (1 - ‖q‖)⁻¹ * (‖a‖ ^ (n + 1) * ‖q‖ ^ ((n + 1) * (n + 2) / 2)) := by ring

private lemma summable_neg_pow_tri_div_qPochhammer {a q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      (-a) ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) / TauCeti.qPochhammer q q (n + 1) := by
  obtain ⟨Lq, hLq_pos, hLq⟩ :=
    exists_pos_le_norm_qPochhammer hq (mul_pow_ne_one_of_norm_lt_one hq hq)
  refine Summable.of_norm_bounded
    ((summable_pow_mul_tri (norm_nonneg q) hq ‖a‖ (norm_nonneg a)).mul_left Lq⁻¹) fun n ↦ ?_
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_pow]
  calc ‖a‖ ^ (n + 1) * ‖q‖ ^ ((n + 1) * (n + 2) / 2) / ‖TauCeti.qPochhammer q q (n + 1)‖
      ≤ ‖a‖ ^ (n + 1) * ‖q‖ ^ ((n + 1) * (n + 2) / 2) / Lq :=
        div_le_div_of_nonneg_left (by positivity) hLq_pos (hLq _)
    _ = Lq⁻¹ * (‖a‖ ^ (n + 1) * ‖q‖ ^ ((n + 1) * (n + 2) / 2)) := by ring

private lemma summable_neg_pow_tri_div_qPochhammer_one_sub {a q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (-a) ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) /
      (TauCeti.qPochhammer q q (n + 1) * (1 - q ^ (n + 1))) := by
  obtain ⟨Lq, hLq_pos, hLq⟩ :=
    exists_pos_le_norm_qPochhammer hq (mul_pow_ne_one_of_norm_lt_one hq hq)
  have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  refine Summable.of_norm_bounded
    ((summable_pow_mul_tri (norm_nonneg q) hq ‖a‖ (norm_nonneg a)).mul_left
      (Lq * (1 - ‖q‖))⁻¹) fun n ↦ ?_
  rw [norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_pow]
  have h1 : 1 - ‖q‖ ≤ ‖1 - q ^ (n + 1)‖ := by
    rw [pow_succ']; exact norm_one_sub_mul_pow_ge hq le_rfl n
  calc ‖a‖ ^ (n + 1) * ‖q‖ ^ ((n + 1) * (n + 2) / 2) /
          (‖TauCeti.qPochhammer q q (n + 1)‖ * ‖1 - q ^ (n + 1)‖)
      ≤ ‖a‖ ^ (n + 1) * ‖q‖ ^ ((n + 1) * (n + 2) / 2) / (Lq * (1 - ‖q‖)) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hLq_pos h1q)
          (mul_le_mul (hLq _) h1 h1q.le (norm_nonneg _))
    _ = (Lq * (1 - ‖q‖))⁻¹ * (‖a‖ ^ (n + 1) * ‖q‖ ^ ((n + 1) * (n + 2) / 2)) := by ring

private lemma summable_rhs_diff_piece {c q : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1) :
    Summable fun n : ℕ ↦ (-1 : ℂ) ^ n * (c * q) ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) /
      (TauCeti.qPochhammer q q (n + 1) * (1 - q ^ (n + 1))) := by
  obtain ⟨Lq, hLq_pos, hLq⟩ :=
    exists_pos_le_norm_qPochhammer hq (mul_pow_ne_one_of_norm_lt_one hq hq)
  have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg _) hcq).mul_left
      (‖c * q‖ / (Lq * (1 - ‖q‖)))) fun n ↦ ?_
  rw [norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_pow, norm_pow, pow_succ']
  have hqtri : ‖q‖ ^ ((n + 1) * (n + 2) / 2) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
  have h1 : 1 - ‖q‖ ≤ ‖1 - q ^ (n + 1)‖ := by
    rw [pow_succ']; exact norm_one_sub_mul_pow_ge hq le_rfl n
  calc ‖c * q‖ * ‖c * q‖ ^ n * ‖q‖ ^ ((n + 1) * (n + 2) / 2) /
          (‖TauCeti.qPochhammer q q (n + 1)‖ * ‖1 - q ^ (n + 1)‖)
      ≤ ‖c * q‖ * ‖c * q‖ ^ n * 1 / (Lq * (1 - ‖q‖)) :=
        div_le_div₀ (by positivity) (by gcongr) (mul_pos hLq_pos h1q)
          (mul_le_mul (hLq _) h1 h1q.le (norm_nonneg _))
    _ = ‖c * q‖ / (Lq * (1 - ‖q‖)) * ‖c * q‖ ^ n := by ring

private lemma vanHamme_div_qPochhammer_eq {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    (∑ r ∈ Finset.Icc 1 (n + 1), q ^ r / (1 - q ^ r)) / TauCeti.qPochhammer q q (n + 1) =
      ∑ r ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ r * q ^ ((r + 1) * (r + 2) / 2) /
          (TauCeti.qPochhammer q q (n - r) * TauCeti.qPochhammer q q (r + 1) *
            (1 - q ^ (r + 1))) := by
  have hq_ne : ∀ k ∈ Finset.Icc 1 (n + 1), q ^ k ≠ 1 := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hk).1
    rw [pow_succ']; exact mul_pow_ne_one_of_norm_lt_one hq hq m
  have hvH := vanHamme_finite_sum (q := q) (n := n + 1) hq_ne
  have hIcc : ∀ f : ℕ → ℂ, (∑ r ∈ Finset.Icc 1 (n + 1), f r) =
      ∑ r ∈ Finset.range (n + 1), f (r + 1) := fun f ↦ by
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp [add_comm]
  rw [hvH, hIcc, Finset.sum_div]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hqb := QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq (by omega : r + 1 ≤ n + 1)
  rw [show n + 1 - (r + 1) = n - r by omega] at hqb
  have hqn1 : TauCeti.qPochhammer q q (n + 1) ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (n + 1)
  have hqr1 : TauCeti.qPochhammer q q (r + 1) ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (r + 1)
  have hqnr : TauCeti.qPochhammer q q (n - r) ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (n - r)
  have h1qr : 1 - q ^ (r + 1) ≠ 0 := by
    rw [pow_succ']; exact one_sub_mul_pow_ne_zero hq hq r
  rw [hqb, Nat.add_sub_cancel]
  field_simp [hqn1, hqr1, hqnr, h1qr]

private lemma tsum_triangle_comm {F : ℕ → ℕ → ℂ}
    (hF : Summable fun p : ℕ × ℕ ↦ if p.2 ≤ p.1 then F p.1 p.2 else 0) :
    (∑' n : ℕ, ∑ r ∈ Finset.range (n + 1), F n r) = ∑' r : ℕ, ∑' t : ℕ, F (r + t) r := by
  let G : ℕ → ℕ → ℂ := fun n r ↦ if r ≤ n then F n r else 0
  have hrow : (∑' n : ℕ, ∑ r ∈ Finset.range (n + 1), F n r) = ∑' n : ℕ, ∑' r : ℕ, G n r := by
    refine tsum_congr fun n ↦ ?_
    have hsum : (∑' r : ℕ, G n r) = ∑ r ∈ Finset.range (n + 1), G n r :=
      tsum_eq_sum fun r hr ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le h)) hr
    rw [hsum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    exact (ite_eq_left_iff.mpr fun h ↦
      absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) h).symm
  have hG_sum : Summable (Function.uncurry G) := hF
  have hcomm : (∑' n : ℕ, ∑' r : ℕ, G n r) = ∑' r : ℕ, ∑' n : ℕ, G n r := hG_sum.tsum_comm.symm
  rw [hrow, hcomm]
  refine tsum_congr fun r ↦ ?_
  have hGr : Summable fun n : ℕ ↦ G n r :=
    hF.comp_injective (i := fun n : ℕ ↦ (n, r)) fun _ _ h ↦ (Prod.ext_iff.mp h).1
  have hshift := hGr.sum_add_tsum_nat_add r
  have hpre0 : ∑ n ∈ Finset.range r, G n r = 0 :=
    Finset.sum_eq_zero fun n hn ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_le.mpr (Finset.mem_range.mp hn))
  rw [hpre0, zero_add] at hshift
  rw [← hshift]
  refine tsum_congr fun t ↦ ?_
  rw [add_comm t r]
  exact ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_add_right r t) h

/-! ### Section 4.3: Termwise differentiation and simplification for Entry 2 -/

/-- **Equation `(4.1)`**: Termwise derivative of `theorem_2_3` with respect to `z`. -/
theorem diff_thm_2_3_wrt_z {c q z : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1)
    (hz : ∀ k : ℕ, 1 ≤ k → 1 - z * q ^ k ≠ 0) :
    (∑' n : ℕ, z ^ n * c ^ (n + 1) * q ^ ((n + 1) ^ 2) /
        (TauCeti.qPochhammer (z * q) q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1)) *
        ((n + 1 : ℂ) + ∑ r ∈ Finset.Icc 1 (n + 1), z * q ^ r / (1 - z * q ^ r))) =
      ∑' n : ℕ, (c * q) ^ (n + 1) / TauCeti.qPochhammer (z * q) q (n + 1) *
        (1 + ∑ r ∈ Finset.Icc 1 (n + 1), z * q ^ r / (1 - z * q ^ r)) := by
  have hz' : ∀ k : ℕ, (z * q) * q ^ k ≠ 1 := fun k hk ↦ by
    rw [mul_assoc, ← pow_succ'] at hk
    exact hz (k + 1) (by omega) (by rw [hk, sub_self])
  obtain ⟨L, hL_pos, hL⟩ := exists_pos_le_norm_one_sub_mul_pow hq hz'
  obtain ⟨Lw, hLw_pos, hw_fac, hw_poch_ge⟩ :=
    exists_pos_le_norm_qPochhammer_ball hq hL_pos hL
  obtain ⟨Lcq, hLcq_pos, hLcq⟩ :=
    exists_pos_le_norm_qPochhammer hq (mul_pow_ne_one_of_norm_lt_one hq hcq)
  let U : Set ℂ := Metric.ball z (L / 2)
  let R : ℝ := ‖z‖ + L / 2
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hU_pre : IsPreconnected U := (convex_ball z (L / 2)).isPreconnected
  have hzU : z ∈ U := Metric.mem_ball_self (half_pos hL_pos)
  have hw_bd : ∀ w ∈ U, ‖w‖ ≤ R := fun w hw ↦ by
    have hlt : ‖w - z‖ < L / 2 := by simpa only [dist_eq_norm] using Metric.mem_ball.mp hw
    calc ‖w‖ = ‖z + (w - z)‖ := by ring_nf
      _ ≤ ‖z‖ + ‖w - z‖ := norm_add_le _ _
      _ ≤ ‖z‖ + L / 2 := by gcongr
  have hw_ne : ∀ w ∈ U, ∀ k : ℕ, 1 ≤ k → 1 - w * q ^ k ≠ 0 := fun w hw k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact norm_pos_iff.mp ((half_pos hL_pos).trans_le (hw_fac w hw m))
  have hcqn_ne : ∀ n : ℕ, TauCeti.qPochhammer (c * q) q (n + 1) ≠ 0 := fun n ↦
    qPochhammer_ne_zero_of_norm_lt_one hq hcq (n + 1)
  have hPw_ne : ∀ w ∈ U, ∀ n : ℕ, TauCeti.qPochhammer (w * q) q (n + 1) ≠ 0 := fun w hw n ↦
    norm_pos_iff.mp (hLw_pos.trans_le (hw_poch_ge w hw n))
  let CS : ℝ := R * ((L / 2) * (1 - ‖q‖))⁻¹
  let A : ℝ := 2 * max R 1 * ‖c‖
  have hS_bd : ∀ w ∈ U, ∀ n : ℕ,
      ‖∑ r ∈ Finset.Icc 1 (n + 1), w * q ^ r / (1 - w * q ^ r)‖ ≤ CS := fun w hw n ↦ by
    have hmul_sum : (∑ r ∈ Finset.Icc 1 (n + 1), w * q ^ r / (1 - w * q ^ r)) =
        w * ∑ r ∈ Finset.Icc 1 (n + 1), q ^ r / (1 - w * q ^ r) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by rw [mul_div_assoc']
    rw [hmul_sum, norm_mul]
    exact mul_le_mul (hw_bd w hw)
      (norm_sum_q_div_one_sub_le hq (half_pos hL_pos) (hw_fac w hw) n) (norm_nonneg _)
      (by positivity)
  have hCS_nonneg : 0 ≤ CS := by have h1q := sub_pos.mpr hq; positivity
  let gL : ℕ → ℂ → ℂ := fun n w ↦ w ^ (n + 1) * c ^ (n + 1) * q ^ ((n + 1) ^ 2) /
    (TauCeti.qPochhammer (w * q) q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1))
  let gL' : ℕ → ℂ → ℂ := fun n w ↦ w ^ n * c ^ (n + 1) * q ^ ((n + 1) ^ 2) /
    (TauCeti.qPochhammer (w * q) q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1)) *
    ((n + 1 : ℂ) + ∑ r ∈ Finset.Icc 1 (n + 1), w * q ^ r / (1 - w * q ^ r))
  let gR : ℕ → ℂ → ℂ := fun n w ↦ w * (c * q) ^ (n + 1) / TauCeti.qPochhammer (w * q) q (n + 1)
  let gR' : ℕ → ℂ → ℂ := fun n w ↦ (c * q) ^ (n + 1) / TauCeti.qPochhammer (w * q) q (n + 1) *
    (1 + ∑ r ∈ Finset.Icc 1 (n + 1), w * q ^ r / (1 - w * q ^ r))
  have hL_bd : ∀ n w, w ∈ U →
      ‖gL' n w‖ ≤ ((1 + CS) / (Lw * Lcq)) * (A ^ (n + 1) * ‖q‖ ^ ((n + 1) * (n + 2) / 2)) := by
    intro n w hw
    dsimp only [gL']
    rw [norm_mul, norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
    have hsum_bd : ‖(n + 1 : ℂ) + ∑ r ∈ Finset.Icc 1 (n + 1), w * q ^ r / (1 - w * q ^ r)‖ ≤
        (2 : ℝ) ^ (n + 1) * (1 + CS) := by
      calc ‖(n + 1 : ℂ) + ∑ r ∈ Finset.Icc 1 (n + 1), w * q ^ r / (1 - w * q ^ r)‖
          ≤ ‖(n + 1 : ℂ)‖ + ‖∑ r ∈ Finset.Icc 1 (n + 1), w * q ^ r / (1 - w * q ^ r)‖ :=
            norm_add_le _ _
        _ ≤ (2 : ℝ) ^ (n + 1) + CS := by
            rw [show (n + 1 : ℂ) = ((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
            exact add_le_add (nat_add_one_le_two_pow n) (hS_bd w hw n)
        _ ≤ (2 : ℝ) ^ (n + 1) * 1 + (2 : ℝ) ^ (n + 1) * CS := by
            have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
            nlinarith
        _ = (2 : ℝ) ^ (n + 1) * (1 + CS) := by ring
    have hw_pow : ‖w‖ ^ n ≤ (max R 1) ^ (n + 1) :=
      (pow_le_pow_left₀ (norm_nonneg w) ((hw_bd w hw).trans (le_max_left R 1)) n).trans
        (pow_le_pow_right₀ (le_max_right R 1) (Nat.le_succ n))
    have hq_tri : ‖q‖ ^ ((n + 1) ^ 2) ≤ ‖q‖ ^ ((n + 1) * (n + 2) / 2) :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le (tri_le_sq (n + 1))
    have hden : Lw * Lcq ≤ ‖TauCeti.qPochhammer (w * q) q (n + 1)‖ *
        ‖TauCeti.qPochhammer (c * q) q (n + 1)‖ :=
      mul_le_mul (hw_poch_ge w hw n) (hLcq _) hLcq_pos.le (norm_nonneg _)
    calc ‖w‖ ^ n * ‖c‖ ^ (n + 1) * ‖q‖ ^ ((n + 1) ^ 2) /
            (‖TauCeti.qPochhammer (w * q) q (n + 1)‖ *
              ‖TauCeti.qPochhammer (c * q) q (n + 1)‖) *
            ‖(n + 1 : ℂ) + ∑ r ∈ Finset.Icc 1 (n + 1), w * q ^ r / (1 - w * q ^ r)‖
        ≤ ((max R 1) ^ (n + 1) * ‖c‖ ^ (n + 1) * ‖q‖ ^ ((n + 1) * (n + 2) / 2) / (Lw * Lcq)) *
            ((2 : ℝ) ^ (n + 1) * (1 + CS)) :=
          mul_le_mul (div_le_div₀ (by positivity) (by gcongr) (mul_pos hLw_pos hLcq_pos) hden)
            hsum_bd (norm_nonneg _) (by positivity)
      _ = ((1 + CS) / (Lw * Lcq)) * (A ^ (n + 1) * ‖q‖ ^ ((n + 1) * (n + 2) / 2)) := by
          dsimp only [A]; rw [mul_pow, mul_pow]; ring
  have hR_bd : ∀ n w, w ∈ U →
      ‖gR' n w‖ ≤ ((1 + CS) * ‖c * q‖ / Lw) * ‖c * q‖ ^ n := by
    intro n w hw
    dsimp only [gR']
    rw [norm_mul, norm_div, norm_pow, pow_succ']
    have hsum_bd : ‖(1 : ℂ) + ∑ r ∈ Finset.Icc 1 (n + 1), w * q ^ r / (1 - w * q ^ r)‖ ≤
        1 + CS := by
      calc ‖(1 : ℂ) + ∑ r ∈ Finset.Icc 1 (n + 1), w * q ^ r / (1 - w * q ^ r)‖
          ≤ ‖(1 : ℂ)‖ + ‖∑ r ∈ Finset.Icc 1 (n + 1), w * q ^ r / (1 - w * q ^ r)‖ :=
            norm_add_le _ _
        _ ≤ 1 + CS := by simpa only [norm_one] using add_le_add le_rfl (hS_bd w hw n)
    calc ‖c * q‖ * ‖c * q‖ ^ n / ‖TauCeti.qPochhammer (w * q) q (n + 1)‖ *
            ‖(1 : ℂ) + ∑ r ∈ Finset.Icc 1 (n + 1), w * q ^ r / (1 - w * q ^ r)‖
        ≤ (‖c * q‖ * ‖c * q‖ ^ n / Lw) * (1 + CS) :=
          mul_le_mul (div_le_div_of_nonneg_left (by positivity) hLw_pos (hw_poch_ge w hw n))
            hsum_bd (norm_nonneg _) (by positivity)
      _ = ((1 + CS) * ‖c * q‖ / Lw) * ‖c * q‖ ^ n := by ring
  have hL_sum0 : Summable fun n : ℕ ↦ gL n z := by
    refine Summable.of_norm_bounded
      ((summable_pow_mul_tri (norm_nonneg q) hq (‖z‖ * ‖c‖) (by positivity)).mul_left
        (1 / (Lw * Lcq))) fun n ↦ ?_
    dsimp only [gL]
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
    have hq_tri : ‖q‖ ^ ((n + 1) ^ 2) ≤ ‖q‖ ^ ((n + 1) * (n + 2) / 2) :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le (tri_le_sq (n + 1))
    have hden : Lw * Lcq ≤ ‖TauCeti.qPochhammer (z * q) q (n + 1)‖ *
        ‖TauCeti.qPochhammer (c * q) q (n + 1)‖ :=
      mul_le_mul (hw_poch_ge z hzU n) (hLcq _) hLcq_pos.le (norm_nonneg _)
    calc ‖z‖ ^ (n + 1) * ‖c‖ ^ (n + 1) * ‖q‖ ^ ((n + 1) ^ 2) /
            (‖TauCeti.qPochhammer (z * q) q (n + 1)‖ *
              ‖TauCeti.qPochhammer (c * q) q (n + 1)‖)
        ≤ (‖z‖ ^ (n + 1) * ‖c‖ ^ (n + 1) * ‖q‖ ^ ((n + 1) * (n + 2) / 2)) / (Lw * Lcq) :=
          div_le_div₀ (by positivity) (by gcongr) (mul_pos hLw_pos hLcq_pos) hden
      _ = (1 / (Lw * Lcq)) * ((‖z‖ * ‖c‖) ^ (n + 1) * ‖q‖ ^ ((n + 1) * (n + 2) / 2)) := by
          rw [mul_pow]; ring
  have hR_sum0 : Summable fun n : ℕ ↦ gR n z := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (norm_nonneg _) hcq).mul_left (‖z‖ * ‖c * q‖ / Lw))
      fun n ↦ ?_
    dsimp only [gR]
    rw [norm_div, norm_mul _ ((c * q) ^ (n + 1)), norm_pow, pow_succ']
    calc ‖z‖ * (‖c * q‖ * ‖c * q‖ ^ n) / ‖TauCeti.qPochhammer (z * q) q (n + 1)‖
        ≤ ‖z‖ * (‖c * q‖ * ‖c * q‖ ^ n) / Lw :=
          div_le_div_of_nonneg_left (by positivity) hLw_pos (hw_poch_ge z hzU n)
      _ = (‖z‖ * ‖c * q‖ / Lw) * ‖c * q‖ ^ n := by ring
  have hdL := hasDerivAt_tsum_of_isPreconnected
    ((summable_pow_mul_tri (norm_nonneg q) hq A (by positivity)).mul_left ((1 + CS) / (Lw * Lcq)))
    hU_open hU_pre
    (fun n w hw ↦ hasDerivAt_diff_lhs_term n
      (fun r hr ↦ hw_ne w hw r (Finset.mem_Icc.mp hr).1) (hPw_ne w hw n) (hcqn_ne n))
    hL_bd hzU hL_sum0 hzU
  have hdR := hasDerivAt_tsum_of_isPreconnected
    ((summable_geometric_of_lt_one (norm_nonneg _) hcq).mul_left ((1 + CS) * ‖c * q‖ / Lw))
    hU_open hU_pre
    (fun n w hw ↦ hasDerivAt_diff_rhs_term n
      (fun r hr ↦ hw_ne w hw r (Finset.mem_Icc.mp hr).1) (hPw_ne w hw n))
    hR_bd hzU hR_sum0 hzU
  have heqOn : Set.EqOn (fun w ↦ ∑' n : ℕ, gL n w) (fun w ↦ ∑' n : ℕ, gR n w) U := by
    intro w hw
    have h23 := theorem_2_3 hq hcq (hw_ne w hw)
    have hRw : (∑' n : ℕ, gR n w) =
        w * ∑' n : ℕ, (c * q) ^ (n + 1) / TauCeti.qPochhammer (w * q) q (n + 1) := by
      rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_; dsimp only [gR]; ring
    exact h23.trans hRw.symm
  exact hdL.unique (hdR.congr_of_eventuallyEq (heqOn.eventuallyEq_of_mem (hU_open.mem_nhds hzU)))

/-- **Equation `(4.2)`**: Specialization of `diff_thm_2_3_wrt_z` at `z = 1` with split sums. -/
theorem diff_thm_2_3_at_one {c q : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1) :
    (∑' n : ℕ, (n + 1 : ℂ) * c ^ (n + 1) * q ^ ((n + 1) ^ 2) /
        (TauCeti.qPochhammer q q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1))) +
      (∑' n : ℕ, c ^ (n + 1) * q ^ ((n + 1) ^ 2) /
        (TauCeti.qPochhammer q q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1)) *
        ∑ r ∈ Finset.Icc 1 (n + 1), q ^ r / (1 - q ^ r)) =
      (∑' n : ℕ, (c * q) ^ (n + 1) / TauCeti.qPochhammer q q (n + 1)) +
        ∑' n : ℕ, (c * q) ^ (n + 1) / TauCeti.qPochhammer q q (n + 1) *
          ∑ r ∈ Finset.Icc 1 (n + 1), q ^ r / (1 - q ^ r) := by
  have hz1 : ∀ k : ℕ, 1 ≤ k → 1 - (1 : ℂ) * q ^ k ≠ 0 := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [one_mul, pow_succ']
    exact one_sub_mul_pow_ne_zero hq hq m
  have h42 := diff_thm_2_3_wrt_z (c := c) (q := q) (z := 1) hq hcq hz1
  simp only [one_pow, one_mul] at h42
  have hL :
      (∑' n : ℕ, c ^ (n + 1) * q ^ ((n + 1) ^ 2) /
          (TauCeti.qPochhammer q q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1)) *
          ((n + 1 : ℂ) + ∑ r ∈ Finset.Icc 1 (n + 1), q ^ r / (1 - q ^ r))) =
        (∑' n : ℕ, (n + 1 : ℂ) * c ^ (n + 1) * q ^ ((n + 1) ^ 2) /
          (TauCeti.qPochhammer q q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1))) +
        (∑' n : ℕ, c ^ (n + 1) * q ^ ((n + 1) ^ 2) /
          (TauCeti.qPochhammer q q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1)) *
          ∑ r ∈ Finset.Icc 1 (n + 1), q ^ r / (1 - q ^ r)) := by
    rw [← (summable_diff_lhs_first hq hcq).tsum_add (summable_diff_lhs_second hq hcq)]
    refine tsum_congr fun n ↦ by ring
  have hR :
      (∑' n : ℕ, (c * q) ^ (n + 1) / TauCeti.qPochhammer q q (n + 1) *
          (1 + ∑ r ∈ Finset.Icc 1 (n + 1), q ^ r / (1 - q ^ r))) =
        (∑' n : ℕ, (c * q) ^ (n + 1) / TauCeti.qPochhammer q q (n + 1)) +
        ∑' n : ℕ, (c * q) ^ (n + 1) / TauCeti.qPochhammer q q (n + 1) *
          ∑ r ∈ Finset.Icc 1 (n + 1), q ^ r / (1 - q ^ r) := by
    rw [← (summable_diff_rhs_first hq hcq).tsum_add (summable_diff_rhs_second hq hcq)]
    refine tsum_congr fun n ↦ by ring
  rw [← hL, ← hR]
  exact h42

/-- **Equation `(4.3)`**: Rearrangement of the LHS of `diff_thm_2_3_at_one` after applying
`vanHamme_finite_sum` (`(3.3)`). -/
theorem simplified_lhs_post_vanHamme {c q : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1) :
    (∑' n : ℕ, (n + 1 : ℂ) * c ^ (n + 1) * q ^ ((n + 1) ^ 2) /
        (TauCeti.qPochhammer q q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1))) +
      (∑' n : ℕ, c ^ (n + 1) * q ^ ((n + 1) ^ 2) /
        (TauCeti.qPochhammer q q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1)) *
        ∑ r ∈ Finset.Icc 1 (n + 1), q ^ r / (1 - q ^ r)) =
      (∑' n : ℕ, (n + 1 : ℂ) * c ^ (n + 1) * q ^ ((n + 1) ^ 2) /
        (TauCeti.qPochhammer q q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1))) +
        ∑' r : ℕ, (-1 : ℂ) ^ r * c ^ (r + 1) * q ^ ((r + 1) ^ 2 + (r + 1) * (r + 2) / 2) /
          (TauCeti.qPochhammer q q (r + 1) * TauCeti.qPochhammer (c * q) q (r + 1) *
            (1 - q ^ (r + 1))) *
          ∑' t : ℕ, q ^ (t ^ 2) * (c * q ^ (2 * (r + 1))) ^ t /
            (TauCeti.qPochhammer (c * q ^ (r + 2)) q t * TauCeti.qPochhammer q q t) := by
  congr 1
  let F : ℕ → ℕ → ℂ := fun n r ↦
    c ^ (n + 1) * q ^ ((n + 1) ^ 2) /
      (TauCeti.qPochhammer (c * q) q (n + 1) * TauCeti.qPochhammer q q (n - r)) *
      ((-1 : ℂ) ^ r * q ^ ((r + 1) * (r + 2) / 2) /
        (TauCeti.qPochhammer q q (r + 1) * (1 - q ^ (r + 1))))
  have hF_sum : Summable fun p : ℕ × ℕ ↦ if p.2 ≤ p.1 then F p.1 p.2 else 0 := by
    obtain ⟨Lq, hLq_pos, hLq⟩ :=
      exists_pos_le_norm_qPochhammer hq (mul_pow_ne_one_of_norm_lt_one hq hq)
    obtain ⟨Lcq, hLcq_pos, hLcq⟩ :=
      exists_pos_le_norm_qPochhammer hq (mul_pow_ne_one_of_norm_lt_one hq hcq)
    have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq
    have hS1 : Summable fun n : ℕ ↦ ‖c‖ ^ (n + 1) * ‖q‖ ^ ((n + 1) * (n + 2) / 2) :=
      summable_pow_mul_tri (norm_nonneg q) hq ‖c‖ (norm_nonneg c)
    have hS2 : Summable fun r : ℕ ↦ (1 : ℝ) ^ (r + 1) * ‖q‖ ^ ((r + 1) * (r + 2) / 2) :=
      summable_pow_mul_tri (norm_nonneg q) hq 1 zero_le_one
    have hprod := (hS1.mul_left (Lq * Lq * Lcq * (1 - ‖q‖))⁻¹).mul_of_nonneg hS2
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    refine Summable.of_norm_bounded hprod fun ⟨n, r⟩ ↦ ?_
    split_ifs with hrn
    · dsimp only [F]
      rw [norm_mul, norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_div, norm_mul,
        norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
      have hq1 : ‖q‖ ^ ((n + 1) ^ 2) ≤ ‖q‖ ^ ((n + 1) * (n + 2) / 2) :=
        pow_le_pow_of_le_one (norm_nonneg q) hq.le (tri_le_sq (n + 1))
      have h1r : 1 - ‖q‖ ≤ ‖1 - q ^ (r + 1)‖ := by
        rw [pow_succ']; exact norm_one_sub_mul_pow_ge hq le_rfl r
      have hden1 : Lcq * Lq ≤ ‖TauCeti.qPochhammer (c * q) q (n + 1)‖ *
          ‖TauCeti.qPochhammer q q (n - r)‖ :=
        mul_le_mul (hLcq _) (hLq _) hLq_pos.le (norm_nonneg _)
      have hden2 : Lq * (1 - ‖q‖) ≤ ‖TauCeti.qPochhammer q q (r + 1)‖ * ‖1 - q ^ (r + 1)‖ :=
        mul_le_mul (hLq _) h1r h1q.le (norm_nonneg _)
      calc ‖c‖ ^ (n + 1) * ‖q‖ ^ ((n + 1) ^ 2) /
              (‖TauCeti.qPochhammer (c * q) q (n + 1)‖ * ‖TauCeti.qPochhammer q q (n - r)‖) *
              (‖q‖ ^ ((r + 1) * (r + 2) / 2) /
                (‖TauCeti.qPochhammer q q (r + 1)‖ * ‖1 - q ^ (r + 1)‖))
          ≤ (‖c‖ ^ (n + 1) * ‖q‖ ^ ((n + 1) * (n + 2) / 2) / (Lcq * Lq)) *
              (‖q‖ ^ ((r + 1) * (r + 2) / 2) / (Lq * (1 - ‖q‖))) :=
            mul_le_mul (div_le_div₀ (by positivity) (by gcongr) (mul_pos hLcq_pos hLq_pos) hden1)
              (div_le_div_of_nonneg_left (by positivity) (mul_pos hLq_pos h1q) hden2)
              (by positivity) (by positivity)
        _ = (Lq * Lq * Lcq * (1 - ‖q‖))⁻¹ *
              (‖c‖ ^ (n + 1) * ‖q‖ ^ ((n + 1) * (n + 2) / 2)) *
              ((1 : ℝ) ^ (r + 1) * ‖q‖ ^ ((r + 1) * (r + 2) / 2)) := by
            simp only [one_pow, one_mul, mul_inv, div_eq_mul_inv]; ring
    · simp only [norm_zero]; positivity
  have hL_eq :
      (∑' n : ℕ, c ^ (n + 1) * q ^ ((n + 1) ^ 2) /
          (TauCeti.qPochhammer q q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1)) *
          ∑ r ∈ Finset.Icc 1 (n + 1), q ^ r / (1 - q ^ r)) =
        ∑' n : ℕ, ∑ r ∈ Finset.range (n + 1), F n r := by
    refine tsum_congr fun n ↦ ?_
    rw [show c ^ (n + 1) * q ^ ((n + 1) ^ 2) /
          (TauCeti.qPochhammer q q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1)) *
          ∑ r ∈ Finset.Icc 1 (n + 1), q ^ r / (1 - q ^ r) =
        c ^ (n + 1) * q ^ ((n + 1) ^ 2) / TauCeti.qPochhammer (c * q) q (n + 1) *
          ((∑ r ∈ Finset.Icc 1 (n + 1), q ^ r / (1 - q ^ r)) /
            TauCeti.qPochhammer q q (n + 1)) by simp only [div_eq_mul_inv, mul_inv]; ring,
      vanHamme_div_qPochhammer_eq hq n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [F]
    simp only [div_eq_mul_inv, mul_inv]; ring
  rw [hL_eq, tsum_triangle_comm hF_sum]
  refine tsum_congr fun r ↦ ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun t ↦ ?_
  dsimp only [F]
  rw [Nat.add_sub_cancel_left]
  have hc_add := TauCeti.qPochhammer_add (c * q) q (r + 1) t
  rw [show c * q * q ^ (r + 1) = c * q ^ (r + 2) by rw [pow_succ' q (r + 1)]; ring] at hc_add
  have hpow_c : c ^ (r + t + 1) = c ^ (r + 1) * c ^ t := by
    rw [show r + t + 1 = (r + 1) + t by omega, pow_add]
  have hpow_q1 : q ^ ((r + t + 1) ^ 2) =
      q ^ ((r + 1) ^ 2) * q ^ (t ^ 2) * (q ^ (2 * (r + 1))) ^ t := by
    rw [← pow_mul, ← pow_add, ← pow_add]
    congr 1; ring
  have hcq_t : (c * q ^ (2 * (r + 1))) ^ t = c ^ t * (q ^ (2 * (r + 1))) ^ t := mul_pow _ _ _
  have hqr1 : TauCeti.qPochhammer q q (r + 1) ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (r + 1)
  have hqt : TauCeti.qPochhammer q q t ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq t
  have h1qr : 1 - q ^ (r + 1) ≠ 0 := by
    rw [pow_succ']; exact one_sub_mul_pow_ne_zero hq hq r
  have hcqr : TauCeti.qPochhammer (c * q) q (r + 1) ≠ 0 :=
    qPochhammer_ne_zero_of_norm_lt_one hq hcq (r + 1)
  have hcqrt : TauCeti.qPochhammer (c * q ^ (r + 2)) q t ≠ 0 := by
    have hnorm : ‖c * q ^ (r + 2)‖ < 1 := by
      rw [show c * q ^ (r + 2) = (c * q) * q ^ (r + 1) by
        rw [show r + 2 = (r + 1) + 1 by omega, pow_succ']; ring]
      exact norm_mul_pow_lt_one hq hcq (r + 1)
    exact qPochhammer_ne_zero_of_norm_lt_one hq hnorm t
  rw [show r + t + 1 = (r + 1) + t by omega]
  rw [hc_add, show (r + 1) + t = r + t + 1 by omega, hpow_c, hpow_q1, hcq_t]
  field_simp [hqr1, hqt, h1qr, hcqr, hcqrt]; ring

/-- **Equation `(4.6)`**: Simplified form of the LHS of `diff_thm_2_3_at_one`. -/
theorem simplified_lhs_diff_at_one {c q : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1) :
    (∑' n : ℕ, (n + 1 : ℂ) * c ^ (n + 1) * q ^ ((n + 1) ^ 2) /
        (TauCeti.qPochhammer q q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1))) +
      (∑' n : ℕ, c ^ (n + 1) * q ^ ((n + 1) ^ 2) /
        (TauCeti.qPochhammer q q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1)) *
        ∑ r ∈ Finset.Icc 1 (n + 1), q ^ r / (1 - q ^ r)) =
      (∑' n : ℕ, (n + 1 : ℂ) * c ^ (n + 1) * q ^ ((n + 1) ^ 2) /
        (TauCeti.qPochhammer q q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1))) -
        (TauCeti.qPochhammerInf (c * q) q)⁻¹ *
          ∑' s : ℕ, (-c) ^ (s + 1) * q ^ ((s + 1) * (s + 2) / 2) / (1 - q ^ (s + 1)) *
            ((TauCeti.qPochhammer q q (s + 1))⁻¹ - 1) := by
  rw [simplified_lhs_post_vanHamme hq hcq, sub_eq_add_neg]
  congr 1
  let H : ℕ → ℕ → ℂ := fun r t ↦
    (-c) ^ (r + t + 1) * q ^ ((r + t + 1) * (r + t + 2) / 2) * q ^ ((r + 1) ^ 2) *
      TauCeti.qPochhammer (q ^ (r + 1)) q t /
      (TauCeti.qPochhammer q q (r + 1) * TauCeti.qPochhammer q q t * (1 - q ^ (r + 1)))
  have hK_sum : Summable fun p : ℕ × ℕ ↦ if p.2 ≤ p.1 then H p.2 (p.1 - p.2) else 0 := by
    obtain ⟨Lq, hLq_pos, hLq⟩ :=
      exists_pos_le_norm_qPochhammer hq (mul_pow_ne_one_of_norm_lt_one hq hq)
    have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq
    set Eq1 : ℝ := Real.exp (1 / (1 - ‖q‖))
    have hS1 : Summable fun s : ℕ ↦ ‖c‖ ^ (s + 1) * ‖q‖ ^ ((s + 1) * (s + 2) / 2) :=
      summable_pow_mul_tri (norm_nonneg q) hq ‖c‖ (norm_nonneg c)
    have hS2 : Summable fun r : ℕ ↦ (1 : ℝ) ^ (r + 1) * ‖q‖ ^ ((r + 1) * (r + 2) / 2) :=
      summable_pow_mul_tri (norm_nonneg q) hq 1 zero_le_one
    have hprod := (hS1.mul_left (Eq1 / (Lq * Lq * (1 - ‖q‖)))).mul_of_nonneg hS2
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    refine Summable.of_norm_bounded hprod fun ⟨s, r⟩ ↦ ?_
    split_ifs with hrs
    · dsimp only [H]
      rw [Nat.add_sub_of_le hrs, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
        norm_pow, norm_neg, norm_pow, norm_pow]
      have hpoch_bd : ‖TauCeti.qPochhammer (q ^ (r + 1)) q (s - r)‖ ≤ Eq1 :=
        norm_qPochhammer_le_exp_of_le hq
          (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le) (s - r)
      have hq_tri : ‖q‖ ^ ((r + 1) ^ 2) ≤ ‖q‖ ^ ((r + 1) * (r + 2) / 2) :=
        pow_le_pow_of_le_one (norm_nonneg q) hq.le (tri_le_sq (r + 1))
      have h1r : 1 - ‖q‖ ≤ ‖1 - q ^ (r + 1)‖ := by
        rw [pow_succ']; exact norm_one_sub_mul_pow_ge hq le_rfl r
      have hden : Lq * Lq * (1 - ‖q‖) ≤ ‖TauCeti.qPochhammer q q (r + 1)‖ *
          ‖TauCeti.qPochhammer q q (s - r)‖ * ‖1 - q ^ (r + 1)‖ :=
        mul_le_mul (mul_le_mul (hLq _) (hLq _) hLq_pos.le (norm_nonneg _)) h1r h1q.le
          (by positivity)
      calc ‖c‖ ^ (s + 1) * ‖q‖ ^ ((s + 1) * (s + 2) / 2) * ‖q‖ ^ ((r + 1) ^ 2) *
              ‖TauCeti.qPochhammer (q ^ (r + 1)) q (s - r)‖ /
              (‖TauCeti.qPochhammer q q (r + 1)‖ * ‖TauCeti.qPochhammer q q (s - r)‖ *
                ‖1 - q ^ (r + 1)‖)
          ≤ (‖c‖ ^ (s + 1) * ‖q‖ ^ ((s + 1) * (s + 2) / 2) * ‖q‖ ^ ((r + 1) * (r + 2) / 2) *
              Eq1) / (Lq * Lq * (1 - ‖q‖)) :=
            div_le_div₀ (by positivity) (by gcongr) (by positivity) hden
        _ = (Eq1 / (Lq * Lq * (1 - ‖q‖))) *
              (‖c‖ ^ (s + 1) * ‖q‖ ^ ((s + 1) * (s + 2) / 2)) *
              ((1 : ℝ) ^ (r + 1) * ‖q‖ ^ ((r + 1) * (r + 2) / 2)) := by
            rw [one_pow, one_mul]; ring
    · simp only [norm_zero]; positivity
  have hLHS_eq :
      (∑' r : ℕ, (-1 : ℂ) ^ r * c ^ (r + 1) * q ^ ((r + 1) ^ 2 + (r + 1) * (r + 2) / 2) /
          (TauCeti.qPochhammer q q (r + 1) * TauCeti.qPochhammer (c * q) q (r + 1) *
            (1 - q ^ (r + 1))) *
          ∑' t : ℕ, q ^ (t ^ 2) * (c * q ^ (2 * (r + 1))) ^ t /
            (TauCeti.qPochhammer (c * q ^ (r + 2)) q t * TauCeti.qPochhammer q q t)) =
        -(TauCeti.qPochhammerInf (c * q) q)⁻¹ * ∑' r : ℕ, ∑' t : ℕ, H r t := by
    rw [← tsum_mul_left]
    refine tsum_congr fun r ↦ ?_
    have hc_ne : ∀ k : ℕ, c * q ^ (r + 1 + 1 + k) ≠ 1 := fun k ↦ by
      rw [show c * q ^ (r + 1 + 1 + k) = (c * q) * q ^ (r + 1 + k) by
        rw [show r + 1 + 1 + k = (r + 1 + k) + 1 by omega, pow_succ']; ring]
      exact mul_pow_ne_one_of_norm_lt_one hq hcq _
    have hmad := madhya_heine_limit hq (r + 1) hc_ne
    rw [show r + 1 + 1 = r + 2 by omega] at hmad
    rw [hmad]
    have hinf_eq : TauCeti.qPochhammer (c * q) q (r + 1) *
        TauCeti.qPochhammerInf (c * q ^ (r + 2)) q = TauCeti.qPochhammerInf (c * q) q := by
      have h := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (c * q) (r + 1)
      rw [show c * q * q ^ (r + 1) = c * q ^ (r + 2) by
        rw [show r + 2 = (r + 1) + 1 by omega, pow_succ']; ring] at h
      exact h.symm
    have hcqr : TauCeti.qPochhammer (c * q) q (r + 1) ≠ 0 :=
      qPochhammer_ne_zero_of_norm_lt_one hq hcq (r + 1)
    have hqr1 : TauCeti.qPochhammer q q (r + 1) ≠ 0 :=
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (r + 1)
    have h1qr : 1 - q ^ (r + 1) ≠ 0 := by
      rw [pow_succ']; exact one_sub_mul_pow_ne_zero hq hq r
    have hinf_ne : TauCeti.qPochhammerInf (c * q) q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hcq
    have hinf_r2_ne : TauCeti.qPochhammerInf (c * q ^ (r + 2)) q ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hinf_eq; exact hinf_ne hinf_eq.symm
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun t ↦ ?_
    have hqt : TauCeti.qPochhammer q q t ≠ 0 :=
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq t
    have hneg_pow : (-1 : ℂ) ^ r * c ^ (r + 1) * (-c) ^ t = -((-c) ^ (r + t + 1)) := by
      rw [neg_eq_neg_one_mul c, mul_pow, mul_pow, show r + t + 1 = (r + 1) + t by omega,
        pow_add, pow_add, pow_succ (-1 : ℂ) r]; ring
    have hq_exp :
        q ^ ((r + 1) ^ 2 + (r + 1) * (r + 2) / 2) * q ^ ((r + 1) * t + t * (t + 1) / 2) =
          q ^ ((r + t + 1) * (r + t + 2) / 2) * q ^ ((r + 1) ^ 2) := by
      rw [← pow_add, ← pow_add, show (r + 1) ^ 2 + (r + 1) * (r + 2) / 2 +
        ((r + 1) * t + t * (t + 1) / 2) =
        ((r + 1) * (r + 2) / 2 + (r + 1) * t + t * (t + 1) / 2) + (r + 1) ^ 2 by omega,
        tri_add_eq]
    dsimp only [H]
    calc (-1 : ℂ) ^ r * c ^ (r + 1) * q ^ ((r + 1) ^ 2 + (r + 1) * (r + 2) / 2) /
            (TauCeti.qPochhammer q q (r + 1) * TauCeti.qPochhammer (c * q) q (r + 1) *
              (1 - q ^ (r + 1))) *
            ((TauCeti.qPochhammerInf (c * q ^ (r + 2)) q)⁻¹ *
              (TauCeti.qPochhammer (q ^ (r + 1)) q t * (-c) ^ t *
                q ^ ((r + 1) * t + t * (t + 1) / 2) / TauCeti.qPochhammer q q t))
        = (TauCeti.qPochhammer (c * q) q (r + 1) *
              TauCeti.qPochhammerInf (c * q ^ (r + 2)) q)⁻¹ *
            (((-1 : ℂ) ^ r * c ^ (r + 1) * (-c) ^ t) *
              (q ^ ((r + 1) ^ 2 + (r + 1) * (r + 2) / 2) *
                q ^ ((r + 1) * t + t * (t + 1) / 2)) *
              TauCeti.qPochhammer (q ^ (r + 1)) q t /
              (TauCeti.qPochhammer q q (r + 1) * TauCeti.qPochhammer q q t *
                (1 - q ^ (r + 1)))) := by
          field_simp [hcqr, hqr1, h1qr, hinf_r2_ne, hqt]
      _ = -(TauCeti.qPochhammerInf (c * q) q)⁻¹ *
            ((-c) ^ (r + t + 1) * q ^ ((r + t + 1) * (r + t + 2) / 2) * q ^ ((r + 1) ^ 2) *
              TauCeti.qPochhammer (q ^ (r + 1)) q t /
              (TauCeti.qPochhammer q q (r + 1) * TauCeti.qPochhammer q q t *
                (1 - q ^ (r + 1)))) := by
          rw [hinf_eq, hneg_pow, hq_exp]; ring
  have hcomm_eq : (∑' r : ℕ, ∑' t : ℕ, H r t) =
      ∑' s : ℕ, ∑ r ∈ Finset.range (s + 1), H r (s - r) := by
    have htri := tsum_triangle_comm (F := fun s r ↦ H r (s - r)) hK_sum
    have hsimp : (∑' r : ℕ, ∑' t : ℕ, H r t) = ∑' r : ℕ, ∑' t : ℕ, H r (r + t - r) :=
      tsum_congr fun r ↦ tsum_congr fun t ↦ by rw [Nat.add_sub_cancel_left]
    exact hsimp.trans htri.symm
  have hinner_eq : ∀ s : ℕ, (∑ r ∈ Finset.range (s + 1), H r (s - r)) =
      (-c) ^ (s + 1) * q ^ ((s + 1) * (s + 2) / 2) / (1 - q ^ (s + 1)) *
        ((TauCeti.qPochhammer q q (s + 1))⁻¹ - 1) := fun s ↦ by
    have hqs_ne : ∀ k ∈ Finset.Icc 1 (s + 1), q ^ k ≠ 1 := fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hk).1
      rw [pow_succ']; exact mul_pow_ne_one_of_norm_lt_one hq hq m
    have hdurfee := andrews_finite_durfee_sum (q := q) (N := s + 1) hqs_ne
    rw [Finset.sum_range_succ', QAnalogue.qBinom_zero_right, zero_pow (by decide), pow_zero,
      TauCeti.qPochhammer_zero, div_one, mul_one, add_comm _ (1 : ℂ)] at hdurfee
    have hdurfee' : (TauCeti.qPochhammer q q (s + 1))⁻¹ - 1 =
        ∑ r ∈ Finset.range (s + 1),
          QAnalogue.qBinom q (s + 1) (r + 1) *
            (q ^ ((r + 1) ^ 2) / TauCeti.qPochhammer q q (r + 1)) :=
      (eq_sub_of_add_eq' hdurfee.symm).symm
    rw [hdurfee', Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrs : r ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hadd := TauCeti.qPochhammer_add q q r (s - r)
    rw [Nat.add_sub_cancel' hrs, show q * q ^ r = q ^ (r + 1) by rw [pow_succ']] at hadd
    have hqr : TauCeti.qPochhammer q q r ≠ 0 :=
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq r
    have hqr1 : TauCeti.qPochhammer q q (r + 1) ≠ 0 :=
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (r + 1)
    have hqsr : TauCeti.qPochhammer q q (s - r) ≠ 0 :=
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (s - r)
    have h1qs : 1 - q ^ (s + 1) ≠ 0 := by
      rw [pow_succ']; exact one_sub_mul_pow_ne_zero hq hq s
    have h1qr : 1 - q ^ (r + 1) ≠ 0 := by
      rw [pow_succ']; exact one_sub_mul_pow_ne_zero hq hq r
    have hqb := QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq hrs
    have hqrel := qBinom_mul_one_sub_pow_div q s r h1qs h1qr
    dsimp only [H]
    rw [Nat.add_sub_cancel' hrs]
    calc (-c) ^ (s + 1) * q ^ ((s + 1) * (s + 2) / 2) * q ^ ((r + 1) ^ 2) *
            TauCeti.qPochhammer (q ^ (r + 1)) q (s - r) /
            (TauCeti.qPochhammer q q (r + 1) * TauCeti.qPochhammer q q (s - r) *
              (1 - q ^ (r + 1)))
        = (-c) ^ (s + 1) * q ^ ((s + 1) * (s + 2) / 2) *
            (TauCeti.qPochhammer q q s /
              (TauCeti.qPochhammer q q r * TauCeti.qPochhammer q q (s - r))) /
            (1 - q ^ (r + 1)) * (q ^ ((r + 1) ^ 2) / TauCeti.qPochhammer q q (r + 1)) := by
          rw [hadd]; field_simp [hqr, hqr1, hqsr, h1qr]
      _ = (-c) ^ (s + 1) * q ^ ((s + 1) * (s + 2) / 2) *
            (QAnalogue.qBinom q s r / (1 - q ^ (r + 1))) *
            (q ^ ((r + 1) ^ 2) / TauCeti.qPochhammer q q (r + 1)) := by
          rw [← hqb]; ring
      _ = (-c) ^ (s + 1) * q ^ ((s + 1) * (s + 2) / 2) / (1 - q ^ (s + 1)) *
            (QAnalogue.qBinom q (s + 1) (r + 1) *
              (q ^ ((r + 1) ^ 2) / TauCeti.qPochhammer q q (r + 1))) := by
          rw [hqrel]; ring
  rw [hLHS_eq, hcomm_eq, tsum_congr hinner_eq]
  ring

/-- **Equation `(4.7)`**: Simplified form of the RHS of `diff_thm_2_3_at_one`. -/
theorem simplified_rhs_diff_at_one {c q : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1) :
    (∑' n : ℕ, (c * q) ^ (n + 1) / TauCeti.qPochhammer q q (n + 1)) +
      (∑' n : ℕ, (c * q) ^ (n + 1) / TauCeti.qPochhammer q q (n + 1) *
        ∑ r ∈ Finset.Icc 1 (n + 1), q ^ r / (1 - q ^ r)) =
      ((TauCeti.qPochhammerInf (c * q) q)⁻¹ - 1) +
        (TauCeti.qPochhammerInf (c * q) q)⁻¹ *
          ∑' n : ℕ, (-1 : ℂ) ^ n * (c * q) ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) /
            (TauCeti.qPochhammer q q (n + 1) * (1 - q ^ (n + 1))) := by
  have hqb0 : (∑' n : ℕ, (c * q) ^ n / TauCeti.qPochhammer q q n) =
      (TauCeti.qPochhammerInf (c * q) q)⁻¹ := by
    have h := qBinomial_tsum (0 : ℂ) hq hcq
    simp only [TauCeti.qPochhammer_zero_left, one_div, zero_mul,
      TauCeti.qPochhammerInf_zero_left] at h
    rw [← h]
    exact tsum_congr fun n ↦ by ring
  have hfirst : (∑' n : ℕ, (c * q) ^ (n + 1) / TauCeti.qPochhammer q q (n + 1)) =
      (TauCeti.qPochhammerInf (c * q) q)⁻¹ - 1 := by
    have hsum0 : Summable fun n : ℕ ↦ (c * q) ^ n / TauCeti.qPochhammer q q n := by
      have h0 := QCalculus.summable_qBinomial_term (0 : ℂ) hq hcq
      simp only [TauCeti.qPochhammer_zero_left, one_div] at h0
      exact h0.congr fun n ↦ by ring
    have hsplit := hsum0.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one, pow_zero, TauCeti.qPochhammer_zero, div_one] at hsplit
    rw [hqb0] at hsplit
    exact eq_sub_of_add_eq' hsplit
  rw [hfirst]
  congr 1
  let M : ℕ → ℕ → ℂ := fun n r ↦
    (c * q) ^ (n + 1) / TauCeti.qPochhammer q q (n - r) *
      ((-1 : ℂ) ^ r * q ^ ((r + 1) * (r + 2) / 2) /
        (TauCeti.qPochhammer q q (r + 1) * (1 - q ^ (r + 1))))
  have hM_sum : Summable fun p : ℕ × ℕ ↦ if p.2 ≤ p.1 then M p.1 p.2 else 0 := by
    obtain ⟨Lq, hLq_pos, hLq⟩ :=
      exists_pos_le_norm_qPochhammer hq (mul_pow_ne_one_of_norm_lt_one hq hq)
    have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq
    have hS1 : Summable fun n : ℕ ↦ (‖c‖ * ‖q‖) ^ n := by
      rw [← norm_mul]
      exact summable_geometric_of_lt_one (norm_nonneg _) hcq
    have hS2 : Summable fun r : ℕ ↦ (1 : ℝ) ^ (r + 1) * ‖q‖ ^ ((r + 1) * (r + 2) / 2) :=
      summable_pow_mul_tri (norm_nonneg q) hq 1 zero_le_one
    have hprod := (hS1.mul_left ((‖c‖ * ‖q‖) / (Lq * Lq * (1 - ‖q‖)))).mul_of_nonneg hS2
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    refine Summable.of_norm_bounded hprod fun ⟨n, r⟩ ↦ ?_
    split_ifs with hrn
    · dsimp only [M]
      simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      rw [pow_succ' (‖c‖ * ‖q‖) n]
      have h1r : 1 - ‖q‖ ≤ ‖1 - q ^ (r + 1)‖ := by
        rw [pow_succ']; exact norm_one_sub_mul_pow_ge hq le_rfl r
      have hden : Lq * (1 - ‖q‖) ≤ ‖TauCeti.qPochhammer q q (r + 1)‖ * ‖1 - q ^ (r + 1)‖ :=
        mul_le_mul (hLq _) h1r h1q.le (norm_nonneg _)
      calc ‖c‖ * ‖q‖ * (‖c‖ * ‖q‖) ^ n / ‖TauCeti.qPochhammer q q (n - r)‖ *
              (‖q‖ ^ ((r + 1) * (r + 2) / 2) /
                (‖TauCeti.qPochhammer q q (r + 1)‖ * ‖1 - q ^ (r + 1)‖))
          ≤ (‖c‖ * ‖q‖ * (‖c‖ * ‖q‖) ^ n / Lq) *
              (‖q‖ ^ ((r + 1) * (r + 2) / 2) / (Lq * (1 - ‖q‖))) :=
            mul_le_mul (div_le_div_of_nonneg_left (by positivity) hLq_pos (hLq _))
              (div_le_div_of_nonneg_left (by positivity) (mul_pos hLq_pos h1q) hden)
              (by positivity) (by positivity)
        _ = ((‖c‖ * ‖q‖) / (Lq * Lq * (1 - ‖q‖))) * (‖c‖ * ‖q‖) ^ n *
              ‖q‖ ^ ((r + 1) * (r + 2) / 2) := by
            simp only [mul_inv, div_eq_mul_inv]; ring
    · simp only [norm_zero]; positivity
  have hLHS_eq :
      (∑' n : ℕ, (c * q) ^ (n + 1) / TauCeti.qPochhammer q q (n + 1) *
          ∑ r ∈ Finset.Icc 1 (n + 1), q ^ r / (1 - q ^ r)) =
        ∑' n : ℕ, ∑ r ∈ Finset.range (n + 1), M n r := by
    refine tsum_congr fun n ↦ ?_
    rw [show (c * q) ^ (n + 1) / TauCeti.qPochhammer q q (n + 1) *
          ∑ r ∈ Finset.Icc 1 (n + 1), q ^ r / (1 - q ^ r) =
        (c * q) ^ (n + 1) *
          ((∑ r ∈ Finset.Icc 1 (n + 1), q ^ r / (1 - q ^ r)) /
            TauCeti.qPochhammer q q (n + 1)) by ring,
      vanHamme_div_qPochhammer_eq hq n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [M]
    simp only [div_eq_mul_inv, mul_inv]; ring
  rw [hLHS_eq, tsum_triangle_comm hM_sum, ← tsum_mul_left]
  refine tsum_congr fun r ↦ ?_
  rw [← hqb0, ← tsum_mul_right]
  refine tsum_congr fun t ↦ ?_
  dsimp only [M]
  rw [Nat.add_sub_cancel_left, show r + t + 1 = (r + 1) + t by omega, pow_add]
  ring

/-- **Entry 2 of Ramanujan (`(1.2)`) for `‖a * q‖ < 1`** (first proof via differentiation of
`theorem_2_3`). -/
theorem entry_2_proof1 {a q : ℂ} (hq : ‖q‖ < 1) (haq : ‖a * q‖ < 1) :
    TauCeti.qPochhammerInf (a * q) q *
        ∑' n : ℕ, (n + 1 : ℂ) * a ^ (n + 1) * q ^ ((n + 1) ^ 2) /
          (TauCeti.qPochhammer q q (n + 1) * TauCeti.qPochhammer (a * q) q (n + 1)) =
      ∑' n : ℕ, (-1 : ℂ) ^ n * a ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) / (1 - q ^ (n + 1)) := by
  have heq := ((simplified_lhs_diff_at_one hq haq).symm.trans (diff_thm_2_3_at_one hq haq)).trans
    (simplified_rhs_diff_at_one hq haq)
  set S : ℂ := ∑' n : ℕ, (n + 1 : ℂ) * a ^ (n + 1) * q ^ ((n + 1) ^ 2) /
    (TauCeti.qPochhammer q q (n + 1) * TauCeti.qPochhammer (a * q) q (n + 1))
  set P : ℂ := (TauCeti.qPochhammerInf (a * q) q)⁻¹
  let f1 : ℕ → ℂ := fun n ↦
    (-a) ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) /
      (TauCeti.qPochhammer q q (n + 1) * (1 - q ^ (n + 1)))
  let f2 : ℕ → ℂ := fun n ↦
    (-a) ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) / (1 - q ^ (n + 1))
  let g1 : ℕ → ℂ := fun n ↦
    (-1 : ℂ) ^ n * (a * q) ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) /
      (TauCeti.qPochhammer q q (n + 1) * (1 - q ^ (n + 1)))
  have hf1_sum : Summable f1 := summable_neg_pow_tri_div_qPochhammer_one_sub hq
  have hf2_sum : Summable f2 := summable_neg_pow_tri_div_one_sub hq
  have hg1_sum : Summable g1 := summable_rhs_diff_piece hq haq
  have ht1_eq : (∑' n : ℕ, (-a) ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) / (1 - q ^ (n + 1)) *
      ((TauCeti.qPochhammer q q (n + 1))⁻¹ - 1)) = (∑' n : ℕ, f1 n) - ∑' n : ℕ, f2 n := by
    rw [← hf1_sum.tsum_sub hf2_sum]
    refine tsum_congr fun n ↦ ?_
    dsimp only [f1, f2]
    have hqn1 : TauCeti.qPochhammer q q (n + 1) ≠ 0 :=
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (n + 1)
    have h1qn : 1 - q ^ (n + 1) ≠ 0 := by
      rw [pow_succ']; exact one_sub_mul_pow_ne_zero hq hq n
    field_simp [hqn1, h1qn]
  have hcomb : (∑' n : ℕ, f1 n) + ∑' n : ℕ, g1 n =
      ∑' n : ℕ, (-a) ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) /
        TauCeti.qPochhammer q q (n + 1) := by
    rw [← hf1_sum.tsum_add hg1_sum]
    refine tsum_congr fun n ↦ ?_
    dsimp only [f1, g1]
    have hqn1 : TauCeti.qPochhammer q q (n + 1) ≠ 0 :=
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (n + 1)
    have h1qn : 1 - q ^ (n + 1) ≠ 0 := by
      rw [pow_succ']; exact one_sub_mul_pow_ne_zero hq hq n
    have hneg : (-1 : ℂ) ^ n * (a * q) ^ (n + 1) = -((-a) ^ (n + 1) * q ^ (n + 1)) := by
      rw [mul_pow, neg_eq_neg_one_mul a, mul_pow, pow_succ (-1 : ℂ) n]; ring
    rw [hneg]
    field_simp [hqn1, h1qn]; ring
  have heul : (∑' n : ℕ, (-a) ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) /
      TauCeti.qPochhammer q q (n + 1)) = TauCeti.qPochhammerInf (a * q) q - 1 := by
    have hsum1 : Summable fun n : ℕ ↦
        (-a) ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) / TauCeti.qPochhammer q q (n + 1) :=
      summable_neg_pow_tri_div_qPochhammer hq
    have hsum0 : Summable fun n : ℕ ↦
        (-a) ^ n * q ^ (n * (n + 1) / 2) / TauCeti.qPochhammer q q n :=
      (summable_nat_add_iff 1).mp hsum1
    have hsplit := hsum0.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one, pow_zero, zero_mul, Nat.zero_div,
      TauCeti.qPochhammer_zero, mul_one, div_one] at hsplit
    rw [euler_qPochhammerInf_alt a hq] at hsplit
    exact eq_sub_of_add_eq' hsplit
  have hinf_ne : TauCeti.qPochhammerInf (a * q) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq haq
  have hPI : P * TauCeti.qPochhammerInf (a * q) q = 1 := inv_mul_cancel₀ hinf_ne
  rw [ht1_eq] at heq
  have hSF2 : S = -(P * ∑' n : ℕ, f2 n) := by
    linear_combination heq + P * (hcomb.trans heul) + hPI
  have hIS : TauCeti.qPochhammerInf (a * q) q * S = -(∑' n : ℕ, f2 n) := by
    rw [hSF2, mul_neg, ← mul_assoc, mul_inv_cancel₀ hinf_ne, one_mul]
  rw [hIS, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  dsimp only [f2]
  rw [← neg_div, neg_eq_neg_one_mul a, mul_pow, pow_succ (-1 : ℂ) n]
  ring

end Papers.arxiv_2011_07767
