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

public import Papers.arxiv_2011_07767.HeineLimit

import PaperLib.Analysis.QCalculus.ThreePhiTwo

/-!
# Theorem 2.1: Two-Variable Generalization of Dixit--Maji and Analytic Helpers

This module establishes the main two-variable $q$-series identity `theorem_2_1` (`(2.1)`) from
Sections 2 and 4 of `arXiv:2011.07767`, together with shared analytic, $q$-Pochhammer, and limit
sequence helpers used across downstream sections, under standard Lean axioms:

- **Main Theorem 2.1 (`theorem_2_1`, `(2.1)`)**:
  Proved via Hall's ${}_3\phi_2$ transformation (`Gasper--Rahman (III.9)`,
  `QCalculus.phi32_hall_transform`, handling `q = 0` directly and `b = 0` via
  `QCalculus.phi21_heine_second`), together with absolute convergence of both series
  (`summable_theorem_2_1_lhs`, `summable_theorem_2_1_rhs`).
- **Shared analytic and $q$-Pochhammer API**:
  Exports norm bounds, nonvanishing criteria (`qPochhammer_ne_zero_of_norm_lt_one`), ratio shift
  identities (`qPochhammer_mul_q_eq`, `qPochhammerInf_shift_div`), holomorphic $q$-Pochhammer
  differentiability, and null/unit approximation sequences (`posDivSeq`, `oneAddDivSeq`).

## Main declarations

- `Papers.«arxiv-2011.07767».summable_theorem_2_1_lhs`
- `Papers.«arxiv-2011.07767».summable_theorem_2_1_rhs`
- `Papers.«arxiv-2011.07767».theorem_2_1`

## Source correspondence

Source file: `main.tex`:
- Section 2 (`L272–279`): Theorem 2.1 (`(2.1)`).
- Section 4 (`L600–640`): proof of Theorem 2.1.
-/

public section

namespace Papers.arxiv_2011_07767

/-! ### Analytic and $q$-Pochhammer helpers -/

/-- Norm bound `‖a * q ^ k‖ < 1` when `‖q‖ < 1` and `‖a‖ < 1`. -/
theorem norm_mul_pow_lt_one {a q : ℂ} (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) (k : ℕ) :
    ‖a * q ^ k‖ < 1 := by
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt ha

/-- Non-equality `a * q ^ k ≠ 1` when `‖q‖ < 1` and `‖a‖ < 1`. -/
theorem mul_pow_ne_one_of_norm_lt_one {a q : ℂ} (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) (k : ℕ) :
    a * q ^ k ≠ 1 := fun h ↦ by
  have h1 := norm_mul_pow_lt_one hq ha k; rw [h, norm_one] at h1; exact lt_irrefl _ h1

/-- Nonvanishing `1 - x * q ^ k ≠ 0` when `‖q‖ < 1` and `‖x‖ < 1`. -/
theorem one_sub_mul_pow_ne_zero {x q : ℂ} (hq : ‖q‖ < 1) (hx : ‖x‖ < 1) (k : ℕ) :
    1 - x * q ^ k ≠ 0 :=
  sub_ne_zero.mpr (mul_pow_ne_one_of_norm_lt_one hq hx k).symm

/-- Lower bound `1 - r ≤ ‖1 - x * q ^ m‖` when `‖q‖ < 1` and `‖x‖ ≤ r`. -/
theorem norm_one_sub_mul_pow_ge {x q : ℂ} {r : ℝ} (hq : ‖q‖ < 1) (hx : ‖x‖ ≤ r)
    (m : ℕ) : 1 - r ≤ ‖1 - x * q ^ m‖ := by
  have htri : 1 - ‖x * q ^ m‖ ≤ ‖1 - x * q ^ m‖ := by
    simpa using norm_sub_norm_le (1 : ℂ) (x * q ^ m)
  have hxm : ‖x * q ^ m‖ ≤ r := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg x)
      (pow_le_one₀ (norm_nonneg q) hq.le)).trans hx
  linarith

/-- Nonvanishing `(a; q)_n ≠ 0` when `‖q‖ < 1` and `‖a‖ < 1`. -/
theorem qPochhammer_ne_zero_of_norm_lt_one {a q : ℂ} (hq : ‖q‖ < 1) (ha : ‖a‖ < 1)
    (n : ℕ) : TauCeti.qPochhammer a q n ≠ 0 :=
  TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ mul_pow_ne_one_of_norm_lt_one hq ha k

/-- Exponential bound `‖(w; q)_n‖ ≤ exp (R / (1 - ‖q‖))` when `‖w‖ ≤ R`. -/
theorem norm_qPochhammer_le_exp_of_le {w q : ℂ} {R : ℝ} (hq : ‖q‖ < 1) (hw : ‖w‖ ≤ R)
    (n : ℕ) : ‖TauCeti.qPochhammer w q n‖ ≤ Real.exp (R / (1 - ‖q‖)) :=
  (QCalculus.norm_qPochhammer_le_exp w hq n).trans
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hw (sub_pos.mpr hq).le))

/-- Uniform positive lower bound on `‖1 - b * q ^ k‖` when `b * q ^ k ≠ 1` for all `k`. -/
theorem exists_pos_le_norm_one_sub_mul_pow {b q : ℂ} (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, b * q ^ k ≠ 1) :
    ∃ L : ℝ, 0 < L ∧ ∀ k : ℕ, L ≤ ‖1 - b * q ^ k‖ := by
  have htend : Filter.Tendsto (fun k : ℕ ↦ ‖b * q ^ k‖) Filter.atTop (nhds 0) := by
    simpa [norm_mul, norm_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).const_mul ‖b‖
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (htend.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  have hfin : ∀ m : ℕ, ∃ L : ℝ, 0 < L ∧ ∀ k < m, L ≤ ‖1 - b * q ^ k‖ := by
    intro m; induction m with
    | zero => exact ⟨1, one_pos, fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨L, hLp, hL⟩ := ih
      refine ⟨min L ‖1 - b * q ^ m‖, lt_min hLp (norm_pos_iff.mpr (sub_ne_zero.mpr (hb m).symm)),
        fun k hk ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact (min_le_left _ _).trans (hL k hlt)
      · exact min_le_right _ _
  obtain ⟨L0, hL0p, hL0⟩ := hfin M
  refine ⟨min (1 / 2 : ℝ) L0, lt_min (by norm_num) hL0p, fun k ↦ ?_⟩
  by_cases hk : M ≤ k
  · have htri : 1 - ‖b * q ^ k‖ ≤ ‖1 - b * q ^ k‖ := by
      simpa using norm_sub_norm_le (1 : ℂ) (b * q ^ k)
    exact (min_le_left _ _).trans (by linarith [hM k hk])
  · exact (min_le_right _ _).trans (hL0 k (Nat.lt_of_not_ge hk))

/-- Summability of `A ^ (n + 1) * r ^ ((n + 1) * (n + 2) / 2)` for `0 ≤ r < 1`. -/
theorem summable_pow_mul_tri {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (A : ℝ) (hA : 0 ≤ A) :
    Summable fun n : ℕ ↦ A ^ (n + 1) * r ^ ((n + 1) * (n + 2) / 2) := by
  by_cases hr0' : r = 0
  · subst hr0'
    exact summable_of_ne_finset_zero (s := ∅) fun n _ ↦ by
      simp [zero_pow (Nat.div_pos (by nlinarith) (by norm_num) :
        0 < (n + 1) * (n + 2) / 2).ne']
  have htend : Filter.Tendsto (fun K : ℕ ↦ A * r ^ K) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul A
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    (htend.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine (summable_nat_add_iff (2 * K)).mp ?_
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (pow_nonneg hA _) (pow_nonneg hr0 _))
    (fun n ↦ ?_) ((summable_geometric_two).mul_left ((1 / 2 : ℝ) ^ (2 * K + 1)))
  have hexp : (n + 2 * K + 1) * K ≤ (n + 2 * K + 1) * (n + 2 * K + 2) / 2 :=
    (Nat.le_div_iff_mul_le (by norm_num)).mpr
      (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by omega))
  calc A ^ (n + 2 * K + 1) * r ^ ((n + 2 * K + 1) * (n + 2 * K + 2) / 2)
      ≤ A ^ (n + 2 * K + 1) * r ^ ((n + 2 * K + 1) * K) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1.le hexp) (pow_nonneg hA _)
    _ = (A * r ^ K) ^ (n + 2 * K + 1) := by rw [mul_pow, ← pow_mul, mul_comm K]
    _ ≤ (1 / 2 : ℝ) ^ (n + 2 * K + 1) :=
        pow_le_pow_left₀ (mul_nonneg hA (pow_nonneg hr0 K)) (hK K le_rfl) _
    _ = (1 / 2 : ℝ) ^ (2 * K + 1) * (1 / 2 : ℝ) ^ n := by
        rw [show n + 2 * K + 1 = (2 * K + 1) + n by omega, pow_add]

/-- Ratio identity `(x; q)_{n + 1} / (x q; q)_{n + 1} = (1 - x) / (1 - x q ^ (n + 1))`. -/
theorem qPochhammer_ratio_succ {K : Type*} [Field K] (x q : K) (n : ℕ)
    (hxq : TauCeti.qPochhammer (x * q) q n ≠ 0) (hxqn : 1 - x * q ^ (n + 1) ≠ 0) :
    TauCeti.qPochhammer x q (n + 1) / TauCeti.qPochhammer (x * q) q (n + 1) =
      (1 - x) / (1 - x * q ^ (n + 1)) := by
  rw [TauCeti.qPochhammer_succ_left, TauCeti.qPochhammer_succ,
    show x * q * q ^ n = x * q ^ (n + 1) by ring]
  field_simp [hxq, hxqn]

/-- Shift identity `(x q; q)_m = (x; q)_m * (1 - x q ^ m) / (1 - x)`. -/
theorem qPochhammer_mul_q_eq {K : Type*} [Field K] (x q : K) (m : ℕ) (hx : 1 - x ≠ 0) :
    TauCeti.qPochhammer (x * q) q m =
      TauCeti.qPochhammer x q m * (1 - x * q ^ m) / (1 - x) := by
  rw [eq_div_iff hx, mul_comm _ (1 - x), ← TauCeti.qPochhammer_succ_left, TauCeti.qPochhammer_succ]

/-- Infinite ratio `(a; q)_∞ / (a q; q)_∞ = 1 - a` for `‖q‖ < 1`. -/
theorem qPochhammerInf_shift_div {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {a q : 𝕜} (hq : ‖q‖ < 1) (ha : TauCeti.qPochhammerInf (a * q) q ≠ 0) :
    TauCeti.qPochhammerInf a q / TauCeti.qPochhammerInf (a * q) q = 1 - a := by
  rw [TauCeti.qPochhammerInf_eq_mul_shift hq a, mul_div_cancel_right₀ _ ha]

private lemma qPochhammerInf_pref_ratio {c x q : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1)
    (hx : ‖x‖ < 1) :
    (TauCeti.qPochhammerInf (c * q) q * TauCeti.qPochhammerInf (x * q) q) /
        (TauCeti.qPochhammerInf (c * q ^ 2) q * TauCeti.qPochhammerInf x q) =
      (1 - c * q) / (1 - x) := by
  have hc2 : c * q * q = c * q ^ 2 := by ring
  have h1 : TauCeti.qPochhammerInf (c * q) q / TauCeti.qPochhammerInf (c * q ^ 2) q =
      1 - c * q := by
    rw [← hc2]
    exact qPochhammerInf_shift_div hq (TauCeti.qPochhammerInf_ne_zero hq fun k ↦ by
      rw [show c * q * q * q ^ k = (c * q) * q ^ (k + 1) by ring]
      exact mul_pow_ne_one_of_norm_lt_one hq hcq (k + 1))
  have hx0 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hx
  have hx1 : TauCeti.qPochhammerInf (x * q) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero hq fun k ↦ by
      rw [show x * q * q ^ k = x * q ^ (k + 1) by ring]
      exact mul_pow_ne_one_of_norm_lt_one hq hx (k + 1)
  have h2 := qPochhammerInf_shift_div hq hx1
  have h1x : 1 - x ≠ 0 := by simpa using one_sub_mul_pow_ne_zero hq hx 0
  calc _ = (TauCeti.qPochhammerInf (c * q) q / TauCeti.qPochhammerInf (c * q ^ 2) q) *
          (TauCeti.qPochhammerInf (x * q) q / TauCeti.qPochhammerInf x q) := by ring
    _ = (1 - c * q) * (1 - x)⁻¹ := by congr 1; field_simp [hx0, hx1, h1x] at h2 ⊢; exact h2.symm
    _ = (1 - c * q) / (1 - x) := div_eq_mul_inv _ _

/-- Positive null sequence `δ / (k + 1)` embedded in `ℂ`. -/
noncomputable def posDivSeq (δ : ℝ) (k : ℕ) : ℂ := ((δ / (k + 1 : ℝ) : ℝ) : ℂ)

/-- Nonvanishing of `posDivSeq δ k` for `0 < δ`. -/
theorem posDivSeq_ne_zero {δ : ℝ} (hδ : 0 < δ) (k : ℕ) : posDivSeq δ k ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (div_pos hδ (by positivity)).ne'

/-- Norm bound `‖posDivSeq δ k‖ ≤ δ` for `0 < δ`. -/
theorem norm_posDivSeq_le {δ : ℝ} (hδ : 0 < δ) (k : ℕ) : ‖posDivSeq δ k‖ ≤ δ := by
  rw [posDivSeq, Complex.norm_real, Real.norm_of_nonneg (div_pos hδ (by positivity)).le]
  exact div_le_self hδ.le (by linarith)

/-- Convergence `posDivSeq δ k → 0` as `k → ∞`. -/
theorem tendsto_posDivSeq (δ : ℝ) :
    Filter.Tendsto (posDivSeq δ) Filter.atTop (nhds 0) := by
  have hreal : Filter.Tendsto (fun k : ℕ ↦ δ / (k + 1 : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hcomp := (Complex.continuous_ofReal.tendsto 0).comp hreal
  rw [Complex.ofReal_zero] at hcomp
  exact hcomp

/-- Sequence `1 + δ / (k + 1)` approaching `1` while keeping `‖u k * q‖ ≤ (1 + ‖q‖) / 2`. -/
noncomputable def oneAddDivSeq (q : ℂ) (k : ℕ) : ℂ :=
  1 + posDivSeq ((1 - ‖q‖) / (2 * (‖q‖ + 1))) k

/-- Nonvanishing of `oneAddDivSeq q k` for `‖q‖ < 1`. -/
theorem oneAddDivSeq_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) : oneAddDivSeq q k ≠ 0 := by
  intro h
  have hδ : 0 < (1 - ‖q‖) / (2 * (‖q‖ + 1)) := div_pos (sub_pos.mpr hq) (by positivity)
  have hre : oneAddDivSeq q k = ((1 + (1 - ‖q‖) / (2 * (‖q‖ + 1)) / (k + 1 : ℝ) : ℝ) : ℂ) := by
    simp only [oneAddDivSeq, posDivSeq, Complex.ofReal_add, Complex.ofReal_one]
  rw [hre, Complex.ofReal_eq_zero] at h
  have : 0 < 1 + (1 - ‖q‖) / (2 * (‖q‖ + 1)) / (k + 1 : ℝ) := by positivity
  linarith

/-- Avoidance of `1` by `oneAddDivSeq q k` for `‖q‖ < 1`. -/
theorem oneAddDivSeq_ne_one {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) : oneAddDivSeq q k ≠ 1 := by
  intro h
  have h0 : posDivSeq ((1 - ‖q‖) / (2 * (‖q‖ + 1))) k = 0 := by
    have := sub_eq_zero.mpr h; simpa [oneAddDivSeq] using this
  exact posDivSeq_ne_zero (div_pos (sub_pos.mpr hq) (by positivity)) k h0

/-- Lower norm bound `1 ≤ ‖oneAddDivSeq q k‖` for `‖q‖ < 1`. -/
theorem one_le_norm_oneAddDivSeq {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    1 ≤ ‖oneAddDivSeq q k‖ := by
  have hδ : 0 < (1 - ‖q‖) / (2 * (‖q‖ + 1)) := div_pos (sub_pos.mpr hq) (by positivity)
  have hre : oneAddDivSeq q k = ((1 + (1 - ‖q‖) / (2 * (‖q‖ + 1)) / (k + 1 : ℝ) : ℝ) : ℂ) := by
    simp only [oneAddDivSeq, posDivSeq, Complex.ofReal_add, Complex.ofReal_one]
  rw [hre, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  linarith [div_nonneg hδ.le (by positivity : (0 : ℝ) ≤ (k + 1 : ℝ))]

/-- Product norm bound `‖oneAddDivSeq q k * q‖ ≤ (1 + ‖q‖) / 2` for `‖q‖ < 1`. -/
theorem norm_oneAddDivSeq_mul_le {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    ‖oneAddDivSeq q k * q‖ ≤ (1 + ‖q‖) / 2 := by
  set δ := (1 - ‖q‖) / (2 * (‖q‖ + 1))
  have hδ : 0 < δ := div_pos (sub_pos.mpr hq) (by positivity)
  have hre : oneAddDivSeq q k = ((1 + δ / (k + 1 : ℝ) : ℝ) : ℂ) := by
    simp only [oneAddDivSeq, posDivSeq, δ, Complex.ofReal_add, Complex.ofReal_one]
  rw [norm_mul, hre, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hk1 : δ / (k + 1 : ℝ) ≤ δ := div_le_self hδ.le (by linarith)
  have hmul : δ * ‖q‖ ≤ (1 - ‖q‖) / 2 := by
    dsimp only [δ]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [norm_nonneg q]
  calc (1 + δ / (k + 1 : ℝ)) * ‖q‖ ≤ (1 + δ) * ‖q‖ := by gcongr
    _ = ‖q‖ + δ * ‖q‖ := by ring
    _ ≤ (1 + ‖q‖) / 2 := by linarith

/-- Convergence `oneAddDivSeq q k → 1` as `k → ∞`. -/
theorem tendsto_oneAddDivSeq (q : ℂ) :
    Filter.Tendsto (oneAddDivSeq q) Filter.atTop (nhds 1) := by
  have h := tendsto_const_nhds (x := (1 : ℂ)).add
    (tendsto_posDivSeq ((1 - ‖q‖) / (2 * (‖q‖ + 1))))
  rw [add_zero] at h
  exact h

/-- Complex differentiability of `w ↦ (α w; q)_k` when `α` is differentiable. -/
theorem differentiable_qPochhammer (q : ℂ) (k : ℕ) {α : ℂ → ℂ} (hα : Differentiable ℂ α) :
    Differentiable ℂ fun w ↦ TauCeti.qPochhammer (α w) q k := by
  induction k with
  | zero => simp [differentiable_const]
  | succ k ih =>
    simpa only [TauCeti.qPochhammer_succ] using by fun_prop

/-- Convergence `(u k * x; q)_m → 1` when `u k → 0`. -/
theorem tendsto_qPochhammer_zero {u : ℕ → ℂ} (hu : Filter.Tendsto u Filter.atTop (nhds 0))
    (x q : ℂ) (m : ℕ) :
    Filter.Tendsto (fun k : ℕ ↦ TauCeti.qPochhammer (u k * x) q m) Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun k : ℕ ↦ ∏ j ∈ Finset.range m, (1 - u k * x * q ^ j))
      Filter.atTop (nhds (∏ _j ∈ Finset.range m, (1 : ℂ))) :=
    tendsto_finsetProd _ fun j _ ↦ by
      simpa using tendsto_const_nhds.sub (((hu.mul_const x).mul_const (q ^ j)))
  simpa [TauCeti.qPochhammer_def] using h1

/-- Convergence `(x / u k; q)_m → (x; q)_m` when `u k → 1`. -/
theorem tendsto_qPochhammer_div {u : ℕ → ℂ} (hu : Filter.Tendsto u Filter.atTop (nhds 1))
    (x q : ℂ) (m : ℕ) :
    Filter.Tendsto (fun k : ℕ ↦ TauCeti.qPochhammer (x / u k) q m)
      Filter.atTop (nhds (TauCeti.qPochhammer x q m)) := by
  simp only [TauCeti.qPochhammer_def]
  exact tendsto_finsetProd _ fun j _ ↦ by
    simpa using tendsto_const_nhds.sub (((tendsto_const_nhds.div hu one_ne_zero).mul_const (q ^ j)))

/-- Triangular index sum `∑ i : Fin (L + 1), (i.1 + 1) = (L + 1) * (L + 2) / 2`. -/
theorem sum_fin_succ_eq_tri (L : ℕ) :
    (∑ i : Fin (L + 1), (i.1 + 1)) = (L + 1) * (L + 2) / 2 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    simp only [Fin.val_castSucc, ih]
    have h1 : 2 ∣ (L + 1) * (L + 2) := Nat.even_mul_succ_self (L + 1) |>.two_dvd
    refine Nat.eq_div_of_mul_eq_left (by norm_num) ?_
    rw [add_mul, Nat.div_mul_cancel h1]; ring


/-! ### Section 2: Theorem 2.1 (Two-Variable Dixit--Maji Identity) -/

/-- Absolute summability (and hence summability) of the left-hand side series in `theorem_2_1`. -/
theorem summable_theorem_2_1_lhs {a b c d q : ℂ} (hq : ‖q‖ < 1) (had : ‖a * d‖ < 1)
    (hcq : ‖c * q‖ < 1) (hb_ne : ∀ k : ℕ, b * q ^ k ≠ 1) :
    Summable fun n : ℕ ↦
      TauCeti.qPochhammer (b / a) q (n + 1) * TauCeti.qPochhammer (c / d) q (n + 1) *
        (a * d) ^ (n + 1) /
        (TauCeti.qPochhammer b q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1)) := by
  obtain ⟨Lb, hLb_pos, hLb⟩ := exists_pos_le_norm_qPochhammer hq hb_ne
  obtain ⟨Lcq, hLcq_pos, hLcq⟩ :=
    exists_pos_le_norm_qPochhammer hq (mul_pow_ne_one_of_norm_lt_one hq hcq)
  set E1 := Real.exp (‖b / a‖ / (1 - ‖q‖))
  set E2 := Real.exp (‖c / d‖ / (1 - ‖q‖))
  refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg _) had).mul_left
      (E1 * E2 * ‖a * d‖ / (Lb * Lcq)))).of_norm
  rw [norm_div, norm_mul, norm_mul, norm_mul, norm_pow, pow_succ']
  have h1 : ‖TauCeti.qPochhammer (b / a) q (n + 1)‖ ≤ E1 := QCalculus.norm_qPochhammer_le_exp _ hq _
  have h2 : ‖TauCeti.qPochhammer (c / d) q (n + 1)‖ ≤ E2 := QCalculus.norm_qPochhammer_le_exp _ hq _
  calc _ ≤ (E1 * E2 * (‖a * d‖ * ‖a * d‖ ^ n)) / (Lb * Lcq) :=
        div_le_div₀ (by positivity) (by gcongr) (mul_pos hLb_pos hLcq_pos)
          (mul_le_mul (hLb _) (hLcq _) hLcq_pos.le (norm_nonneg _))
    _ = E1 * E2 * ‖a * d‖ / (Lb * Lcq) * ‖a * d‖ ^ n := by ring

/-- Absolute summability (and hence summability) of the right-hand side series in `theorem_2_1`. -/
theorem summable_theorem_2_1_rhs {a b c d q : ℂ} (hq : ‖q‖ < 1) (had : ‖a * d‖ < 1)
    (hcq : ‖c * q‖ < 1) (hb_ne : ∀ k : ℕ, b * q ^ k ≠ 1) :
    Summable fun m : ℕ ↦
      TauCeti.qPochhammer a q m * TauCeti.qPochhammer (b * d / c) q m * c ^ m /
        (TauCeti.qPochhammer b q m * TauCeti.qPochhammer (a * d) q m) *
        (a * d * q ^ m / (1 - a * d * q ^ m) - b * q ^ m / (1 - b * q ^ m)) := by
  obtain ⟨Lb, hLb_pos, hLb⟩ := exists_pos_le_norm_qPochhammer hq hb_ne
  obtain ⟨Lad, hLad_pos, hLad⟩ :=
    exists_pos_le_norm_qPochhammer hq (mul_pow_ne_one_of_norm_lt_one hq had)
  obtain ⟨L1b, hL1b_pos, hL1b⟩ := exists_pos_le_norm_one_sub_mul_pow hq hb_ne
  set E1 := Real.exp (‖a‖ / (1 - ‖q‖))
  set E2 := Real.exp (‖b * d / c‖ / (1 - ‖q‖))
  have h1ad_pos : 0 < 1 - ‖a * d‖ := sub_pos.mpr had
  refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg _) hcq).mul_left
      (E1 * E2 * ‖a * d - b‖ / (Lb * Lad * ((1 - ‖a * d‖) * L1b))))).of_norm
  have hne1 : 1 - a * d * q ^ m ≠ 0 := one_sub_mul_pow_ne_zero hq had m
  have hne2 : 1 - b * q ^ m ≠ 0 := sub_ne_zero.mpr (hb_ne m).symm
  have hdiff : c ^ m * (a * d * q ^ m / (1 - a * d * q ^ m) - b * q ^ m / (1 - b * q ^ m)) =
      (a * d - b) * (c * q) ^ m / ((1 - a * d * q ^ m) * (1 - b * q ^ m)) := by
    rw [div_sub_div _ _ hne1 hne2, mul_div_assoc', mul_pow]
    congr 1; ring
  have hrew :
      TauCeti.qPochhammer a q m * TauCeti.qPochhammer (b * d / c) q m * c ^ m /
          (TauCeti.qPochhammer b q m * TauCeti.qPochhammer (a * d) q m) *
          (a * d * q ^ m / (1 - a * d * q ^ m) - b * q ^ m / (1 - b * q ^ m)) =
        TauCeti.qPochhammer a q m * TauCeti.qPochhammer (b * d / c) q m *
          ((a * d - b) * (c * q) ^ m) /
          (TauCeti.qPochhammer b q m * TauCeti.qPochhammer (a * d) q m *
            ((1 - a * d * q ^ m) * (1 - b * q ^ m))) := by
    calc _ = (TauCeti.qPochhammer a q m * TauCeti.qPochhammer (b * d / c) q m /
            (TauCeti.qPochhammer b q m * TauCeti.qPochhammer (a * d) q m)) *
            (c ^ m * (a * d * q ^ m / (1 - a * d * q ^ m) - b * q ^ m / (1 - b * q ^ m))) := by
          ring
      _ = _ := by rw [hdiff, div_mul_div_comm]
  rw [hrew, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow]
  have h1 : ‖TauCeti.qPochhammer a q m‖ ≤ E1 := QCalculus.norm_qPochhammer_le_exp _ hq _
  have h2 : ‖TauCeti.qPochhammer (b * d / c) q m‖ ≤ E2 := QCalculus.norm_qPochhammer_le_exp _ hq _
  have h1ad : 1 - ‖a * d‖ ≤ ‖1 - a * d * q ^ m‖ := norm_one_sub_mul_pow_ge hq le_rfl m
  have hden : Lb * Lad * ((1 - ‖a * d‖) * L1b) ≤
      ‖TauCeti.qPochhammer b q m‖ * ‖TauCeti.qPochhammer (a * d) q m‖ *
        (‖1 - a * d * q ^ m‖ * ‖1 - b * q ^ m‖) :=
    mul_le_mul (mul_le_mul (hLb _) (hLad _) hLad_pos.le (norm_nonneg _))
      (mul_le_mul h1ad (hL1b _) hL1b_pos.le (norm_nonneg _)) (by positivity) (by positivity)
  calc _ ≤ (E1 * E2 * (‖a * d - b‖ * ‖c * q‖ ^ m)) / (Lb * Lad * ((1 - ‖a * d‖) * L1b)) :=
        div_le_div₀ (by positivity) (by gcongr) (by positivity) hden
    _ = E1 * E2 * ‖a * d - b‖ / (Lb * Lad * ((1 - ‖a * d‖) * L1b)) * ‖c * q‖ ^ m := by ring

/-- **Theorem 2.1 (`(2.1)`)**: Two-variable generalization of Dixit--Maji's $q$-series identity. -/
theorem theorem_2_1 {a b c d q : ℂ} (hq : ‖q‖ < 1) (had : ‖a * d‖ < 1) (hcq : ‖c * q‖ < 1)
    (ha0 : a ≠ 0) (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hadb : a * d - b ≠ 0)
    (hb_ne : ∀ k : ℕ, b * q ^ k ≠ 1) :
    (∑' n : ℕ, TauCeti.qPochhammer (b / a) q (n + 1) * TauCeti.qPochhammer (c / d) q (n + 1) *
        (a * d) ^ (n + 1) /
        (TauCeti.qPochhammer b q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1))) =
      ((a - b) * (d - c) / (a * d - b)) *
        ∑' m : ℕ, TauCeti.qPochhammer a q m * TauCeti.qPochhammer (b * d / c) q m * c ^ m /
          (TauCeti.qPochhammer b q m * TauCeti.qPochhammer (a * d) q m) *
          (a * d * q ^ m / (1 - a * d * q ^ m) - b * q ^ m / (1 - b * q ^ m)) := by
  have hb0_ne : 1 - b ≠ 0 := sub_ne_zero.mpr (by simpa using (hb_ne 0).symm)
  have had1_ne : 1 - a * d ≠ 0 := by simpa using one_sub_mul_pow_ne_zero hq had 0
  by_cases hq0 : q = 0
  · subst hq0
    have hL :
        (∑' n : ℕ, TauCeti.qPochhammer (b / a) 0 (n + 1) *
            TauCeti.qPochhammer (c / d) 0 (n + 1) * (a * d) ^ (n + 1) /
            (TauCeti.qPochhammer b 0 (n + 1) * TauCeti.qPochhammer (c * 0) 0 (n + 1))) =
          ((1 - b / a) * (1 - c / d) / (1 - b)) * ((a * d) * (1 - a * d)⁻¹) := by
      have hterm : (fun n : ℕ ↦ TauCeti.qPochhammer (b / a) 0 (n + 1) *
            TauCeti.qPochhammer (c / d) 0 (n + 1) * (a * d) ^ (n + 1) /
            (TauCeti.qPochhammer b 0 (n + 1) * TauCeti.qPochhammer (c * 0) 0 (n + 1))) =
          fun n : ℕ ↦ ((1 - b / a) * (1 - c / d) / (1 - b)) * ((a * d) * (a * d) ^ n) := by
        ext n; simp only [TauCeti.qPochhammer_zero_right_succ, mul_zero, sub_zero, mul_one,
          pow_succ']; ring
      rw [hterm, tsum_mul_left, tsum_mul_left, tsum_geometric_of_norm_lt_one had]
    have hR :
        (∑' m : ℕ, TauCeti.qPochhammer a 0 m * TauCeti.qPochhammer (b * d / c) 0 m * c ^ m /
            (TauCeti.qPochhammer b 0 m * TauCeti.qPochhammer (a * d) 0 m) *
            (a * d * (0 : ℂ) ^ m / (1 - a * d * (0 : ℂ) ^ m) -
              b * (0 : ℂ) ^ m / (1 - b * (0 : ℂ) ^ m))) =
          a * d / (1 - a * d) - b / (1 - b) := by
      rw [tsum_eq_single 0] <;> simp +contextual [zero_pow]
    rw [hL, hR]; field_simp [ha0, hd0, hb0_ne, had1_ne, hadb]; ring
  have hcq1_ne : 1 - c * q ≠ 0 := by simpa using one_sub_mul_pow_ne_zero hq hcq 0
  have hcqn_ne : ∀ n, TauCeti.qPochhammer (c * q ^ 2) q n ≠ 0 := fun n ↦
    TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ by
      rw [show c * q ^ 2 * q ^ k = (c * q) * q ^ (k + 1) by ring]
      exact mul_pow_ne_one_of_norm_lt_one hq hcq (k + 1)
  have hadmn_ne : ∀ m, TauCeti.qPochhammer (a * d * q) q m ≠ 0 := fun m ↦
    TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ by
      rw [show a * d * q * q ^ k = (a * d) * q ^ (k + 1) by ring]
      exact mul_pow_ne_one_of_norm_lt_one hq had (k + 1)
  by_cases hb0 : b = 0
  · subst hb0
    have hH := QCalculus.phi21_heine_second (c * q / d) hq had
      (by rw [show c * q ^ 2 / q = c * q by field_simp [hq0]]; exact hcq)
      hq0 (mul_ne_zero hc0 (pow_ne_zero 2 hq0))
      (fun k ↦ by rw [show c * q ^ 2 * q ^ k = c * q * q ^ (k + 1) by ring]
                  exact mul_pow_ne_one_of_norm_lt_one hq hcq (k + 1))
      (fun k ↦ by rw [show q * (a * d) * q ^ k = (a * d) * q ^ (k + 1) by ring]
                  exact mul_pow_ne_one_of_norm_lt_one hq had (k + 1))
    rw [QCalculus.phi21_eq_tsum, QCalculus.phi21_eq_tsum,
      show (c * q / d) * q * (a * d) / (c * q ^ 2) = a by field_simp [hc0, hd0, hq0],
      show c * q ^ 2 / q = c * q by field_simp [hq0],
      show q * (a * d) = a * d * q by ring, qPochhammerInf_pref_ratio hq hcq had] at hH
    have hL :
        (∑' n : ℕ, TauCeti.qPochhammer (0 / a) q (n + 1) *
            TauCeti.qPochhammer (c / d) q (n + 1) * (a * d) ^ (n + 1) /
            (TauCeti.qPochhammer 0 q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1))) =
          ((1 - c / d) * (a * d) / (1 - c * q)) *
            ∑' n : ℕ, TauCeti.qPochhammer (c * q / d) q n * TauCeti.qPochhammer q q n /
              (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (c * q ^ 2) q n) *
              (a * d) ^ n := by
      rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
      have hqn := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n
      simp only [zero_div, TauCeti.qPochhammer_zero_left, one_mul]
      rw [TauCeti.qPochhammer_succ_left (c / d), TauCeti.qPochhammer_succ_left (c * q),
        show c / d * q = c * q / d by ring, show c * q * q = c * q ^ 2 by ring, pow_succ']
      field_simp [hqn, hcq1_ne]
    have hR :
        ((a - 0) * (d - c) / (a * d - 0)) *
            (∑' m : ℕ, TauCeti.qPochhammer a q m * TauCeti.qPochhammer (0 * d / c) q m * c ^ m /
              (TauCeti.qPochhammer 0 q m * TauCeti.qPochhammer (a * d) q m) *
              (a * d * q ^ m / (1 - a * d * q ^ m) - 0 * q ^ m / (1 - 0 * q ^ m))) =
          ((1 - c / d) * (a * d) / (1 - c * q)) * ((1 - c * q) / (1 - a * d) *
            ∑' m : ℕ, TauCeti.qPochhammer a q m * TauCeti.qPochhammer q q m /
              (TauCeti.qPochhammer q q m * TauCeti.qPochhammer (a * d * q) q m) *
              (c * q) ^ m) := by
      rw [← mul_assoc,
        show ((1 - c / d) * (a * d) / (1 - c * q)) * ((1 - c * q) / (1 - a * d)) =
          (1 - c / d) * (a * d) / (1 - a * d) by field_simp [hcq1_ne],
        ← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      have hqm := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq m
      have hadm0 := qPochhammer_ne_zero_of_norm_lt_one hq had m
      have had1m : 1 - a * d * q ^ m ≠ 0 := one_sub_mul_pow_ne_zero hq had m
      simp only [sub_zero, zero_mul, zero_div, TauCeti.qPochhammer_zero_left, mul_one, one_mul]
      rw [qPochhammer_mul_q_eq (a * d) q m had1_ne, mul_pow]
      field_simp [ha0, hd0, hqm, had1_ne, had1m, hadm0]
    rw [hL, hH, ← hR]
  have hS := QCalculus.phi32_hall_transform (a := q) (b := b * q / a) (c := c * q / d)
    (d := b * q) (e := c * q ^ 2) hq
    hq0 (div_ne_zero (mul_ne_zero hb0 hq0) ha0) (div_ne_zero (mul_ne_zero hc0 hq0) hd0)
    (mul_ne_zero hb0 hq0)
    (by rw [show b * q * (c * q ^ 2) / (q * (b * q / a) * (c * q / d)) = a * d by
          field_simp [ha0, hb0, hc0, hd0, hq0]]; exact had)
    (by rw [show c * q ^ 2 / q = c * q by field_simp [hq0]]; exact hcq)
    (fun k ↦ by rw [show b * q * q ^ k = b * q ^ (k + 1) by ring]; exact hb_ne (k + 1))
    (TauCeti.qPochhammerInf_ne_zero hq fun k ↦ by
      rw [show c * q ^ 2 * q ^ k = c * q * q ^ (k + 1) by ring]
      exact mul_pow_ne_one_of_norm_lt_one hq hcq (k + 1))
    (fun k ↦ by
      rw [show b * q * (c * q ^ 2) / (b * q / a * (c * q / d)) * q ^ k =
        (a * d) * q ^ (k + 1) by field_simp [ha0, hb0, hc0, hd0, hq0]; ring]
      exact mul_pow_ne_one_of_norm_lt_one hq had (k + 1))
  rw [QCalculus.phi32_eq_tsum, QCalculus.phi32_eq_tsum,
    show b * q * (c * q ^ 2) / (q * (b * q / a) * (c * q / d)) = a * d by
      field_simp [ha0, hb0, hc0, hd0, hq0],
    show c * q ^ 2 / q = c * q by field_simp [hq0],
    show b * q * (c * q ^ 2) / (b * q / a * (c * q / d)) = a * d * q by
      field_simp [ha0, hb0, hc0, hd0, hq0],
    show b * q / (b * q / a) = a by field_simp [ha0, hb0, hq0],
    show b * q / (c * q / d) = b * d / c by field_simp [hb0, hc0, hd0, hq0],
    qPochhammerInf_pref_ratio hq hcq had] at hS
  have hL :
      (∑' n : ℕ, TauCeti.qPochhammer (b / a) q (n + 1) * TauCeti.qPochhammer (c / d) q (n + 1) *
          (a * d) ^ (n + 1) /
          (TauCeti.qPochhammer b q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1))) =
        ((1 - b / a) * (1 - c / d) * (a * d) / ((1 - b) * (1 - c * q))) *
          ∑' n : ℕ, TauCeti.qPochhammer q q n * TauCeti.qPochhammer (b * q / a) q n *
            TauCeti.qPochhammer (c * q / d) q n /
            (TauCeti.qPochhammer q q n *
              (TauCeti.qPochhammer (b * q) q n * TauCeti.qPochhammer (c * q ^ 2) q n)) *
            (a * d) ^ n := by
    rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    have hqn := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n
    have hbn : TauCeti.qPochhammer (b * q) q n ≠ 0 :=
      TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ by
        rw [show b * q * q ^ k = b * q ^ (k + 1) by ring]; exact hb_ne (k + 1)
    rw [TauCeti.qPochhammer_succ_left (b / a), TauCeti.qPochhammer_succ_left (c / d),
      TauCeti.qPochhammer_succ_left b, TauCeti.qPochhammer_succ_left (c * q),
      show b / a * q = b * q / a by ring, show c / d * q = c * q / d by ring,
      show c * q * q = c * q ^ 2 by ring, pow_succ']
    field_simp [hqn, hbn, hcqn_ne n, hb0_ne, hcq1_ne]
  have hR :
      ((a - b) * (d - c) / (a * d - b)) *
          (∑' m : ℕ, TauCeti.qPochhammer a q m * TauCeti.qPochhammer (b * d / c) q m * c ^ m /
            (TauCeti.qPochhammer b q m * TauCeti.qPochhammer (a * d) q m) *
            (a * d * q ^ m / (1 - a * d * q ^ m) - b * q ^ m / (1 - b * q ^ m))) =
        ((1 - b / a) * (1 - c / d) * (a * d) / ((1 - b) * (1 - c * q))) *
          ((1 - c * q) / (1 - a * d) *
            ∑' m : ℕ, TauCeti.qPochhammer q q m * TauCeti.qPochhammer a q m *
              TauCeti.qPochhammer (b * d / c) q m /
              (TauCeti.qPochhammer q q m *
                (TauCeti.qPochhammer (b * q) q m * TauCeti.qPochhammer (a * d * q) q m)) *
              (c * q) ^ m) := by
    rw [← mul_assoc,
      show ((1 - b / a) * (1 - c / d) * (a * d) / ((1 - b) * (1 - c * q))) *
          ((1 - c * q) / (1 - a * d)) =
        (a - b) * (d - c) / ((1 - b) * (1 - a * d)) by
        field_simp [ha0, hd0, hb0_ne, hcq1_ne, had1_ne],
      ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have hqm := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq m
    have hbm0 : TauCeti.qPochhammer b q m ≠ 0 :=
      TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ hb_ne k
    have hadm0 := qPochhammer_ne_zero_of_norm_lt_one hq had m
    have h1bm : 1 - b * q ^ m ≠ 0 := sub_ne_zero.mpr (hb_ne m).symm
    have h1adm : 1 - a * d * q ^ m ≠ 0 := one_sub_mul_pow_ne_zero hq had m
    rw [qPochhammer_mul_q_eq b q m hb0_ne, qPochhammer_mul_q_eq (a * d) q m had1_ne, mul_pow]
    field_simp [hadb, hb0_ne, had1_ne, hqm, hbm0, hadm0, h1bm, h1adm]; ring
  rw [hL, hS, ← hR]


end Papers.arxiv_2011_07767
