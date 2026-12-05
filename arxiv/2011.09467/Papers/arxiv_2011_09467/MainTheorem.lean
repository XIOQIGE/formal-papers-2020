module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zaijong Hwang, Christoph A. Marx, Joseph Seaward, Svetlana Jitomirskaya, and Maxim Olshanii,
"Growth of the Wang-Casati-Prosen counter in an integrable billiard", arXiv:2011.09467 (v4),
https://arxiv.org/abs/2011.09467, published in SciPost Phys. 14, 017 (2023),
https://doi.org/10.21468/SciPostPhys.14.2.017. Original paper copyright (c) 2020 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2011_09467.RationalAux
public import Papers.arxiv_2011_09467.ContinuedFractionSeq

/-!
# Shadowing Estimates, Main Unboundedness Theorems, and Explicit Continued-Fraction Growth

This module formalizes Sections 3 (Theorem 3.1), 7 (trajectory shadowing and Theorem 7.1), and 8
(explicit example `\sigma = [0; 2, 3, 4, \dots]`) of Hwang, Marx, Seaward, Jitomirskaya, and
Olshanii (`arXiv:2011.09467v4`).

## Main declarations

- `shadowHorizon`: shadowing time horizon `j_m^{(Q)} = \lfloor a_{n+1} / Q \rfloor q_n`.
- `convergent_drift_lt_inv_mul_convDen`, `rotTraj_convergent_lt_one_sub_inv`: trajectory drift
  and auxiliary rational orbit upper bounds up to `shadowHorizon σ n Q`.
- `rotTraj_eq_rotTraj_convergent_add`, `rotTraj_lt_rotTraj_convergent_add`,
  `rotTraj_convergent_add_le_rotTraj`: exact fractional-part unfolding and shadowing inequalities.
- `rotObs_eq_rotObs_convergent_of_pos`, `counterSum_eq_counterSum_convergent`,
  `counterSum_eq_one_sub_counterSum_convergent`, `natAbs_counterSum_convergent_sub_one_le`,
  `two_mul_div_sub_one_le_natAbs_counterSum_shadowHorizon`,
  `two_mul_div_le_natAbs_counterSum_shadowHorizon`: observable and counter matching along the
  shadowing window, handling both `x₀ ∉ [σ_n, σ)` and `x₀ ∈ [σ_n, σ)`.
- `limsup_counterSum_of_tendsto_odd_conv`, `limsup_counterSum_of_subseq_odd_conv`: Theorem 7.1,
  proving full Lebesgue measure of `Ω(σ)` and `limsup_{j → ∞} |S_j| = ∞`.
- `exists_irrational_set_full_measure_limsup_counterSum`: Theorem 3.1,
  existence of a nonempty set `Σ ⊆ (0, 1)` of irrationals with full-measure initial conditions.
- `shadowHorizon_sigmaFixed_two_one`, `shadowHorizon_sigmaFixed_six_one`,
  `shadowHorizon_sigmaFixed_ten_one`, `eight_le_natAbs_counterSum_sigmaFixed_28`,
  `sixteen_le_natAbs_counterSum_sigmaFixed_55688`,
  `twenty_four_le_natAbs_counterSum_sigmaFixed_695991252`, `limsup_counterSum_sigmaFixed_zero`:
  Section 8 explicit growth indices `j = 28, 55688, 695991252` and lower bounds `8, 16, 24`.

## Source correspondence

- `Hwang_counter_to_arXiv_V12.tex` (`arXiv:2011.09467v4`):
  - Section 3 (Theorem 3.1, Eq. (9), lines 358–369):
    `exists_irrational_set_full_measure_limsup_counterSum`.
  - Section 7 (Theorem 7.1, Eq. (24), Eqs. (39)–(51), lines 785–993):
    `shadowHorizon`, `convergent_drift_lt_inv_mul_convDen`, `rotTraj_convergent_lt_one_sub_inv`,
    `rotTraj_eq_rotTraj_convergent_add`, `rotTraj_lt_rotTraj_convergent_add`,
    `rotTraj_convergent_add_le_rotTraj`, `rotObs_eq_rotObs_convergent_of_pos`,
    `counterSum_eq_counterSum_convergent`, `counterSum_eq_one_sub_counterSum_convergent`,
    `natAbs_counterSum_convergent_sub_one_le`,
    `two_mul_div_sub_one_le_natAbs_counterSum_shadowHorizon`,
    `two_mul_div_le_natAbs_counterSum_shadowHorizon`, `limsup_counterSum_of_tendsto_odd_conv`,
    `limsup_counterSum_of_subseq_odd_conv`.
  - Section 8 (Eq. (52), lines 1037–1088):
    `shadowHorizon_sigmaFixed_two_one`, `shadowHorizon_sigmaFixed_six_one`,
    `shadowHorizon_sigmaFixed_ten_one`, `eight_le_natAbs_counterSum_sigmaFixed_28`,
    `sixteen_le_natAbs_counterSum_sigmaFixed_55688`,
    `twenty_four_le_natAbs_counterSum_sigmaFixed_695991252`, `limsup_counterSum_sigmaFixed_zero`.

## Formalization notes

- In Theorem 7.1, hypothesis (a) states `(a_{n_m})_{m ∈ ℕ}` is unbounded, whereas Eq. (39) and
  Eq. (51) (and Section 8) use unboundedness of `(a_{n_m + 1})_{m ∈ ℕ}`.
- In the proof of Theorem 7.1 (Eq. (48) and Eq. (50)), `f_0^{(σ_n, σ_n)} = f_0^{(σ, σ)}` and
  `S_j^{(σ, σ)} = S_j^{(σ_n, σ_n)}` are stated unconditionally, whereas when
  `x_0 ∈ [σ_{n_m}, σ)` one has `f_0^{(σ_n, σ_n)} = -1 ≠ +1 = f_0^{(σ, σ)}` and
  `S_j^{(σ, σ)} = 1 - S_j^{(σ_n, σ_n)}` for `1 ≤ j ≤ j_m^{(Q)}`. See `README.md`
  (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2011_09467

open Filter MeasureTheory Topology Dynamics PaperLib.Dynamics
open scoped ENNReal

/-! ### Shadowing Horizon and Convergent Orbit Estimates (Section 7) -/

/-- Shadowing horizon `j_m^{(Q)} = \lfloor a_{n+1} / Q \rfloor q_n` over which the irrational
rotation by `σ` shadows its `n`-th continued-fraction convergent `σ_n = p_n / q_n`. -/
noncomputable def shadowHorizon (σ : ℝ) (n Q : ℕ) : ℕ :=
  (cfPartQuotNat σ (n + 1) / Q) * convDen σ n

/-- Definitional formula for `shadowHorizon σ n Q`. -/
theorem shadowHorizon_def (σ : ℝ) (n Q : ℕ) :
    shadowHorizon σ n Q = (cfPartQuotNat σ (n + 1) / Q) * convDen σ n := rfl

/-- When `cfPartQuotNat σ (n + 1) < Q`, the shadowing horizon `shadowHorizon σ n Q` is `0`. -/
theorem shadowHorizon_eq_zero_of_lt {σ : ℝ} {n Q : ℕ} (hlt : cfPartQuotNat σ (n + 1) < Q) :
    shadowHorizon σ n Q = 0 := by
  rw [shadowHorizon_def, Nat.div_eq_of_lt hlt, zero_mul]

/-- When `1 ≤ Q` and `Q ≤ cfPartQuotNat σ (n + 1)`, at least one full convergent period
`convDen σ n` fits inside `shadowHorizon σ n Q`. -/
theorem convDen_le_shadowHorizon {σ : ℝ} {n Q : ℕ} (hQ : 1 ≤ Q)
    (hle : Q ≤ cfPartQuotNat σ (n + 1)) :
    convDen σ n ≤ shadowHorizon σ n Q := by
  rw [shadowHorizon_def]
  have hdiv : 1 ≤ cfPartQuotNat σ (n + 1) / Q := Nat.div_pos hle hQ
  exact Nat.le_mul_of_pos_left _ hdiv

private lemma convergent_lt_of_even {σ : ℝ} (hσ : Irrational σ) {n : ℕ} (hn : Even n) :
    (σ.convergent n : ℝ) < σ := by
  rcases hn with ⟨k, rfl⟩
  simpa [two_mul] using convergent_two_mul_lt_self hσ k

private lemma convDen_mul_sub_convergent_eq_cfApproxDist {σ : ℝ} (hσ : Irrational σ) {n : ℕ}
    (hn : Even n) :
    (convDen σ n : ℝ) * (σ - (σ.convergent n : ℝ)) = cfApproxDist σ n := by
  have hlt := convergent_lt_of_even hσ hn
  have hq : (0 : ℝ) < convDen σ n := by exact_mod_cast one_le_convDen hσ n
  rw [cfApproxDist_def, convergent_eq_convNum_div_convDen hσ n,
    abs_of_nonneg (by
      have hsub : 0 < σ - (convNum σ n : ℝ) / (convDen σ n : ℝ) := by
        rw [← convergent_eq_convNum_div_convDen hσ n]
        exact sub_pos.mpr hlt
      have hmul : 0 < (convDen σ n : ℝ) * (σ - (convNum σ n : ℝ) / (convDen σ n : ℝ)) :=
        mul_pos hq hsub
      nlinarith [mul_div_cancel₀ (convNum σ n : ℝ) hq.ne'])]
  rw [mul_sub, mul_div_cancel₀ _ hq.ne']

/-- Trajectory drift estimate (Eq. (40)): for irrational `σ`, even `n`, `1 ≤ Q`, and
`j < shadowHorizon σ n Q`, `0 ≤ j * (σ - σ_n) < 1 / (Q * q_n)`. -/
theorem convergent_drift_lt_inv_mul_convDen {σ : ℝ} (hσ : Irrational σ) {n Q j : ℕ}
    (hn : Even n) (hQ : 1 ≤ Q) (hj : j < shadowHorizon σ n Q) :
    0 ≤ (j : ℝ) * (σ - (σ.convergent n : ℝ)) ∧
      (j : ℝ) * (σ - (σ.convergent n : ℝ)) < 1 / ((Q : ℝ) * (convDen σ n : ℝ)) := by
  have hdiff_pos : 0 < σ - (σ.convergent n : ℝ) := sub_pos.mpr (convergent_lt_of_even hσ hn)
  refine ⟨mul_nonneg (Nat.cast_nonneg j) hdiff_pos.le, ?_⟩
  have hq_pos : (0 : ℝ) < convDen σ n := by exact_mod_cast one_le_convDen hσ n
  have hq1_pos : (0 : ℝ) < convDen σ (n + 1) := by exact_mod_cast one_le_convDen hσ (n + 1)
  have hQ_pos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have ha_pos : (0 : ℝ) < cfPartQuotNat σ (n + 1) := by
    exact_mod_cast one_le_cfPartQuotNat_succ hσ n
  have hj_real : (j : ℝ) < ((cfPartQuotNat σ (n + 1) / Q : ℕ) : ℝ) * (convDen σ n : ℝ) := by
    exact_mod_cast hj
  have hdiv_le : ((cfPartQuotNat σ (n + 1) / Q : ℕ) : ℝ) ≤
      (cfPartQuotNat σ (n + 1) : ℝ) / (Q : ℝ) :=
    Nat.cast_div_le
  have hj_bound :
      (j : ℝ) < ((cfPartQuotNat σ (n + 1) : ℝ) / (Q : ℝ)) * (convDen σ n : ℝ) :=
    hj_real.trans_le (mul_le_mul_of_nonneg_right hdiv_le hq_pos.le)
  have herr := cfApproxDist_lt_one_div_convDen hσ n
  rw [← convDen_mul_sub_convergent_eq_cfApproxDist hσ hn] at herr
  have hden_ge :
      (cfPartQuotNat σ (n + 1) : ℝ) * (convDen σ n : ℝ) ≤ (convDen σ (n + 1) : ℝ) := by
    have hnat : cfPartQuotNat σ (n + 1) * convDen σ n ≤ convDen σ (n + 1) := by
      rw [convDen_succ_eq]
      exact Nat.le_add_right _ _
    exact_mod_cast hnat
  calc
    (j : ℝ) * (σ - (σ.convergent n : ℝ))
      < (((cfPartQuotNat σ (n + 1) : ℝ) / (Q : ℝ)) * (convDen σ n : ℝ)) *
          (σ - (σ.convergent n : ℝ)) :=
        mul_lt_mul_of_pos_right hj_bound hdiff_pos
    _ = ((cfPartQuotNat σ (n + 1) : ℝ) / (Q : ℝ)) *
          ((convDen σ n : ℝ) * (σ - (σ.convergent n : ℝ))) := by ring
    _ < ((cfPartQuotNat σ (n + 1) : ℝ) / (Q : ℝ)) * (1 / (convDen σ (n + 1) : ℝ)) :=
        mul_lt_mul_of_pos_left herr (div_pos ha_pos hQ_pos)
    _ ≤ ((cfPartQuotNat σ (n + 1) : ℝ) / (Q : ℝ)) *
          (1 / ((cfPartQuotNat σ (n + 1) : ℝ) * (convDen σ n : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (one_div_le_one_div_of_le (mul_pos ha_pos hq_pos) hden_ge)
          (div_nonneg ha_pos.le hQ_pos.le)
    _ = 1 / ((Q : ℝ) * (convDen σ n : ℝ)) := by
        field_simp [ha_pos.ne', hQ_pos.ne', hq_pos.ne']

/-- Rational auxiliary trajectory upper bound (Eq. (42)): when
`Int.fract (x₀ * q_n) < 1 - 1 / Q`, every point `x_j^{(σ_n)}` stays below `1 - 1 / (Q * q_n)`. -/
theorem rotTraj_convergent_lt_one_sub_inv {σ : ℝ} (hσ : Irrational σ)
    (hσ01 : σ ∈ Set.Ioo 0 1) (n : ℕ) {Q : ℕ} (hQ : 1 ≤ Q) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ico 0 1) (hfract : Int.fract (x₀ * (convDen σ n : ℝ)) ≤ 1 - 1 / (Q : ℝ))
    (j : ℕ) :
    rotTraj (σ.convergent n : ℝ) x₀ j ≤ 1 - 1 / ((Q : ℝ) * (convDen σ n : ℝ)) := by
  have hq : 1 ≤ convDen σ n := one_le_convDen hσ n
  have hq_pos : (0 : ℝ) < convDen σ n := by exact_mod_cast hq
  have hQ_pos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hp_nonneg : 0 ≤ convNum σ n := convNum_nonneg_of_mem_Ioo hσ hσ01 n
  have hconv :
      (σ.convergent n : ℝ) = ((convNum σ n).natAbs : ℝ) / (convDen σ n : ℝ) := by
    rw [convergent_eq_convNum_div_convDen hσ n]
    congr 1
    conv_rhs => rw [← Int.cast_natCast, Int.natAbs_of_nonneg hp_nonneg]
  rw [hconv, rotTraj_eq_ratFracMod_add_ratResSeq hq hx₀ j, ratFracMod_def]
  have hres_lt : ratResSeq (convNum σ n).natAbs (convDen σ n) x₀ j < convDen σ n :=
    ratResSeq_lt hq x₀ j
  have hres_le :
      (ratResSeq (convNum σ n).natAbs (convDen σ n) x₀ j : ℝ) ≤ (convDen σ n : ℝ) - 1 := by
    have h1 : ratResSeq (convNum σ n).natAbs (convDen σ n) x₀ j + 1 ≤ convDen σ n := hres_lt
    have h2 :
        ((ratResSeq (convNum σ n).natAbs (convDen σ n) x₀ j : ℝ) + 1) ≤ (convDen σ n : ℝ) := by
      exact_mod_cast h1
    linarith
  have h1 : Int.fract (x₀ * (convDen σ n : ℝ)) / (convDen σ n : ℝ) ≤
      (1 - 1 / (Q : ℝ)) / (convDen σ n : ℝ) :=
    div_le_div_of_nonneg_right hfract hq_pos.le
  have h2 : (ratResSeq (convNum σ n).natAbs (convDen σ n) x₀ j : ℝ) / (convDen σ n : ℝ) ≤
      ((convDen σ n : ℝ) - 1) / (convDen σ n : ℝ) :=
    div_le_div_of_nonneg_right hres_le hq_pos.le
  have hsum : (1 - 1 / (Q : ℝ)) / (convDen σ n : ℝ) +
      ((convDen σ n : ℝ) - 1) / (convDen σ n : ℝ) =
      1 - 1 / ((Q : ℝ) * (convDen σ n : ℝ)) := by
    field_simp [hq_pos.ne', hQ_pos.ne']
    ring
  linarith

/-- Exact non-wrapping trajectory decomposition `x_j^{(σ)} = x_j^{(σ_n)} + j (σ - σ_n)` for all
`0 ≤ j < shadowHorizon σ n Q`. -/
theorem rotTraj_eq_rotTraj_convergent_add {σ : ℝ} (hσ : Irrational σ)
    (hσ01 : σ ∈ Set.Ioo 0 1) {n Q j : ℕ} (hn : Even n) (hQ : 1 ≤ Q) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ico 0 1) (hfract : Int.fract (x₀ * (convDen σ n : ℝ)) ≤ 1 - 1 / (Q : ℝ))
    (hj : j < shadowHorizon σ n Q) :
    rotTraj σ x₀ j =
      rotTraj (σ.convergent n : ℝ) x₀ j + (j : ℝ) * (σ - (σ.convergent n : ℝ)) := by
  have hdrift := convergent_drift_lt_inv_mul_convDen hσ hn hQ hj
  have haux := rotTraj_convergent_lt_one_sub_inv hσ hσ01 n hQ hx₀ hfract j
  rw [rotTraj_eq_fract_add hx₀ j, rotTraj_eq_fract_add hx₀ j]
  have hsplit : x₀ + (j : ℝ) * σ =
      (Int.fract (x₀ + (j : ℝ) * (σ.convergent n : ℝ)) +
        (j : ℝ) * (σ - (σ.convergent n : ℝ))) +
      (⌊x₀ + (j : ℝ) * (σ.convergent n : ℝ)⌋ : ℝ) := by
    rw [Int.fract]
    ring
  rw [hsplit, Int.fract_add_intCast]
  have hfr_nonneg : 0 ≤ Int.fract (x₀ + (j : ℝ) * (σ.convergent n : ℝ)) := Int.fract_nonneg _
  refine Int.fract_eq_self.mpr ⟨by linarith, ?_⟩
  rw [rotTraj_eq_fract_add hx₀ j] at haux
  linarith

/-- First shadowing inequality (Eq. (43)):
`x_j^{(σ)} < x_j^{(σ_n)} + 1 / (Q q_n)` for `0 ≤ j < shadowHorizon σ n Q`. -/
theorem rotTraj_lt_rotTraj_convergent_add {σ : ℝ} (hσ : Irrational σ)
    (hσ01 : σ ∈ Set.Ioo 0 1) {n Q j : ℕ} (hn : Even n) (hQ : 1 ≤ Q) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ico 0 1) (hfract : Int.fract (x₀ * (convDen σ n : ℝ)) ≤ 1 - 1 / (Q : ℝ))
    (hj : j < shadowHorizon σ n Q) :
    rotTraj σ x₀ j <
      rotTraj (σ.convergent n : ℝ) x₀ j + 1 / ((Q : ℝ) * (convDen σ n : ℝ)) := by
  rw [rotTraj_eq_rotTraj_convergent_add hσ hσ01 hn hQ hx₀ hfract hj]
  linarith [(convergent_drift_lt_inv_mul_convDen hσ hn hQ hj).2]

/-- Second shadowing inequality (Eq. (44)):
`x_j^{(σ_n)} + (σ - σ_n) ≤ x_j^{(σ)}` for `1 ≤ j < shadowHorizon σ n Q`. -/
theorem rotTraj_convergent_add_le_rotTraj {σ : ℝ} (hσ : Irrational σ)
    (hσ01 : σ ∈ Set.Ioo 0 1) {n Q j : ℕ} (hn : Even n) (hQ : 1 ≤ Q) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ico 0 1) (hfract : Int.fract (x₀ * (convDen σ n : ℝ)) ≤ 1 - 1 / (Q : ℝ))
    (hj1 : 1 ≤ j) (hj : j < shadowHorizon σ n Q) :
    rotTraj (σ.convergent n : ℝ) x₀ j + (σ - (σ.convergent n : ℝ)) ≤ rotTraj σ x₀ j := by
  rw [rotTraj_eq_rotTraj_convergent_add hσ hσ01 hn hQ hx₀ hfract hj]
  have hdiff_nonneg : 0 ≤ σ - (σ.convergent n : ℝ) :=
    sub_nonneg.mpr (convergent_lt_of_even hσ hn).le
  have hj_real : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
  nlinarith

/-! ### Observable and Counter Shadowing along `shadowHorizon` (Section 7) -/

/-- Observable agreement (Eq. (45)) for positive indices `1 ≤ j < shadowHorizon σ n Q`:
`f_j^{(σ, σ)} = f_j^{(σ_n, σ_n)}`. -/
theorem rotObs_eq_rotObs_convergent_of_pos {σ : ℝ} (hσ : Irrational σ)
    (hσ01 : σ ∈ Set.Ioo 0 1) {n Q j : ℕ} (hn : Even n) (hQ : 1 ≤ Q) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ico 0 1) (hfract : Int.fract (x₀ * (convDen σ n : ℝ)) ≤ 1 - 1 / (Q : ℝ))
    (hj1 : 1 ≤ j) (hj : j < shadowHorizon σ n Q) :
    rotObs σ σ x₀ j = rotObs (σ.convergent n : ℝ) (σ.convergent n : ℝ) x₀ j := by
  have hq : 1 ≤ convDen σ n := one_le_convDen hσ n
  have hq_pos : (0 : ℝ) < convDen σ n := by exact_mod_cast hq
  have hQ_pos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hp_nonneg : 0 ≤ convNum σ n := convNum_nonneg_of_mem_Ioo hσ hσ01 n
  have hconv :
      (σ.convergent n : ℝ) = ((convNum σ n).natAbs : ℝ) / (convDen σ n : ℝ) := by
    rw [convergent_eq_convNum_div_convDen hσ n]
    congr 1
    conv_rhs => rw [← Int.cast_natCast, Int.natAbs_of_nonneg hp_nonneg]
  rcases rotObs_eq_one_or_neg_one (σ.convergent n : ℝ) (σ.convergent n : ℝ) x₀ j with h1 | hm1
  · rw [h1, rotObs_eq_one_iff]
    have h1' := h1
    rw [hconv, rotObs_rat_eq_one_iff hq hx₀ j] at h1'
    have hres_le :
        (ratResSeq (convNum σ n).natAbs (convDen σ n) x₀ j : ℝ) ≤
          ((convNum σ n).natAbs : ℝ) - 1 := by
      have hk1 : ratResSeq (convNum σ n).natAbs (convDen σ n) x₀ j + 1 ≤ (convNum σ n).natAbs := h1'
      have hk2 : ((ratResSeq (convNum σ n).natAbs (convDen σ n) x₀ j : ℝ) + 1) ≤
          ((convNum σ n).natAbs : ℝ) := by exact_mod_cast hk1
      linarith
    have haux_ub :
        rotTraj (σ.convergent n : ℝ) x₀ j + 1 / ((Q : ℝ) * (convDen σ n : ℝ)) ≤
          (σ.convergent n : ℝ) := by
      rw [hconv, rotTraj_eq_ratFracMod_add_ratResSeq hq hx₀ j, ratFracMod_def]
      have hf1 : Int.fract (x₀ * (convDen σ n : ℝ)) / (convDen σ n : ℝ) ≤
          (1 - 1 / (Q : ℝ)) / (convDen σ n : ℝ) :=
        div_le_div_of_nonneg_right hfract hq_pos.le
      have hf2 : (ratResSeq (convNum σ n).natAbs (convDen σ n) x₀ j : ℝ) / (convDen σ n : ℝ) ≤
          (((convNum σ n).natAbs : ℝ) - 1) / (convDen σ n : ℝ) :=
        div_le_div_of_nonneg_right hres_le hq_pos.le
      have hsum : (1 - 1 / (Q : ℝ)) / (convDen σ n : ℝ) +
          (((convNum σ n).natAbs : ℝ) - 1) / (convDen σ n : ℝ) +
          1 / ((Q : ℝ) * (convDen σ n : ℝ)) =
          ((convNum σ n).natAbs : ℝ) / (convDen σ n : ℝ) := by
        field_simp [hq_pos.ne', hQ_pos.ne']
        ring
      linarith
    exact (rotTraj_lt_rotTraj_convergent_add hσ hσ01 hn hQ hx₀ hfract hj).trans_le
      (haux_ub.trans (convergent_lt_of_even hσ hn).le)
  · rw [hm1, rotObs_eq_neg_one_iff]
    have hge : (σ.convergent n : ℝ) ≤ rotTraj (σ.convergent n : ℝ) x₀ j :=
      (rotObs_eq_neg_one_iff _ _ _ _).mp hm1
    have hstep := rotTraj_convergent_add_le_rotTraj hσ hσ01 hn hQ hx₀ hfract hj1 hj
    linarith

/-- Exact counter identity (Eq. (50)) when `x₀ ∉ [σ_n, σ)`:
`S_j^{(σ, σ)} = S_j^{(σ_n, σ_n)}` for all `j ≤ shadowHorizon σ n Q`. -/
theorem counterSum_eq_counterSum_convergent {σ : ℝ} (hσ : Irrational σ)
    (hσ01 : σ ∈ Set.Ioo 0 1) {n Q j : ℕ} (hn : Even n) (hQ : 1 ≤ Q) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ico 0 1) (hfract : Int.fract (x₀ * (convDen σ n : ℝ)) ≤ 1 - 1 / (Q : ℝ))
    (hx₀_not_gap : x₀ < (σ.convergent n : ℝ) ∨ σ ≤ x₀) (hj : j ≤ shadowHorizon σ n Q) :
    counterSum σ σ x₀ j =
      counterSum (σ.convergent n : ℝ) (σ.convergent n : ℝ) x₀ j := by
  have hobs : ∀ i < shadowHorizon σ n Q,
      rotObs σ σ x₀ i = rotObs (σ.convergent n : ℝ) (σ.convergent n : ℝ) x₀ i := by
    intro i hi
    rcases i with _ | i
    · rcases hx₀_not_gap with hlt | hge
      · have h1 : rotObs σ σ x₀ 0 = 1 :=
          (rotObs_eq_one_iff _ _ _ 0).mpr (hlt.trans (convergent_lt_of_even hσ hn))
        have h2 : rotObs (σ.convergent n : ℝ) (σ.convergent n : ℝ) x₀ 0 = 1 :=
          (rotObs_eq_one_iff _ _ _ 0).mpr hlt
        rw [h1, h2]
      · have h1 : rotObs σ σ x₀ 0 = -1 :=
          (rotObs_eq_neg_one_iff _ _ _ 0).mpr hge
        have h2 : rotObs (σ.convergent n : ℝ) (σ.convergent n : ℝ) x₀ 0 = -1 :=
          (rotObs_eq_neg_one_iff _ _ _ 0).mpr ((convergent_lt_of_even hσ hn).le.trans hge)
        rw [h1, h2]
    · exact rotObs_eq_rotObs_convergent_of_pos hσ hσ01 hn hQ hx₀ hfract (by omega) hi
  have hprod : ∀ i < shadowHorizon σ n Q,
      rotObsProd σ σ x₀ i = rotObsProd (σ.convergent n : ℝ) (σ.convergent n : ℝ) x₀ i := by
    intro i hi
    rw [rotObsProd_def, rotObsProd_def]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    exact hobs k (by omega)
  rw [counterSum_def, counterSum_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [counterInc_def, counterInc_def, hobs i (by omega), hprod i (by omega)]

/-- Exact boundary-gap counter relation when `x₀ ∈ [σ_n, σ)`:
`S_j^{(σ, σ)} = 1 - S_j^{(σ_n, σ_n)}` for all `1 ≤ j ≤ shadowHorizon σ n Q`. -/
theorem counterSum_eq_one_sub_counterSum_convergent {σ : ℝ} (hσ : Irrational σ)
    (hσ01 : σ ∈ Set.Ioo 0 1) {n Q j : ℕ} (hn : Even n) (hQ : 1 ≤ Q) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ico 0 1) (hfract : Int.fract (x₀ * (convDen σ n : ℝ)) ≤ 1 - 1 / (Q : ℝ))
    (hx₀_lo : (σ.convergent n : ℝ) ≤ x₀) (hx₀_hi : x₀ < σ)
    (hj1 : 1 ≤ j) (hj : j ≤ shadowHorizon σ n Q) :
    counterSum σ σ x₀ j =
      1 - counterSum (σ.convergent n : ℝ) (σ.convergent n : ℝ) x₀ j := by
  have hobs0_sig : rotObs σ σ x₀ 0 = 1 := (rotObs_eq_one_iff _ _ _ 0).mpr hx₀_hi
  have hobs0_conv : rotObs (σ.convergent n : ℝ) (σ.convergent n : ℝ) x₀ 0 = -1 :=
    (rotObs_eq_neg_one_iff _ _ _ 0).mpr hx₀_lo
  have hprod_neg : ∀ i < shadowHorizon σ n Q,
      rotObsProd σ σ x₀ i = -rotObsProd (σ.convergent n : ℝ) (σ.convergent n : ℝ) x₀ i := by
    intro i hi
    induction i with
    | zero => rw [rotObsProd_zero, rotObsProd_zero, hobs0_sig, hobs0_conv]; norm_num
    | succ i ih =>
      rw [rotObsProd_succ, rotObsProd_succ, ih (by omega),
        rotObs_eq_rotObs_convergent_of_pos hσ hσ01 hn hQ hx₀ hfract (by omega) hi]
      ring
  have hinc0 : counterInc σ σ x₀ 0 +
      counterInc (σ.convergent n : ℝ) (σ.convergent n : ℝ) x₀ 0 = 1 := by
    rw [counterInc_def, counterInc_def, rotObsProd_zero, rotObsProd_zero,
      hobs0_sig, hobs0_conv, obsChi_one, obsChi_neg_one]
    norm_num
  have hinc_neg : ∀ i, 1 ≤ i → i < shadowHorizon σ n Q →
      counterInc σ σ x₀ i =
        -counterInc (σ.convergent n : ℝ) (σ.convergent n : ℝ) x₀ i := by
    intro i hi1 hi
    rw [counterInc_def, counterInc_def,
      rotObs_eq_rotObs_convergent_of_pos hσ hσ01 hn hQ hx₀ hfract hi1 hi, hprod_neg i hi]
    ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj1
  clear hj1
  induction m with
  | zero =>
    simp only [zero_add, counterSum_succ, counterSum_zero]
    linarith
  | succ m ih =>
    have hm_le : m + 1 ≤ shadowHorizon σ n Q := by omega
    rw [show m + 1 + 1 = (m + 1) + 1 by omega]
    conv_lhs => rw [counterSum_succ]
    conv_rhs => rw [counterSum_succ]
    rw [ih hm_le, hinc_neg (m + 1) (by omega) (by omega)]
    ring

/-- Unconditional absolute-value comparison along `1 ≤ j ≤ shadowHorizon σ n Q`:
`|(S_j^{(σ_n, σ_n)})| - 1 ≤ |(S_j^{(σ, σ)})|`. -/
theorem natAbs_counterSum_convergent_sub_one_le {σ : ℝ} (hσ : Irrational σ)
    (hσ01 : σ ∈ Set.Ioo 0 1) {n Q j : ℕ} (hn : Even n) (hQ : 1 ≤ Q) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ico 0 1) (hfract : Int.fract (x₀ * (convDen σ n : ℝ)) ≤ 1 - 1 / (Q : ℝ))
    (hj1 : 1 ≤ j) (hj : j ≤ shadowHorizon σ n Q) :
    (counterSum (σ.convergent n : ℝ) (σ.convergent n : ℝ) x₀ j).natAbs - 1 ≤
      (counterSum σ σ x₀ j).natAbs := by
  by_cases hgap : (σ.convergent n : ℝ) ≤ x₀ ∧ x₀ < σ
  · rw [counterSum_eq_one_sub_counterSum_convergent hσ hσ01 hn hQ hx₀ hfract hgap.1 hgap.2 hj1 hj]
    omega
  · have hnot : x₀ < (σ.convergent n : ℝ) ∨ σ ≤ x₀ := by
      rcases lt_or_ge x₀ (σ.convergent n : ℝ) with hlt | hge
      · exact Or.inl hlt
      · exact Or.inr (le_of_not_gt fun hlt' ↦ hgap ⟨hge, hlt'⟩)
    rw [counterSum_eq_counterSum_convergent hσ hσ01 hn hQ hx₀ hfract hnot hj]
    omega

/-- Sharp lower bound (Eq. (51)) when `x₀ ∉ [σ_n, σ)` (e.g. `x₀ = 0`):
`2 * ⌊a_{n+1} / Q⌋ ≤ |S_{j_m^{(Q)}}^{(σ, σ)}|`. -/
theorem two_mul_div_le_natAbs_counterSum_shadowHorizon {σ : ℝ} (hσ : Irrational σ)
    (hσ01 : σ ∈ Set.Ioo 0 1) {n Q : ℕ} (hn_even : Even n) (hn_pos : 1 ≤ n)
    (hp_odd : Odd (convNum σ n).natAbs) (hq_odd : Odd (convDen σ n)) (hQ : 1 ≤ Q)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ico 0 1)
    (hfract : Int.fract (x₀ * (convDen σ n : ℝ)) ≤ 1 - 1 / (Q : ℝ))
    (hx₀_not_gap : x₀ < (σ.convergent n : ℝ) ∨ σ ≤ x₀) :
    2 * (cfPartQuotNat σ (n + 1) / Q) ≤
      (counterSum σ σ x₀ (shadowHorizon σ n Q)).natAbs := by
  rw [counterSum_eq_counterSum_convergent hσ hσ01 hn_even hQ hx₀ hfract hx₀_not_gap le_rfl]
  have hq : 1 ≤ convDen σ n := one_le_convDen hσ n
  have hp_pos : 0 < convNum σ n := convNum_pos_of_mem_Ioo hσ hσ01 hn_pos
  have hp_eq : ((convNum σ n).natAbs : ℤ) = convNum σ n := Int.natAbs_of_nonneg hp_pos.le
  have hconv : (σ.convergent n : ℝ) = ((convNum σ n).natAbs : ℝ) / (convDen σ n : ℝ) := by
    rw [convergent_eq_convNum_div_convDen hσ n]
    congr 1
    conv_rhs => rw [← Int.cast_natCast, hp_eq]
  have heven_sub : Even ((convDen σ n : ℤ) - convNum σ n) := by
    rcases hp_odd with ⟨a, ha⟩
    rcases hq_odd with ⟨b, hb⟩
    refine ⟨(b : ℤ) - (a : ℤ), ?_⟩
    omega
  have hsign :
      periodSign (σ.convergent n : ℝ) (σ.convergent n : ℝ) x₀ (convDen σ n) = 1 :=
    periodSign_convergent_eq_one_of_even_sub hσ hσ01 hn_pos heven_sub hx₀
  have hmul :
      counterSum (σ.convergent n : ℝ) (σ.convergent n : ℝ) x₀ (shadowHorizon σ n Q) =
        ((cfPartQuotNat σ (n + 1) / Q : ℕ) : ℤ) *
          counterSum (σ.convergent n : ℝ) (σ.convergent n : ℝ) x₀ (convDen σ n) := by
    rw [shadowHorizon_def, hconv]
    rw [hconv] at hsign
    exact counterSum_mul_of_periodSign_eq_one hq hx₀ hsign (cfPartQuotNat σ (n + 1) / Q)
  rw [hmul, Int.natAbs_mul, Int.natAbs_natCast]
  have hbase : 2 ≤
      (counterSum (σ.convergent n : ℝ) (σ.convergent n : ℝ) x₀ (convDen σ n)).natAbs :=
    two_le_natAbs_counterSum_convergent hσ hσ01 hn_pos hp_odd hq_odd hx₀
  calc
    2 * (cfPartQuotNat σ (n + 1) / Q)
      = (cfPartQuotNat σ (n + 1) / Q) * 2 := by ring
    _ ≤ (cfPartQuotNat σ (n + 1) / Q) *
          (counterSum (σ.convergent n : ℝ) (σ.convergent n : ℝ) x₀ (convDen σ n)).natAbs :=
        Nat.mul_le_mul_left _ hbase

/-- Unconditional lower bound along `shadowHorizon σ n Q` for all `x₀ ∈ [0, 1)` with
`Int.fract (x₀ * q_n) < 1 - 1 / Q`:
`2 * ⌊a_{n+1} / Q⌋ - 1 ≤ |S_{j_m^{(Q)}}^{(σ, σ)}|`. -/
theorem two_mul_div_sub_one_le_natAbs_counterSum_shadowHorizon {σ : ℝ} (hσ : Irrational σ)
    (hσ01 : σ ∈ Set.Ioo 0 1) {n Q : ℕ} (hn_even : Even n) (hn_pos : 1 ≤ n)
    (hp_odd : Odd (convNum σ n).natAbs) (hq_odd : Odd (convDen σ n)) (hQ : 1 ≤ Q)
    (hle : Q ≤ cfPartQuotNat σ (n + 1)) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ico 0 1)
    (hfract : Int.fract (x₀ * (convDen σ n : ℝ)) ≤ 1 - 1 / (Q : ℝ)) :
    2 * (cfPartQuotNat σ (n + 1) / Q) - 1 ≤
      (counterSum σ σ x₀ (shadowHorizon σ n Q)).natAbs := by
  have hj1 : 1 ≤ shadowHorizon σ n Q :=
    (one_le_convDen hσ n).trans (convDen_le_shadowHorizon hQ hle)
  have hcomp := natAbs_counterSum_convergent_sub_one_le hσ hσ01 hn_even hQ hx₀ hfract hj1 le_rfl
  have hq : 1 ≤ convDen σ n := one_le_convDen hσ n
  have hp_pos : 0 < convNum σ n := convNum_pos_of_mem_Ioo hσ hσ01 hn_pos
  have hp_eq : ((convNum σ n).natAbs : ℤ) = convNum σ n := Int.natAbs_of_nonneg hp_pos.le
  have hconv : (σ.convergent n : ℝ) = ((convNum σ n).natAbs : ℝ) / (convDen σ n : ℝ) := by
    rw [convergent_eq_convNum_div_convDen hσ n]
    congr 1
    conv_rhs => rw [← Int.cast_natCast, hp_eq]
  have heven_sub : Even ((convDen σ n : ℤ) - convNum σ n) := by
    rcases hp_odd with ⟨a, ha⟩
    rcases hq_odd with ⟨b, hb⟩
    refine ⟨(b : ℤ) - (a : ℤ), ?_⟩
    omega
  have hsign :
      periodSign (σ.convergent n : ℝ) (σ.convergent n : ℝ) x₀ (convDen σ n) = 1 :=
    periodSign_convergent_eq_one_of_even_sub hσ hσ01 hn_pos heven_sub hx₀
  have hmul :
      counterSum (σ.convergent n : ℝ) (σ.convergent n : ℝ) x₀ (shadowHorizon σ n Q) =
        ((cfPartQuotNat σ (n + 1) / Q : ℕ) : ℤ) *
          counterSum (σ.convergent n : ℝ) (σ.convergent n : ℝ) x₀ (convDen σ n) := by
    rw [shadowHorizon_def, hconv]
    rw [hconv] at hsign
    exact counterSum_mul_of_periodSign_eq_one hq hx₀ hsign (cfPartQuotNat σ (n + 1) / Q)
  rw [hmul, Int.natAbs_mul, Int.natAbs_natCast] at hcomp
  have hbase : 2 ≤
      (counterSum (σ.convergent n : ℝ) (σ.convergent n : ℝ) x₀ (convDen σ n)).natAbs :=
    two_le_natAbs_counterSum_convergent hσ hσ01 hn_pos hp_odd hq_odd hx₀
  have hprod : 2 * (cfPartQuotNat σ (n + 1) / Q) ≤
      (cfPartQuotNat σ (n + 1) / Q) *
        (counterSum (σ.convergent n : ℝ) (σ.convergent n : ℝ) x₀ (convDen σ n)).natAbs := by
    calc
      2 * (cfPartQuotNat σ (n + 1) / Q)
        = (cfPartQuotNat σ (n + 1) / Q) * 2 := by ring
      _ ≤ (cfPartQuotNat σ (n + 1) / Q) *
            (counterSum (σ.convergent n : ℝ) (σ.convergent n : ℝ) x₀ (convDen σ n)).natAbs :=
          Nat.mul_le_mul_left _ hbase
  omega

/-! ### Main Unboundedness Theorems (Theorem 7.1 and Theorem 3.1) -/

/-- **Theorem 7.1 (divergent partial-quotient form)**: if `σ ∈ (0, 1)` is
irrational and `(n_m)_{m ∈ ℕ}` is a sequence of positive even indices along which
`cfPartQuotNat σ (n_m + 1) → ∞` and both `(convNum σ n_m).natAbs` and `convDen σ n_m` are odd,
then `Ω(σ) := omegaSet (fun m ↦ convDen σ (n m))` is Borel measurable with Lebesgue measure `1`,
and for every `x₀ ∈ Ω(σ)`, `limsup_{j → ∞} |S_j^{(σ, σ)}(x₀)| = ∞`. -/
theorem limsup_counterSum_of_tendsto_odd_conv {σ : ℝ} (hσ : Irrational σ)
    (hσ01 : σ ∈ Set.Ioo 0 1) {n : ℕ → ℕ}
    (hn_even : ∀ m, Even (n m)) (hn_pos : ∀ m, 1 ≤ n m)
    (ha_tendsto : Filter.Tendsto (fun m ↦ cfPartQuotNat σ (n m + 1)) Filter.atTop Filter.atTop)
    (hp_odd : ∀ m, Odd (convNum σ (n m)).natAbs) (hq_odd : ∀ m, Odd (convDen σ (n m))) :
    MeasurableSet (omegaSet fun m ↦ convDen σ (n m)) ∧
      MeasureTheory.volume (omegaSet fun m ↦ convDen σ (n m)) = 1 ∧
      ∀ x₀ ∈ omegaSet fun m ↦ convDen σ (n m),
        (∀ M : ℕ, ∃ j : ℕ, M < (counterSum σ σ x₀ j).natAbs) ∧
        Filter.limsup (fun j ↦ ((counterSum σ σ x₀ j).natAbs : EReal)) Filter.atTop = ⊤ := by
  refine ⟨measurableSet_omegaSet _, volume_omegaSet_eq_one hq_odd, fun x₀ hx₀ ↦ ?_⟩
  rcases mem_omegaSet_iff.mp hx₀ with ⟨hx₀_Ico, Q, hQ, hfreq⟩
  have hunbdd : ∀ M : ℕ, ∃ j : ℕ, M < (counterSum σ σ x₀ j).natAbs := by
    intro M
    have hev : ∀ᶠ m in Filter.atTop, Q * (M + 1) ≤ cfPartQuotNat σ (n m + 1) :=
      ha_tendsto.eventually (Filter.eventually_ge_atTop (Q * (M + 1)))
    obtain ⟨m, hlarge, hfrac⟩ := (hev.and_frequently hfreq).exists
    refine ⟨shadowHorizon σ (n m) Q, ?_⟩
    have hleQ : Q ≤ cfPartQuotNat σ (n m + 1) := by nlinarith
    have hdiv : M + 1 ≤ cfPartQuotNat σ (n m + 1) / Q :=
      (Nat.le_div_iff_mul_le hQ).mpr (by simpa [mul_comm] using hlarge)
    have hlb := two_mul_div_sub_one_le_natAbs_counterSum_shadowHorizon hσ hσ01
      (hn_even m) (hn_pos m) (hp_odd m) (hq_odd m) hQ hleQ hx₀_Ico hfrac.le
    omega
  refine ⟨hunbdd, ?_⟩
  rw [← top_le_iff, Filter.le_limsup_iff]
  intro y hy
  rw [Filter.frequently_atTop]
  intro j₀
  induction y using EReal.rec with
  | bot => exact ⟨j₀, le_rfl, by rw [← EReal.coe_natCast]; exact EReal.bot_lt_coe _⟩
  | top => exact absurd hy (lt_irrefl ⊤)
  | coe r =>
    obtain ⟨M, hM⟩ := exists_nat_gt r
    let K := max M j₀ + 1
    have hev : ∀ᶠ m in Filter.atTop, Q * K ≤ cfPartQuotNat σ (n m + 1) :=
      ha_tendsto.eventually (Filter.eventually_ge_atTop (Q * K))
    obtain ⟨m, hlarge, hfrac⟩ := (hev.and_frequently hfreq).exists
    have hleQ : Q ≤ cfPartQuotNat σ (n m + 1) := by
      have hK1 : 1 ≤ K := by omega
      nlinarith
    have hdiv : K ≤ cfPartQuotNat σ (n m + 1) / Q :=
      (Nat.le_div_iff_mul_le hQ).mpr (by simpa [mul_comm] using hlarge)
    have hq_pos : 1 ≤ convDen σ (n m) := one_le_convDen hσ (n m)
    have hj_ge : j₀ ≤ shadowHorizon σ (n m) Q := by
      rw [shadowHorizon_def]
      have : K ≤ (cfPartQuotNat σ (n m + 1) / Q) * convDen σ (n m) := by nlinarith
      omega
    have hlb := two_mul_div_sub_one_le_natAbs_counterSum_shadowHorizon hσ hσ01
      (hn_even m) (hn_pos m) (hp_odd m) (hq_odd m) hQ hleQ hx₀_Ico hfrac.le
    refine ⟨shadowHorizon σ (n m) Q, hj_ge, ?_⟩
    rw [← EReal.coe_natCast]
    refine EReal.coe_lt_coe (hM.trans (Nat.cast_lt.mpr ?_))
    omega

/-- **Theorem 7.1**: if `σ ∈ (0, 1)` is irrational and `(n_m)_{m ∈ ℕ}` is a
sequence of positive even indices along which `cfPartQuotNat σ (n_m + 1)` is unbounded and both
`(convNum σ n_m).natAbs` and `convDen σ n_m` are odd, then there exists a Borel set
`Ω(σ) ⊆ [0, 1)` of full Lebesgue measure `1` such that `limsup_{j → ∞} |S_j^{(σ, σ)}(x₀)| = ∞`
for every `x₀ ∈ Ω(σ)`. -/
theorem limsup_counterSum_of_subseq_odd_conv {σ : ℝ} (hσ : Irrational σ)
    (hσ01 : σ ∈ Set.Ioo 0 1) {n : ℕ → ℕ}
    (hn_even : ∀ m, Even (n m)) (hn_pos : ∀ m, 1 ≤ n m)
    (ha_unbdd : ∀ B : ℕ, ∃ m : ℕ, B < cfPartQuotNat σ (n m + 1))
    (hp_odd : ∀ m, Odd (convNum σ (n m)).natAbs) (hq_odd : ∀ m, Odd (convDen σ (n m))) :
    ∃ Ω : Set ℝ, Ω ⊆ Set.Ico (0 : ℝ) 1 ∧ MeasurableSet Ω ∧ MeasureTheory.volume Ω = 1 ∧
      ∀ x₀ ∈ Ω,
        (∀ M : ℕ, ∃ j : ℕ, M < (counterSum σ σ x₀ j).natAbs) ∧
        Filter.limsup (fun j ↦ ((counterSum σ σ x₀ j).natAbs : EReal)) Filter.atTop = ⊤ := by
  let φ : ℕ → ℕ := Nat.rec
    (Classical.choose (ha_unbdd 0))
    (fun _ prev ↦ Classical.choose (ha_unbdd (cfPartQuotNat σ (n prev + 1))))
  have hφ_strict : StrictMono (fun k ↦ cfPartQuotNat σ (n (φ k) + 1)) := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    exact Classical.choose_spec (ha_unbdd (cfPartQuotNat σ (n (φ k) + 1)))
  have ha_tendsto :
      Filter.Tendsto (fun k ↦ cfPartQuotNat σ (n (φ k) + 1)) Filter.atTop Filter.atTop :=
    hφ_strict.tendsto_atTop
  obtain ⟨hmeas, hvol, hlim⟩ := limsup_counterSum_of_tendsto_odd_conv hσ hσ01
    (fun k ↦ hn_even (φ k)) (fun k ↦ hn_pos (φ k)) ha_tendsto
    (fun k ↦ hp_odd (φ k)) (fun k ↦ hq_odd (φ k))
  exact ⟨omegaSet fun k ↦ convDen σ (n (φ k)), omegaSet_subset_Ico _, hmeas, hvol, hlim⟩

/-- **Theorem 3.1 (Eq. (9))**: there exists a nonempty set `S_irrat ⊆ (0, 1)` of
irrational numbers such that for every `σ ∈ S_irrat`, there is a full-measure set `Ω(σ) ⊆ [0, 1)`
of initial conditions along which `limsup_{j → ∞} |S_j^{(σ, σ)}(x₀)| = ∞`. -/
theorem exists_irrational_set_full_measure_limsup_counterSum :
    ∃ S_irrat : Set ℝ, S_irrat ⊆ Set.Ioo (0 : ℝ) 1 ∧ S_irrat.Nonempty ∧
      (∀ σ ∈ S_irrat, Irrational σ) ∧
      ∀ σ ∈ S_irrat, ∃ Ω : Set ℝ, Ω ⊆ Set.Ico (0 : ℝ) 1 ∧ MeasurableSet Ω ∧
        MeasureTheory.volume Ω = 1 ∧
        ∀ x₀ ∈ Ω,
          Filter.limsup (fun j ↦ ((counterSum σ σ x₀ j).natAbs : EReal)) Filter.atTop = ⊤ := by
  refine ⟨{sigmaFixed}, Set.singleton_subset_iff.mpr sigmaFixed_mem_Ioo,
    Set.singleton_nonempty sigmaFixed, ?_, ?_⟩
  · intro σ hσ
    rw [Set.mem_singleton_iff.mp hσ]
    exact irrational_sigmaFixed
  · intro σ hσ
    rw [Set.mem_singleton_iff.mp hσ]
    have ha_tendsto :
        Filter.Tendsto (fun m ↦ cfPartQuotNat sigmaFixed (4 * m + 2 + 1))
          Filter.atTop Filter.atTop := by
      have heq : (fun m ↦ cfPartQuotNat sigmaFixed (4 * m + 2 + 1)) = fun m ↦ 4 * m + 4 := by
        funext m
        rw [cfPartQuotNat_sigmaFixed_succ (4 * m + 2)]
      rw [heq]
      exact (strictMono_nat_of_lt_succ fun m ↦ by omega).tendsto_atTop
    obtain ⟨hmeas, hvol, hlim⟩ := limsup_counterSum_of_tendsto_odd_conv
      irrational_sigmaFixed sigmaFixed_mem_Ioo
      (n := fun m ↦ 4 * m + 2) (fun m ↦ ⟨2 * m + 1, by omega⟩) (fun m ↦ by omega)
      ha_tendsto (fun m ↦ (odd_conv_four_mul_add_two_sigmaFixed m).1)
      (fun m ↦ (odd_conv_four_mul_add_two_sigmaFixed m).2)
    exact ⟨omegaSet fun m ↦ convDen sigmaFixed (4 * m + 2), omegaSet_subset_Ico _, hmeas, hvol,
      fun x₀ hx₀ ↦ (hlim x₀ hx₀).2⟩

/-! ### Explicit Section 8 Example `σ = [0; 2, 3, 4, …]` (Eq. (52)) -/

/-- For `σ = [0; 2, 3, 4, …]`, `Q = 1`, and `m = 0` (`n₀ = 2`), `j₀ = a₃ q₂ = 4 · 7 = 28`. -/
theorem shadowHorizon_sigmaFixed_two_one : shadowHorizon sigmaFixed 2 1 = 28 := by
  rw [shadowHorizon_def, cfPartQuotNat_sigmaFixed_succ 2,
    convDen_linear_two cfPartQuotNat_sigmaFixed_succ]

/-- For `σ = [0; 2, 3, 4, …]`, `Q = 1`, and `m = 1` (`n₁ = 6`), `j₁ = a₇ q₆ = 8 · 6961 = 55688`. -/
theorem shadowHorizon_sigmaFixed_six_one : shadowHorizon sigmaFixed 6 1 = 55688 := by
  rw [shadowHorizon_def, cfPartQuotNat_sigmaFixed_succ 6,
    convDen_linear_six cfPartQuotNat_sigmaFixed_succ]

/-- For `σ = [0; 2, 3, 4, …]`, `Q = 1`, and `m = 2` (`n₂ = 10`),
`j₂ = a₁₁ q₁₀ = 12 · 57999271 = 695991252`. -/
theorem shadowHorizon_sigmaFixed_ten_one : shadowHorizon sigmaFixed 10 1 = 695991252 := by
  rw [shadowHorizon_def, cfPartQuotNat_sigmaFixed_succ 10,
    convDen_linear_ten cfPartQuotNat_sigmaFixed_succ]

private lemma two_mul_cfPartQuotNat_le_sigmaFixed_zero (m : ℕ) :
    2 * cfPartQuotNat sigmaFixed (4 * m + 2 + 1) ≤
      (counterSum sigmaFixed sigmaFixed 0 (shadowHorizon sigmaFixed (4 * m + 2) 1)).natAbs := by
  have hodd := odd_conv_four_mul_add_two_sigmaFixed m
  have hconv_pos : (0 : ℝ) < (sigmaFixed.convergent (4 * m + 2) : ℝ) := by
    rw [convergent_eq_convNum_div_convDen irrational_sigmaFixed (4 * m + 2)]
    have hp : (0 : ℝ) < convNum sigmaFixed (4 * m + 2) := by
      exact_mod_cast convNum_pos_of_mem_Ioo irrational_sigmaFixed sigmaFixed_mem_Ioo
        (by omega : 1 ≤ 4 * m + 2)
    have hq : (0 : ℝ) < convDen sigmaFixed (4 * m + 2) := by
      exact_mod_cast one_le_convDen irrational_sigmaFixed (4 * m + 2)
    exact div_pos hp hq
  have hlb := two_mul_div_le_natAbs_counterSum_shadowHorizon
    irrational_sigmaFixed sigmaFixed_mem_Ioo
    (n := 4 * m + 2) (Q := 1) ⟨2 * m + 1, by omega⟩ (by omega) hodd.1 hodd.2 le_rfl
    ⟨le_rfl, zero_lt_one⟩ (by norm_num) (Or.inl hconv_pos)
  rwa [Nat.div_one] at hlb

/-- Section 8 explicit lower bound at `m = 0` (`j = 28`): `8 ≤ |S₂₈|` for `σ = [0; 2, 3, 4, …]`
and `x₀ = 0`. -/
theorem eight_le_natAbs_counterSum_sigmaFixed_28 :
    8 ≤ (counterSum sigmaFixed sigmaFixed 0 28).natAbs := by
  have h := two_mul_cfPartQuotNat_le_sigmaFixed_zero 0
  rw [show 4 * 0 + 2 = 2 by omega, shadowHorizon_sigmaFixed_two_one,
    cfPartQuotNat_sigmaFixed_succ 2] at h
  omega

/-- Section 8 explicit lower bound at `m = 1` (`j = 55688`): `16 ≤ |S₅₅₆₈₈|` for
`σ = [0; 2, 3, 4, …]` and `x₀ = 0`. -/
theorem sixteen_le_natAbs_counterSum_sigmaFixed_55688 :
    16 ≤ (counterSum sigmaFixed sigmaFixed 0 55688).natAbs := by
  have h := two_mul_cfPartQuotNat_le_sigmaFixed_zero 1
  rw [show 4 * 1 + 2 = 6 by omega, shadowHorizon_sigmaFixed_six_one,
    cfPartQuotNat_sigmaFixed_succ 6] at h
  omega

/-- Section 8 explicit lower bound at `m = 2` (`j = 695991252`): `24 ≤ |S₆₉₅₉₉₁₂₅₂|` for
`σ = [0; 2, 3, 4, …]` and `x₀ = 0`. -/
theorem twenty_four_le_natAbs_counterSum_sigmaFixed_695991252 :
    24 ≤ (counterSum sigmaFixed sigmaFixed 0 695991252).natAbs := by
  have h := two_mul_cfPartQuotNat_le_sigmaFixed_zero 2
  rw [show 4 * 2 + 2 = 10 by omega, shadowHorizon_sigmaFixed_ten_one,
    cfPartQuotNat_sigmaFixed_succ 10] at h
  omega

/-- Section 8 unboundedness at `x₀ = 0` for `σ = [0; 2, 3, 4, …]`:
`limsup_{j → ∞} |S_j^{(σ, σ)}(0)| = ∞`. -/
theorem limsup_counterSum_sigmaFixed_zero :
    Filter.limsup (fun j ↦ ((counterSum sigmaFixed sigmaFixed 0 j).natAbs : EReal))
      Filter.atTop = ⊤ := by
  have ha_tendsto :
      Filter.Tendsto (fun m ↦ cfPartQuotNat sigmaFixed (4 * m + 2 + 1))
        Filter.atTop Filter.atTop := by
    have heq : (fun m ↦ cfPartQuotNat sigmaFixed (4 * m + 2 + 1)) = fun m ↦ 4 * m + 4 := by
      funext m
      rw [cfPartQuotNat_sigmaFixed_succ (4 * m + 2)]
    rw [heq]
    exact (strictMono_nat_of_lt_succ fun m ↦ by omega).tendsto_atTop
  obtain ⟨_, _, hlim⟩ := limsup_counterSum_of_tendsto_odd_conv
    irrational_sigmaFixed sigmaFixed_mem_Ioo
    (n := fun m ↦ 4 * m + 2) (fun m ↦ ⟨2 * m + 1, by omega⟩) (fun m ↦ by omega)
    ha_tendsto (fun m ↦ (odd_conv_four_mul_add_two_sigmaFixed m).1)
    (fun m ↦ (odd_conv_four_mul_add_two_sigmaFixed m).2)
  exact (hlim 0 (zero_mem_omegaSet _)).2

end Papers.arxiv_2011_09467
