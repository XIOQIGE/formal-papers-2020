module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Corban Harwood and Ethan Jensen, "Eigenvector decomposition to determine the existence, shape, and
location of numerical oscillations in Parabolic PDEs", arXiv:2012.14640v1 (2020),
https://arxiv.org/abs/2012.14640v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2012_14640.Oscillations

/-!
# Balanced Eigenvalue Condition and Scheme Stability Bounds (`arXiv:2012.14640v1`)

This module formalizes Sections 4.1–4.2 (lines 143–197) and Table 1 (lines 340–374) of Corban
Harwood and Ethan Jensen, *Eigenvector decomposition to determine the existence, shape, and
location of numerical oscillations in Parabolic PDEs*
(`FinalDraft.tex`), building directly on
`Papers.arxiv_2012_14640.Oscillations`.

## Main declarations

* Balanced eigenvalue condition and envelope dominance:
  `Papers.arxiv_2012_14640.IsBalancedEigSpectrum`,
  `Papers.arxiv_2012_14640.isBalancedEigSpectrum_def`,
  `Papers.arxiv_2012_14640.isBalancedEigSpectrum_iff`,
  `Papers.arxiv_2012_14640.isBalancedEigSpectrum_iff_forall`,
  `Papers.arxiv_2012_14640.IsBalancedAmplitude`,
  `Papers.arxiv_2012_14640.isBalancedAmplitude_def`,
  `Papers.arxiv_2012_14640.isBalancedAmplitude_iff`,
  `Papers.arxiv_2012_14640.IsBalancedEigenvalueCond`,
  `Papers.arxiv_2012_14640.isBalancedEigenvalueCond_def`,
  `Papers.arxiv_2012_14640.isBalancedEigenvalueCond_iff`,
  `Papers.arxiv_2012_14640.eig_abs_rev_le_of_balanced`,
  `Papers.arxiv_2012_14640.balanced_mode_pair_identity`,
  `Papers.arxiv_2012_14640.balanced_term_abs_le`,
  `Papers.arxiv_2012_14640.balanced_relative_amplitude_tendsto_zero`.
* Heat equation Table 1 thresholds (`u_t = δ u_{xx}`):
  `Papers.arxiv_2012_14640.forwardEuler_nonneg_iff`,
  `Papers.arxiv_2012_14640.forwardEuler_balanced_iff`,
  `Papers.arxiv_2012_14640.crankNicolson_nonneg_iff`,
  `Papers.arxiv_2012_14640.crankNicolson_balanced_iff`,
  `Papers.arxiv_2012_14640.crankNicolson_isBalancedEigSpectrum`,
  `Papers.arxiv_2012_14640.crankNicolson_balanced_odd_iff`,
  `Papers.arxiv_2012_14640.rk3NonnegCrit`, `Papers.arxiv_2012_14640.existsUnique_rk3NonnegCrit`,
  `Papers.arxiv_2012_14640.rk3NonnegCrit_spec`, `Papers.arxiv_2012_14640.rk3NonnegCrit_eq`,
  `Papers.arxiv_2012_14640.rk3NonnegCrit_bounds`, `Papers.arxiv_2012_14640.rk3_nonneg_iff`,
  `Papers.arxiv_2012_14640.rk3BalCrit`, `Papers.arxiv_2012_14640.existsUnique_rk3BalCrit`,
  `Papers.arxiv_2012_14640.rk3BalCrit_spec`, `Papers.arxiv_2012_14640.rk3BalCrit_eq`,
  `Papers.arxiv_2012_14640.rk3BalCrit_bounds`, `Papers.arxiv_2012_14640.rk3_balanced_iff`,
  `Papers.arxiv_2012_14640.rk3_isBalancedEigSpectrum`,
  `Papers.arxiv_2012_14640.rk3_stable_iff_balanced`,
  `Papers.arxiv_2012_14640.rk5NonnegCrit`, `Papers.arxiv_2012_14640.existsUnique_rk5NonnegCrit`,
  `Papers.arxiv_2012_14640.rk5NonnegCrit_spec`, `Papers.arxiv_2012_14640.rk5NonnegCrit_eq`,
  `Papers.arxiv_2012_14640.rk5NonnegCrit_bounds`, `Papers.arxiv_2012_14640.rk5_nonneg_iff`,
  `Papers.arxiv_2012_14640.rk5BalCrit`, `Papers.arxiv_2012_14640.existsUnique_rk5BalCrit`,
  `Papers.arxiv_2012_14640.rk5BalCrit_spec`, `Papers.arxiv_2012_14640.rk5BalCrit_eq`,
  `Papers.arxiv_2012_14640.rk5BalCrit_bounds`, `Papers.arxiv_2012_14640.rk5_balanced_iff`,
  `Papers.arxiv_2012_14640.rk5_isBalancedEigSpectrum`,
  `Papers.arxiv_2012_14640.rk5_stable_iff_balanced`.
* Linear reaction-diffusion Table 1 thresholds (`u_t = δ u_{xx} - ρ u`):
  `Papers.arxiv_2012_14640.forwardEuler_reactionDiffusion_nonneg_iff`,
  `Papers.arxiv_2012_14640.forwardEuler_reactionDiffusion_balanced_iff`,
  `Papers.arxiv_2012_14640.crankNicolson_reactionDiffusion_nonneg_iff`,
  `Papers.arxiv_2012_14640.crankNicolson_reactionDiffusion_balanced_iff`,
  `Papers.arxiv_2012_14640.crankNicolson_reactionDiffusion_isBalancedEigSpectrum`,
  `Papers.arxiv_2012_14640.crankNicolson_reactionDiffusion_balanced_odd_iff`.
* Concrete Section 4.2 `k = 3` Forward Euler demonstration witnesses:
  `Papers.arxiv_2012_14640.forwardEuler_three_half_demonstration_witness`,
  `Papers.arxiv_2012_14640.forwardEuler_three_decay_dominance_witness`.

## Source correspondence

Corresponds to `FinalDraft.tex`:
* Section 4.1 (lines 143–158): `IsBalancedEigSpectrum`, `IsBalancedAmplitude`,
  `IsBalancedEigenvalueCond`, `eig_abs_rev_le_of_balanced`, `balanced_mode_pair_identity`,
  `balanced_term_abs_le`, `balanced_relative_amplitude_tendsto_zero`.
* Section 4.1 and Table 1, heat equation (lines 162–171, 344–360):
  `forwardEuler_nonneg_iff`, `forwardEuler_balanced_iff`, `crankNicolson_nonneg_iff`,
  `crankNicolson_balanced_iff`, `crankNicolson_isBalancedEigSpectrum`,
  `crankNicolson_balanced_odd_iff`, `rk3NonnegCrit`, `rk3_nonneg_iff`, `rk3BalCrit`,
  `rk3_balanced_iff`, `rk3_isBalancedEigSpectrum`, `rk3_stable_iff_balanced`, `rk5NonnegCrit`,
  `rk5_nonneg_iff`, `rk5BalCrit`, `rk5_balanced_iff`, `rk5_isBalancedEigSpectrum`,
  `rk5_stable_iff_balanced`.
* Section 4.1 and Table 1, linear reaction-diffusion (lines 173–176, 361–371):
  `forwardEuler_reactionDiffusion_nonneg_iff`, `forwardEuler_reactionDiffusion_balanced_iff`,
  `crankNicolson_reactionDiffusion_nonneg_iff`, `crankNicolson_reactionDiffusion_balanced_iff`,
  `crankNicolson_reactionDiffusion_isBalancedEigSpectrum`,
  `crankNicolson_reactionDiffusion_balanced_odd_iff`.
* Section 4.2 (lines 187–197): `forwardEuler_three_half_demonstration_witness`,
  `forwardEuler_three_decay_dominance_witness`.

## Formalization notes

Formalization notes on `FinalDraft.tex` (`arXiv:2012.14640v1`,
December 2020):
1. **Table 1 numerical rounding for RK3 and RK5 (lines 352, 355)**: the paper prints 5-decimal
   values `0.39902` and `0.62819` for RK3 (rounding up past `rk3NonnegCrit ≈ 0.3990179` and
   `rk3BalCrit ≈ 0.6281863`, where `(taylorPoly 3).eval (-4 * 0.39902) < 0` and
   `1 + (taylorPoly 3).eval (-4 * 0.62819) < 0`) and `0.54515` and `0.80426` for RK5 (rounding
   down below `rk5NonnegCrit ≈ 0.5451518` and `rk5BalCrit ≈ 0.8042620`). The formalization defines
   the exact unique roots and proves the sharp 5-decimal brackets.
2. **Crank–Nicolson balanced threshold and grid parity (lines 358, 369)**: `r ≤ 1` (and
   `r ≤ 1 - (1 / 2) * ρ * Δt` for reaction-diffusion) is the sharp threshold over the continuous
   spectral interval `[-4, 0]` and for every odd grid size `k = 2 * m + 1`, and is sufficient for
   every `k : ℕ`; for fixed even `k`, `λ_j * λ_{rev j} < 4`, so slightly larger `r` satisfies the
   discrete condition.
3. **Sign hypothesis `0 ≤ r` in Forward Euler reaction-diffusion (line 366)**: for unconstrained
   `ρ * Δt > 1`, `r < 0` could satisfy `1 - 4r - ρΔt ≥ 0` while violating `1 - ρΔt ≥ 0`; the
   exact threshold `r ≤ 1 / 4 - (1 / 4) * (ρ * Δt)` holds under the paper's standing `0 ≤ r`.
-/

@[expose] public section

open Filter Set
open scoped Matrix Topology

namespace Papers.arxiv_2012_14640

/-! ### 1. Balanced Eigenvalue Condition and Envelope Dominance -/

section BalancedEigenvalueCondition

/-- Balanced eigenspectrum condition: paired complementary eigenvalues satisfy
`0 ≤ eig j + eig (Fin.rev j)` for every low-frequency index `j ≤ Fin.rev j`. -/
def IsBalancedEigSpectrum (k : ℕ) (eig : Fin k → ℝ) : Prop :=
  ∀ j : Fin k, j ≤ Fin.rev j → 0 ≤ eig j + eig (Fin.rev j)

/-- Definitional unfolding of `Papers.arxiv_2012_14640.IsBalancedEigSpectrum`. -/
theorem isBalancedEigSpectrum_def (k : ℕ) (eig : Fin k → ℝ) :
    IsBalancedEigSpectrum k eig = (∀ j : Fin k, j ≤ Fin.rev j → 0 ≤ eig j + eig (Fin.rev j)) :=
  rfl

/-- Characterization equivalence for `Papers.arxiv_2012_14640.IsBalancedEigSpectrum`. -/
@[simp, grind =]
theorem isBalancedEigSpectrum_iff {k : ℕ} {eig : Fin k → ℝ} :
    IsBalancedEigSpectrum k eig ↔ ∀ j : Fin k, j ≤ Fin.rev j → 0 ≤ eig j + eig (Fin.rev j) :=
  Iff.rfl

/-- By `Fin.rev_rev` symmetry, `IsBalancedEigSpectrum k eig` is equivalent to
`0 ≤ eig j + eig (Fin.rev j)` for all `j : Fin k`. -/
theorem isBalancedEigSpectrum_iff_forall {k : ℕ} {eig : Fin k → ℝ} :
    IsBalancedEigSpectrum k eig ↔ ∀ j : Fin k, 0 ≤ eig j + eig (Fin.rev j) := by
  constructor
  · intro h j
    rcases le_total j (Fin.rev j) with hj | hj
    · exact h j hj
    · have hrev : Fin.rev j ≤ Fin.rev (Fin.rev j) := by
        rw [Fin.rev_rev]
        exact hj
      simpa only [Fin.rev_rev, add_comm] using h (Fin.rev j) hrev
  · intro h j _
    exact h j

/-- Balanced modal amplitude condition: paired high-frequency amplitudes do not exceed their
low-frequency envelope amplitudes, `|a (Fin.rev j)| ≤ |a j|` for all `j ≤ Fin.rev j`. -/
def IsBalancedAmplitude (k : ℕ) (a : Fin k → ℝ) : Prop :=
  ∀ j : Fin k, j ≤ Fin.rev j → |a (Fin.rev j)| ≤ |a j|

/-- Definitional unfolding of `Papers.arxiv_2012_14640.IsBalancedAmplitude`. -/
theorem isBalancedAmplitude_def (k : ℕ) (a : Fin k → ℝ) :
    IsBalancedAmplitude k a = (∀ j : Fin k, j ≤ Fin.rev j → |a (Fin.rev j)| ≤ |a j|) :=
  rfl

/-- Characterization equivalence for `Papers.arxiv_2012_14640.IsBalancedAmplitude`. -/
@[simp, grind =]
theorem isBalancedAmplitude_iff {k : ℕ} {a : Fin k → ℝ} :
    IsBalancedAmplitude k a ↔ ∀ j : Fin k, j ≤ Fin.rev j → |a (Fin.rev j)| ≤ |a j| :=
  Iff.rfl

/-- Full **balanced eigenvalue condition**: both the eigenspectrum `eig` and the initial modal
amplitudes `a` are balanced (`IsBalancedEigSpectrum k eig ∧ IsBalancedAmplitude k a`). -/
def IsBalancedEigenvalueCond (k : ℕ) (eig a : Fin k → ℝ) : Prop :=
  IsBalancedEigSpectrum k eig ∧ IsBalancedAmplitude k a

/-- Definitional unfolding of `Papers.arxiv_2012_14640.IsBalancedEigenvalueCond`. -/
theorem isBalancedEigenvalueCond_def (k : ℕ) (eig a : Fin k → ℝ) :
    IsBalancedEigenvalueCond k eig a = (IsBalancedEigSpectrum k eig ∧ IsBalancedAmplitude k a) :=
  rfl

/-- Characterization equivalence for `Papers.arxiv_2012_14640.IsBalancedEigenvalueCond`. -/
@[simp, grind =]
theorem isBalancedEigenvalueCond_iff {k : ℕ} {eig a : Fin k → ℝ} :
    IsBalancedEigenvalueCond k eig a ↔ IsBalancedEigSpectrum k eig ∧ IsBalancedAmplitude k a :=
  Iff.rfl

/-- Under a decreasing eigenspectrum `Antitone eig` and `IsBalancedEigSpectrum k eig`, every
low-frequency eigenvalue `eig j` (`j ≤ Fin.rev j`) is nonnegative and dominates
`|eig (Fin.rev j)|`. -/
theorem eig_abs_rev_le_of_balanced {k : ℕ} {eig : Fin k → ℝ} (heig : Antitone eig)
    (hbal : IsBalancedEigSpectrum k eig) {j : Fin k} (hj : j ≤ Fin.rev j) :
    0 ≤ eig j ∧ |eig (Fin.rev j)| ≤ eig j := by
  have hmono : eig (Fin.rev j) ≤ eig j := heig hj
  have hsum : 0 ≤ eig j + eig (Fin.rev j) := hbal j hj
  have hnonneg : 0 ≤ eig j := by linarith
  exact ⟨hnonneg, abs_le.mpr ⟨by linarith, hmono⟩⟩

/-- **Paired envelope factorization identity**: using `sineEigMatrix_rev`, combining paired modes
`j` and `Fin.rev j` at node `m` and time step `n` factors out the low-frequency carrier wave
`sineEigMatrix k m j`. -/
theorem balanced_mode_pair_identity (k : ℕ) (eig a : Fin k → ℝ) (n : ℕ) (m j : Fin k) :
    a j * eig j ^ n * sineEigMatrix k m j +
        a (Fin.rev j) * eig (Fin.rev j) ^ n * sineEigMatrix k m (Fin.rev j) =
      sineEigMatrix k m j *
        (a j * eig j ^ n + (-1 : ℝ) ^ (m.1 + 2) * a (Fin.rev j) * eig (Fin.rev j) ^ n) := by
  have hrev : sineEigMatrix k m (Fin.rev j) = (-1 : ℝ) ^ (m.1 + 2) * sineEigMatrix k m j := by
    have hs := sineEigMatrix_rev k m j
    have hsq : ((-1 : ℝ) ^ (m.1 + 2)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    calc
      sineEigMatrix k m (Fin.rev j)
          = ((-1 : ℝ) ^ (m.1 + 2)) ^ 2 * sineEigMatrix k m (Fin.rev j) := by rw [hsq, one_mul]
      _ = (-1 : ℝ) ^ (m.1 + 2) * ((-1 : ℝ) ^ (m.1 + 2) * sineEigMatrix k m (Fin.rev j)) := by
          ring
      _ = (-1 : ℝ) ^ (m.1 + 2) * sineEigMatrix k m j := by rw [← hs]
  rw [hrev]
  ring

/-- **Pointwise termwise envelope dominance**: under `IsBalancedEigenvalueCond k eig a` and
`Antitone eig`, for every `j ≤ Fin.rev j`, every time step `n : ℕ`, and every spatial node
`m : Fin k`, the high-frequency mode term has magnitude bounded by its envelope term. -/
theorem balanced_term_abs_le {k : ℕ} {eig a : Fin k → ℝ}
    (hcond : IsBalancedEigenvalueCond k eig a) (heig : Antitone eig)
    {j : Fin k} (hj : j ≤ Fin.rev j) (n : ℕ) (m : Fin k) :
    |a (Fin.rev j) * eig (Fin.rev j) ^ n * sineEigMatrix k m (Fin.rev j)| ≤
      |a j * eig j ^ n * sineEigMatrix k m j| := by
  obtain ⟨hspec, hamp⟩ := hcond
  obtain ⟨heig_nonneg, heig_abs⟩ := eig_abs_rev_le_of_balanced heig hspec hj
  have ha_le : |a (Fin.rev j)| ≤ |a j| := hamp j hj
  have hpow_le : |eig (Fin.rev j) ^ n| ≤ |eig j ^ n| := by
    rw [abs_pow, abs_pow, abs_of_nonneg heig_nonneg]
    exact pow_le_pow_left₀ (abs_nonneg _) heig_abs n
  have hsine_eq : |sineEigMatrix k m (Fin.rev j)| = |sineEigMatrix k m j| := by
    rw [sineEigMatrix_rev k m j, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [abs_mul, abs_mul, abs_mul, abs_mul, hsine_eq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul ha_le hpow_le (abs_nonneg _) (abs_nonneg _))
    (abs_nonneg _)

/-- **Asymptotic relative decay dominance**: whenever `|eig (Fin.rev j)| < eig j` and `a j ≠ 0`,
the relative amplitude ratio `|a (Fin.rev j) * eig (Fin.rev j) ^ n| / |a j * eig j ^ n|` decays
exponentially to `0` as `n → ∞`. -/
theorem balanced_relative_amplitude_tendsto_zero {k : ℕ} {eig a : Fin k → ℝ} {j : Fin k}
    (heig : |eig (Fin.rev j)| < eig j) (ha : a j ≠ 0) :
    Filter.Tendsto
      (fun n : ℕ ↦ |a (Fin.rev j) * eig (Fin.rev j) ^ n| / |a j * eig j ^ n|)
      Filter.atTop (nhds 0) := by
  have heig_pos : 0 < eig j := lt_of_le_of_lt (abs_nonneg _) heig
  have ha_pos : 0 < |a j| := abs_pos.mpr ha
  have h_eq :
      (fun n : ℕ ↦ |a (Fin.rev j) * eig (Fin.rev j) ^ n| / |a j * eig j ^ n|) =
        fun n : ℕ ↦ (|a (Fin.rev j)| / |a j|) * (|eig (Fin.rev j)| / eig j) ^ n := by
    ext n
    rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg heig_pos.le, div_pow]
    have hpow_ne : eig j ^ n ≠ 0 := pow_ne_zero n heig_pos.ne'
    have ha_ne : |a j| ≠ 0 := ha_pos.ne'
    field_simp
  rw [h_eq]
  have hq_nonneg : 0 ≤ |eig (Fin.rev j)| / eig j := div_nonneg (abs_nonneg _) heig_pos.le
  have hq_lt : |eig (Fin.rev j)| / eig j < 1 := (div_lt_one heig_pos).mpr heig
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt).const_mul
    (|a (Fin.rev j)| / |a j|)

end BalancedEigenvalueCondition

/-! ### 2. Table 1 — Heat Equation Conditions (`u_t = δ u_{xx}`) -/

section HeatEquationTable1

private lemma taylorPoly_one_eval (x : ℝ) : (taylorPoly 1).eval x = 1 + x := by
  rw [taylorPoly_one, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]

private lemma taylorPoly_three_eval (x : ℝ) :
    (taylorPoly 3).eval x = 1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by
  rw [taylorPoly_three]
  simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  ring

private lemma taylorPoly_five_eval (x : ℝ) :
    (taylorPoly 5).eval x =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 := by
  rw [taylorPoly_five]
  simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  ring

private lemma neg_four_mem_Icc : (-4 : ℝ) ∈ Set.Icc (-4 : ℝ) 0 := by norm_num

private lemma neg_two_mem_Icc : (-2 : ℝ) ∈ Set.Icc (-4 : ℝ) 0 := by norm_num

private lemma zero_mem_Icc_neg_four : (0 : ℝ) ∈ Set.Icc (-4 : ℝ) 0 := by norm_num

private lemma laplacianToeplitzEig_mem_Icc (k : ℕ) (j : Fin k) :
    laplacianToeplitzEig k j ∈ Set.Icc (-4 : ℝ) 0 :=
  Set.Ioo_subset_Icc_self (laplacianToeplitzEig_mem_Ioo k j)

/-- Forward Euler non-negative eigenvalue condition on `[-4, 0]`:
`0 ≤ (taylorPoly 1).eval (r * lam)` for all `lam ∈ [-4, 0]` if and only if `r ≤ 1 / 4`. -/
theorem forwardEuler_nonneg_iff (r : ℝ) :
    (∀ lam ∈ Set.Icc (-4 : ℝ) 0, 0 ≤ (taylorPoly 1).eval (r * lam)) ↔ r ≤ 1 / 4 := by
  simp_rw [taylorPoly_one_eval]
  constructor
  · intro h
    linarith [h (-4) neg_four_mem_Icc]
  · intro hr lam hlam
    rcases Set.mem_Icc.mp hlam with ⟨hlam0, hlam1⟩
    nlinarith

/-- Forward Euler balanced eigenspectrum condition: for every nonzero grid size `k`,
`IsBalancedEigSpectrum k (fun j ↦ (taylorPoly 1).eval (r * λ_j))` holds if and only if
`r ≤ 1 / 2`. -/
theorem forwardEuler_balanced_iff {k : ℕ} [NeZero k] (r : ℝ) :
    IsBalancedEigSpectrum k (fun j ↦ (taylorPoly 1).eval (r * laplacianToeplitzEig k j)) ↔
      r ≤ 1 / 2 := by
  rw [isBalancedEigSpectrum_iff]
  simp_rw [taylorPoly_one_eval]
  have hsum : ∀ j : Fin k,
      (1 + r * laplacianToeplitzEig k j) + (1 + r * laplacianToeplitzEig k (Fin.rev j)) =
        2 - 4 * r := fun j ↦ by
    have hadd := laplacianToeplitzEig_add_rev k j
    have hmul : r * laplacianToeplitzEig k j + r * laplacianToeplitzEig k (Fin.rev j) = -4 * r := by
      rw [← mul_add, hadd]
      ring
    linarith
  constructor
  · intro h
    have h0 := h 0 (Fin.zero_le _)
    rw [hsum 0] at h0
    linarith
  · intro hr j _
    rw [hsum j]
    linarith

/-- Crank–Nicolson non-negative eigenvalue condition on `[-4, 0]` for `0 ≤ r`:
`0 ≤ crankNicolsonEval (r * lam)` for all `lam ∈ [-4, 0]` if and only if `r ≤ 1 / 2`. -/
theorem crankNicolson_nonneg_iff {r : ℝ} (hr : 0 ≤ r) :
    (∀ lam ∈ Set.Icc (-4 : ℝ) 0, 0 ≤ crankNicolsonEval (r * lam)) ↔ r ≤ 1 / 2 := by
  simp_rw [crankNicolsonEval_def]
  constructor
  · intro h
    have h4 := h (-4) neg_four_mem_Icc
    have hden : 0 < 1 - r * (-4) / 2 := by linarith
    have hnum : 0 ≤ 1 + r * (-4) / 2 := by
      have hmul := mul_nonneg h4 hden.le
      rwa [div_mul_cancel₀ _ hden.ne'] at hmul
    linarith
  · intro hr_le lam hlam
    rcases Set.mem_Icc.mp hlam with ⟨hlam0, hlam1⟩
    have hprod_nonpos : r * lam ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr hlam1
    have hprod_ge : -4 * r ≤ r * lam := by nlinarith
    exact div_nonneg (by linarith) (by linarith)

private lemma crankNicolson_pair_eq {x₁ x₂ : ℝ} (h1 : 1 - x₁ / 2 ≠ 0) (h2 : 1 - x₂ / 2 ≠ 0) :
    crankNicolsonEval x₁ + crankNicolsonEval x₂ =
      (2 - x₁ * x₂ / 2) / ((1 - x₁ / 2) * (1 - x₂ / 2)) := by
  rw [crankNicolsonEval_def, crankNicolsonEval_def, div_add_div _ _ h1 h2]
  congr 1
  ring

/-- Crank–Nicolson continuous balanced condition on `[-4, 0]` for `0 ≤ r`:
`0 ≤ crankNicolsonEval (r * lam₁) + crankNicolsonEval (r * lam₂)` for all `lam₁, lam₂ ∈ [-4, 0]`
with `lam₁ + lam₂ = -4` if and only if `r ≤ 1`. -/
theorem crankNicolson_balanced_iff {r : ℝ} (hr : 0 ≤ r) :
    (∀ lam₁ ∈ Set.Icc (-4 : ℝ) 0, ∀ lam₂ ∈ Set.Icc (-4 : ℝ) 0, lam₁ + lam₂ = -4 →
      0 ≤ crankNicolsonEval (r * lam₁) + crankNicolsonEval (r * lam₂)) ↔ r ≤ 1 := by
  constructor
  · intro h
    have hmid := h (-2) neg_two_mem_Icc (-2) neg_two_mem_Icc (by norm_num)
    have hfac : 0 < 1 - r * (-2) / 2 := by linarith
    rw [crankNicolson_pair_eq hfac.ne' hfac.ne'] at hmid
    have hden : 0 < (1 - r * (-2) / 2) * (1 - r * (-2) / 2) := mul_pos hfac hfac
    have hnum : 0 ≤ 2 - r * (-2) * (r * (-2)) / 2 := by
      have hmul := mul_nonneg hmid hden.le
      rwa [div_mul_cancel₀ _ hden.ne'] at hmul
    have hsq : r ^ 2 ≤ 1 := by linarith
    nlinarith
  · intro hr1 lam₁ hlam₁ lam₂ hlam₂ hsum
    rcases Set.mem_Icc.mp hlam₁ with ⟨_, hlam₁_le⟩
    rcases Set.mem_Icc.mp hlam₂ with ⟨_, hlam₂_le⟩
    have hx₁ : r * lam₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr hlam₁_le
    have hx₂ : r * lam₂ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr hlam₂_le
    have h1 : 0 < 1 - r * lam₁ / 2 := by linarith
    have h2 : 0 < 1 - r * lam₂ / 2 := by linarith
    rw [crankNicolson_pair_eq h1.ne' h2.ne']
    have hden : 0 < (1 - r * lam₁ / 2) * (1 - r * lam₂ / 2) := mul_pos h1 h2
    have hlam_prod : lam₁ * lam₂ ≤ 4 := by
      have hid : 4 - lam₁ * lam₂ = (lam₁ + 2) ^ 2 := by
        have hlam₂_eq : lam₂ = -4 - lam₁ := by linarith
        rw [hlam₂_eq]
        ring
      linarith [sq_nonneg (lam₁ + 2)]
    have hlam_prod_nonneg : 0 ≤ lam₁ * lam₂ := mul_nonneg_of_nonpos_of_nonpos hlam₁_le hlam₂_le
    have hr_sq : r ^ 2 ≤ 1 := by nlinarith
    have hnum : 0 ≤ 2 - r * lam₁ * (r * lam₂) / 2 := by
      have hprod_le : r ^ 2 * (lam₁ * lam₂) ≤ 4 := by nlinarith
      linarith [show r * lam₁ * (r * lam₂) = r ^ 2 * (lam₁ * lam₂) by ring]
    exact div_nonneg hnum hden.le

/-- Crank–Nicolson satisfies `IsBalancedEigSpectrum k` for every grid size `k` whenever
`0 ≤ r` and `r ≤ 1`. -/
theorem crankNicolson_isBalancedEigSpectrum (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    IsBalancedEigSpectrum k (fun j ↦ crankNicolsonEval (r * laplacianToeplitzEig k j)) := by
  rw [isBalancedEigSpectrum_iff]
  intro j _
  exact (crankNicolson_balanced_iff hr0).mpr hr1 _ (laplacianToeplitzEig_mem_Icc k j) _
    (laplacianToeplitzEig_mem_Icc k (Fin.rev j)) (laplacianToeplitzEig_add_rev k j)

/-- For every odd grid size `k = 2 * m + 1` and `0 ≤ r`, Crank–Nicolson satisfies
`IsBalancedEigSpectrum (2 * m + 1)` if and only if `r ≤ 1`. -/
theorem crankNicolson_balanced_odd_iff (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    IsBalancedEigSpectrum (2 * m + 1)
        (fun j ↦ crankNicolsonEval (r * laplacianToeplitzEig (2 * m + 1) j)) ↔ r ≤ 1 := by
  constructor
  · intro hbal
    let jmid : Fin (2 * m + 1) := ⟨m, by omega⟩
    have hrev : Fin.rev jmid = jmid := by
      ext
      rw [Fin.val_rev]
      dsimp [jmid]
      omega
    have hmid_val : laplacianToeplitzEig (2 * m + 1) jmid = -2 :=
      laplacianToeplitzEig_mid_of_odd m
    have hj : 0 ≤ crankNicolsonEval (r * laplacianToeplitzEig (2 * m + 1) jmid) +
        crankNicolsonEval (r * laplacianToeplitzEig (2 * m + 1) (Fin.rev jmid)) :=
      hbal jmid (by rw [hrev])
    rw [hrev, hmid_val, crankNicolsonEval_def] at hj
    have hden : 0 < 1 - r * (-2) / 2 := by linarith
    have hnum : 0 ≤ 1 + r * (-2) / 2 := by
      have hmul := mul_nonneg (by linarith : 0 ≤ (1 + r * (-2) / 2) / (1 - r * (-2) / 2)) hden.le
      rwa [div_mul_cancel₀ _ hden.ne'] at hmul
    linarith
  · exact crankNicolson_isBalancedEigSpectrum (2 * m + 1) hr

/-! #### Runge–Kutta 3 and Runge–Kutta 5 Critical Thresholds -/

private lemma existsUnique_root_of_strictAnti {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_anti : StrictAnti f) {a b : ℝ} (hab : a ≤ b) (ha : 0 < f a) (hb : f b < 0) :
    ∃! r : ℝ, f r = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Icc (f b) (f a) := ⟨hb.le, ha.le⟩
  obtain ⟨r, _, hr⟩ := intermediate_value_Icc' hab hf_cont.continuousOn hmem
  exact ⟨r, hr, fun y hy ↦ hf_anti.injective (hy.trans hr.symm)⟩

private lemma root_mem_Ioo_of_strictAnti {f : ℝ → ℝ} (hf_anti : StrictAnti f)
    {a b r : ℝ} (hr : f r = 0) (ha : 0 < f a) (hb : f b < 0) :
    a < r ∧ r < b :=
  ⟨hf_anti.lt_iff_gt.mp (hr ▸ ha), hf_anti.lt_iff_gt.mp (hr ▸ hb)⟩

private lemma strictAnti_taylorPoly_odd_neg_four (m : ℕ) :
    StrictAnti (fun r : ℝ ↦ (taylorPoly (2 * m + 1)).eval (-4 * r)) :=
  (taylorPoly_odd_strictMono m).comp_strictAnti fun _ _ h ↦ by linarith

private lemma taylorPoly_odd_nonneg_iff_of_root (m : ℕ) {c : ℝ}
    (hc : (taylorPoly (2 * m + 1)).eval (-4 * c) = 0) {r : ℝ} (hr : 0 ≤ r) :
    (∀ lam ∈ Set.Icc (-4 : ℝ) 0, 0 ≤ (taylorPoly (2 * m + 1)).eval (r * lam)) ↔ r ≤ c := by
  have hmono := taylorPoly_odd_strictMono m
  have hanti := strictAnti_taylorPoly_odd_neg_four m
  constructor
  · intro h
    have h4 : (taylorPoly (2 * m + 1)).eval (-4 * c) ≤ (taylorPoly (2 * m + 1)).eval (-4 * r) := by
      rw [hc, mul_comm (-4 : ℝ) r]
      exact h (-4) neg_four_mem_Icc
    exact hanti.le_iff_ge.mp h4
  · intro hrc lam hlam
    rcases Set.mem_Icc.mp hlam with ⟨hlam0, _⟩
    have hle : -4 * c ≤ r * lam := by nlinarith
    rw [← hc]
    exact hmono.monotone hle

private lemma taylorPoly_odd_abs_le_one_iff_of_root (m : ℕ) {c : ℝ}
    (hc : 1 + (taylorPoly (2 * m + 1)).eval (-4 * c) = 0) {r : ℝ} (hr : 0 ≤ r) :
    (∀ lam ∈ Set.Icc (-4 : ℝ) 0, |(taylorPoly (2 * m + 1)).eval (r * lam)| ≤ 1) ↔ r ≤ c := by
  have hmono := taylorPoly_odd_strictMono m
  have hanti := strictAnti_taylorPoly_odd_neg_four m
  have hc_eval : (taylorPoly (2 * m + 1)).eval (-4 * c) = -1 := by linarith
  constructor
  · intro h
    have h4 := abs_le.mp (h (-4) neg_four_mem_Icc)
    have hle : (taylorPoly (2 * m + 1)).eval (-4 * c) ≤ (taylorPoly (2 * m + 1)).eval (-4 * r) := by
      rw [hc_eval, mul_comm (-4 : ℝ) r]
      exact h4.1
    exact hanti.le_iff_ge.mp hle
  · intro hrc lam hlam
    rcases Set.mem_Icc.mp hlam with ⟨hlam0, hlam1⟩
    have hlo : -4 * c ≤ r * lam := by nlinarith
    have hhi : r * lam ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr hlam1
    have hlower : -1 ≤ (taylorPoly (2 * m + 1)).eval (r * lam) := by
      rw [← hc_eval]
      exact hmono.monotone hlo
    have hupper : (taylorPoly (2 * m + 1)).eval (r * lam) ≤ 1 := by
      rw [← taylorPoly_eval_zero (2 * m + 1)]
      exact hmono.monotone hhi
    exact abs_le.mpr ⟨hlower, hupper⟩

/-- Existence and uniqueness of the critical Courant number where
`(taylorPoly 3).eval (-4 * r) = 0`. -/
theorem existsUnique_rk3NonnegCrit :
    ∃! r : ℝ, (taylorPoly 3).eval (-4 * r) = 0 := by
  have hcont : Continuous (fun r : ℝ ↦ (taylorPoly 3).eval (-4 * r)) := by
    simp_rw [taylorPoly_three_eval]
    fun_prop
  have ha : 0 < (taylorPoly 3).eval (-4 * (39901 / 100000 : ℝ)) := by
    rw [taylorPoly_three_eval]
    norm_num
  have hb : (taylorPoly 3).eval (-4 * (39902 / 100000 : ℝ)) < 0 := by
    rw [taylorPoly_three_eval]
    norm_num
  exact existsUnique_root_of_strictAnti hcont (strictAnti_taylorPoly_odd_neg_four 1)
    (by norm_num) ha hb

/-- Exact critical Courant number `rk3NonnegCrit ≈ 0.3990179` for the non-negative eigenvalue
condition of the 3-stage Runge–Kutta method (`taylorPoly 3`). -/
noncomputable def rk3NonnegCrit : ℝ :=
  Classical.choose existsUnique_rk3NonnegCrit.exists

/-- Defining equation of `Papers.arxiv_2012_14640.rk3NonnegCrit`:
`(taylorPoly 3).eval (-4 * rk3NonnegCrit) = 0`. -/
theorem rk3NonnegCrit_spec : (taylorPoly 3).eval (-4 * rk3NonnegCrit) = 0 :=
  Classical.choose_spec existsUnique_rk3NonnegCrit.exists

/-- Uniqueness characterization of `Papers.arxiv_2012_14640.rk3NonnegCrit`. -/
theorem rk3NonnegCrit_eq {r : ℝ} (hr : (taylorPoly 3).eval (-4 * r) = 0) : r = rk3NonnegCrit :=
  existsUnique_rk3NonnegCrit.unique hr rk3NonnegCrit_spec

/-- Tight rational bracket `0.39901 < rk3NonnegCrit < 0.39902`. -/
theorem rk3NonnegCrit_bounds : 39901 / 100000 < rk3NonnegCrit ∧ rk3NonnegCrit < 39902 / 100000 := by
  have ha : 0 < (taylorPoly 3).eval (-4 * (39901 / 100000 : ℝ)) := by
    rw [taylorPoly_three_eval]
    norm_num
  have hb : (taylorPoly 3).eval (-4 * (39902 / 100000 : ℝ)) < 0 := by
    rw [taylorPoly_three_eval]
    norm_num
  exact root_mem_Ioo_of_strictAnti (strictAnti_taylorPoly_odd_neg_four 1) rk3NonnegCrit_spec ha hb

/-- Runge–Kutta 3 non-negative eigenvalue condition on `[-4, 0]` for `0 ≤ r`:
`0 ≤ (taylorPoly 3).eval (r * lam)` for all `lam ∈ [-4, 0]` if and only if
`r ≤ rk3NonnegCrit`. -/
theorem rk3_nonneg_iff {r : ℝ} (hr : 0 ≤ r) :
    (∀ lam ∈ Set.Icc (-4 : ℝ) 0, 0 ≤ (taylorPoly 3).eval (r * lam)) ↔ r ≤ rk3NonnegCrit := by
  have hspec : (taylorPoly (2 * 1 + 1)).eval (-4 * rk3NonnegCrit) = 0 := rk3NonnegCrit_spec
  change (∀ lam ∈ Set.Icc (-4 : ℝ) 0, 0 ≤ (taylorPoly (2 * 1 + 1)).eval (r * lam)) ↔
    r ≤ rk3NonnegCrit
  exact taylorPoly_odd_nonneg_iff_of_root 1 hspec hr

/-- Existence and uniqueness of the critical Courant number where
`1 + (taylorPoly 3).eval (-4 * r) = 0`. -/
theorem existsUnique_rk3BalCrit :
    ∃! r : ℝ, 1 + (taylorPoly 3).eval (-4 * r) = 0 := by
  have hcont : Continuous (fun r : ℝ ↦ 1 + (taylorPoly 3).eval (-4 * r)) := by
    simp_rw [taylorPoly_three_eval]
    fun_prop
  have hanti : StrictAnti (fun r : ℝ ↦ 1 + (taylorPoly 3).eval (-4 * r)) := fun x y hxy ↦ by
    dsimp only
    linarith [strictAnti_taylorPoly_odd_neg_four 1 hxy]
  have ha : 0 < 1 + (taylorPoly 3).eval (-4 * (62818 / 100000 : ℝ)) := by
    rw [taylorPoly_three_eval]
    norm_num
  have hb : 1 + (taylorPoly 3).eval (-4 * (62819 / 100000 : ℝ)) < 0 := by
    rw [taylorPoly_three_eval]
    norm_num
  exact existsUnique_root_of_strictAnti hcont hanti (by norm_num) ha hb

/-- Exact critical Courant number `rk3BalCrit ≈ 0.6281863` for the balanced eigenvalue (and
`[-4, 0]` stability) condition of the 3-stage Runge–Kutta method (`taylorPoly 3`). -/
noncomputable def rk3BalCrit : ℝ :=
  Classical.choose existsUnique_rk3BalCrit.exists

/-- Defining equation of `Papers.arxiv_2012_14640.rk3BalCrit`:
`1 + (taylorPoly 3).eval (-4 * rk3BalCrit) = 0`. -/
theorem rk3BalCrit_spec : 1 + (taylorPoly 3).eval (-4 * rk3BalCrit) = 0 :=
  Classical.choose_spec existsUnique_rk3BalCrit.exists

/-- Uniqueness characterization of `Papers.arxiv_2012_14640.rk3BalCrit`. -/
theorem rk3BalCrit_eq {r : ℝ} (hr : 1 + (taylorPoly 3).eval (-4 * r) = 0) : r = rk3BalCrit :=
  existsUnique_rk3BalCrit.unique hr rk3BalCrit_spec

/-- Tight rational bracket `0.62818 < rk3BalCrit < 0.62819`. -/
theorem rk3BalCrit_bounds : 62818 / 100000 < rk3BalCrit ∧ rk3BalCrit < 62819 / 100000 := by
  have hanti : StrictAnti (fun r : ℝ ↦ 1 + (taylorPoly 3).eval (-4 * r)) := fun x y hxy ↦ by
    dsimp only
    linarith [strictAnti_taylorPoly_odd_neg_four 1 hxy]
  have ha : 0 < 1 + (taylorPoly 3).eval (-4 * (62818 / 100000 : ℝ)) := by
    rw [taylorPoly_three_eval]
    norm_num
  have hb : 1 + (taylorPoly 3).eval (-4 * (62819 / 100000 : ℝ)) < 0 := by
    rw [taylorPoly_three_eval]
    norm_num
  exact root_mem_Ioo_of_strictAnti hanti rk3BalCrit_spec ha hb

private lemma rk3_pair_convex_identity (c d : ℝ) :
    c ^ 2 * ((taylorPoly 3).eval (-c - d) + (taylorPoly 3).eval (-c + d)) =
      (c ^ 2 - d ^ 2) * (2 * (taylorPoly 3).eval (-c)) +
        d ^ 2 * (1 + (taylorPoly 3).eval (-2 * c)) := by
  simp only [taylorPoly_three_eval]
  ring

private lemma pair_param_bounds {r lam₁ lam₂ : ℝ} (hlam₁ : lam₁ ∈ Set.Icc (-4 : ℝ) 0)
    (hlam₂ : lam₂ ∈ Set.Icc (-4 : ℝ) 0) (hsum : lam₁ + lam₂ = -4) :
    let c := 2 * r
    let d := r * (lam₂ - lam₁) / 2
    r * lam₁ = -c - d ∧ r * lam₂ = -c + d ∧ d ^ 2 ≤ c ^ 2 := by
  rcases Set.mem_Icc.mp hlam₁ with ⟨h1lo, h1hi⟩
  rcases Set.mem_Icc.mp hlam₂ with ⟨_, _⟩
  have hlam₂_eq : lam₂ = -4 - lam₁ := by linarith
  refine ⟨by rw [hlam₂_eq]; ring, by rw [hlam₂_eq]; ring, ?_⟩
  have hdiff_sq : (lam₂ - lam₁) ^ 2 ≤ 16 := by
    rw [hlam₂_eq]
    nlinarith [sq_nonneg (lam₁ + 2)]
  have hc_sq : (2 * r) ^ 2 = 4 * r ^ 2 := by ring
  have hd_sq : (r * (lam₂ - lam₁) / 2) ^ 2 = r ^ 2 * (lam₂ - lam₁) ^ 2 / 4 := by ring
  rw [hc_sq, hd_sq]
  nlinarith [sq_nonneg r]

/-- Runge–Kutta 3 continuous balanced condition on `[-4, 0]` for `0 ≤ r`:
`0 ≤ (taylorPoly 3).eval (r * lam₁) + (taylorPoly 3).eval (r * lam₂)` for all
`lam₁, lam₂ ∈ [-4, 0]` with `lam₁ + lam₂ = -4` if and only if `r ≤ rk3BalCrit`. -/
theorem rk3_balanced_iff {r : ℝ} (hr : 0 ≤ r) :
    (∀ lam₁ ∈ Set.Icc (-4 : ℝ) 0, ∀ lam₂ ∈ Set.Icc (-4 : ℝ) 0, lam₁ + lam₂ = -4 →
      0 ≤ (taylorPoly 3).eval (r * lam₁) + (taylorPoly 3).eval (r * lam₂)) ↔ r ≤ rk3BalCrit := by
  constructor
  · intro h
    have h04 := h (-4) neg_four_mem_Icc 0 zero_mem_Icc_neg_four (by norm_num)
    rw [mul_zero, taylorPoly_eval_zero, mul_comm r (-4)] at h04
    have hle : (taylorPoly 3).eval (-4 * rk3BalCrit) ≤ (taylorPoly 3).eval (-4 * r) := by
      linarith [rk3BalCrit_spec]
    exact (strictAnti_taylorPoly_odd_neg_four 1).le_iff_ge.mp hle
  · intro hbal lam₁ hlam₁ lam₂ hlam₂ hsum
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · simp [taylorPoly_eval_zero]
    · obtain ⟨h1, h2, hdsq⟩ := pair_param_bounds hlam₁ hlam₂ hsum
      set c := 2 * r
      set d := r * (lam₂ - lam₁) / 2
      have hc_pos : 0 < c := by positivity
      have hmid_pos : 0 ≤ (taylorPoly 3).eval (-c) := by
        have hr2_le : r / 2 ≤ rk3NonnegCrit := by
          linarith [rk3BalCrit_bounds.2, rk3NonnegCrit_bounds.1]
        have hspec : -4 * rk3NonnegCrit ≤ -c := by
          dsimp [c]
          linarith
        rw [← rk3NonnegCrit_spec]
        exact (taylorPoly_odd_strictMono 1).monotone hspec
      have hend_pos : 0 ≤ 1 + (taylorPoly 3).eval (-2 * c) := by
        have hspec : -4 * rk3BalCrit ≤ -2 * c := by
          dsimp [c]
          linarith
        have hle : (taylorPoly 3).eval (-4 * rk3BalCrit) ≤ (taylorPoly 3).eval (-2 * c) :=
          (taylorPoly_odd_strictMono 1).monotone hspec
        linarith [rk3BalCrit_spec]
      have hid := rk3_pair_convex_identity c d
      have hnonneg_mul :
          0 ≤ c ^ 2 * ((taylorPoly 3).eval (-c - d) + (taylorPoly 3).eval (-c + d)) := by
        rw [hid]
        have hdiff : 0 ≤ c ^ 2 - d ^ 2 := sub_nonneg.mpr hdsq
        nlinarith [sq_nonneg d]
      rw [h1, h2]
      exact nonneg_of_mul_nonneg_right hnonneg_mul (sq_pos_of_pos hc_pos)

/-- Runge–Kutta 3 satisfies `IsBalancedEigSpectrum k` for every grid size `k` whenever
`0 ≤ r` and `r ≤ rk3BalCrit`. -/
theorem rk3_isBalancedEigSpectrum (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ rk3BalCrit) :
    IsBalancedEigSpectrum k (fun j ↦ (taylorPoly 3).eval (r * laplacianToeplitzEig k j)) := by
  rw [isBalancedEigSpectrum_iff]
  intro j _
  exact (rk3_balanced_iff hr0).mpr hr1 _ (laplacianToeplitzEig_mem_Icc k j) _
    (laplacianToeplitzEig_mem_Icc k (Fin.rev j)) (laplacianToeplitzEig_add_rev k j)

/-- For `0 ≤ r`, Runge–Kutta 3 is stable on `[-4, 0]` (`|(taylorPoly 3).eval (r * lam)| ≤ 1` for
all `lam ∈ [-4, 0]`) if and only if it satisfies the balanced threshold `r ≤ rk3BalCrit`. -/
theorem rk3_stable_iff_balanced {r : ℝ} (hr : 0 ≤ r) :
    (∀ lam ∈ Set.Icc (-4 : ℝ) 0, |(taylorPoly 3).eval (r * lam)| ≤ 1) ↔ r ≤ rk3BalCrit := by
  have hspec : 1 + (taylorPoly (2 * 1 + 1)).eval (-4 * rk3BalCrit) = 0 := rk3BalCrit_spec
  change (∀ lam ∈ Set.Icc (-4 : ℝ) 0, |(taylorPoly (2 * 1 + 1)).eval (r * lam)| ≤ 1) ↔
    r ≤ rk3BalCrit
  exact taylorPoly_odd_abs_le_one_iff_of_root 1 hspec hr

/-- Existence and uniqueness of the critical Courant number where
`(taylorPoly 5).eval (-4 * r) = 0`. -/
theorem existsUnique_rk5NonnegCrit :
    ∃! r : ℝ, (taylorPoly 5).eval (-4 * r) = 0 := by
  have hcont : Continuous (fun r : ℝ ↦ (taylorPoly 5).eval (-4 * r)) := by
    simp_rw [taylorPoly_five_eval]
    fun_prop
  have ha : 0 < (taylorPoly 5).eval (-4 * (54515 / 100000 : ℝ)) := by
    rw [taylorPoly_five_eval]
    norm_num
  have hb : (taylorPoly 5).eval (-4 * (54516 / 100000 : ℝ)) < 0 := by
    rw [taylorPoly_five_eval]
    norm_num
  exact existsUnique_root_of_strictAnti hcont (strictAnti_taylorPoly_odd_neg_four 2)
    (by norm_num) ha hb

/-- Exact critical Courant number `rk5NonnegCrit ≈ 0.5451518` for the non-negative eigenvalue
condition of the 5-stage Runge–Kutta method (`taylorPoly 5`). -/
noncomputable def rk5NonnegCrit : ℝ :=
  Classical.choose existsUnique_rk5NonnegCrit.exists

/-- Defining equation of `Papers.arxiv_2012_14640.rk5NonnegCrit`:
`(taylorPoly 5).eval (-4 * rk5NonnegCrit) = 0`. -/
theorem rk5NonnegCrit_spec : (taylorPoly 5).eval (-4 * rk5NonnegCrit) = 0 :=
  Classical.choose_spec existsUnique_rk5NonnegCrit.exists

/-- Uniqueness characterization of `Papers.arxiv_2012_14640.rk5NonnegCrit`. -/
theorem rk5NonnegCrit_eq {r : ℝ} (hr : (taylorPoly 5).eval (-4 * r) = 0) : r = rk5NonnegCrit :=
  existsUnique_rk5NonnegCrit.unique hr rk5NonnegCrit_spec

/-- Tight rational bracket `0.54515 < rk5NonnegCrit < 0.54516`. -/
theorem rk5NonnegCrit_bounds : 54515 / 100000 < rk5NonnegCrit ∧ rk5NonnegCrit < 54516 / 100000 := by
  have ha : 0 < (taylorPoly 5).eval (-4 * (54515 / 100000 : ℝ)) := by
    rw [taylorPoly_five_eval]
    norm_num
  have hb : (taylorPoly 5).eval (-4 * (54516 / 100000 : ℝ)) < 0 := by
    rw [taylorPoly_five_eval]
    norm_num
  exact root_mem_Ioo_of_strictAnti (strictAnti_taylorPoly_odd_neg_four 2) rk5NonnegCrit_spec ha hb

/-- Runge–Kutta 5 non-negative eigenvalue condition on `[-4, 0]` for `0 ≤ r`:
`0 ≤ (taylorPoly 5).eval (r * lam)` for all `lam ∈ [-4, 0]` if and only if
`r ≤ rk5NonnegCrit`. -/
theorem rk5_nonneg_iff {r : ℝ} (hr : 0 ≤ r) :
    (∀ lam ∈ Set.Icc (-4 : ℝ) 0, 0 ≤ (taylorPoly 5).eval (r * lam)) ↔ r ≤ rk5NonnegCrit := by
  have hspec : (taylorPoly (2 * 2 + 1)).eval (-4 * rk5NonnegCrit) = 0 := rk5NonnegCrit_spec
  change (∀ lam ∈ Set.Icc (-4 : ℝ) 0, 0 ≤ (taylorPoly (2 * 2 + 1)).eval (r * lam)) ↔
    r ≤ rk5NonnegCrit
  exact taylorPoly_odd_nonneg_iff_of_root 2 hspec hr

/-- Existence and uniqueness of the critical Courant number where
`1 + (taylorPoly 5).eval (-4 * r) = 0`. -/
theorem existsUnique_rk5BalCrit :
    ∃! r : ℝ, 1 + (taylorPoly 5).eval (-4 * r) = 0 := by
  have hcont : Continuous (fun r : ℝ ↦ 1 + (taylorPoly 5).eval (-4 * r)) := by
    simp_rw [taylorPoly_five_eval]
    fun_prop
  have hanti : StrictAnti (fun r : ℝ ↦ 1 + (taylorPoly 5).eval (-4 * r)) := fun x y hxy ↦ by
    dsimp only
    linarith [strictAnti_taylorPoly_odd_neg_four 2 hxy]
  have ha : 0 < 1 + (taylorPoly 5).eval (-4 * (80426 / 100000 : ℝ)) := by
    rw [taylorPoly_five_eval]
    norm_num
  have hb : 1 + (taylorPoly 5).eval (-4 * (80427 / 100000 : ℝ)) < 0 := by
    rw [taylorPoly_five_eval]
    norm_num
  exact existsUnique_root_of_strictAnti hcont hanti (by norm_num) ha hb

/-- Exact critical Courant number `rk5BalCrit ≈ 0.8042620` for the balanced eigenvalue (and
`[-4, 0]` stability) condition of the 5-stage Runge–Kutta method (`taylorPoly 5`). -/
noncomputable def rk5BalCrit : ℝ :=
  Classical.choose existsUnique_rk5BalCrit.exists

/-- Defining equation of `Papers.arxiv_2012_14640.rk5BalCrit`:
`1 + (taylorPoly 5).eval (-4 * rk5BalCrit) = 0`. -/
theorem rk5BalCrit_spec : 1 + (taylorPoly 5).eval (-4 * rk5BalCrit) = 0 :=
  Classical.choose_spec existsUnique_rk5BalCrit.exists

/-- Uniqueness characterization of `Papers.arxiv_2012_14640.rk5BalCrit`. -/
theorem rk5BalCrit_eq {r : ℝ} (hr : 1 + (taylorPoly 5).eval (-4 * r) = 0) : r = rk5BalCrit :=
  existsUnique_rk5BalCrit.unique hr rk5BalCrit_spec

/-- Tight rational bracket `0.80426 < rk5BalCrit < 0.80427`. -/
theorem rk5BalCrit_bounds : 80426 / 100000 < rk5BalCrit ∧ rk5BalCrit < 80427 / 100000 := by
  have hanti : StrictAnti (fun r : ℝ ↦ 1 + (taylorPoly 5).eval (-4 * r)) := fun x y hxy ↦ by
    dsimp only
    linarith [strictAnti_taylorPoly_odd_neg_four 2 hxy]
  have ha : 0 < 1 + (taylorPoly 5).eval (-4 * (80426 / 100000 : ℝ)) := by
    rw [taylorPoly_five_eval]
    norm_num
  have hb : 1 + (taylorPoly 5).eval (-4 * (80427 / 100000 : ℝ)) < 0 := by
    rw [taylorPoly_five_eval]
    norm_num
  exact root_mem_Ioo_of_strictAnti hanti rk5BalCrit_spec ha hb

private lemma taylorPoly_five_pair_eval (c d : ℝ) :
    (taylorPoly 5).eval (-c - d) + (taylorPoly 5).eval (-c + d) =
      2 * (taylorPoly 5).eval (-c) + (taylorPoly 3).eval (-c) * d ^ 2 +
        (1 / 12) * (1 - c) * d ^ 4 := by
  simp only [taylorPoly_five_eval, taylorPoly_three_eval]
  ring

private lemma quad_concavity_identity (A B K C s : ℝ) :
    C * (A + B * s - K * s ^ 2) =
      (C - s) * A + s * (A + B * C - K * C ^ 2) + K * C * s * (C - s) := by
  ring

/-- Runge–Kutta 5 continuous balanced condition on `[-4, 0]` for `0 ≤ r`:
`0 ≤ (taylorPoly 5).eval (r * lam₁) + (taylorPoly 5).eval (r * lam₂)` for all
`lam₁, lam₂ ∈ [-4, 0]` with `lam₁ + lam₂ = -4` if and only if `r ≤ rk5BalCrit`. -/
theorem rk5_balanced_iff {r : ℝ} (hr : 0 ≤ r) :
    (∀ lam₁ ∈ Set.Icc (-4 : ℝ) 0, ∀ lam₂ ∈ Set.Icc (-4 : ℝ) 0, lam₁ + lam₂ = -4 →
      0 ≤ (taylorPoly 5).eval (r * lam₁) + (taylorPoly 5).eval (r * lam₂)) ↔ r ≤ rk5BalCrit := by
  constructor
  · intro h
    have h04 := h (-4) neg_four_mem_Icc 0 zero_mem_Icc_neg_four (by norm_num)
    rw [mul_zero, taylorPoly_eval_zero, mul_comm r (-4)] at h04
    have hle : (taylorPoly 5).eval (-4 * rk5BalCrit) ≤ (taylorPoly 5).eval (-4 * r) := by
      linarith [rk5BalCrit_spec]
    exact (strictAnti_taylorPoly_odd_neg_four 2).le_iff_ge.mp hle
  · intro hbal lam₁ hlam₁ lam₂ hlam₂ hsum
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · simp [taylorPoly_eval_zero]
    · obtain ⟨h1, h2, hdsq⟩ := pair_param_bounds hlam₁ hlam₂ hsum
      set c := 2 * r
      set d := r * (lam₂ - lam₁) / 2
      have hP5_mid : 0 ≤ (taylorPoly 5).eval (-c) := by
        have hspec : -4 * rk5NonnegCrit ≤ -c := by
          dsimp [c]
          linarith [rk5BalCrit_bounds.2, rk5NonnegCrit_bounds.1]
        rw [← rk5NonnegCrit_spec]
        exact (taylorPoly_odd_strictMono 2).monotone hspec
      rw [h1, h2, taylorPoly_five_pair_eval]
      rcases le_or_gt c 1 with hc1 | hc1
      · have hP3_mid : 0 ≤ (taylorPoly 3).eval (-c) := by
          have hspec : -4 * rk3NonnegCrit ≤ -c := by
            linarith [rk3NonnegCrit_bounds.1]
          rw [← rk3NonnegCrit_spec]
          exact (taylorPoly_odd_strictMono 1).monotone hspec
        have ht1 : 0 ≤ 2 * (taylorPoly 5).eval (-c) := by linarith
        have ht2 : 0 ≤ (taylorPoly 3).eval (-c) * d ^ 2 := mul_nonneg hP3_mid (sq_nonneg d)
        have ht3 : 0 ≤ (1 / 12 : ℝ) * (1 - c) * d ^ 4 :=
          mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hc1)) (by positivity)
        linarith
      · have hC_pos : 0 < c ^ 2 := sq_pos_of_pos (by positivity)
        have hK_nonneg : 0 ≤ (c - 1) / 12 := by linarith
        have hend : 0 ≤ 2 * (taylorPoly 5).eval (-c) + (taylorPoly 3).eval (-c) * c ^ 2 -
            (c - 1) / 12 * (c ^ 2) ^ 2 := by
          have hid : 2 * (taylorPoly 5).eval (-c) + (taylorPoly 3).eval (-c) * c ^ 2 -
              (c - 1) / 12 * (c ^ 2) ^ 2 = 1 + (taylorPoly 5).eval (-2 * c) := by
            have hpair := taylorPoly_five_pair_eval c c
            have hzero : -c + c = 0 := by ring
            have htwo : -c - c = -2 * c := by ring
            rw [htwo, hzero, taylorPoly_eval_zero] at hpair
            linarith
          rw [hid]
          have hspec : -4 * rk5BalCrit ≤ -2 * c := by
            dsimp [c]
            linarith
          have hle : (taylorPoly 5).eval (-4 * rk5BalCrit) ≤ (taylorPoly 5).eval (-2 * c) :=
            (taylorPoly_odd_strictMono 2).monotone hspec
          linarith [rk5BalCrit_spec]
        have hquad_eq : 2 * (taylorPoly 5).eval (-c) + (taylorPoly 3).eval (-c) * d ^ 2 +
              (1 / 12 : ℝ) * (1 - c) * d ^ 4 =
            2 * (taylorPoly 5).eval (-c) + (taylorPoly 3).eval (-c) * d ^ 2 -
              (c - 1) / 12 * (d ^ 2) ^ 2 := by ring
        rw [hquad_eq]
        have hconc := quad_concavity_identity (2 * (taylorPoly 5).eval (-c))
          ((taylorPoly 3).eval (-c)) ((c - 1) / 12) (c ^ 2) (d ^ 2)
        have hdiff : 0 ≤ c ^ 2 - d ^ 2 := sub_nonneg.mpr hdsq
        have ht1 : 0 ≤ (c ^ 2 - d ^ 2) * (2 * (taylorPoly 5).eval (-c)) :=
          mul_nonneg hdiff (by linarith)
        have ht2 : 0 ≤ d ^ 2 * (2 * (taylorPoly 5).eval (-c) +
            (taylorPoly 3).eval (-c) * c ^ 2 - (c - 1) / 12 * (c ^ 2) ^ 2) :=
          mul_nonneg (sq_nonneg d) hend
        have ht3 : 0 ≤ (c - 1) / 12 * c ^ 2 * d ^ 2 * (c ^ 2 - d ^ 2) :=
          mul_nonneg (mul_nonneg (mul_nonneg hK_nonneg hC_pos.le) (sq_nonneg d)) hdiff
        have hrhs : 0 ≤ c ^ 2 * (2 * (taylorPoly 5).eval (-c) + (taylorPoly 3).eval (-c) * d ^ 2 -
            (c - 1) / 12 * (d ^ 2) ^ 2) := by
          rw [hconc]
          linarith
        exact nonneg_of_mul_nonneg_right hrhs hC_pos

/-- Runge–Kutta 5 satisfies `IsBalancedEigSpectrum k` for every grid size `k` whenever
`0 ≤ r` and `r ≤ rk5BalCrit`. -/
theorem rk5_isBalancedEigSpectrum (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ rk5BalCrit) :
    IsBalancedEigSpectrum k (fun j ↦ (taylorPoly 5).eval (r * laplacianToeplitzEig k j)) := by
  rw [isBalancedEigSpectrum_iff]
  intro j _
  exact (rk5_balanced_iff hr0).mpr hr1 _ (laplacianToeplitzEig_mem_Icc k j) _
    (laplacianToeplitzEig_mem_Icc k (Fin.rev j)) (laplacianToeplitzEig_add_rev k j)

/-- For `0 ≤ r`, Runge–Kutta 5 is stable on `[-4, 0]` (`|(taylorPoly 5).eval (r * lam)| ≤ 1` for
all `lam ∈ [-4, 0]`) if and only if it satisfies the balanced threshold `r ≤ rk5BalCrit`. -/
theorem rk5_stable_iff_balanced {r : ℝ} (hr : 0 ≤ r) :
    (∀ lam ∈ Set.Icc (-4 : ℝ) 0, |(taylorPoly 5).eval (r * lam)| ≤ 1) ↔ r ≤ rk5BalCrit := by
  have hspec : 1 + (taylorPoly (2 * 2 + 1)).eval (-4 * rk5BalCrit) = 0 := rk5BalCrit_spec
  change (∀ lam ∈ Set.Icc (-4 : ℝ) 0, |(taylorPoly (2 * 2 + 1)).eval (r * lam)| ≤ 1) ↔
    r ≤ rk5BalCrit
  exact taylorPoly_odd_abs_le_one_iff_of_root 2 hspec hr

end HeatEquationTable1

/-! ### 3. Table 1 — Linear Reaction-Diffusion Conditions (`u_t = δ u_{xx} - ρ u`) -/

section ReactionDiffusionTable1

/-- Forward Euler non-negative eigenvalue condition for linear reaction-diffusion
`u_t = δ u_{xx} - ρ u` (`0 ≤ r`): `0 ≤ (taylorPoly 1).eval (r * lam - ρ * dt)` for all
`lam ∈ [-4, 0]` if and only if `r ≤ 1 / 4 - (1 / 4) * (ρ * dt)`. -/
theorem forwardEuler_reactionDiffusion_nonneg_iff {r : ℝ} (hr : 0 ≤ r) (ρ dt : ℝ) :
    (∀ lam ∈ Set.Icc (-4 : ℝ) 0, 0 ≤ (taylorPoly 1).eval (r * lam - ρ * dt)) ↔
      r ≤ 1 / 4 - (1 / 4) * (ρ * dt) := by
  simp_rw [taylorPoly_one_eval]
  constructor
  · intro h
    linarith [h (-4) neg_four_mem_Icc]
  · intro hr_le lam hlam
    rcases Set.mem_Icc.mp hlam with ⟨hlam0, _⟩
    have hprod : -4 * r ≤ r * lam := by nlinarith
    linarith

/-- Forward Euler balanced eigenspectrum condition for linear reaction-diffusion
`u_t = δ u_{xx} - ρ u`: for every nonzero grid size `k`,
`IsBalancedEigSpectrum k (fun j ↦ (taylorPoly 1).eval (r * λ_j - ρ * dt))` holds if and only if
`r ≤ 1 / 2 - (1 / 2) * (ρ * dt)`. -/
theorem forwardEuler_reactionDiffusion_balanced_iff {k : ℕ} [NeZero k] (r ρ dt : ℝ) :
    IsBalancedEigSpectrum k
        (fun j ↦ (taylorPoly 1).eval (r * laplacianToeplitzEig k j - ρ * dt)) ↔
      r ≤ 1 / 2 - (1 / 2) * (ρ * dt) := by
  rw [isBalancedEigSpectrum_iff]
  simp_rw [taylorPoly_one_eval]
  have hsum : ∀ j : Fin k,
      (1 + (r * laplacianToeplitzEig k j - ρ * dt)) +
          (1 + (r * laplacianToeplitzEig k (Fin.rev j) - ρ * dt)) =
        2 - 2 * (ρ * dt) - 4 * r := fun j ↦ by
    have hadd := laplacianToeplitzEig_add_rev k j
    have hmul : r * laplacianToeplitzEig k j + r * laplacianToeplitzEig k (Fin.rev j) = -4 * r := by
      rw [← mul_add, hadd]
      ring
    linarith
  constructor
  · intro h
    have h0 := h 0 (Fin.zero_le _)
    rw [hsum 0] at h0
    linarith
  · intro hr j _
    rw [hsum j]
    linarith

/-- Crank–Nicolson non-negative eigenvalue condition for linear reaction-diffusion
`u_t = δ u_{xx} - ρ u` (`0 ≤ r`, `0 ≤ ρ * dt`): `0 ≤ crankNicolsonEval (r * lam - ρ * dt)` for
all `lam ∈ [-4, 0]` if and only if `r ≤ 1 / 2 - (1 / 4) * (ρ * dt)`. -/
theorem crankNicolson_reactionDiffusion_nonneg_iff {r ρ dt : ℝ} (hr : 0 ≤ r) (hρdt : 0 ≤ ρ * dt) :
    (∀ lam ∈ Set.Icc (-4 : ℝ) 0, 0 ≤ crankNicolsonEval (r * lam - ρ * dt)) ↔
      r ≤ 1 / 2 - (1 / 4) * (ρ * dt) := by
  simp_rw [crankNicolsonEval_def]
  constructor
  · intro h
    have h4 := h (-4) neg_four_mem_Icc
    have hden : 0 < 1 - (r * (-4) - ρ * dt) / 2 := by linarith
    have hnum : 0 ≤ 1 + (r * (-4) - ρ * dt) / 2 := by
      have hmul := mul_nonneg h4 hden.le
      rwa [div_mul_cancel₀ _ hden.ne'] at hmul
    linarith
  · intro hr_le lam hlam
    rcases Set.mem_Icc.mp hlam with ⟨hlam0, hlam1⟩
    have hx_nonpos : r * lam - ρ * dt ≤ 0 := by nlinarith
    have hx_ge : -4 * r - ρ * dt ≤ r * lam - ρ * dt := by nlinarith
    exact div_nonneg (by linarith) (by linarith)

/-- Crank–Nicolson continuous balanced condition for linear reaction-diffusion
`u_t = δ u_{xx} - ρ u` (`0 ≤ r`, `0 ≤ ρ * dt`):
`0 ≤ crankNicolsonEval (r * lam₁ - ρ * dt) + crankNicolsonEval (r * lam₂ - ρ * dt)` for all
`lam₁, lam₂ ∈ [-4, 0]` with `lam₁ + lam₂ = -4` if and only if `r ≤ 1 - (1 / 2) * (ρ * dt)`. -/
theorem crankNicolson_reactionDiffusion_balanced_iff {r ρ dt : ℝ} (hr : 0 ≤ r)
    (hρdt : 0 ≤ ρ * dt) :
    (∀ lam₁ ∈ Set.Icc (-4 : ℝ) 0, ∀ lam₂ ∈ Set.Icc (-4 : ℝ) 0, lam₁ + lam₂ = -4 →
      0 ≤ crankNicolsonEval (r * lam₁ - ρ * dt) + crankNicolsonEval (r * lam₂ - ρ * dt)) ↔
        r ≤ 1 - (1 / 2) * (ρ * dt) := by
  constructor
  · intro h
    have hmid := h (-2) neg_two_mem_Icc (-2) neg_two_mem_Icc (by norm_num)
    rw [crankNicolsonEval_def] at hmid
    have hden : 0 < 1 - (r * (-2) - ρ * dt) / 2 := by linarith
    have hnum : 0 ≤ 1 + (r * (-2) - ρ * dt) / 2 := by
      have hmul := mul_nonneg (by linarith :
        0 ≤ (1 + (r * (-2) - ρ * dt) / 2) / (1 - (r * (-2) - ρ * dt) / 2)) hden.le
      rwa [div_mul_cancel₀ _ hden.ne'] at hmul
    linarith
  · intro hr_le lam₁ hlam₁ lam₂ hlam₂ hsum
    rcases Set.mem_Icc.mp hlam₁ with ⟨_, hlam₁_le⟩
    rcases Set.mem_Icc.mp hlam₂ with ⟨_, hlam₂_le⟩
    have hx₁ : r * lam₁ - ρ * dt ≤ 0 := by nlinarith
    have hx₂ : r * lam₂ - ρ * dt ≤ 0 := by nlinarith
    have h1 : 0 < 1 - (r * lam₁ - ρ * dt) / 2 := by linarith
    have h2 : 0 < 1 - (r * lam₂ - ρ * dt) / 2 := by linarith
    rw [crankNicolson_pair_eq h1.ne' h2.ne']
    have hden : 0 < (1 - (r * lam₁ - ρ * dt) / 2) * (1 - (r * lam₂ - ρ * dt) / 2) :=
      mul_pos h1 h2
    have hnum_id :
        2 - (r * lam₁ - ρ * dt) * (r * lam₂ - ρ * dt) / 2 =
          ((2 - (2 * r + ρ * dt)) * (2 + (2 * r + ρ * dt)) + (r * (lam₁ + 2)) ^ 2) / 2 := by
      have hlam₂_eq : lam₂ = -4 - lam₁ := by linarith
      rw [hlam₂_eq]
      ring
    rw [hnum_id]
    have hfac1 : 0 ≤ 2 - (2 * r + ρ * dt) := by linarith
    have hfac2 : 0 ≤ 2 + (2 * r + ρ * dt) := by linarith
    have hnum : 0 ≤ ((2 - (2 * r + ρ * dt)) * (2 + (2 * r + ρ * dt)) +
        (r * (lam₁ + 2)) ^ 2) / 2 := by
      nlinarith [mul_nonneg hfac1 hfac2, sq_nonneg (r * (lam₁ + 2))]
    exact div_nonneg hnum hden.le

/-- Crank–Nicolson satisfies `IsBalancedEigSpectrum k` for linear reaction-diffusion for every
grid size `k` whenever `0 ≤ r`, `0 ≤ ρ * dt`, and `r ≤ 1 - (1 / 2) * (ρ * dt)`. -/
theorem crankNicolson_reactionDiffusion_isBalancedEigSpectrum (k : ℕ) {r ρ dt : ℝ} (hr0 : 0 ≤ r)
    (hρdt : 0 ≤ ρ * dt) (hr1 : r ≤ 1 - (1 / 2) * (ρ * dt)) :
    IsBalancedEigSpectrum k
      (fun j ↦ crankNicolsonEval (r * laplacianToeplitzEig k j - ρ * dt)) := by
  rw [isBalancedEigSpectrum_iff]
  intro j _
  exact (crankNicolson_reactionDiffusion_balanced_iff hr0 hρdt).mpr hr1 _
    (laplacianToeplitzEig_mem_Icc k j) _ (laplacianToeplitzEig_mem_Icc k (Fin.rev j))
    (laplacianToeplitzEig_add_rev k j)

/-- For every odd grid size `k = 2 * m + 1` with `0 ≤ r` and `0 ≤ ρ * dt`, Crank–Nicolson for
linear reaction-diffusion satisfies `IsBalancedEigSpectrum (2 * m + 1)` if and only if
`r ≤ 1 - (1 / 2) * (ρ * dt)`. -/
theorem crankNicolson_reactionDiffusion_balanced_odd_iff (m : ℕ) {r ρ dt : ℝ} (hr : 0 ≤ r)
    (hρdt : 0 ≤ ρ * dt) :
    IsBalancedEigSpectrum (2 * m + 1)
        (fun j ↦ crankNicolsonEval (r * laplacianToeplitzEig (2 * m + 1) j - ρ * dt)) ↔
      r ≤ 1 - (1 / 2) * (ρ * dt) := by
  constructor
  · intro hbal
    let jmid : Fin (2 * m + 1) := ⟨m, by omega⟩
    have hrev : Fin.rev jmid = jmid := by
      ext
      rw [Fin.val_rev]
      dsimp [jmid]
      omega
    have hmid_val : laplacianToeplitzEig (2 * m + 1) jmid = -2 :=
      laplacianToeplitzEig_mid_of_odd m
    have hj : 0 ≤ crankNicolsonEval (r * laplacianToeplitzEig (2 * m + 1) jmid - ρ * dt) +
        crankNicolsonEval (r * laplacianToeplitzEig (2 * m + 1) (Fin.rev jmid) - ρ * dt) :=
      hbal jmid (by rw [hrev])
    rw [hrev, hmid_val, crankNicolsonEval_def] at hj
    have hden : 0 < 1 - (r * (-2) - ρ * dt) / 2 := by linarith
    have hnum : 0 ≤ 1 + (r * (-2) - ρ * dt) / 2 := by
      have hmul := mul_nonneg (by linarith :
        0 ≤ (1 + (r * (-2) - ρ * dt) / 2) / (1 - (r * (-2) - ρ * dt) / 2)) hden.le
      rwa [div_mul_cancel₀ _ hden.ne'] at hmul
    linarith
  · exact crankNicolson_reactionDiffusion_isBalancedEigSpectrum (2 * m + 1) hr hρdt

end ReactionDiffusionTable1

/-! ### 4. Concrete Section 4.2 Demonstration Witnesses (`k = 3`, Forward Euler) -/

section DemonstrationWitness

private lemma dstCoeff_three_zero_add_smul_two (c : ℝ) (j : Fin 3) :
    dstCoeff 3 (Matrix.discreteSineMode 3 0 + c • Matrix.discreteSineMode 3 2) j =
      if j = 0 then 2 else if j = 2 then 2 * c else 0 := by
  rw [dstCoeff_add, dstCoeff_smul, dstCoeff_discreteSineMode, dstCoeff_discreteSineMode]
  fin_cases j
  · norm_num
  · norm_num
  · norm_num
    ring

private lemma isUnit_aeval_one_shifted (k : ℕ) (r : ℝ) :
    IsUnit (Polynomial.aeval (r • laplacianToeplitz k) (1 : Polynomial ℝ)) := by
  rw [map_one]
  exact isUnit_one

private lemma isBalancedEigSpectrum_three_forwardEuler {r : ℝ} (hr : r ≤ 1 / 2) :
    IsBalancedEigSpectrum 3 (fun j ↦ (taylorPoly 1).eval (r * laplacianToeplitzEig 3 j)) :=
  (forwardEuler_balanced_iff r).mpr hr

private lemma antitone_forwardEuler_eig (k : ℕ) {r : ℝ} (hr : 0 < r) :
    Antitone (fun j : Fin k ↦ (taylorPoly 1).eval (r * laplacianToeplitzEig k j)) :=
  (strictAnti_odd_taylorRK_eig k 0 hr).antitone

/-- **Concrete `k = 3` Forward Euler demonstration witness (`r = 1 / 2` and `r = 1 / 4`)**:
1. At `r = 1 / 2`, Forward Euler satisfies `IsBalancedEigSpectrum`.
2. Pure high-mode `uHigh = discreteSineMode 3 2` and noisy `uNoisy = discreteSineMode 3 0 +
   2 • discreteSineMode 3 2` violate `IsBalancedAmplitude`, oscillate on mode `2`, and are NOT
   `IsModalOscillationFree`.
3. Smooth `uSmooth = discreteSineMode 3 0` satisfies `IsBalancedEigenvalueCond` and IS
   `IsModalOscillationFree`.
4. Slightly perturbed `uMixed = discreteSineMode 3 0 + (1 / 2) • discreteSineMode 3 2` satisfies
   `IsBalancedEigenvalueCond`, so mode `0` acts as an envelope bounding mode `2` pointwise at
   every step `n` and node `m`.
5. At `r = 1 / 4`, Forward Euler satisfies `IsModalOscillationFree` for every initial condition
   `u₀ : Fin 3 → ℝ`. -/
theorem forwardEuler_three_half_demonstration_witness :
    let Mhalf := rationalStepMatrix (taylorPoly 1) 1 ((1 / 2 : ℝ) • laplacianToeplitz 3)
    let Mquarter := rationalStepMatrix (taylorPoly 1) 1 ((1 / 4 : ℝ) • laplacianToeplitz 3)
    let eigHalf : Fin 3 → ℝ := fun j ↦ (taylorPoly 1).eval ((1 / 2 : ℝ) * laplacianToeplitzEig 3 j)
    let uHigh : Fin 3 → ℝ := Matrix.discreteSineMode 3 2
    let uNoisy : Fin 3 → ℝ := Matrix.discreteSineMode 3 0 + (2 : ℝ) • Matrix.discreteSineMode 3 2
    let uSmooth : Fin 3 → ℝ := Matrix.discreteSineMode 3 0
    let uMixed : Fin 3 → ℝ :=
      Matrix.discreteSineMode 3 0 + (1 / 2 : ℝ) • Matrix.discreteSineMode 3 2
    IsBalancedEigSpectrum 3 eigHalf ∧
      ¬ IsBalancedAmplitude 3 (dstCoeff 3 (uHigh - 0)) ∧
      ¬ IsModalOscillationFree 3 (affineStepSeq Mhalf 0 uHigh) 0 ∧
      ¬ IsBalancedAmplitude 3 (dstCoeff 3 (uNoisy - 0)) ∧
      (∀ n : ℕ,
        dstCoeff 3 (affineStepSeq Mhalf 0 uNoisy (n + 1) - 0) 2 *
          dstCoeff 3 (affineStepSeq Mhalf 0 uNoisy n - 0) 2 < 0) ∧
      ¬ IsModalOscillationFree 3 (affineStepSeq Mhalf 0 uNoisy) 0 ∧
      IsBalancedEigenvalueCond 3 eigHalf (dstCoeff 3 (uSmooth - 0)) ∧
      IsModalOscillationFree 3 (affineStepSeq Mhalf 0 uSmooth) 0 ∧
      IsBalancedEigenvalueCond 3 eigHalf (dstCoeff 3 (uMixed - 0)) ∧
      (∀ (n : ℕ) (m : Fin 3),
        |dstCoeff 3 (uMixed - 0) 2 * eigHalf 2 ^ n * sineEigMatrix 3 m 2| ≤
          |dstCoeff 3 (uMixed - 0) 0 * eigHalf 0 ^ n * sineEigMatrix 3 m 0|) ∧
      (∀ u₀ : Fin 3 → ℝ, IsModalOscillationFree 3 (affineStepSeq Mquarter 0 u₀) 0) := by
  intro Mhalf Mquarter eigHalf uHigh uNoisy uSmooth uMixed
  have hbal : IsBalancedEigSpectrum 3 eigHalf :=
    isBalancedEigSpectrum_three_forwardEuler (r := 1 / 2) (by norm_num)
  have hanti : Antitone eigHalf := antitone_forwardEuler_eig 3 (by norm_num : (0 : ℝ) < 1 / 2)
  have hmid : laplacianToeplitzEig 3 1 = -2 := by
    simpa using laplacianToeplitzEig_mid_of_odd 1
  have hlam2 : laplacianToeplitzEig 3 2 < -2 := by
    rw [← hmid]
    exact strictAnti_laplacianToeplitzEig 3 (by decide : (1 : Fin 3) < 2)
  have heig2_neg : eigHalf 2 < 0 := by
    dsimp [eigHalf]
    rw [taylorPoly_one_eval]
    linarith
  have hqHalf := isUnit_aeval_one_shifted 3 (1 / 2)
  have hqQuarter := isUnit_aeval_one_shifted 3 (1 / 4)
  have huBarHalf : Mhalf *ᵥ 0 + 0 = 0 := by simp only [Matrix.mulVec_zero, add_zero]
  have huBarQuarter : Mquarter *ᵥ 0 + 0 = 0 := by simp only [Matrix.mulVec_zero, add_zero]
  have haHigh2 : dstCoeff 3 (uHigh - 0) 2 = 2 := by
    dsimp only [uHigh]
    rw [sub_zero, dstCoeff_discreteSineMode]
    norm_num
  have haHigh0 : dstCoeff 3 (uHigh - 0) 0 = 0 := by
    dsimp only [uHigh]
    rw [sub_zero, dstCoeff_discreteSineMode]
    norm_num
  have hnotAmpHigh : ¬ IsBalancedAmplitude 3 (dstCoeff 3 (uHigh - 0)) := by
    intro hamp
    have h02 := hamp 0 (by decide : (0 : Fin 3) ≤ Fin.rev 0)
    have hrev0 : Fin.rev (0 : Fin 3) = 2 := by decide
    rw [hrev0, haHigh2, haHigh0] at h02
    norm_num at h02
  have hnotFreeHigh : ¬ IsModalOscillationFree 3 (affineStepSeq Mhalf 0 uHigh) 0 := by
    intro hfree
    have hcond := (fundamental_theorem_numerical_oscillations hqHalf huBarHalf).mp hfree 2
    rw [Polynomial.eval_one, inv_one, mul_one, haHigh2] at hcond
    change 0 ≤ |(2 : ℝ)| * eigHalf 2 at hcond
    norm_num at hcond
    linarith
  have haNoisy0 : dstCoeff 3 (uNoisy - 0) 0 = 2 := by
    dsimp only [uNoisy]
    rw [sub_zero, dstCoeff_three_zero_add_smul_two]
    norm_num
  have haNoisy2 : dstCoeff 3 (uNoisy - 0) 2 = 4 := by
    dsimp only [uNoisy]
    rw [sub_zero, dstCoeff_three_zero_add_smul_two]
    norm_num
  have hnotAmpNoisy : ¬ IsBalancedAmplitude 3 (dstCoeff 3 (uNoisy - 0)) := by
    intro hamp
    have h02 := hamp 0 (by decide : (0 : Fin 3) ≤ Fin.rev 0)
    have hrev0 : Fin.rev (0 : Fin 3) = 2 := by decide
    rw [hrev0, haNoisy2, haNoisy0] at h02
    norm_num at h02
  have haltNoisy : ∀ n : ℕ,
      dstCoeff 3 (affineStepSeq Mhalf 0 uNoisy (n + 1) - 0) 2 *
        dstCoeff 3 (affineStepSeq Mhalf 0 uNoisy n - 0) 2 < 0 := by
    intro n
    have hneg : |dstCoeff 3 (uNoisy - 0) 2| *
        ((taylorPoly 1).eval ((1 / 2 : ℝ) * laplacianToeplitzEig 3 2) *
          ((1 : Polynomial ℝ).eval ((1 / 2 : ℝ) * laplacianToeplitzEig 3 2))⁻¹) < 0 := by
      rw [Polynomial.eval_one, inv_one, mul_one, haNoisy2]
      change |(4 : ℝ)| * eigHalf 2 < 0
      norm_num
      linarith
    exact modal_oscillation_alternates_of_neg hqHalf huBarHalf hneg n
  have hnotFreeNoisy : ¬ IsModalOscillationFree 3 (affineStepSeq Mhalf 0 uNoisy) 0 := by
    intro hfree
    have hcond := (fundamental_theorem_numerical_oscillations hqHalf huBarHalf).mp hfree 2
    rw [Polynomial.eval_one, inv_one, mul_one, haNoisy2] at hcond
    change 0 ≤ |(4 : ℝ)| * eigHalf 2 at hcond
    norm_num at hcond
    linarith
  have hcondSmooth : IsBalancedEigenvalueCond 3 eigHalf (dstCoeff 3 (uSmooth - 0)) := by
    refine ⟨hbal, fun j hj ↦ ?_⟩
    dsimp only [uSmooth]
    rw [sub_zero]
    fin_cases j
    · rw [dstCoeff_discreteSineMode, dstCoeff_discreteSineMode]
      norm_num
    · rw [dstCoeff_discreteSineMode, dstCoeff_discreteSineMode]
      norm_num
    · exact absurd hj (by decide)
  have hfreeSmooth : IsModalOscillationFree 3 (affineStepSeq Mhalf 0 uSmooth) 0 := by
    refine (fundamental_theorem_numerical_oscillations hqHalf huBarHalf).mpr fun j ↦ ?_
    rw [Polynomial.eval_one, inv_one, mul_one]
    fin_cases j
    · have h0nonneg :=
        (eig_abs_rev_le_of_balanced hanti hbal (by decide : (0 : Fin 3) ≤ Fin.rev 0)).1
      exact mul_nonneg (abs_nonneg _) h0nonneg
    · dsimp only [uSmooth]
      rw [sub_zero, dstCoeff_discreteSineMode]
      norm_num
    · dsimp only [uSmooth]
      rw [sub_zero, dstCoeff_discreteSineMode]
      norm_num
  have hcondMixed : IsBalancedEigenvalueCond 3 eigHalf (dstCoeff 3 (uMixed - 0)) := by
    refine ⟨hbal, fun j hj ↦ ?_⟩
    dsimp only [uMixed]
    rw [sub_zero]
    fin_cases j
    · rw [dstCoeff_three_zero_add_smul_two, dstCoeff_three_zero_add_smul_two]
      norm_num
    · rw [dstCoeff_three_zero_add_smul_two, dstCoeff_three_zero_add_smul_two]
      norm_num
    · exact absurd hj (by decide)
  have hdomMixed : ∀ (n : ℕ) (m : Fin 3),
      |dstCoeff 3 (uMixed - 0) 2 * eigHalf 2 ^ n * sineEigMatrix 3 m 2| ≤
        |dstCoeff 3 (uMixed - 0) 0 * eigHalf 0 ^ n * sineEigMatrix 3 m 0| := by
    intro n m
    have hrev0 : Fin.rev (0 : Fin 3) = 2 := by decide
    simpa only [hrev0] using
      balanced_term_abs_le hcondMixed hanti (by decide : (0 : Fin 3) ≤ Fin.rev 0) n m
  have hfreeQuarter : ∀ u₀ : Fin 3 → ℝ,
      IsModalOscillationFree 3 (affineStepSeq Mquarter 0 u₀) 0 := by
    intro u₀
    refine (fundamental_theorem_numerical_oscillations hqQuarter huBarQuarter).mpr fun j ↦ ?_
    rw [Polynomial.eval_one, inv_one, mul_one]
    have hnn := (forwardEuler_nonneg_iff (1 / 4)).mpr le_rfl (laplacianToeplitzEig 3 j)
      (laplacianToeplitzEig_mem_Icc 3 j)
    exact mul_nonneg (abs_nonneg _) hnn
  exact ⟨hbal, hnotAmpHigh, hnotFreeHigh, hnotAmpNoisy, haltNoisy, hnotFreeNoisy,
    hcondSmooth, hfreeSmooth, hcondMixed, hdomMixed, hfreeQuarter⟩

private lemma laplacianToeplitzEig_three_two_eq :
    laplacianToeplitzEig 3 2 = -2 - Real.sqrt 2 := by
  rw [laplacianToeplitzEig_eq]
  have hang : (((2 : Fin 3).1 + 1 : ℝ) * Real.pi) / (2 * ((3 : ℕ) + 1)) =
      3 * Real.pi / 8 := by
    norm_num
  rw [hang]
  have hcos_three : Real.cos (3 * Real.pi / 4) = -Real.sqrt 2 / 2 := by
    have hsub : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    rw [hsub, Real.cos_pi_sub, Real.cos_pi_div_four]
    ring
  have hsin_sq : Real.sin (3 * Real.pi / 8) ^ 2 = (1 - Real.cos (3 * Real.pi / 4)) / 2 := by
    have h2 : 3 * Real.pi / 4 = 2 * (3 * Real.pi / 8) := by ring
    rw [h2, Real.cos_two_mul, Real.cos_sq']
    ring
  rw [hsin_sq, hcos_three]
  ring

/-- **Strict decay dominance witness (`k = 3`, Forward Euler at `r = 3 / 8 < 1 / 2`)**:
for `uMixed = discreteSineMode 3 0 + (1 / 2) • discreteSineMode 3 2`, the high-frequency mode
`j = 2` has a strictly negative eigenvalue (`eig 2 < 0`, so it oscillates in time), yet
`IsBalancedEigenvalueCond` holds with strict spectral gap `|eig 2| < eig 0`, giving both
pointwise envelope dominance and exponential relative decay to `0`. -/
theorem forwardEuler_three_decay_dominance_witness :
    let eig : Fin 3 → ℝ := fun j ↦ (taylorPoly 1).eval ((3 / 8 : ℝ) * laplacianToeplitzEig 3 j)
    let uMixed : Fin 3 → ℝ :=
      Matrix.discreteSineMode 3 0 + (1 / 2 : ℝ) • Matrix.discreteSineMode 3 2
    IsBalancedEigenvalueCond 3 eig (dstCoeff 3 (uMixed - 0)) ∧
      eig 2 < 0 ∧
      |eig 2| < eig 0 ∧
      (∀ (n : ℕ) (m : Fin 3),
        |dstCoeff 3 (uMixed - 0) 2 * eig 2 ^ n * sineEigMatrix 3 m 2| ≤
          |dstCoeff 3 (uMixed - 0) 0 * eig 0 ^ n * sineEigMatrix 3 m 0|) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ |dstCoeff 3 (uMixed - 0) 2 * eig 2 ^ n| /
          |dstCoeff 3 (uMixed - 0) 0 * eig 0 ^ n|)
        Filter.atTop (nhds 0) := by
  intro eig uMixed
  have hbal : IsBalancedEigSpectrum 3 eig :=
    isBalancedEigSpectrum_three_forwardEuler (r := 3 / 8) (by norm_num)
  have hanti : Antitone eig := antitone_forwardEuler_eig 3 (by norm_num : (0 : ℝ) < 3 / 8)
  have hcond : IsBalancedEigenvalueCond 3 eig (dstCoeff 3 (uMixed - 0)) := by
    refine ⟨hbal, fun j hj ↦ ?_⟩
    dsimp only [uMixed]
    rw [sub_zero]
    fin_cases j
    · rw [dstCoeff_three_zero_add_smul_two, dstCoeff_three_zero_add_smul_two]
      norm_num
    · rw [dstCoeff_three_zero_add_smul_two, dstCoeff_three_zero_add_smul_two]
      norm_num
    · exact absurd hj (by decide)
  have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
    have hsq : (1 : ℝ) ^ 2 < 2 := by norm_num
    exact Real.lt_sqrt_of_sq_lt hsq
  have heig2_neg : eig 2 < 0 := by
    dsimp only [eig]
    rw [taylorPoly_one_eval, laplacianToeplitzEig_three_two_eq]
    linarith
  have hsum : eig 0 + eig 2 = 1 / 2 := by
    dsimp only [eig]
    rw [taylorPoly_one_eval, taylorPoly_one_eval]
    have hrev0 : Fin.rev (0 : Fin 3) = 2 := by decide
    have hadd := laplacianToeplitzEig_add_rev 3 0
    rw [hrev0] at hadd
    have hmul : (3 / 8 : ℝ) * laplacianToeplitzEig 3 0 +
        (3 / 8 : ℝ) * laplacianToeplitzEig 3 2 = -(3 / 2) := by
      rw [← mul_add, hadd]
      ring
    linarith
  have hgap : |eig 2| < eig 0 := by
    rw [abs_of_neg heig2_neg]
    linarith
  have hdom : ∀ (n : ℕ) (m : Fin 3),
      |dstCoeff 3 (uMixed - 0) 2 * eig 2 ^ n * sineEigMatrix 3 m 2| ≤
        |dstCoeff 3 (uMixed - 0) 0 * eig 0 ^ n * sineEigMatrix 3 m 0| := by
    intro n m
    have hrev0 : Fin.rev (0 : Fin 3) = 2 := by decide
    simpa only [hrev0] using
      balanced_term_abs_le hcond hanti (by decide : (0 : Fin 3) ≤ Fin.rev 0) n m
  have ha0 : dstCoeff 3 (uMixed - 0) 0 ≠ 0 := by
    dsimp only [uMixed]
    rw [sub_zero, dstCoeff_three_zero_add_smul_two]
    norm_num
  have htend :
      Filter.Tendsto
        (fun n : ℕ ↦ |dstCoeff 3 (uMixed - 0) 2 * eig 2 ^ n| /
          |dstCoeff 3 (uMixed - 0) 0 * eig 0 ^ n|)
        Filter.atTop (nhds 0) := by
    have hrev0 : Fin.rev (0 : Fin 3) = 2 := by decide
    simpa only [hrev0] using
      balanced_relative_amplitude_tendsto_zero (eig := eig) (a := dstCoeff 3 (uMixed - 0))
        (j := 0) (by simpa only [hrev0] using hgap) ha0
  exact ⟨hcond, heig2_neg, hgap, hdom, htend⟩

end DemonstrationWitness

end Papers.arxiv_2012_14640
