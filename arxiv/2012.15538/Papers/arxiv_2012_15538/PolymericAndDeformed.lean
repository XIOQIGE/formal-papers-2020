module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoqiang Zhang, Liming Ling, Zhenya Yan,
   Vladimir V. Konotop, "Parity-time-symmetric vector rational rogue wave solutions in any
   n-component nonlinear Schr\"odinger models", arXiv:2012.15538 (v1),
   https://arxiv.org/abs/2012.15538, DOI: https://doi.org/10.1063/5.0048922. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2012_15538.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Polymeric $\mathcal{PT}$-Symmetric Vector Rogue Waves and $\delta$-Deformed $3$-NLS

Formalizes the origin peak-amplitude analysis for polymeric $\mathcal{PT}$-symmetric vector
rational rogue waves (Case A collective amplification with logarithmic bounds and large-$n$
growth; Case B middle-component amplification for odd and even $n$) and the $\mathcal{P}$- and
$\mathcal{PT}$-symmetry properties of the non-integrable $\delta$-deformed $3$-NLS model.

## Main declarations

- `Papers.arxiv_2012_15538.matrixA_zero_zero`: origin evaluation $\mathbf{A}(0,0) = \mathbb{I}$.
- `Papers.arxiv_2012_15538.polymericParam`,
  `Papers.arxiv_2012_15538.polymeric_origin_peak`: general polymeric origin peak amplitude.
- `Papers.arxiv_2012_15538.caseAParam`, `Papers.arxiv_2012_15538.collectiveAmpRatio`,
  `Papers.arxiv_2012_15538.caseA_component_peak_ratio`,
  `Papers.arxiv_2012_15538.caseA_collective_peak_ratio`,
  `Papers.arxiv_2012_15538.caseA_ra_lower_bound`,
  `Papers.arxiv_2012_15538.caseA_ra_upper_bound`,
  `Papers.arxiv_2012_15538.caseA_ra_one_eq_three`,
  `Papers.arxiv_2012_15538.caseA_ra_le_three_of_le_eleven`,
  `Papers.arxiv_2012_15538.caseA_ra_tendsto_atTop`: Case A peak ratio, bounds, and asymptotics.
- `Papers.arxiv_2012_15538.caseBOddParam`, `Papers.arxiv_2012_15538.caseB_odd_middle_peak`,
  `Papers.arxiv_2012_15538.caseB_odd_other_eq_bg`, `Papers.arxiv_2012_15538.caseBEvenParam`,
  `Papers.arxiv_2012_15538.caseB_even_middle_peak`,
  `Papers.arxiv_2012_15538.caseB_even_other_eq_bg`: Case B odd and even middle-component peaks.
- `Papers.arxiv_2012_15538.isDeformedThreeNLSSolution`,
  `Papers.arxiv_2012_15538.isDeformedThreeNLSSolution_zero_iff`,
  `Papers.arxiv_2012_15538.isDeformedThreeNLSSolution_parity`,
  `Papers.arxiv_2012_15538.isDeformedThreeNLSSolution_pt`,
  `Papers.arxiv_2012_15538.ptSymmetric_three_component_abs_eq`,
  `Papers.arxiv_2012_15538.isDeformedThreeNLSSolution_exists`: $\delta$-deformed $3$-NLS.

## Source correspondence

- Source: `v48.tex` (`arXiv:2012.15538v1`).
- Origin polymeric peak (`v48.tex`, lines 234-235): `matrixA_zero_zero`, `polymericParam`,
  `polymeric_origin_peak`.
- Case A polymeric RW (`v48.tex`, lines 247-256, Eq.): `caseAParam`,
  `collectiveAmpRatio`, `caseA_component_peak_ratio`, `caseA_collective_peak_ratio`,
  `sum_ampParam_le`, `caseA_ra_lower_bound`, `sum_ampParam_ge`, `caseA_ra_upper_bound`,
  `caseA_ra_one_eq_three`, `caseA_ra_le_three_of_le_eleven`, `caseA_ra_tendsto_atTop`.
- Case B polymeric RW (`v48.tex`, lines 259-262): `caseBOddParam`, `caseB_odd_middle_peak`,
  `caseB_odd_other_eq_bg`, `caseBEvenParam`, `caseB_even_middle_peak`,
  `caseB_even_middle_peak_succ`, `caseB_even_other_eq_bg`.
- Non-integrable $\delta$-deformed $3$-NLS (`v48.tex`, lines 275-280, Eq.):
  `isDeformedThreeNLSSolution`, `isDeformedThreeNLSSolution_zero_iff`,
  `isDeformedThreeNLSSolution_parity`, `isDeformedThreeNLSSolution_pt`,
  `ptSymmetric_three_component_abs_eq`, `isDeformedThreeNLSSolution_exists`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2012_15538/PolymericExtrema.lean` for
the Case B even origin-maximum discrepancy (`v48.tex:243,261-262`).
-/

namespace Papers.arxiv_2012_15538

open Complex Matrix Finset

noncomputable section

/-! ### Private Trigonometric, Symmetry, and Analytic Helpers -/

private lemma thetaParam_pos (n : ℕ) (j : Fin n) : 0 < thetaParam n j := by
  rw [thetaParam_def]; positivity

private lemma thetaParam_lt_pi (n : ℕ) (j : Fin n) : thetaParam n j < Real.pi := by
  rw [thetaParam_def, div_lt_iff₀ (by positivity)]
  have hj : ((j.val : ℝ) + 1) < (n : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ j.isLt
  nlinarith [Real.pi_pos]

private lemma thetaParam_rev (n : ℕ) (j : Fin n) :
    thetaParam n j.rev = Real.pi - thetaParam n j := by
  simp only [thetaParam_def, Fin.val_rev]
  have hj1 : j.val + 1 ≤ n := j.isLt
  have hcast : ((n - (j.val + 1) : ℕ) : ℝ) = (n : ℝ) - ((j.val : ℝ) + 1) := by
    rw [Nat.cast_sub hj1, Nat.cast_add, Nat.cast_one]
  rw [hcast]
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp; ring

private lemma sin_thetaParam_pos (n : ℕ) (j : Fin n) : 0 < Real.sin (thetaParam n j) :=
  Real.sin_pos_of_pos_of_lt_pi (thetaParam_pos n j) (thetaParam_lt_pi n j)

private lemma ampParam_pos (n : ℕ) (j : Fin n) : 0 < ampParam n j := by
  rw [ampParam_def]; exact one_div_pos.mpr (sin_thetaParam_pos n j)

private lemma ampParam_ne_zero (n : ℕ) (j : Fin n) : (ampParam n j : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (ampParam_pos n j).ne'

private lemma ampParam_rev (n : ℕ) (j : Fin n) : ampParam n j.rev = ampParam n j := by
  simp only [ampParam_def, thetaParam_rev, Real.sin_pi_sub]

private lemma sum_ampParam_pos {n : ℕ} (hn : 1 ≤ n) : 0 < ∑ j : Fin n, ampParam n j := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Finset.sum_pos (fun j _ ↦ ampParam_pos n j) Finset.univ_nonempty

private lemma sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have hcos : ∀ t ∈ Set.Ici (0 : ℝ), Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
    let g (t : ℝ) : ℝ := (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t
    have hdg : ∀ t : ℝ, HasDerivAt g (Real.sin t - (t - t ^ 3 / 6)) t := fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24) (-t + t ^ 3 / 6) t :=
        (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).congr_deriv (by norm_num; ring)
      exact (h1.sub (Real.hasDerivAt_cos t)).congr_deriv (by ring)
    have hmono : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ ↦ (hdg t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hdg t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
          rw [interior_Ici, Set.mem_Ioi] at ht; rw [(hdg t).deriv]
          linarith [Real.sin_gt_sub_cube ht]
    intro t ht
    have h0 : g 0 ≤ g t := hmono (by simp) ht ht
    simp only [g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
      add_zero, Real.cos_zero, sub_self] at h0
    linarith
  let f (t : ℝ) : ℝ := (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t
  have hdf : ∀ t : ℝ, HasDerivAt f ((1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s - s ^ 3 / 6 + s ^ 5 / 120)
        (1 - t ^ 2 / 2 + t ^ 4 / 24) t :=
      (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).congr_deriv (by norm_num; ring)
    exact h1.sub (Real.hasDerivAt_sin t)
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hdf t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hdf t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [interior_Ici, Set.mem_Ioi] at ht; rw [(hdf t).deriv]
        linarith [hcos t ht.le]
  have h0 : f 0 ≤ f x := hmono (by simp) hx hx
  simp only [f, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    add_zero, Real.sin_zero, sub_self] at h0
  linarith

private lemma taylor5_mono_on_Icc :
    MonotoneOn (fun t : ℝ ↦ t - t ^ 3 / 6 + t ^ 5 / 120) (Set.Icc 0 (1571 / 1000)) := by
  let p (t : ℝ) : ℝ := t - t ^ 3 / 6 + t ^ 5 / 120
  have hdp : ∀ t : ℝ, HasDerivAt p (1 - t ^ 2 / 2 + t ^ 4 / 24) t := fun t ↦
    (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
      ((hasDerivAt_pow 5 t).div_const 120)).congr_deriv (by norm_num; ring)
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1571 / 1000))
    (fun t _ ↦ (hdp t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hdp t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
  rw [interior_Icc, Set.mem_Ioo] at ht; rw [(hdp t).deriv]
  have ht2 : t ^ 2 ≤ (1571 / 1000 : ℝ) ^ 2 := by nlinarith
  have hsq : 0 ≤ (6 - t ^ 2) ^ 2 := sq_nonneg _
  nlinarith

private lemma sum_erase_rev {α : Type*} [AddCommMonoid α] {n : ℕ} (j : Fin n) (f : Fin n → α) :
    ∑ m ∈ Finset.univ.erase j, f m.rev = ∑ m ∈ Finset.univ.erase j.rev, f m := by
  refine Finset.sum_bij (fun m _ ↦ m.rev) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hm ⊢
    exact fun h ↦ hm (Fin.rev_inj.mp h)
  · intro _ _ _ _ h; exact Fin.rev_inj.mp h
  · intro m hm
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hm
    refine ⟨m.rev, ?_, Fin.rev_rev m⟩
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact fun h ↦ hm (by rw [← Fin.rev_rev m, h])
  · intro _ _; rfl

public section

/-! ### 1. Origin Evaluation of `matrixA` and General Polymeric Origin Peak -/

/-- At $(x, t) = (0, 0)$, the polynomial propagator $\mathbf{A}(0,0)$ reduces to the identity
matrix $\mathbb{I}_{n+1}$. -/
@[simp]
theorem matrixA_zero_zero (n : ℕ) : matrixA n 0 0 = 1 := by
  rw [matrixA_def, Finset.sum_eq_single 0, Finset.sum_eq_single 0]
  · simp
  · intro m _ hm; simp [hm]
  · intro hm; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) hm
  · intro s _ hs; simp [hs]
  · intro hs; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) hs

/-- Polymeric parameter vector $\mathbf{c} = (1, \mathrm{i}\tilde{c}_1, \ldots,
\mathrm{i}\tilde{c}_n)^{\mathrm{T}}$ parameterized by real amplitudes $\tilde{c}_j \in \mathbb{R}$
(`v48.tex`, line 234). -/
def polymericParam (n : ℕ) (ctilde : Fin n → ℝ) : Fin (n + 1) → ℂ :=
  Fin.cases 1 fun j ↦ Complex.I * (ctilde j : ℂ)

lemma polymericParam_def (n : ℕ) (ctilde : Fin n → ℝ) :
    polymericParam n ctilde = Fin.cases 1 fun j ↦ Complex.I * (ctilde j : ℂ) := by
  unfold polymericParam; rfl

@[simp]
lemma polymericParam_zero (n : ℕ) (ctilde : Fin n → ℝ) :
    polymericParam n ctilde 0 = 1 := by
  simp [polymericParam]

@[simp]
lemma polymericParam_succ (n : ℕ) (ctilde : Fin n → ℝ) (j : Fin n) :
    polymericParam n ctilde j.succ = Complex.I * (ctilde j : ℂ) := by
  simp [polymericParam]

/-- At the origin $(x,t) = (0,0)$, the polymeric vector rational rogue wave evaluates to
$q_j(0,0) = a_j + \frac{2(n+1)\tilde{c}_j}{1 + |\tilde{\mathbf{c}}|^2}$ (`v48.tex`, lines
234–235). -/
theorem polymeric_origin_peak (n : ℕ) (ctilde : Fin n → ℝ) (j : Fin n) :
    vectorRationalRW n (polymericParam n ctilde) j 0 0 =
      ((ampParam n j + 2 * ((n : ℝ) + 1) * ctilde j /
        (1 + ∑ m : Fin n, (ctilde m) ^ 2) : ℝ) : ℂ) := by
  have hnorm : vecNormSq (polymericParam n ctilde) = 1 + ∑ m : Fin n, (ctilde m) ^ 2 := by
    rw [vecNormSq_def, Fin.sum_univ_succ]; simp [Complex.normSq_mul, sq]
  have hden : (1 + ∑ m : Fin n, (ctilde m) ^ 2 : ℝ) ≠ 0 := by
    have : 0 ≤ ∑ m : Fin n, (ctilde m) ^ 2 := Finset.sum_nonneg fun m _ ↦ sq_nonneg _
    linarith
  have hdenC : (1 + ∑ m : Fin n, (ctilde m : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hden
  have haC : (ampParam n j : ℂ) ≠ 0 := ampParam_ne_zero n j
  rw [vectorRationalRW_def]; dsimp only
  rw [matrixA_zero_zero, Matrix.one_mulVec, bgBackground_def, cwBackground_zero, hnorm,
    polymericParam_zero, polymericParam_succ]
  simp only [Complex.star_def, map_one, mul_one]
  push_cast
  field_simp [haC, hdenC]
  rw [Complex.I_sq]; ring

/-! ### 2. Case A Polymeric Rogue Wave and Amplification Estimates -/

/-- Case A polymeric parameter vector $\mathbf{c} = (\sqrt{n}, \mathrm{i}, \ldots,
\mathrm{i})^{\mathrm{T}}$ maximizing collective amplification at the origin (`v48.tex`,
line 247). -/
def caseAParam (n : ℕ) : Fin (n + 1) → ℂ :=
  Fin.cases (Real.sqrt n : ℂ) fun _ ↦ Complex.I

lemma caseAParam_def (n : ℕ) :
    caseAParam n = Fin.cases (Real.sqrt n : ℂ) fun _ ↦ Complex.I := by
  unfold caseAParam; rfl

@[simp]
lemma caseAParam_zero (n : ℕ) :
    caseAParam n 0 = (Real.sqrt n : ℂ) := by
  simp [caseAParam]

@[simp]
lemma caseAParam_succ (n : ℕ) (j : Fin n) :
    caseAParam n j.succ = Complex.I := by
  simp [caseAParam]

/-- Collective amplitude ratio $|\mathbf{q}(x,t)| / |\mathbf{a}| =
\left(\sum_{j=1}^n |q_j(x,t)|\right) / \left(\sum_{j=1}^n a_j\right)$ (`v48.tex`, line 247). -/
def collectiveAmpRatio (n : ℕ) (c : Fin (n + 1) → ℂ) (x t : ℝ) : ℝ :=
  (∑ j : Fin n, ‖vectorRationalRW n c j x t‖) / (∑ j : Fin n, ampParam n j)

lemma collectiveAmpRatio_def (n : ℕ) (c : Fin (n + 1) → ℂ) (x t : ℝ) :
    collectiveAmpRatio n c x t =
      (∑ j : Fin n, ‖vectorRationalRW n c j x t‖) / (∑ j : Fin n, ampParam n j) := by
  unfold collectiveAmpRatio; rfl

/-- Componentwise peak-to-background ratio $|q_j(0,0)| / a_j = 1 + (n+1)\sin\theta_j / \sqrt{n}$
for Case A (`v48.tex`, line 256). -/
theorem caseA_component_peak_ratio (n : ℕ) (j : Fin n) :
    ‖vectorRationalRW n (caseAParam n) j 0 0‖ / ampParam n j =
      1 + ((n : ℝ) + 1) * Real.sin (thetaParam n j) / Real.sqrt n := by
  have hn1 : 1 ≤ n := j.pos
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hnorm : vecNormSq (caseAParam n) = 2 * (n : ℝ) := by
    rw [vecNormSq_def, Fin.sum_univ_succ]; simp [Complex.normSq_ofReal, two_mul]
  have ha_pos : 0 < ampParam n j := ampParam_pos n j
  have haC : (ampParam n j : ℂ) ≠ 0 := ampParam_ne_zero n j
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hsin_pos := sin_thetaParam_pos n j
  have hval : vectorRationalRW n (caseAParam n) j 0 0 =
      ((ampParam n j * (1 + ((n : ℝ) + 1) * Real.sin (thetaParam n j) / Real.sqrt n) : ℝ) : ℂ) := by
    rw [vectorRationalRW_def]; dsimp only
    rw [matrixA_zero_zero, Matrix.one_mulVec, bgBackground_def, cwBackground_zero, hnorm,
      caseAParam_zero, caseAParam_succ]
    simp only [Complex.star_def, Complex.conj_ofReal]
    rw [show Real.sin (thetaParam n j) = (ampParam n j)⁻¹ by rw [ampParam_def, one_div, inv_inv]]
    push_cast
    field_simp [haC, hnC, Complex.ofReal_ne_zero.mpr hsqrt_pos.ne']
    rw [Complex.I_sq, show (n : ℂ) = (Real.sqrt n : ℂ) ^ 2 by exact_mod_cast hsqrt_sq.symm]
    ring
  rw [hval, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg ha_pos.le (by positivity)),
    mul_div_cancel_left₀ _ ha_pos.ne']

/-- Exact collective peak amplification ratio $Ra = |\mathbf{q}(0,0)| / |\mathbf{a}| =
1 + \sqrt{n}(n+1) / \sum_{j=1}^n a_j$ for Case A (`v48.tex`, Eq. (9)). -/
theorem caseA_collective_peak_ratio (n : ℕ) (hn : 1 ≤ n) :
    collectiveAmpRatio n (caseAParam n) 0 0 =
      1 + Real.sqrt n * ((n : ℝ) + 1) / (∑ j : Fin n, ampParam n j) := by
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hterm : ∀ j : Fin n,
      ‖vectorRationalRW n (caseAParam n) j 0 0‖ =
        ampParam n j + ((n : ℝ) + 1) / Real.sqrt n := fun j ↦ by
    have hr := caseA_component_peak_ratio n j
    have ha_sin : ampParam n j * Real.sin (thetaParam n j) = 1 := by
      rw [ampParam_def, one_div_mul_cancel (sin_thetaParam_pos n j).ne']
    rw [div_eq_iff (ampParam_pos n j).ne'] at hr
    calc ‖vectorRationalRW n (caseAParam n) j 0 0‖
        = (1 + ((n : ℝ) + 1) * Real.sin (thetaParam n j) / Real.sqrt n) * ampParam n j := hr
      _ = ampParam n j + ((n : ℝ) + 1) * (ampParam n j * Real.sin (thetaParam n j)) /
            Real.sqrt n := by ring
      _ = ampParam n j + ((n : ℝ) + 1) / Real.sqrt n := by rw [ha_sin, mul_one]
  rw [collectiveAmpRatio_def]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnum : (n : ℝ) * (((n : ℝ) + 1) / Real.sqrt n) = Real.sqrt n * ((n : ℝ) + 1) := by
    calc (n : ℝ) * (((n : ℝ) + 1) / Real.sqrt n)
        = Real.sqrt n * Real.sqrt n * (((n : ℝ) + 1) / Real.sqrt n) := by
            rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]
      _ = Real.sqrt n * (((n : ℝ) + 1) / Real.sqrt n * Real.sqrt n) := by ring
      _ = Real.sqrt n * ((n : ℝ) + 1) := by rw [div_mul_cancel₀ _ hsqrt_pos.ne']
  rw [hnum, add_div, div_self (sum_ampParam_pos hn).ne']

/-- Upper bound $\sum_{j=1}^n a_j \le (n+1)(\ln(n+1) + 1)$ via Jordan's inequality and the
harmonic sum bound (`v48.tex`, Eq. (10)). -/
theorem sum_ampParam_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ j : Fin n, ampParam n j ≤ ((n : ℝ) + 1) * (Real.log ((n : ℝ) + 1) + 1) := by
  let S1 : Finset (Fin n) := Finset.univ.filter fun j ↦ 2 * (j.val + 1) ≤ n + 1
  let S2 : Finset (Fin n) := Finset.univ.filter fun j ↦ ¬ 2 * (j.val + 1) ≤ n + 1
  have hsplit : ∑ j : Fin n, ampParam n j =
      (∑ j ∈ S1, ampParam n j) + ∑ j ∈ S2, ampParam n j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin n ↦ 2 * (j.val + 1) ≤ n + 1)]
  have hS2 : ∑ j ∈ S2, ampParam n j ≤ ∑ j ∈ S1, ampParam n j := by
    have himg : S2.image Fin.rev ⊆ S1 := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
      have hjlt : j.val < n := j.isLt
      have hrev_val : j.rev.val = n - (j.val + 1) := Fin.val_rev j
      dsimp only [S1, S2] at hj ⊢
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      omega
    calc ∑ j ∈ S2, ampParam n j
        = ∑ j ∈ S2, ampParam n j.rev :=
          Finset.sum_congr rfl fun j _ ↦ (ampParam_rev n j).symm
      _ = ∑ k ∈ S2.image Fin.rev, ampParam n k :=
          (Finset.sum_image (fun j1 _ j2 _ h ↦ Fin.rev_inj.mp h)).symm
      _ ≤ ∑ k ∈ S1, ampParam n k :=
          Finset.sum_le_sum_of_subset_of_nonneg himg fun k _ _ ↦ (ampParam_pos n k).le
  have hterm : ∀ j ∈ S1, 2 * ampParam n j ≤ ((n : ℝ) + 1) * (1 / ((j.val : ℝ) + 1)) := by
    intro j hj
    dsimp only [S1] at hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hle_half : thetaParam n j ≤ Real.pi / 2 := by
      rw [thetaParam_def, div_le_div_iff₀ (by positivity) (by positivity)]
      have hcast : 2 * ((j.val : ℝ) + 1) ≤ (n : ℝ) + 1 := by exact_mod_cast hj
      nlinarith [Real.pi_pos]
    have hjordan : 2 / Real.pi * thetaParam n j ≤ Real.sin (thetaParam n j) :=
      Real.mul_le_sin (thetaParam_pos n j).le hle_half
    have hpos_lhs : 0 < 2 / Real.pi * thetaParam n j :=
      mul_pos (div_pos (by positivity) Real.pi_pos) (thetaParam_pos n j)
    rw [ampParam_def]
    have hinv : 1 / Real.sin (thetaParam n j) ≤ 1 / (2 / Real.pi * thetaParam n j) :=
      one_div_le_one_div_of_le hpos_lhs hjordan
    have hsimpl : 2 * (1 / (2 / Real.pi * thetaParam n j)) =
        ((n : ℝ) + 1) * (1 / ((j.val : ℝ) + 1)) := by
      rw [thetaParam_def]; field_simp [Real.pi_pos.ne']
    linarith
  have hsum_S1 : ∑ j ∈ S1, (1 / ((j.val : ℝ) + 1)) ≤ Real.log ((n : ℝ) + 1) + 1 := by
    have hsub : ∑ j ∈ S1, (1 / ((j.val : ℝ) + 1)) ≤
        ∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1)) := by
      have himg : Finset.image (fun j : Fin n ↦ j.val) S1 ⊆ Finset.range n := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨j, _, rfl⟩
        exact Finset.mem_range.mpr j.isLt
      calc ∑ j ∈ S1, (1 / ((j.val : ℝ) + 1))
          = ∑ k ∈ Finset.image (fun j : Fin n ↦ j.val) S1, (1 / ((k : ℝ) + 1)) := by
              rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext h)]
        _ ≤ ∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1)) :=
              Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by positivity
    have hharm : ∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1)) = (harmonic n : ℝ) := by
      rw [harmonic, Rat.cast_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; simp [one_div]
    have hlog := harmonic_le_one_add_log n
    have hlog_mono : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith
  calc ∑ j : Fin n, ampParam n j
      ≤ ∑ j ∈ S1, 2 * ampParam n j := by rw [← Finset.mul_sum]; linarith
    _ ≤ ∑ j ∈ S1, ((n : ℝ) + 1) * (1 / ((j.val : ℝ) + 1)) := Finset.sum_le_sum hterm
    _ = ((n : ℝ) + 1) * ∑ j ∈ S1, (1 / ((j.val : ℝ) + 1)) := by rw [← Finset.mul_sum]
    _ ≤ ((n : ℝ) + 1) * (Real.log ((n : ℝ) + 1) + 1) :=
        mul_le_mul_of_nonneg_left hsum_S1 (by positivity)

/-- Lower bound $1 + \frac{\sqrt{n}}{\ln(n+1) + 1} \le Ra$ for Case A (`v48.tex`, Eq. (10) LHS). -/
theorem caseA_ra_lower_bound (n : ℕ) (hn : 1 ≤ n) :
    1 + Real.sqrt n / (Real.log ((n : ℝ) + 1) + 1) ≤
      collectiveAmpRatio n (caseAParam n) 0 0 := by
  rw [caseA_collective_peak_ratio n hn]
  have hlog_pos : 0 < Real.log ((n : ℝ) + 1) + 1 := by
    have : 0 ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_nonneg (by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn])
    linarith
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hdiv : Real.sqrt n * ((n : ℝ) + 1) / (((n : ℝ) + 1) * (Real.log ((n : ℝ) + 1) + 1)) ≤
      Real.sqrt n * ((n : ℝ) + 1) / (∑ j : Fin n, ampParam n j) :=
    div_le_div_of_nonneg_left (by positivity) (sum_ampParam_pos hn) (sum_ampParam_le n hn)
  have hcancel : Real.sqrt n * ((n : ℝ) + 1) / (((n : ℝ) + 1) * (Real.log ((n : ℝ) + 1) + 1)) =
      Real.sqrt n / (Real.log ((n : ℝ) + 1) + 1) := by
    field_simp [hn1.ne', hlog_pos.ne']
  linarith

/-- Lower bound $\sum_{j=1}^n a_j \ge \frac{2(n+1)\ln(n/2)}{\pi}$ for $n \ge 3$ via
$\csc\theta_j \ge 1/\theta_j$ and $H_{\lfloor n/2\rfloor} \ge \ln(\lfloor n/2\rfloor + 1)$
(`v48.tex`, Eq. (10)). -/
theorem sum_ampParam_ge (n : ℕ) (hn : 3 ≤ n) :
    2 * ((n : ℝ) + 1) * Real.log ((n : ℝ) / 2) / Real.pi ≤ ∑ j : Fin n, ampParam n j := by
  let m : ℕ := n / 2
  let A : Finset (Fin n) := Finset.univ.filter fun j ↦ j.val < m
  let B : Finset (Fin n) := Finset.univ.filter fun j ↦ n - m ≤ j.val
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro j hjA hjB
    dsimp only [A, B, m] at hjA hjB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjA hjB
    omega
  have hsub_univ : A ∪ B ⊆ Finset.univ := Finset.subset_univ _
  have hsum_AB : (∑ j ∈ A, ampParam n j) + ∑ j ∈ B, ampParam n j ≤ ∑ j : Fin n, ampParam n j := by
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_univ fun j _ _ ↦ (ampParam_pos n j).le
  have hB_eq : ∑ j ∈ B, ampParam n j = ∑ j ∈ A, ampParam n j := by
    refine Finset.sum_bij (fun j _ ↦ j.rev) ?_ ?_ ?_ ?_
    · intro j hj
      dsimp only [A, B, m] at hj ⊢
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hj ⊢
      omega
    · intro _ _ _ _ h; exact Fin.rev_inj.mp h
    · intro j hj
      dsimp only [A, B, m] at hj ⊢
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨j.rev, ?_, Fin.rev_rev j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev]
      omega
    · intro j _; exact (ampParam_rev n j).symm
  have hterm : ∀ j ∈ A,
      ((n : ℝ) + 1) / Real.pi * (1 / ((j.val : ℝ) + 1)) ≤ ampParam n j := by
    intro j hj
    dsimp only [A, m] at hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hsin_le : Real.sin (thetaParam n j) ≤ thetaParam n j :=
      Real.sin_le (thetaParam_pos n j).le
    rw [ampParam_def]
    have hinv : 1 / thetaParam n j ≤ 1 / Real.sin (thetaParam n j) :=
      one_div_le_one_div_of_le (sin_thetaParam_pos n j) hsin_le
    have hsimpl : ((n : ℝ) + 1) / Real.pi * (1 / ((j.val : ℝ) + 1)) = 1 / thetaParam n j := by
      rw [thetaParam_def]; field_simp [Real.pi_pos.ne']
    linarith
  have hsum_A : (harmonic m : ℝ) = ∑ j ∈ A, (1 / ((j.val : ℝ) + 1)) := by
    rw [harmonic, Rat.cast_sum]
    refine Finset.sum_bij (fun (k : ℕ) hk ↦ (⟨k, by
      rw [Finset.mem_range] at hk; dsimp only [m] at hk; omega⟩ : Fin n)) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      dsimp only [A]
      simp [hk]
    · intro _ _ _ _ h; exact Fin.mk.inj h
    · intro j hj
      dsimp only [A] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨j.val, Finset.mem_range.mpr hj, rfl⟩
    · intro k _; simp [one_div]
  have hlog_m : Real.log ((n : ℝ) / 2) ≤ (harmonic m : ℝ) := by
    have h1 := log_add_one_le_harmonic m
    have hm_ge : (n : ℝ) / 2 ≤ ((m + 1 : ℕ) : ℝ) := by
      have : n ≤ 2 * (m + 1) := by dsimp only [m]; omega
      have hcast : (n : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have h2 : Real.log ((n : ℝ) / 2) ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) hm_ge
    linarith
  have hA_lb : ((n : ℝ) + 1) / Real.pi * Real.log ((n : ℝ) / 2) ≤ ∑ j ∈ A, ampParam n j := by
    calc ((n : ℝ) + 1) / Real.pi * Real.log ((n : ℝ) / 2)
        ≤ ((n : ℝ) + 1) / Real.pi * (harmonic m : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_m (by positivity)
      _ = ∑ j ∈ A, ((n : ℝ) + 1) / Real.pi * (1 / ((j.val : ℝ) + 1)) := by
          rw [hsum_A, Finset.mul_sum]
      _ ≤ ∑ j ∈ A, ampParam n j := Finset.sum_le_sum hterm
  calc 2 * ((n : ℝ) + 1) * Real.log ((n : ℝ) / 2) / Real.pi
      = 2 * (((n : ℝ) + 1) / Real.pi * Real.log ((n : ℝ) / 2)) := by ring
    _ ≤ (∑ j ∈ A, ampParam n j) + ∑ j ∈ B, ampParam n j := by linarith
    _ ≤ ∑ j : Fin n, ampParam n j := hsum_AB

/-- Upper bound $Ra \le 1 + \frac{\sqrt{n}\pi}{2\ln(n/2)}$ for $n \ge 3$ (`v48.tex`, Eq. (10)
RHS). -/
theorem caseA_ra_upper_bound (n : ℕ) (hn : 3 ≤ n) :
    collectiveAmpRatio n (caseAParam n) 0 0 ≤
      1 + Real.sqrt n * Real.pi / (2 * Real.log ((n : ℝ) / 2)) := by
  have hn1 : 1 ≤ n := by omega
  rw [caseA_collective_peak_ratio n hn1]
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_pos : 0 < Real.log ((n : ℝ) / 2) := Real.log_pos (by linarith)
  have hlb_pos : 0 < 2 * ((n : ℝ) + 1) * Real.log ((n : ℝ) / 2) / Real.pi := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hdiv : Real.sqrt n * ((n : ℝ) + 1) / (∑ j : Fin n, ampParam n j) ≤
      Real.sqrt n * ((n : ℝ) + 1) / (2 * ((n : ℝ) + 1) * Real.log ((n : ℝ) / 2) / Real.pi) :=
    div_le_div_of_nonneg_left (by positivity) hlb_pos (sum_ampParam_ge n hn)
  have hcancel :
      Real.sqrt n * ((n : ℝ) + 1) / (2 * ((n : ℝ) + 1) * Real.log ((n : ℝ) / 2) / Real.pi) =
        Real.sqrt n * Real.pi / (2 * Real.log ((n : ℝ) / 2)) := by
    field_simp [hn_pos.ne', hlog_pos.ne', Real.pi_pos.ne']
  linarith

/-- For $n = 1$, Case A attains collective peak ratio $Ra = 3$. -/
theorem caseA_ra_one_eq_three :
    collectiveAmpRatio 1 (caseAParam 1) 0 0 = 3 := by
  rw [caseA_collective_peak_ratio 1 le_rfl]
  have hsum : ∑ j : Fin 1, ampParam 1 j = 1 := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ampParam_def,
      thetaParam_def, Fin.val_zero, CharP.cast_eq_zero, zero_add, mul_one, Nat.cast_one]
    norm_num
  rw [hsum]; norm_num

/-- For all $2 \le n \le 11$, Case A satisfies $Ra \le 3$ (`v48.tex`, line 255). -/
theorem caseA_ra_le_three_of_le_eleven (n : ℕ) (hn2 : 2 ≤ n) (hn11 : n ≤ 11) :
    collectiveAmpRatio n (caseAParam n) 0 0 ≤ 3 := by
  have hn1 : 1 ≤ n := by omega
  rw [caseA_collective_peak_ratio n hn1]
  have hsum_pos := sum_ampParam_pos hn1
  suffices hgoal : Real.sqrt n * ((n : ℝ) + 1) ≤ 2 * ∑ j : Fin n, ampParam n j by
    have : Real.sqrt n * ((n : ℝ) + 1) / (∑ j : Fin n, ampParam n j) ≤ 2 :=
      (div_le_iff₀ hsum_pos).mpr hgoal
    linarith
  have hpi_hi : Real.pi ≤ 31416 / 10000 := by linarith [Real.pi_lt_d4]
  let p (t : ℝ) : ℝ := t - t ^ 3 / 6 + t ^ 5 / 120
  have hp_bound : ∀ j : Fin n,
      0 ≤ 1 / p ((31416 / 10000 : ℝ) * ((min (j.val + 1) (n - j.val) : ℕ) : ℝ) / ((n : ℝ) + 1)) ∧
      1 / p ((31416 / 10000 : ℝ) * ((min (j.val + 1) (n - j.val) : ℕ) : ℝ) / ((n : ℝ) + 1)) ≤
        ampParam n j := fun j ↦ by
    let k : ℕ := min (j.val + 1) (n - j.val)
    have hk_pos : 1 ≤ k := by have := j.isLt; omega
    have hk_half : 2 * k ≤ n + 1 := by have := j.isLt; omega
    let t_hi : ℝ := (31416 / 10000 : ℝ) * (k : ℝ) / ((n : ℝ) + 1)
    let θ_sym : ℝ := Real.pi * (k : ℝ) / ((n : ℝ) + 1)
    have hθ_pos : 0 < θ_sym := by dsimp only [θ_sym]; positivity
    have hθ_le_thi : θ_sym ≤ t_hi := by dsimp only [θ_sym, t_hi]; gcongr
    have hthi_pos : 0 < t_hi := lt_of_lt_of_le hθ_pos hθ_le_thi
    have hthi_le : t_hi ≤ 1571 / 1000 := by
      dsimp only [t_hi]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hcast : 2 * (k : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hk_half
      nlinarith
    have hp_pos : 0 < p t_hi := by
      have hpt0 : p t_hi = t_hi * (1 - t_hi ^ 2 / 6 + t_hi ^ 4 / 120) := by dsimp only [p]; ring
      rw [hpt0]
      have hsqt : t_hi ^ 2 ≤ (1571 / 1000 : ℝ) ^ 2 := by nlinarith
      have hq : 0 ≤ (10 - t_hi ^ 2) ^ 2 := sq_nonneg _
      exact mul_pos hthi_pos (by nlinarith)
    have hsin_eq : Real.sin (thetaParam n j) = Real.sin θ_sym := by
      by_cases hle : j.val + 1 ≤ n - j.val
      · have hk_eq : k = j.val + 1 := min_eq_left hle
        simp only [θ_sym, thetaParam_def, hk_eq, Nat.cast_add, Nat.cast_one]
      · have hk_eq : k = n - j.val := min_eq_right (by omega)
        have hrev : θ_sym = thetaParam n j.rev := by
          simp only [θ_sym, thetaParam_def, hk_eq, Fin.val_rev]
          have : ((n - (j.val + 1) : ℕ) : ℝ) + 1 = ((n - j.val : ℕ) : ℝ) := by
            exact_mod_cast (show n - (j.val + 1) + 1 = n - j.val by omega)
          rw [this]
        rw [hrev, thetaParam_rev, Real.sin_pi_sub]
    have hsin_le : Real.sin θ_sym ≤ p t_hi :=
      (sin_le_taylor5 hθ_pos.le).trans
        (taylor5_mono_on_Icc ⟨hθ_pos.le, hθ_le_thi.trans hthi_le⟩ ⟨by linarith, hthi_le⟩ hθ_le_thi)
    refine ⟨one_div_nonneg.mpr hp_pos.le, ?_⟩
    rw [ampParam_def, hsin_eq]
    exact one_div_le_one_div_of_le ((sin_thetaParam_pos n j).trans_eq hsin_eq) hsin_le
  suffices hsq : (n : ℝ) * ((n : ℝ) + 1) ^ 2 ≤
      4 * (∑ j : Fin n,
        1 / p ((31416 / 10000 : ℝ) *
          ((min (j.val + 1) (n - j.val) : ℕ) : ℝ) / ((n : ℝ) + 1))) ^ 2 by
    have hsum_lb : ∑ j : Fin n,
        1 / p ((31416 / 10000 : ℝ) * ((min (j.val + 1) (n - j.val) : ℕ) : ℝ) / ((n : ℝ) + 1)) ≤
          ∑ j : Fin n, ampParam n j := Finset.sum_le_sum fun j _ ↦ (hp_bound j).2
    have hlb_nonneg : 0 ≤ ∑ j : Fin n,
        1 / p ((31416 / 10000 : ℝ) * ((min (j.val + 1) (n - j.val) : ℕ) : ℝ) / ((n : ℝ) + 1)) :=
      Finset.sum_nonneg fun j _ ↦ (hp_bound j).1
    have hsq2 : (Real.sqrt n * ((n : ℝ) + 1)) ^ 2 ≤ (2 * ∑ j : Fin n, ampParam n j) ^ 2 := by
      calc (Real.sqrt n * ((n : ℝ) + 1)) ^ 2
          = (n : ℝ) * ((n : ℝ) + 1) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        _ ≤ 4 * (∑ j : Fin n,
              1 / p ((31416 / 10000 : ℝ) *
                ((min (j.val + 1) (n - j.val) : ℕ) : ℝ) / ((n : ℝ) + 1))) ^ 2 := hsq
        _ ≤ 4 * (∑ j : Fin n, ampParam n j) ^ 2 := by nlinarith
        _ = (2 * ∑ j : Fin n, ampParam n j) ^ 2 := by ring
    nlinarith [Real.sqrt_nonneg n, hsum_pos]
  interval_cases n <;> simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero,
    Fin.val_succ, p] <;> norm_num

/-- Asymptotic unboundedness $\lim_{n \to \infty} Ra(n) = +\infty$ (`v48.tex`, line 255). -/
theorem caseA_ra_tendsto_atTop :
    Filter.Tendsto (fun n ↦ collectiveAmpRatio n (caseAParam n) 0 0)
      Filter.atTop Filter.atTop := by
  have h_log_atTop : Filter.Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp
      ((Filter.tendsto_id.atTop_add tendsto_const_nhds).comp tendsto_natCast_atTop_atTop)
  have h_exp_div : Filter.Tendsto
      (fun n : ℕ ↦ (1 / 4 : ℝ) * (Real.exp ((1 / 2 : ℝ) * Real.log ((n : ℝ) + 1)) /
        (Real.log ((n : ℝ) + 1)) ^ (1 : ℝ))) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num)
      ((tendsto_exp_mul_div_rpow_atTop (1 : ℝ) (1 / 2 : ℝ) (by norm_num)).comp h_log_atTop)
  have h_nat : Filter.Tendsto (fun n : ℕ ↦ 1 + Real.sqrt n / (Real.log ((n : ℝ) + 1) + 1))
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_add_const_left Filter.atTop 1
      (Filter.tendsto_atTop_mono' Filter.atTop ?_ h_exp_div)
    filter_upwards [Filter.eventually_ge_atTop 1, h_log_atTop.eventually_ge_atTop 1] with n hn hlog1
    have hlog_pos : 0 < Real.log ((n : ℝ) + 1) := by linarith
    have hexp_eq : Real.exp ((1 / 2 : ℝ) * Real.log ((n : ℝ) + 1)) =
        ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by
      rw [mul_comm, Real.rpow_def_of_pos (by positivity)]
    have hpow_le : ((n : ℝ) + 1) ^ (1 / 2 : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      calc ((n : ℝ) + 1) ^ (1 / 2 : ℝ)
          ≤ (4 * (n : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
        _ = (4 : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) :=
            Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)
        _ = 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.sqrt_eq_rpow 4, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hexp_eq, Real.rpow_one, Real.sqrt_eq_rpow]
    calc (1 / 4 : ℝ) * (((n : ℝ) + 1) ^ (1 / 2 : ℝ) / Real.log ((n : ℝ) + 1))
        ≤ (1 / 4 : ℝ) * ((2 * (n : ℝ) ^ (1 / 2 : ℝ)) / Real.log ((n : ℝ) + 1)) := by gcongr
      _ = (n : ℝ) ^ (1 / 2 : ℝ) / (2 * Real.log ((n : ℝ) + 1)) := by ring
      _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (Real.log ((n : ℝ) + 1) + 1) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ h_nat
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact caseA_ra_lower_bound n hn

/-! ### 3. Case B Polymeric Rogue Wave (Odd and Even $n$) -/

/-- Case B parameter vector $\mathbf{c} = (1, 0, \ldots, 0, \mathrm{i}, 0, \ldots, 0)^{\mathrm{T}}$
for odd component count $n = 2m + 1$ (`v48.tex`, line 259). -/
def caseBOddParam (m : ℕ) : Fin ((2 * m + 1) + 1) → ℂ :=
  Fin.cases 1 fun j ↦ if j = ⟨m, by omega⟩ then Complex.I else 0

lemma caseBOddParam_def (m : ℕ) :
    caseBOddParam m =
      Fin.cases 1 fun j ↦ if j = ⟨m, by omega⟩ then Complex.I else 0 := by
  unfold caseBOddParam; rfl

@[simp]
lemma caseBOddParam_zero (m : ℕ) :
    caseBOddParam m 0 = 1 := by
  simp [caseBOddParam]

@[simp]
lemma caseBOddParam_succ (m : ℕ) (j : Fin (2 * m + 1)) :
    caseBOddParam m j.succ = if j = ⟨m, by omega⟩ then Complex.I else 0 := by
  simp [caseBOddParam]

/-- For odd $n = 2m + 1$, the middle component $q_{m+1}(0,0)/a_{m+1} = n + 2$ (`v48.tex`, line
259). -/
theorem caseB_odd_middle_peak (m : ℕ) :
    vectorRationalRW (2 * m + 1) (caseBOddParam m) ⟨m, by omega⟩ 0 0 /
        (ampParam (2 * m + 1) ⟨m, by omega⟩ : ℂ) =
      ((2 * m + 1 : ℕ) + 2 : ℂ) := by
  let j0 : Fin (2 * m + 1) := ⟨m, by omega⟩
  have htheta : thetaParam (2 * m + 1) j0 = Real.pi / 2 := by
    simp only [thetaParam_def, j0]; push_cast
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm]; ring
  have ha : ampParam (2 * m + 1) j0 = 1 := by simp [ampParam_def, htheta]
  have hnorm : vecNormSq (caseBOddParam m) = 2 := by
    rw [vecNormSq_def, Fin.sum_univ_succ]
    simp only [caseBOddParam_zero, Complex.normSq_one, caseBOddParam_succ, apply_ite Complex.normSq,
      Complex.normSq_I, Complex.normSq_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    norm_num
  rw [vectorRationalRW_def]; dsimp only
  rw [matrixA_zero_zero, Matrix.one_mulVec, bgBackground_def, cwBackground_zero, hnorm, ha,
    caseBOddParam_zero, caseBOddParam_succ]
  simp only [↓reduceIte, Complex.ofReal_one, Complex.ofReal_ofNat, one_mul, div_one,
    Complex.star_def, map_one, mul_one]
  calc 1 - 2 * Complex.I * (((2 * m + 1 : ℕ) : ℂ) + 1) * Complex.I / 2
      = 1 - (Complex.I * Complex.I) * (((2 * m + 1 : ℕ) : ℂ) + 1) := by ring
    _ = ((2 * m + 1 : ℕ) + 2 : ℂ) := by rw [Complex.I_mul_I]; ring

/-- For odd $n = 2m + 1$, every non-middle component equals its CW background amplitude $a_j$ at
the origin (`v48.tex`, line 260). -/
theorem caseB_odd_other_eq_bg (m : ℕ) (j : Fin (2 * m + 1)) (hj : j ≠ ⟨m, by omega⟩) :
    vectorRationalRW (2 * m + 1) (caseBOddParam m) j 0 0 =
      (ampParam (2 * m + 1) j : ℂ) := by
  rw [vectorRationalRW_def]; dsimp only
  rw [matrixA_zero_zero, Matrix.one_mulVec, bgBackground_def, cwBackground_zero,
    caseBOddParam_succ, ite_eq_right_iff.mpr fun h ↦ (hj h).elim]
  simp

/-- Case B parameter vector $\mathbf{c} = (1, 0, \ldots, 0, \mathrm{i}/\sqrt{2},
\mathrm{i}/\sqrt{2}, 0, \ldots, 0)^{\mathrm{T}}$ for even component count $n = 2(m + 1)$
(`v48.tex`, line 261). -/
def caseBEvenParam (m : ℕ) : Fin ((2 * (m + 1)) + 1) → ℂ :=
  Fin.cases 1 fun j ↦
    if j = ⟨m, by omega⟩ ∨ j = ⟨m + 1, by omega⟩ then
      Complex.I / (Real.sqrt 2 : ℂ)
    else 0

lemma caseBEvenParam_def (m : ℕ) :
    caseBEvenParam m =
      Fin.cases 1 fun j ↦
        if j = ⟨m, by omega⟩ ∨ j = ⟨m + 1, by omega⟩ then
          Complex.I / (Real.sqrt 2 : ℂ)
        else 0 := by
  unfold caseBEvenParam; rfl

@[simp]
lemma caseBEvenParam_zero (m : ℕ) :
    caseBEvenParam m 0 = 1 := by
  simp [caseBEvenParam]

@[simp]
lemma caseBEvenParam_succ (m : ℕ) (j : Fin (2 * (m + 1))) :
    caseBEvenParam m j.succ =
      if j = ⟨m, by omega⟩ ∨ j = ⟨m + 1, by omega⟩ then
        Complex.I / (Real.sqrt 2 : ℂ)
      else 0 := by
  simp [caseBEvenParam]

private lemma caseBEvenParam_vecNormSq (m : ℕ) :
    vecNormSq (caseBEvenParam m) = 2 := by
  rw [vecNormSq_def, Fin.sum_univ_succ]
  have hne : (⟨m, by omega⟩ : Fin (2 * (m + 1))) ≠ ⟨m + 1, by omega⟩ := by simp [Fin.ext_iff]
  have hsq2 : Complex.normSq (Complex.I / (Real.sqrt 2 : ℂ)) = 1 / 2 := by
    rw [Complex.normSq_div, Complex.normSq_I, Complex.normSq_ofReal,
      Real.mul_self_sqrt (by norm_num)]
  have hsum : ∑ j : Fin (2 * (m + 1)), Complex.normSq (caseBEvenParam m j.succ) = 1 := by
    have hsplit : ∑ j : Fin (2 * (m + 1)), Complex.normSq (caseBEvenParam m j.succ) =
        ∑ j : Fin (2 * (m + 1)),
          ((if j = ⟨m, by omega⟩ then (1 / 2 : ℝ) else 0) +
            if j = ⟨m + 1, by omega⟩ then (1 / 2 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [caseBEvenParam_succ]
      by_cases h1 : j = ⟨m, by omega⟩
      · subst h1; simp [hne, hsq2]
      · by_cases h2 : j = ⟨m + 1, by omega⟩
        · subst h2; simp [hne.symm, hsq2]
        · simp [h1, h2]
    rw [hsplit, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    norm_num
  rw [caseBEvenParam_zero, Complex.normSq_one, hsum]
  norm_num

private lemma caseB_even_mid_eval (m : ℕ) (j : Fin (2 * (m + 1)))
    (hj : j = ⟨m, by omega⟩ ∨ j = ⟨m + 1, by omega⟩) :
    vectorRationalRW (2 * (m + 1)) (caseBEvenParam m) j 0 0 /
        (ampParam (2 * (m + 1)) j : ℂ) =
      ((1 + ((2 * (m + 1) : ℝ) + 1) *
        Real.sin (thetaParam (2 * (m + 1)) j) / Real.sqrt 2 : ℝ) : ℂ) := by
  have haC : (ampParam (2 * (m + 1)) j : ℂ) ≠ 0 := ampParam_ne_zero (2 * (m + 1)) j
  have hsqrt2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [vectorRationalRW_def]; dsimp only
  rw [matrixA_zero_zero, Matrix.one_mulVec, bgBackground_def, cwBackground_zero,
    caseBEvenParam_vecNormSq, caseBEvenParam_zero, caseBEvenParam_succ,
    ite_eq_left_iff.mpr fun h ↦ (h hj).elim]
  simp only [Complex.star_def, map_one, mul_one, mul_div_cancel_left₀ _ haC]
  rw [show Real.sin (thetaParam (2 * (m + 1)) j) = (ampParam (2 * (m + 1)) j)⁻¹ by
    rw [ampParam_def, one_div, inv_inv]]
  push_cast
  field_simp [haC, hsqrt2]
  rw [Complex.I_sq]; ring

/-- For even $n = 2(m + 1)$, the first middle component attains peak ratio
$q_{n/2}(0,0)/a_{n/2} = 1 + (n+1)\sin(\theta_{n/2})/\sqrt{2}$ (`v48.tex`, line 262). -/
theorem caseB_even_middle_peak (m : ℕ) :
    vectorRationalRW (2 * (m + 1)) (caseBEvenParam m) ⟨m, by omega⟩ 0 0 /
        (ampParam (2 * (m + 1)) ⟨m, by omega⟩ : ℂ) =
      ((1 + ((2 * (m + 1) : ℝ) + 1) *
        Real.sin (thetaParam (2 * (m + 1)) ⟨m, by omega⟩) / Real.sqrt 2 : ℝ) : ℂ) :=
  caseB_even_mid_eval m ⟨m, by omega⟩ (Or.inl rfl)

/-- For even $n = 2(m + 1)$, the second middle component attains the same peak ratio
$q_{n/2+1}(0,0)/a_{n/2+1} = 1 + (n+1)\sin(\theta_{n/2})/\sqrt{2}$ (`v48.tex`, line 262). -/
theorem caseB_even_middle_peak_succ (m : ℕ) :
    vectorRationalRW (2 * (m + 1)) (caseBEvenParam m) ⟨m + 1, by omega⟩ 0 0 /
        (ampParam (2 * (m + 1)) ⟨m + 1, by omega⟩ : ℂ) =
      ((1 + ((2 * (m + 1) : ℝ) + 1) *
        Real.sin (thetaParam (2 * (m + 1)) ⟨m, by omega⟩) / Real.sqrt 2 : ℝ) : ℂ) := by
  rw [caseB_even_mid_eval m ⟨m + 1, by omega⟩ (Or.inr rfl)]
  have hrev : (⟨m + 1, by omega⟩ : Fin (2 * (m + 1))).rev = ⟨m, by omega⟩ := by
    ext; simp [Fin.val_rev]; omega
  rw [← show (⟨m + 1, by omega⟩ : Fin (2 * (m + 1))).rev = ⟨m, by omega⟩ from hrev,
    thetaParam_rev, Real.sin_pi_sub]

/-- For even $n = 2(m + 1)$, all non-middle components equal their CW background amplitudes $a_j$
at the origin (`v48.tex`, line 262). -/
theorem caseB_even_other_eq_bg (m : ℕ) (j : Fin (2 * (m + 1)))
    (hj1 : j ≠ ⟨m, by omega⟩) (hj2 : j ≠ ⟨m + 1, by omega⟩) :
    vectorRationalRW (2 * (m + 1)) (caseBEvenParam m) j 0 0 =
      (ampParam (2 * (m + 1)) j : ℂ) := by
  rw [vectorRationalRW_def]; dsimp only
  rw [matrixA_zero_zero, Matrix.one_mulVec, bgBackground_def, cwBackground_zero,
    caseBEvenParam_succ, ite_eq_right_iff.mpr fun h ↦ by tauto]
  simp

/-! ### 4. Non-Integrable $\delta$-Deformed $3$-NLS Model and Symmetries -/

/-- Classical solution predicate for the non-integrable $\delta$-deformed $3$-NLS system
$\mathrm{i}\partial_t q_{j_1} + \frac{1}{2}\partial_x^2 q_{j_1} + \left[|q_{j_1}|^2 +
(1 - \delta)(|q_{j_2}|^2 + |q_{j_3}|^2)\right] q_{j_1} = 0$ (`v48.tex`, Eq. (11)). -/
def isDeformedThreeNLSSolution (delta : ℝ) (q : Fin 3 → ℝ → ℝ → ℂ) : Prop :=
  (∀ j x t, DifferentiableAt ℝ (fun τ ↦ q j x τ) t) ∧
  (∀ j x t, DifferentiableAt ℝ (fun ξ ↦ q j ξ t) x) ∧
  (∀ j x t, DifferentiableAt ℝ (fun ξ ↦ deriv (fun ζ ↦ q j ζ t) ξ) x) ∧
  (∀ j x t,
    Complex.I * deriv (fun τ ↦ q j x τ) t +
      (1 / 2 : ℂ) * deriv (fun ξ ↦ deriv (fun ζ ↦ q j ζ t) ξ) x +
      (((Complex.normSq (q j x t) +
        (1 - delta) * ∑ m ∈ Finset.univ.erase j, Complex.normSq (q m x t)) : ℝ) : ℂ) *
        q j x t = 0)

lemma isDeformedThreeNLSSolution_def (delta : ℝ) (q : Fin 3 → ℝ → ℝ → ℂ) :
    isDeformedThreeNLSSolution delta q ↔
      (∀ j x t, DifferentiableAt ℝ (fun τ ↦ q j x τ) t) ∧
      (∀ j x t, DifferentiableAt ℝ (fun ξ ↦ q j ξ t) x) ∧
      (∀ j x t, DifferentiableAt ℝ (fun ξ ↦ deriv (fun ζ ↦ q j ζ t) ξ) x) ∧
      (∀ j x t,
        Complex.I * deriv (fun τ ↦ q j x τ) t +
          (1 / 2 : ℂ) * deriv (fun ξ ↦ deriv (fun ζ ↦ q j ζ t) ξ) x +
          (((Complex.normSq (q j x t) +
            (1 - delta) * ∑ m ∈ Finset.univ.erase j, Complex.normSq (q m x t)) : ℝ) : ℂ) *
            q j x t = 0) := by
  unfold isDeformedThreeNLSSolution; rfl

/-- At $\delta = 0$, the $\delta$-deformed $3$-NLS system reduces identically to the integrable
$3$-NLS system (`v48.tex`, Eq. (11)). -/
@[simp]
theorem isDeformedThreeNLSSolution_zero_iff (q : Fin 3 → ℝ → ℝ → ℂ) :
    isDeformedThreeNLSSolution 0 q ↔ isNLSSolution 3 q := by
  simp only [isDeformedThreeNLSSolution_def, isNLSSolution_def, vecNormSq_def, sub_zero, one_mul]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine forall₃_congr fun j x t ↦ ?_
  rw [Finset.add_sum_erase Finset.univ (fun m ↦ Complex.normSq (q m x t)) (Finset.mem_univ j)]

/-- Parity invariance of the $\delta$-deformed $3$-NLS model under component reversal $\mathcal{P}$
(`v48.tex`, line 280). -/
theorem isDeformedThreeNLSSolution_parity (delta : ℝ) (q : Fin 3 → ℝ → ℝ → ℂ)
    (hq : isDeformedThreeNLSSolution delta q) :
    isDeformedThreeNLSSolution delta (fun j x t ↦ parityOp 3 (fun m ↦ q m x t) j) := by
  rcases hq with ⟨hdt, hdx, hdxx, hpde⟩
  refine ⟨fun j x t ↦ hdt j.rev x t, fun j x t ↦ hdx j.rev x t,
    fun j x t ↦ hdxx j.rev x t, fun j x t ↦ ?_⟩
  simp only [parityOp_apply]
  rw [sum_erase_rev j (fun m ↦ Complex.normSq (q m x t))]
  exact hpde j.rev x t

/-- Parity-time ($\mathcal{PT}$) invariance of the $\delta$-deformed $3$-NLS model. -/
theorem isDeformedThreeNLSSolution_pt (delta : ℝ) (q : Fin 3 → ℝ → ℝ → ℂ)
    (hq : isDeformedThreeNLSSolution delta q) :
    isDeformedThreeNLSSolution delta (ptOp 3 q) := by
  rcases hq with ⟨hdt, hdx, hdxx, hpde⟩
  have hstar_diff : ∀ {f : ℝ → ℂ} {s : ℝ},
      DifferentiableAt ℝ f s → DifferentiableAt ℝ (fun u ↦ star (f u)) s := fun hf ↦
    Complex.conjCLE.differentiableAt.comp _ hf
  have hstar_deriv : ∀ {f : ℝ → ℂ} {s : ℝ},
      DifferentiableAt ℝ f s → deriv (fun u ↦ star (f u)) s = star (deriv f s) := by
    intro f s hf
    change deriv (⇑Complex.conjCLE ∘ f) s = star (deriv f s)
    simpa [Complex.conjCLE_apply] using
      (Complex.conjCLE.hasFDerivAt.comp s hf.hasFDerivAt).hasDerivAt.deriv
  have hderiv_x_eq : ∀ (j : Fin 3) (t : ℝ), (fun ξ ↦ deriv (fun ζ ↦ ptOp 3 q j ζ t) ξ) =
      fun ξ ↦ star (deriv (fun ζ ↦ q j.rev ζ (-t)) ξ) := by
    intro j t; ext ξ; simp only [ptOp_apply]; exact hstar_deriv (hdx j.rev ξ (-t))
  refine ⟨fun j x t ↦ hstar_diff ((hdt j.rev x (-t)).comp t differentiableAt_id.neg),
    fun j x t ↦ hstar_diff (hdx j.rev x (-t)),
    fun j x t ↦ by rw [hderiv_x_eq j t]; exact hstar_diff (hdxx j.rev x (-t)),
    fun j x t ↦ ?_⟩
  have hdt_eq : deriv (fun τ ↦ ptOp 3 q j x τ) t = -star (deriv (fun u ↦ q j.rev x u) (-t)) := by
    have h1 := hstar_deriv ((hdt j.rev x (-t)).comp t differentiableAt_id.neg)
    have hcomp : deriv (fun τ ↦ q j.rev x (-τ)) t = -deriv (fun u ↦ q j.rev x u) (-t) := by
      have h0 : HasDerivAt (fun τ ↦ q j.rev x (-τ)) (-deriv (fun u ↦ q j.rev x u) (-t)) t := by
        simpa [Function.comp_def] using
          (hdt j.rev x (-t)).hasDerivAt.scomp t (hasDerivAt_neg t)
      exact h0.deriv
    change deriv (fun τ ↦ ptOp 3 q j x τ) t = star (deriv (fun τ ↦ q j.rev x (-τ)) t) at h1
    rw [h1, hcomp, star_neg]
  have hdxx_eq : deriv (fun ξ ↦ deriv (fun ζ ↦ ptOp 3 q j ζ t) ξ) x =
      star (deriv (fun ξ ↦ deriv (fun ζ ↦ q j.rev ζ (-t)) ξ) x) := by
    rw [hderiv_x_eq j t]; exact hstar_deriv (hdxx j.rev x (-t))
  have herase : ∑ m ∈ Finset.univ.erase j, Complex.normSq (ptOp 3 q m x t) =
      ∑ m ∈ Finset.univ.erase j.rev, Complex.normSq (q m x (-t)) := by
    have hconj_norm : ∀ m : Fin 3, Complex.normSq (ptOp 3 q m x t) =
        Complex.normSq (q m.rev x (-t)) := fun m ↦ by simp [ptOp_apply]
    simp_rw [hconj_norm]
    exact sum_erase_rev j (fun m ↦ Complex.normSq (q m x (-t)))
  have hconj := congrArg (starRingEnd ℂ) (hpde j.rev x (-t))
  simp only [map_add, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_I,
    Complex.conj_ofReal, map_zero] at hconj
  rw [hdt_eq, hdxx_eq, herase]
  simp only [ptOp_apply, Complex.star_def, Complex.normSq_conj]
  linear_combination hconj

/-- For any $\mathcal{PT}$-symmetric $3$-component field, outer components satisfy
$|q_3(x, -t)| = |q_1(x, t)|$ (0-indexed $|q_2(x, -t)| = |q_0(x, t)|$), and $|q_3(x,0)| = |q_1(x,0)|$
(`v48.tex`, line 269). -/
theorem ptSymmetric_three_component_abs_eq (q : Fin 3 → ℝ → ℝ → ℂ)
    (hq : IsPTSymmetric 3 q) (x t : ℝ) :
    ‖q 2 x (-t)‖ = ‖q 0 x t‖ := by
  have h := congrArg norm (hq 0 x t)
  simpa [ptOp_apply] using h

/-- At $t = 0$, every $\mathcal{PT}$-symmetric $3$-component field satisfies
$|q_3(x,0)| = |q_1(x,0)|$ (0-indexed $|q_2(x,0)| = |q_0(x,0)|$). -/
theorem ptSymmetric_three_component_abs_eq_zero (q : Fin 3 → ℝ → ℝ → ℂ)
    (hq : IsPTSymmetric 3 q) (x : ℝ) :
    ‖q 2 x 0‖ = ‖q 0 x 0‖ := by
  simpa using ptSymmetric_three_component_abs_eq q hq x 0

/-- Non-vacuity witness for the non-integrable $\delta$-deformed $3$-NLS model: for every
$\delta \in \mathbb{R}$, there exists a nontrivial $\mathcal{PT}$-symmetric classical solution
$q_j(x,t) = \mathrm{e}^{\mathrm{i}(3 - 2\delta)t}$ solving Eq.. -/
theorem isDeformedThreeNLSSolution_exists (delta : ℝ) :
    ∃ q : Fin 3 → ℝ → ℝ → ℂ,
      isDeformedThreeNLSSolution delta q ∧ IsPTSymmetric 3 q ∧ ∀ j x t, q j x t ≠ 0 := by
  let ω : ℝ := 3 - 2 * delta
  let q : Fin 3 → ℝ → ℝ → ℂ := fun _ _ t ↦ Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))
  have hdt : ∀ j x t, HasDerivAt (fun τ ↦ q j x τ) (Complex.I * (ω : ℂ) * q j x t) t := by
    intro j x t
    have h1 : HasDerivAt (fun τ : ℝ ↦ ω * τ) ω t := by simpa using (hasDerivAt_id t).const_mul ω
    have h2 : HasDerivAt (fun τ : ℝ ↦ Complex.I * ((ω * τ : ℝ) : ℂ))
        (Complex.I * (ω : ℂ)) t := by simpa using h1.ofReal_comp.const_mul Complex.I
    exact ((Complex.hasDerivAt_exp _).comp t h2).congr_deriv (by ring)
  have hnorm : ∀ j x t, Complex.normSq (q j x t) = 1 := fun j x t ↦ by
    dsimp only [q]; rw [mul_comm, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  refine ⟨q, ?_, ?_, fun j x t ↦ Complex.exp_ne_zero _⟩
  · rw [isDeformedThreeNLSSolution_def]
    refine ⟨fun j x t ↦ (hdt j x t).differentiableAt,
      fun j x t ↦ (hasDerivAt_const x (q j x t)).differentiableAt,
      fun j x t ↦ ?_, fun j x t ↦ ?_⟩
    · have hconst : (fun ξ ↦ deriv (fun ζ ↦ q j ζ t) ξ) = fun _ ↦ (0 : ℂ) := by
        ext ξ; exact deriv_const ξ _
      rw [hconst]; exact (hasDerivAt_const x (0 : ℂ)).differentiableAt
    · have hdx0 : deriv (fun ξ ↦ deriv (fun ζ ↦ q j ζ t) ξ) x = 0 := by
        have hconst : (fun ξ ↦ deriv (fun ζ ↦ q j ζ t) ξ) = fun _ ↦ (0 : ℂ) := by
          ext ξ; exact deriv_const ξ _
        rw [hconst]; exact deriv_const x (0 : ℂ)
      have herase : ∑ m ∈ Finset.univ.erase j, Complex.normSq (q m x t) = 2 := by
        simp only [hnorm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; norm_num
      rw [(hdt j x t).deriv, hdx0, hnorm j x t, herase]
      push_cast; simp only [ω]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  · rw [isPTSymmetric_def]; intro j x t
    simp only [ptOp_apply, q, mul_neg, Complex.star_def, ← Complex.exp_conj, map_neg, map_mul,
      Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
    congr 2; ring

end

end

end Papers.arxiv_2012_15538
