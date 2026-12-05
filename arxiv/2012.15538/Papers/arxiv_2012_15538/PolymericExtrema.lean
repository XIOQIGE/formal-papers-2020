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

public import Papers.arxiv_2012_15538.PTSymmetry
public import Papers.arxiv_2012_15538.PolymericAndDeformed
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Polymeric $\mathcal{PT}$-Symmetry, Global/Slice Maxima, and Large-$n$ Asymptotics

Formalizes the $\mathcal{PT}$-symmetry of mirror-symmetric polymeric vector rational rogue waves
(general `polymericParam`, Case A, and odd/even Case B), the universal spacetime global maxima
for Case A (`collectiveAmpRatio_le_caseA`) and odd Case B (`caseB_odd_global_max`), the Case B
even $t = 0$ slice maximum repair (`caseB_even_time_zero_max`, `caseB_even_time_zero_max_succ`,
`caseB_even_polymeric_origin_max`) together with spacetime counterexamples refuting global origin
maximality (`caseB_even_origin_not_max`, `caseB_even_origin_not_max_succ`), and the exact
asymptotic growth order $Ra(n) = \Theta(\sqrt{n}/\ln n)$.

## Main declarations

- `polymericParam_isPTSymmetric`, `caseAParam_isPTSymmetric`, `caseBOddParam_isPTSymmetric`,
  `caseBEvenParam_isPTSymmetric`: $\mathcal{PT}$-symmetry of polymeric families.
- `collectiveAmpRatio_le_caseA`, `caseB_odd_global_max`: universal spacetime global maxima.
- `caseB_even_time_zero_max`, `caseB_even_time_zero_max_succ`, `caseB_even_polymeric_origin_max`:
  sharp $t = 0$ and polymeric-origin maxima for even Case B.
- `caseB_even_origin_not_max`, `caseB_even_origin_not_max_succ`: explicit $n = 2$ spacetime
  counterexamples showing $(0,0)$ is not a spacetime maximum for even Case B.
- `caseA_ra_isBigO`, `caseA_ra_isTheta`: $Ra(n) = \mathcal{O}(\sqrt{n}/\ln n)$ and exact order
  $Ra(n) = \Theta(\sqrt{n}/\ln n)$.

## Source correspondence

- Source: `v48.tex` (`arXiv:2012.15538v1`), lines 234–262 and
  Fig. 2(d) caption (line 243).

## Formalization Notes

See `README.md#formalization-notes` §2 for the Case B even spacetime origin-maximum
discrepancy (`v48.tex:243,261-262`), proved false over $(x, t) \in \mathbb{R}^2$ by
`caseB_even_origin_not_max` and repaired on the $t = 0$ slice by `caseB_even_time_zero_max`.
-/

namespace Papers.arxiv_2012_15538

open Complex Matrix Finset

noncomputable section

/-! ### Private Helpers -/

private lemma thetaParam_pos (n : ℕ) (j : Fin n) : 0 < thetaParam n j := by
  rw [thetaParam_def]; positivity

private lemma thetaParam_lt_pi (n : ℕ) (j : Fin n) : thetaParam n j < Real.pi := by
  rw [thetaParam_def, div_lt_iff₀ (by positivity)]
  have hj : ((j.val : ℝ) + 1) < (n : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ j.isLt
  nlinarith [Real.pi_pos]

private lemma norm_bgBackground {n : ℕ} (j : Fin n) (x t : ℝ) :
    ‖bgBackground n j x t‖ = ampParam n j := by
  have ha : 0 < ampParam n j := by
    rw [ampParam_def]; exact one_div_pos.mpr (sin_thetaParam_pos n j)
  rw [bgBackground_def, cwBackground_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg ha.le, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma sum_le_sqrt_mul_sq {n : ℕ} (f : Fin n → ℝ) :
    ∑ j : Fin n, f j ≤ Real.sqrt n * Real.sqrt (∑ j : Fin n, f j ^ 2) := by
  have hsq : (∑ j : Fin n, (1 : ℝ) * f j) ^ 2 ≤
      (∑ _j : Fin n, (1 : ℝ) ^ 2) * (∑ j : Fin n, f j ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) f
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hsq
  have hsq2 : (∑ j : Fin n, f j) ^ 2 ≤ (Real.sqrt n * Real.sqrt (∑ j : Fin n, f j ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n),
      Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg (f j))]
    exact hsq
  exact le_of_sq_le_sq hsq2 (by positivity)

private lemma norm_vectorRationalRW_of_zero {n : ℕ} (c : Fin (n + 1) → ℂ) (j : Fin n) (x t : ℝ)
    (h0 : vecNormSq ((matrixA n x t).mulVec c) = 0) :
    ‖vectorRationalRW n c j x t‖ = ampParam n j := by
  rw [vectorRationalRW_def]; dsimp only
  rw [h0, Complex.ofReal_zero, div_zero, sub_zero, mul_one, norm_bgBackground]

private lemma norm_vectorRationalRW_le {n : ℕ} (c : Fin (n + 1) → ℂ) (j : Fin n) (x t : ℝ)
    (hpos : 0 < vecNormSq ((matrixA n x t).mulVec c)) :
    ‖vectorRationalRW n c j x t‖ ≤
      ampParam n j + 2 * ((n : ℝ) + 1) * ‖(matrixA n x t).mulVec c j.succ‖ *
        ‖(matrixA n x t).mulVec c 0‖ / vecNormSq ((matrixA n x t).mulVec c) := by
  have ha_pos : 0 < ampParam n j := by
    rw [ampParam_def]; exact one_div_pos.mpr (sin_thetaParam_pos n j)
  rw [vectorRationalRW_def]; dsimp only; rw [norm_mul, norm_bgBackground]
  let ac := (matrixA n x t).mulVec c
  have hnorm_n : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have htri : ‖(1 : ℂ) - (2 * Complex.I * ((n : ℂ) + 1) / (ampParam n j : ℂ)) *
      (ac j.succ * star (ac 0)) / ((vecNormSq ac : ℝ) : ℂ)‖ ≤
      1 + 2 * ((n : ℝ) + 1) / ampParam n j * (‖ac j.succ‖ * ‖ac 0‖) / vecNormSq ac := by
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_one, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg ha_pos.le, norm_star]
    rw [Real.norm_of_nonneg (show 0 ≤ vecNormSq ac from hpos.le), hnorm_n]
  calc ampParam n j * ‖(1 : ℂ) - (2 * Complex.I * ((n : ℂ) + 1) / (ampParam n j : ℂ)) *
        (ac j.succ * star (ac 0)) / ((vecNormSq ac : ℝ) : ℂ)‖
      ≤ ampParam n j *
          (1 + 2 * ((n : ℝ) + 1) / ampParam n j * (‖ac j.succ‖ * ‖ac 0‖) / vecNormSq ac) :=
        mul_le_mul_of_nonneg_left htri ha_pos.le
    _ = ampParam n j + 2 * ((n : ℝ) + 1) * ‖ac j.succ‖ * ‖ac 0‖ / vecNormSq ac := by
        field_simp [ha_pos.ne']

private lemma ra_nonneg {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ collectiveAmpRatio n (caseAParam n) 0 0 := by
  have hlb := caseA_ra_lower_bound n hn
  have hlog : 0 ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_nonneg (by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn])
  have : 0 ≤ Real.sqrt n / (Real.log ((n : ℝ) + 1) + 1) := by positivity
  linarith

private lemma caseB_even_slice_bound (m : ℕ) {c : Fin ((2 * (m + 1)) + 1) → ℂ}
    (hc : extParityOp (2 * (m + 1)) (fun i ↦ star (c i)) = c)
    (j : Fin (2 * (m + 1))) (hj_rev : j ≠ j.rev) (x : ℝ) :
    ‖vectorRationalRW (2 * (m + 1)) c j x 0‖ / ampParam (2 * (m + 1)) j ≤
      1 + ((2 * (m + 1) : ℝ) + 1) *
        Real.sin (thetaParam (2 * (m + 1)) j) / Real.sqrt 2 := by
  have ha_pos : 0 < ampParam (2 * (m + 1)) j := by
    rw [ampParam_def]; exact one_div_pos.mpr (sin_thetaParam_pos (2 * (m + 1)) j)
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := by positivity
  let ac := (matrixA (2 * (m + 1)) x 0).mulVec c
  by_cases hnorm0 : vecNormSq ac = 0
  · rw [norm_vectorRationalRW_of_zero c j x 0 hnorm0, div_self ha_pos.ne']
    have hnonneg : 0 ≤ ((2 * (m + 1) : ℝ) + 1) *
        Real.sin (thetaParam (2 * (m + 1)) j) / Real.sqrt 2 :=
      div_nonneg (mul_nonneg (by positivity) (sin_thetaParam_pos (2 * (m + 1)) j).le)
        hsqrt2_pos.le
    linarith
  · have hnorm_pos : 0 < vecNormSq ac :=
      lt_of_le_of_ne (by rw [vecNormSq_def]; exact Finset.sum_nonneg fun _ _ ↦
        Complex.normSq_nonneg _) (Ne.symm hnorm0)
    have hstar : (fun i ↦ star (ac i)) = extParityOp (2 * (m + 1)) ac := by
      have hA := extParityOp_matrixA_mulVec (2 * (m + 1)) x 0 c
      rw [neg_zero, hc] at hA; exact hA
    have hnorm_rev : ‖ac j.rev.succ‖ = ‖ac j.succ‖ := by
      have hj := congr_fun hstar j.succ
      rw [extParityOp_succ] at hj
      calc ‖ac j.rev.succ‖ = ‖-ac j.rev.succ‖ := (norm_neg _).symm
        _ = ‖star (ac j.succ)‖ := by rw [hj]
        _ = ‖ac j.succ‖ := norm_star _
    have hpair : Complex.normSq (ac j.succ) + Complex.normSq (ac j.rev.succ) ≤
        ∑ i : Fin (2 * (m + 1)), Complex.normSq (ac i.succ) := by
      rw [← Finset.sum_pair hj_rev (f := fun i ↦ Complex.normSq (ac i.succ))]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ ↦ Complex.normSq_nonneg _
    have hnorm_ge : ‖ac 0‖ ^ 2 + 2 * ‖ac j.succ‖ ^ 2 ≤ vecNormSq ac := by
      rw [vecNormSq_def, Fin.sum_univ_succ]
      have hsq0 : Complex.normSq (ac 0) = ‖ac 0‖ ^ 2 := Complex.normSq_eq_norm_sq _
      have hsqj : Complex.normSq (ac j.succ) = ‖ac j.succ‖ ^ 2 := Complex.normSq_eq_norm_sq _
      have hsqr : Complex.normSq (ac j.rev.succ) = ‖ac j.succ‖ ^ 2 := by
        rw [Complex.normSq_eq_norm_sq, hnorm_rev]
      linarith
    have hcs : 2 * Real.sqrt 2 * ‖ac j.succ‖ * ‖ac 0‖ ≤ vecNormSq ac := by
      have hsq : 0 ≤ (‖ac 0‖ - Real.sqrt 2 * ‖ac j.succ‖) ^ 2 := sq_nonneg _
      have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hmul : (‖ac 0‖ - Real.sqrt 2 * ‖ac j.succ‖) ^ 2 =
          ‖ac 0‖ ^ 2 - 2 * Real.sqrt 2 * ‖ac j.succ‖ * ‖ac 0‖ +
            (Real.sqrt 2) ^ 2 * ‖ac j.succ‖ ^ 2 := by ring
      rw [h2] at hmul; linarith
    have hratio : 2 * ‖ac j.succ‖ * ‖ac 0‖ / vecNormSq ac ≤ 1 / Real.sqrt 2 := by
      rw [div_le_div_iff₀ hnorm_pos hsqrt2_pos]; linarith
    have hle := norm_vectorRationalRW_le c j x 0 hnorm_pos
    have hbound : ‖vectorRationalRW (2 * (m + 1)) c j x 0‖ ≤
        ampParam (2 * (m + 1)) j + ((2 * (m + 1) : ℝ) + 1) / Real.sqrt 2 := by
      have hcast : ((2 * (m + 1) : ℕ) : ℝ) + 1 = (2 * (m + 1) : ℝ) + 1 := by push_cast; ring
      rw [hcast] at hle
      have hmul : 2 * ((2 * (m + 1) : ℝ) + 1) * ‖ac j.succ‖ * ‖ac 0‖ / vecNormSq ac =
          ((2 * (m + 1) : ℝ) + 1) * (2 * ‖ac j.succ‖ * ‖ac 0‖ / vecNormSq ac) := by ring
      have hn1 : (0 : ℝ) ≤ (2 * (m + 1) : ℝ) + 1 := by positivity
      have hprod : ((2 * (m + 1) : ℝ) + 1) * (2 * ‖ac j.succ‖ * ‖ac 0‖ / vecNormSq ac) ≤
          ((2 * (m + 1) : ℝ) + 1) / Real.sqrt 2 := by
        calc ((2 * (m + 1) : ℝ) + 1) * (2 * ‖ac j.succ‖ * ‖ac 0‖ / vecNormSq ac)
            ≤ ((2 * (m + 1) : ℝ) + 1) * (1 / Real.sqrt 2) :=
              mul_le_mul_of_nonneg_left hratio hn1
          _ = ((2 * (m + 1) : ℝ) + 1) / Real.sqrt 2 := mul_one_div _ _
      dsimp only [ac] at hle hmul hprod ⊢
      linarith [hle, hmul, hprod]
    have hsin : (ampParam (2 * (m + 1)) j)⁻¹ = Real.sin (thetaParam (2 * (m + 1)) j) := by
      rw [ampParam_def, one_div, inv_inv]
    calc ‖vectorRationalRW (2 * (m + 1)) c j x 0‖ / ampParam (2 * (m + 1)) j
        ≤ (ampParam (2 * (m + 1)) j + ((2 * (m + 1) : ℝ) + 1) / Real.sqrt 2) /
            ampParam (2 * (m + 1)) j :=
          div_le_div_of_nonneg_right hbound ha_pos.le
      _ = 1 + ((2 * (m + 1) : ℝ) + 1) *
            Real.sin (thetaParam (2 * (m + 1)) j) / Real.sqrt 2 := by
          rw [add_div, div_self ha_pos.ne', ← hsin]; ring

public section

/-! ### 1. Polymeric $\mathcal{PT}$-Symmetry and Spacetime Global Extrema -/

/-- Every polymeric vector rational rogue wave with mirror-symmetric real weights
$\tilde{c}_{n-1-j} = \tilde{c}_j$ is $\mathcal{PT}$-symmetric. -/
theorem polymericParam_isPTSymmetric (n : ℕ) (ctilde : Fin n → ℝ)
    (hsym : ∀ j : Fin n, ctilde j.rev = ctilde j) :
    IsPTSymmetric n (vectorRationalRW n (polymericParam n ctilde)) := by
  refine vectorRationalRW_isPTSymmetric_of_extParity n ?_; ext i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · simp [polymericParam_zero, extParityOp_zero]
  · simp [polymericParam_succ, extParityOp_succ, hsym j]

/-- The Case A polymeric vector rational rogue wave is $\mathcal{PT}$-symmetric for all $n$. -/
theorem caseAParam_isPTSymmetric (n : ℕ) :
    IsPTSymmetric n (vectorRationalRW n (caseAParam n)) := by
  refine vectorRationalRW_isPTSymmetric_of_extParity n ?_; ext i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · simp [caseAParam_zero, extParityOp_zero]
  · simp [caseAParam_succ, extParityOp_succ]

/-- The Case B polymeric vector rational rogue wave for odd $n = 2m + 1$ is
$\mathcal{PT}$-symmetric. -/
theorem caseBOddParam_isPTSymmetric (m : ℕ) :
    IsPTSymmetric (2 * m + 1) (vectorRationalRW (2 * m + 1) (caseBOddParam m)) := by
  refine vectorRationalRW_isPTSymmetric_of_extParity (2 * m + 1) ?_; ext i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · simp [caseBOddParam_zero, extParityOp_zero]
  · have hrev : j.rev = ⟨m, by omega⟩ ↔ j = ⟨m, by omega⟩ := by
      simp only [Fin.ext_iff, Fin.val_rev]; omega
    rw [extParityOp_succ, caseBOddParam_succ, caseBOddParam_succ]
    by_cases hj : j = ⟨m, by omega⟩
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hj).elim,
        ite_eq_left_iff.mpr fun h ↦ (h (hrev.mpr hj)).elim]; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ (hj h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hj (hrev.mp h)).elim]; simp

/-- The Case B polymeric vector rational rogue wave for even $n = 2(m + 1)$ is
$\mathcal{PT}$-symmetric. -/
theorem caseBEvenParam_isPTSymmetric (m : ℕ) :
    IsPTSymmetric (2 * (m + 1)) (vectorRationalRW (2 * (m + 1)) (caseBEvenParam m)) := by
  refine vectorRationalRW_isPTSymmetric_of_extParity (2 * (m + 1)) ?_; ext i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · simp [caseBEvenParam_zero, extParityOp_zero]
  · have hrev : (j.rev = ⟨m, by omega⟩ ∨ j.rev = ⟨m + 1, by omega⟩) ↔
        (j = ⟨m, by omega⟩ ∨ j = ⟨m + 1, by omega⟩) := by
      simp only [Fin.ext_iff, Fin.val_rev]; omega
    rw [extParityOp_succ, caseBEvenParam_succ, caseBEvenParam_succ]
    by_cases hj : j = ⟨m, by omega⟩ ∨ j = ⟨m + 1, by omega⟩
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hj).elim,
        ite_eq_left_iff.mpr fun h ↦ (h (hrev.mpr hj)).elim]; simp [neg_div]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hj h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hj (hrev.mp h)).elim]; simp

/-- Universal spacetime global maximum of the collective amplitude ratio: for every $n \ge 1$,
$\mathbf{c} \in \mathbb{C}^{n+1}$, and $(x, t) \in \mathbb{R}^2$,
$|\mathbf{q}(x, t)| / |\mathbf{a}| \le Ra(n)$. -/
theorem collectiveAmpRatio_le_caseA {n : ℕ} (hn : 1 ≤ n) (c : Fin (n + 1) → ℂ) (x t : ℝ) :
    collectiveAmpRatio n c x t ≤ collectiveAmpRatio n (caseAParam n) 0 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hsum_a_pos : 0 < ∑ j : Fin n, ampParam n j :=
    Finset.sum_pos (fun j _ ↦ by rw [ampParam_def]; exact one_div_pos.mpr (sin_thetaParam_pos n j))
      Finset.univ_nonempty
  rw [caseA_collective_peak_ratio n hn, collectiveAmpRatio_def]
  let ac := (matrixA n x t).mulVec c
  by_cases hnorm0 : vecNormSq ac = 0
  · simp_rw [norm_vectorRationalRW_of_zero c _ x t hnorm0]; rw [div_self hsum_a_pos.ne']
    have hnonneg : 0 ≤ Real.sqrt n * ((n : ℝ) + 1) / ∑ j : Fin n, ampParam n j := by positivity
    linarith
  · have hnorm_pos : 0 < vecNormSq ac :=
      lt_of_le_of_ne (by rw [vecNormSq_def]; exact Finset.sum_nonneg fun _ _ ↦
        Complex.normSq_nonneg _) (Ne.symm hnorm0)
    have hnorm_split : vecNormSq ac = ‖ac 0‖ ^ 2 + ∑ j : Fin n, ‖ac j.succ‖ ^ 2 := by
      rw [vecNormSq_def, Fin.sum_univ_succ]; simp [Complex.normSq_eq_norm_sq]
    let A : ℝ := ‖ac 0‖; let B : ℝ := Real.sqrt (∑ j : Fin n, ‖ac j.succ‖ ^ 2)
    have hB_sq : B ^ 2 = ∑ j : Fin n, ‖ac j.succ‖ ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hcs : ∑ j : Fin n, ‖ac j.succ‖ ≤ Real.sqrt n * B :=
      sum_le_sqrt_mul_sq (fun j ↦ ‖ac j.succ‖)
    have h2AB : 2 * A * B ≤ vecNormSq ac := by
      rw [hnorm_split, ← hB_sq]; linarith [sq_nonneg (A - B)]
    have hsum_q : ∑ j : Fin n, ‖vectorRationalRW n c j x t‖ ≤
        (∑ j : Fin n, ampParam n j) + Real.sqrt n * ((n : ℝ) + 1) := by
      calc ∑ j : Fin n, ‖vectorRationalRW n c j x t‖
          ≤ ∑ j : Fin n, (ampParam n j + 2 * ((n : ℝ) + 1) * ‖ac j.succ‖ * A / vecNormSq ac) :=
            Finset.sum_le_sum fun j _ ↦ norm_vectorRationalRW_le c j x t hnorm_pos
        _ = (∑ j : Fin n, ampParam n j) +
              (2 * ((n : ℝ) + 1) * A / vecNormSq ac) * ∑ j : Fin n, ‖ac j.succ‖ := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]; congr 1
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ (∑ j : Fin n, ampParam n j) +
              (2 * ((n : ℝ) + 1) * A / vecNormSq ac) * (Real.sqrt n * B) := by gcongr
        _ = (∑ j : Fin n, ampParam n j) +
              Real.sqrt n * ((n : ℝ) + 1) * (2 * A * B / vecNormSq ac) := by ring
        _ ≤ (∑ j : Fin n, ampParam n j) + Real.sqrt n * ((n : ℝ) + 1) * 1 := by
            gcongr; exact (div_le_one hnorm_pos).mpr h2AB
        _ = (∑ j : Fin n, ampParam n j) + Real.sqrt n * ((n : ℝ) + 1) := by ring
    calc (∑ j : Fin n, ‖vectorRationalRW n c j x t‖) / (∑ j : Fin n, ampParam n j)
        ≤ ((∑ j : Fin n, ampParam n j) + Real.sqrt n * ((n : ℝ) + 1)) /
            (∑ j : Fin n, ampParam n j) := div_le_div_of_nonneg_right hsum_q hsum_a_pos.le
      _ = 1 + Real.sqrt n * ((n : ℝ) + 1) / (∑ j : Fin n, ampParam n j) := by
          rw [add_div, div_self hsum_a_pos.ne']

/-- Universal spacetime global maximum of the Case B odd middle component: for every
$m \in \mathbb{N}$, $\mathbf{c} \in \mathbb{C}^{2m+2}$, and $(x, t) \in \mathbb{R}^2$,
$|q_{m+1}(x,t)| / a_{m+1} \le (2m + 1) + 2$. -/
theorem caseB_odd_global_max (m : ℕ) (c : Fin ((2 * m + 1) + 1) → ℂ) (x t : ℝ) :
    ‖vectorRationalRW (2 * m + 1) c ⟨m, by omega⟩ x t‖ /
        ampParam (2 * m + 1) ⟨m, by omega⟩ ≤
      (2 * m + 1 : ℝ) + 2 := by
  let n : ℕ := 2 * m + 1; let j0 : Fin n := ⟨m, by omega⟩
  have htheta : thetaParam n j0 = Real.pi / 2 := by
    simp only [thetaParam_def, n, j0]; push_cast
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm]; ring
  have ha : ampParam n j0 = 1 := by simp [ampParam_def, htheta]
  rw [show (2 * m + 1 : ℝ) + 2 = (n : ℝ) + 2 by simp [n]]
  change ‖vectorRationalRW n c j0 x t‖ / ampParam n j0 ≤ (n : ℝ) + 2
  rw [ha, div_one]; let ac := (matrixA n x t).mulVec c
  by_cases hnorm0 : vecNormSq ac = 0
  · rw [norm_vectorRationalRW_of_zero c j0 x t hnorm0, ha]
    linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  · have hnorm_pos : 0 < vecNormSq ac :=
      lt_of_le_of_ne (by rw [vecNormSq_def]; exact Finset.sum_nonneg fun _ _ ↦
        Complex.normSq_nonneg _) (Ne.symm hnorm0)
    have hnorm_ge : ‖ac 0‖ ^ 2 + ‖ac j0.succ‖ ^ 2 ≤ vecNormSq ac := by
      rw [vecNormSq_def, Fin.sum_univ_succ]; simp only [Complex.normSq_eq_norm_sq]
      gcongr; exact Finset.single_le_sum (f := fun j : Fin n ↦ ‖ac j.succ‖ ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ j0)
    have hratio : 2 * ‖ac j0.succ‖ * ‖ac 0‖ / vecNormSq ac ≤ 1 :=
      (div_le_one hnorm_pos).mpr (by linarith [sq_nonneg (‖ac 0‖ - ‖ac j0.succ‖)])
    have hle := norm_vectorRationalRW_le c j0 x t hnorm_pos
    rw [ha] at hle
    calc ‖vectorRationalRW n c j0 x t‖
        ≤ 1 + ((n : ℝ) + 1) * (2 * ‖ac j0.succ‖ * ‖ac 0‖ / vecNormSq ac) := by
          have hmul : 2 * ((n : ℝ) + 1) * ‖ac j0.succ‖ * ‖ac 0‖ / vecNormSq ac =
              ((n : ℝ) + 1) * (2 * ‖ac j0.succ‖ * ‖ac 0‖ / vecNormSq ac) := by ring
          dsimp only [ac, n] at hle hmul ⊢
          linarith [hle, hmul]
      _ ≤ 1 + ((n : ℝ) + 1) * 1 := by gcongr
      _ = (n : ℝ) + 2 := by ring

/-! ### 2. Case B Even $t = 0$ Slice Maximum and Spacetime Origin-Maximum Counterexamples -/

/-- Sharp $t = 0$ slice maximum of the first middle component in Case B with even $n = 2(m + 1)$:
for every $\mathcal{PT}$-symmetric parameter vector $\mathbf{c}$
($\widehat{\mathcal{P}}\mathbf{c}^* = \mathbf{c}$) and every $x \in \mathbb{R}$,
$|q_m(x,0)| / a_m \le 1 + (n + 1)\sin(\theta_m)/\sqrt{2}$, attained at $x = 0$ by
`caseBEvenParam m` (`v48.tex`, lines 243, 261–262; see `README.md#formalization-notes` §2). -/
theorem caseB_even_time_zero_max (m : ℕ) {c : Fin ((2 * (m + 1)) + 1) → ℂ}
    (hc : extParityOp (2 * (m + 1)) (fun i ↦ star (c i)) = c) (x : ℝ) :
    ‖vectorRationalRW (2 * (m + 1)) c ⟨m, by omega⟩ x 0‖ /
        ampParam (2 * (m + 1)) ⟨m, by omega⟩ ≤
      1 + ((2 * (m + 1) : ℝ) + 1) *
        Real.sin (thetaParam (2 * (m + 1)) ⟨m, by omega⟩) / Real.sqrt 2 := by
  refine caseB_even_slice_bound m hc ⟨m, by omega⟩ ?_ x
  simp only [ne_eq, Fin.ext_iff, Fin.val_rev]; omega

/-- Sharp $t = 0$ slice maximum of the second middle component $q_{m+1}$ in Case B with even
$n = 2(m + 1)$ (`v48.tex`, lines 261–262; see `README.md#formalization-notes` §2). -/
theorem caseB_even_time_zero_max_succ (m : ℕ) {c : Fin ((2 * (m + 1)) + 1) → ℂ}
    (hc : extParityOp (2 * (m + 1)) (fun i ↦ star (c i)) = c) (x : ℝ) :
    ‖vectorRationalRW (2 * (m + 1)) c ⟨m + 1, by omega⟩ x 0‖ /
        ampParam (2 * (m + 1)) ⟨m + 1, by omega⟩ ≤
      1 + ((2 * (m + 1) : ℝ) + 1) *
        Real.sin (thetaParam (2 * (m + 1)) ⟨m, by omega⟩) / Real.sqrt 2 := by
  have hrev : (⟨m + 1, by omega⟩ : Fin (2 * (m + 1))).rev = ⟨m, by omega⟩ := by
    ext; simp [Fin.val_rev]; omega
  have hbound := caseB_even_slice_bound m hc ⟨m + 1, by omega⟩ (by
    simp only [ne_eq, Fin.ext_iff, Fin.val_rev]; omega) x
  have hamp : ampParam (2 * (m + 1)) ⟨m + 1, by omega⟩ =
      ampParam (2 * (m + 1)) ⟨m, by omega⟩ := by
    have h0 := congrArg (ampParam (2 * (m + 1))) hrev
    rwa [ampParam_rev] at h0
  have hsin : Real.sin (thetaParam (2 * (m + 1)) ⟨m + 1, by omega⟩) =
      Real.sin (thetaParam (2 * (m + 1)) ⟨m, by omega⟩) := by
    have h0 := congrArg (fun j ↦ Real.sin (thetaParam (2 * (m + 1)) j)) hrev
    rwa [thetaParam_rev, Real.sin_pi_sub] at h0
  rw [hamp]; rw [hamp, hsin] at hbound; exact hbound

/-- Over all $\mathcal{PT}$-symmetric polymeric parameter vectors (`polymericParam` with
mirror-symmetric weights), `caseBEvenParam m` attains the exact origin maximum of the middle
components (`v48.tex`, line 261–262; see `README.md#formalization-notes` §2). -/
theorem caseB_even_polymeric_origin_max (m : ℕ) (ctilde : Fin (2 * (m + 1)) → ℝ)
    (hsym : ∀ j : Fin (2 * (m + 1)), ctilde j.rev = ctilde j) :
    ‖vectorRationalRW (2 * (m + 1)) (polymericParam (2 * (m + 1)) ctilde)
        ⟨m, by omega⟩ 0 0‖ / ampParam (2 * (m + 1)) ⟨m, by omega⟩ ≤
      ‖vectorRationalRW (2 * (m + 1)) (caseBEvenParam m) ⟨m, by omega⟩ 0 0‖ /
        ampParam (2 * (m + 1)) ⟨m, by omega⟩ := by
  have hc : extParityOp (2 * (m + 1))
      (fun i ↦ star (polymericParam (2 * (m + 1)) ctilde i)) =
      polymericParam (2 * (m + 1)) ctilde := by
    ext i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · simp [polymericParam_zero, extParityOp_zero]
    · simp [polymericParam_succ, extParityOp_succ, hsym j]
  have hslice := caseB_even_time_zero_max m hc 0
  have hpeak := congrArg norm (caseB_even_middle_peak m)
  have ha_pos : 0 < ampParam (2 * (m + 1)) ⟨m, by omega⟩ := by
    rw [ampParam_def]; exact one_div_pos.mpr (sin_thetaParam_pos _ _)
  have hrhs_pos : 0 ≤ 1 + ((2 * (m + 1) : ℝ) + 1) *
      Real.sin (thetaParam (2 * (m + 1)) ⟨m, by omega⟩) / Real.sqrt 2 := by
    have : 0 ≤ ((2 * (m + 1) : ℝ) + 1) *
        Real.sin (thetaParam (2 * (m + 1)) ⟨m, by omega⟩) / Real.sqrt 2 :=
      div_nonneg (mul_nonneg (by positivity) (sin_thetaParam_pos _ _).le) (by positivity)
    linarith
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha_pos.le,
    Complex.norm_real, Real.norm_of_nonneg hrhs_pos] at hpeak
  linarith

/-- Counterexample refuting the spacetime origin-maximum claim for Case B with even $n$
(`v48.tex:243,261-262`, Fig. 2(d)): at $n = 2$, component $q_0$ strictly exceeds its $(0,0)$
amplitude at $(x, t) = (0, -1/64)$. See `README.md#formalization-notes` §2. -/
theorem caseB_even_origin_not_max :
    ‖vectorRationalRW 2 (caseBEvenParam 0) ⟨0, by decide⟩ 0 0‖ <
      ‖vectorRationalRW 2 (caseBEvenParam 0) ⟨0, by decide⟩ 0 (-1 / 64)‖ := by
  let j0 : Fin 2 := ⟨0, by decide⟩
  let j1 : Fin 2 := ⟨1, by decide⟩
  let r : ℝ := Real.sqrt 2
  let s : ℝ := Real.sqrt 3
  let ri : ℝ := r / 2
  let si : ℝ := s / 3
  let rsi : ℝ := r * s / 6
  have hr2 : r * r = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2 : s * s = 3 := Real.mul_self_sqrt (by norm_num)
  have hs_ne : s ≠ 0 := by positivity
  have hri : r * ri = 1 := by dsimp only [ri]; linarith
  have hth0 : thetaParam 2 j0 = Real.pi / 3 := by
    rw [thetaParam_def]; dsimp only [j0]; push_cast; ring
  have hsin0 : Real.sin (thetaParam 2 j0) = s / 2 := by
    rw [hth0, Real.sin_pi_div_three]
  have hcos0 : Real.cos (thetaParam 2 j0) = 1 / 2 := by
    rw [hth0, Real.cos_pi_div_three]
  have ha0 : ampParam 2 j0 = 2 * si := by
    rw [ampParam_def, hsin0]; dsimp only [si]; field_simp [hs_ne]; nlinarith [hs2]
  have ha1 : ampParam 2 j1 = 2 * si := by
    rw [show j1 = j0.rev from rfl, ampParam_rev, ha0]
  have hk0 : waveNumParam 2 j0 = si := by
    rw [waveNumParam_def, hcos0, hsin0]; dsimp only [si]; field_simp [hs_ne]; nlinarith [hs2]
  have hk1 : waveNumParam 2 j1 = -si := by
    rw [show j1 = j0.rev from rfl, waveNumParam_rev, hk0]
  have ha0_pos : 0 < ampParam 2 j0 := by
    rw [ampParam_def]; exact one_div_pos.mpr (sin_thetaParam_pos 2 j0)
  have hA_eq : matrixA 2 0 (-1 / 64) =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) + ((1 / 64 : ℝ) : ℂ) • matrixB 2 +
        (((1 / 8192 : ℝ) : ℂ) - Complex.I * ((1 / 128 : ℝ) : ℂ)) •
          (matrixB 2 * matrixB 2) := by
    have hB3 : matrixB 2 ^ 3 = 0 := matrixB_pow_succ_eq_zero 2
    have hB4 : matrixB 2 ^ 4 = 0 := by rw [pow_succ, hB3, Matrix.zero_mul]
    have hB2 : matrixB 2 ^ 2 = matrixB 2 * matrixB 2 := sq _
    rw [matrixA_def]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      show (2 : ℕ) + 2 * (2 / 2) = 4 by decide, show (1 : ℕ) + 2 * (2 / 2) = 3 by decide,
      show (0 : ℕ) + 2 * (2 / 2) = 2 by decide, show (2 : ℕ) / 2 = 1 by decide,
      hB3, hB4, hB2, smul_zero, add_zero, zero_add, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
      Nat.cast_ofNat, mul_one, one_mul, div_one, Complex.ofReal_zero, mul_zero, one_smul]
    rw [add_right_comm 1 _ ((0 - ((-1 / 64 : ℝ) : ℂ)) • matrixB 2),
      add_assoc (1 + (0 - ((-1 / 64 : ℝ) : ℂ)) • matrixB 2), ← add_smul]
    have h_lin : (0 - ((-1 / 64 : ℝ) : ℂ)) = ((1 / 64 : ℝ) : ℂ) := by push_cast; ring
    have h_quad : Complex.I * ((-1 / 64 : ℝ) : ℂ) / 2 + (0 - ((-1 / 64 : ℝ) : ℂ)) ^ 2 / 2 =
        ((1 / 8192 : ℝ) : ℂ) - Complex.I * ((1 / 128 : ℝ) : ℂ) := by push_cast; ring
    rw [h_quad, h_lin]
  let c := caseBEvenParam 0
  let Bc := (matrixB 2).mulVec c
  let B2c := (matrixB 2).mulVec Bc
  have hI_ri : Complex.I / (r : ℂ) = Complex.I * (ri : ℂ) := by
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hriC : (r : ℂ) * (ri : ℂ) = 1 := by exact_mod_cast hri
    calc Complex.I / (r : ℂ) = Complex.I * ((ri : ℂ) * (r : ℂ)) / (r : ℂ) := by
          rw [mul_comm (ri : ℂ), hriC, mul_one]
      _ = Complex.I * (ri : ℂ) := by rw [← mul_assoc, mul_div_cancel_right₀ _ hrC]
  have hc0 : c 0 = 1 := caseBEvenParam_zero 0
  have hc1 : c 1 = Complex.I * (ri : ℂ) := by
    change caseBEvenParam 0 (0 : Fin 2).succ = _
    rw [caseBEvenParam_succ]; split_ifs with h
    · exact hI_ri
    · exact absurd (Or.inl rfl) h
  have hc2 : c 2 = Complex.I * (ri : ℂ) := by
    change caseBEvenParam 0 (1 : Fin 2).succ = _
    rw [caseBEvenParam_succ]; split_ifs with h
    · exact hI_ri
    · exact absurd (Or.inr rfl) h
  have hsi_ri : si * ri = rsi := by dsimp only [si, ri, rsi]; ring
  have hsi_sq : si * si = 1 / 3 := by dsimp only [si]; nlinarith [hs2]
  have hsi_rsi : si * rsi = ri / 3 := by
    rw [show si * rsi = r * (s * s) / 18 by dsimp only [si, rsi]; ring, hs2]
    dsimp only [ri]; ring
  have hBc0 : Bc 0 = Complex.I * ((2 + 4 * rsi : ℝ) : ℂ) := by
    dsimp only [Bc, Matrix.mulVec, dotProduct]; rw [Fin.sum_univ_three]
    rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
      show (2 : Fin 3) = (1 : Fin 2).succ from rfl,
      matrixB_zero_zero, matrixB_zero_succ, matrixB_zero_succ]
    change Complex.I * (2 : ℂ) * c 0 + (ampParam 2 j0 : ℂ) * c 1 +
      (ampParam 2 j1 : ℂ) * c 2 = _
    rw [hc0, hc1, hc2, ha0, ha1]; push_cast
    linear_combination 4 * Complex.I * (by exact_mod_cast hsi_ri : (si : ℂ) * (ri : ℂ) = rsi)
  have hBc1 : Bc 1 = ((2 * si + ri : ℝ) : ℂ) - Complex.I * (rsi : ℂ) := by
    dsimp only [Bc, Matrix.mulVec, dotProduct]; rw [Fin.sum_univ_three]
    rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
      show (2 : Fin 3) = (1 : Fin 2).succ from rfl,
      matrixB_succ_zero, matrixB_succ_succ, matrixB_succ_succ]
    change (ampParam 2 j0 : ℂ) * c 0 + (-Complex.I - (waveNumParam 2 j0 : ℂ)) * c 1 +
      0 * c 2 = _
    rw [zero_mul, add_zero, hc0, hc1, ha0, hk0]; push_cast; ring_nf; rw [Complex.I_sq]
    linear_combination -Complex.I * (by exact_mod_cast hsi_ri : (si : ℂ) * (ri : ℂ) = rsi)
  have hBc2 : Bc 2 = ((2 * si + ri : ℝ) : ℂ) + Complex.I * (rsi : ℂ) := by
    dsimp only [Bc, Matrix.mulVec, dotProduct]; rw [Fin.sum_univ_three]
    rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
      show (2 : Fin 3) = (1 : Fin 2).succ from rfl,
      matrixB_succ_zero, matrixB_succ_succ, matrixB_succ_succ]
    change (ampParam 2 j1 : ℂ) * c 0 + 0 * c 1 +
      (-Complex.I - (waveNumParam 2 j1 : ℂ)) * c 2 = _
    rw [zero_mul, add_zero, hc0, hc2, ha1, hk1]; push_cast; ring_nf; rw [Complex.I_sq]
    linear_combination Complex.I * (by exact_mod_cast hsi_ri : (si : ℂ) * (ri : ℂ) = rsi)
  have hB2c0 : B2c 0 = ((-4 / 3 - 4 * rsi : ℝ) : ℂ) := by
    dsimp only [B2c, Matrix.mulVec, dotProduct]; rw [Fin.sum_univ_three]
    rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
      show (2 : Fin 3) = (1 : Fin 2).succ from rfl,
      matrixB_zero_zero, matrixB_zero_succ, matrixB_zero_succ]
    change Complex.I * 2 * Bc 0 + (ampParam 2 j0 : ℂ) * Bc 1 + (ampParam 2 j1 : ℂ) * Bc 2 = _
    rw [hBc0, hBc1, hBc2, ha0, ha1]; push_cast; ring_nf; rw [Complex.I_sq]
    have h1 : (si : ℂ) * (ri : ℂ) = (rsi : ℂ) := by exact_mod_cast hsi_ri
    have h2 : (si : ℂ) ^ 2 = (1 / 3 : ℂ) := by
      rw [sq, ← Complex.ofReal_mul, hsi_sq]; push_cast; rfl
    linear_combination 4 * h1 + 8 * h2
  let b1r : ℝ := -2 / 3 - 2 * rsi
  let b1i : ℝ := 2 * si + 2 * ri
  let b2r : ℝ := 2 / 3 + 2 * rsi
  have hB2c1 : B2c 1 = (b1r : ℂ) + Complex.I * (b1i : ℂ) := by
    dsimp only [B2c, Matrix.mulVec, dotProduct]; rw [Fin.sum_univ_three]
    rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
      show (2 : Fin 3) = (1 : Fin 2).succ from rfl,
      matrixB_succ_zero, matrixB_succ_succ, matrixB_succ_succ]
    change (ampParam 2 j0 : ℂ) * Bc 0 + (-Complex.I - (waveNumParam 2 j0 : ℂ)) * Bc 1 +
      0 * Bc 2 = _
    rw [zero_mul, add_zero, hBc0, hBc1, ha0, hk0]
    dsimp only [b1r, b1i]; push_cast; ring_nf; rw [Complex.I_sq]
    have h1 : (si : ℂ) * (ri : ℂ) = (rsi : ℂ) := by exact_mod_cast hsi_ri
    have h2 : (si : ℂ) ^ 2 = (1 / 3 : ℂ) := by
      rw [sq, ← Complex.ofReal_mul, hsi_sq]; push_cast; rfl
    have h3 : (si : ℂ) * (rsi : ℂ) = (ri : ℂ) / 3 := by exact_mod_cast hsi_rsi
    linear_combination 9 * Complex.I * h3 - h1 - 2 * h2
  have hB2c2 : B2c 2 = (b2r : ℂ) + Complex.I * (b1i : ℂ) := by
    dsimp only [B2c, Matrix.mulVec, dotProduct]; rw [Fin.sum_univ_three]
    rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
      show (2 : Fin 3) = (1 : Fin 2).succ from rfl,
      matrixB_succ_zero, matrixB_succ_succ, matrixB_succ_succ]
    change (ampParam 2 j1 : ℂ) * Bc 0 + 0 * Bc 1 +
      (-Complex.I - (waveNumParam 2 j1 : ℂ)) * Bc 2 = _
    rw [zero_mul, add_zero, hBc0, hBc2, ha1, hk1]
    dsimp only [b2r, b1i]; push_cast; ring_nf; rw [Complex.I_sq]
    have h1 : (si : ℂ) * (ri : ℂ) = (rsi : ℂ) := by exact_mod_cast hsi_ri
    have h2 : (si : ℂ) ^ 2 = (1 / 3 : ℂ) := by
      rw [sq, ← Complex.ofReal_mul, hsi_sq]; push_cast; rfl
    have h3 : (si : ℂ) * (rsi : ℂ) = (ri : ℂ) / 3 := by exact_mod_cast hsi_rsi
    linear_combination 9 * Complex.I * h3 + h1 + 2 * h2
  let ac := (matrixA 2 0 (-1 / 64)).mulVec c
  have hac_eq : ac = c + ((1 / 64 : ℝ) : ℂ) • Bc +
      (((1 / 8192 : ℝ) : ℂ) - Complex.I * ((1 / 128 : ℝ) : ℂ)) • B2c := by
    dsimp only [ac]; rw [hA_eq, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  let ac0_re : ℝ := 1 - 1 / 8192 * (4 / 3 + 4 * rsi)
  let ac0_im : ℝ := 1 / 64 * (2 + 4 * rsi) + 1 / 128 * (4 / 3 + 4 * rsi)
  let ac1_re : ℝ := 1 / 64 * (2 * si + ri) + 1 / 8192 * b1r + 1 / 128 * b1i
  let ac1_im : ℝ := ri - 1 / 64 * rsi + 1 / 8192 * b1i - 1 / 128 * b1r
  let ac2_re : ℝ := 1 / 64 * (2 * si + ri) + 1 / 8192 * b2r + 1 / 128 * b1i
  let ac2_im : ℝ := ri + 1 / 64 * rsi + 1 / 8192 * b1i - 1 / 128 * b2r
  have hac0 : ac 0 = (ac0_re : ℂ) + Complex.I * (ac0_im : ℂ) := by
    rw [hac_eq]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hc0, hBc0, hB2c0]
    dsimp only [ac0_re, ac0_im]; push_cast; ring
  have hac1 : ac 1 = (ac1_re : ℂ) + Complex.I * (ac1_im : ℂ) := by
    rw [hac_eq]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hc1, hBc1, hB2c1]; dsimp only [ac1_re, ac1_im]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hac2 : ac 2 = (ac2_re : ℂ) + Complex.I * (ac2_im : ℂ) := by
    rw [hac_eq]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hc2, hBc2, hB2c2]; dsimp only [ac2_re, ac2_im]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hr_lo : (1414 / 1000 : ℝ) < r :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  have hr_hi : r < 1415 / 1000 :=
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  have hs_lo : (1732 / 1000 : ℝ) < s :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  have hs_hi : s < 1733 / 1000 :=
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  have hri_lo : (707 / 1000 : ℝ) < ri := by dsimp only [ri]; linarith only [hr_lo]
  have hri_hi : ri < 7075 / 10000 := by dsimp only [ri]; linarith only [hr_hi]
  have hsi_lo : (5773 / 10000 : ℝ) < si := by dsimp only [si]; linarith only [hs_lo]
  have hsi_hi : si < 5777 / 10000 := by dsimp only [si]; linarith only [hs_hi]
  have hrs_lo : (1414 / 1000 : ℝ) * (1732 / 1000) < r * s :=
    mul_lt_mul'' hr_lo hs_lo (by norm_num) (by norm_num)
  have hrs_hi : r * s < (1415 / 1000 : ℝ) * (1733 / 1000) :=
    mul_lt_mul'' hr_hi hs_hi (by positivity) (by positivity)
  have hrsi_lo : (4081 / 10000 : ℝ) < rsi := by dsimp only [rsi]; linarith only [hrs_lo]
  have hrsi_hi : rsi < 4088 / 10000 := by dsimp only [rsi]; linarith only [hrs_hi]
  have hac0_re_lo : (9996 / 10000 : ℝ) < ac0_re := by dsimp only [ac0_re]; linarith only [hrsi_hi]
  have hac0_re_hi : ac0_re < 9997 / 10000 := by dsimp only [ac0_re]; linarith only [hrsi_lo]
  have hac0_im_lo : (799 / 10000 : ℝ) < ac0_im := by dsimp only [ac0_im]; linarith only [hrsi_lo]
  have hac0_im_hi : ac0_im < 801 / 10000 := by dsimp only [ac0_im]; linarith only [hrsi_hi]
  have hac1_re_lo : (489 / 10000 : ℝ) < ac1_re := by
    dsimp only [ac1_re, b1r, b1i]; linarith only [hsi_lo, hri_lo, hrsi_hi]
  have hac1_re_hi : ac1_re < 491 / 10000 := by
    dsimp only [ac1_re, b1r, b1i]; linarith only [hsi_hi, hri_hi, hrsi_lo]
  have hac1_im_lo : (7125 / 10000 : ℝ) < ac1_im := by
    dsimp only [ac1_im, b1r, b1i]; linarith only [hsi_lo, hri_lo, hrsi_lo, hrsi_hi]
  have hac1_im_hi : ac1_im < 7131 / 10000 := by
    dsimp only [ac1_im, b1r, b1i]; linarith only [hsi_hi, hri_hi, hrsi_lo, hrsi_hi]
  have hac2_re_lo : (493 / 10000 : ℝ) < ac2_re := by
    dsimp only [ac2_re, b2r, b1i]; linarith only [hsi_lo, hri_lo, hrsi_lo]
  have hac2_re_hi : ac2_re < 494 / 10000 := by
    dsimp only [ac2_re, b2r, b1i]; linarith only [hsi_hi, hri_hi, hrsi_hi]
  have hac2_im_lo : (7020 / 10000 : ℝ) < ac2_im := by
    dsimp only [ac2_im, b2r, b1i]; linarith only [hsi_lo, hri_lo, hrsi_lo, hrsi_hi]
  have hac2_im_hi : ac2_im < 7027 / 10000 := by
    dsimp only [ac2_im, b2r, b1i]; linarith only [hsi_hi, hri_hi, hrsi_lo, hrsi_hi]
  have h0r_sq_lo : (9996 / 10000 : ℝ) ^ 2 < ac0_re ^ 2 :=
    pow_lt_pow_left₀ hac0_re_lo (by norm_num) (by norm_num)
  have h0r_sq_hi : ac0_re ^ 2 < (9997 / 10000 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hac0_re_hi (by linarith only [hac0_re_lo]) (by norm_num)
  have h0i_sq_lo : (799 / 10000 : ℝ) ^ 2 < ac0_im ^ 2 :=
    pow_lt_pow_left₀ hac0_im_lo (by norm_num) (by norm_num)
  have h0i_sq_hi : ac0_im ^ 2 < (801 / 10000 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hac0_im_hi (by linarith only [hac0_im_lo]) (by norm_num)
  have h1r_sq_lo : (489 / 10000 : ℝ) ^ 2 < ac1_re ^ 2 :=
    pow_lt_pow_left₀ hac1_re_lo (by norm_num) (by norm_num)
  have h1r_sq_hi : ac1_re ^ 2 < (491 / 10000 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hac1_re_hi (by linarith only [hac1_re_lo]) (by norm_num)
  have h1i_sq_lo : (7125 / 10000 : ℝ) ^ 2 < ac1_im ^ 2 :=
    pow_lt_pow_left₀ hac1_im_lo (by norm_num) (by norm_num)
  have h1i_sq_hi : ac1_im ^ 2 < (7131 / 10000 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hac1_im_hi (by linarith only [hac1_im_lo]) (by norm_num)
  have h2r_sq_lo : (493 / 10000 : ℝ) ^ 2 < ac2_re ^ 2 :=
    pow_lt_pow_left₀ hac2_re_lo (by norm_num) (by norm_num)
  have h2r_sq_hi : ac2_re ^ 2 < (494 / 10000 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hac2_re_hi (by linarith only [hac2_re_lo]) (by norm_num)
  have h2i_sq_lo : (7020 / 10000 : ℝ) ^ 2 < ac2_im ^ 2 :=
    pow_lt_pow_left₀ hac2_im_lo (by norm_num) (by norm_num)
  have h2i_sq_hi : ac2_im ^ 2 < (7027 / 10000 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hac2_im_hi (by linarith only [hac2_im_lo]) (by norm_num)
  let D : ℝ := vecNormSq ac
  have hD_eq : D = (ac0_re ^ 2 + ac0_im ^ 2) + (ac1_re ^ 2 + ac1_im ^ 2) +
      (ac2_re ^ 2 + ac2_im ^ 2) := by
    dsimp only [D]; rw [vecNormSq_def, Fin.sum_univ_three, hac0, hac1, hac2]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  have hD_lo : (20108 / 10000 : ℝ) < D := by
    rw [hD_eq]; linarith only [h0r_sq_lo, h0i_sq_lo, h1r_sq_lo, h1i_sq_lo, h2r_sq_lo, h2i_sq_lo]
  have hD_hi : D < 2013 / 1000 := by
    rw [hD_eq]; linarith only [h0r_sq_hi, h0i_sq_hi, h1r_sq_hi, h1i_sq_hi, h2r_sq_hi, h2i_sq_hi]
  let p_re : ℝ := ac1_re * ac0_re + ac1_im * ac0_im
  let p_im : ℝ := ac1_im * ac0_re - ac1_re * ac0_im
  have hp10 : (489 / 10000 : ℝ) * (9996 / 10000) < ac1_re * ac0_re :=
    mul_lt_mul'' hac1_re_lo hac0_re_lo (by norm_num) (by norm_num)
  have hp1i : (7125 / 10000 : ℝ) * (799 / 10000) < ac1_im * ac0_im :=
    mul_lt_mul'' hac1_im_lo hac0_im_lo (by norm_num) (by norm_num)
  have hp_re_lo : (105 / 1000 : ℝ) < p_re := by
    dsimp only [p_re]; linarith only [hp10, hp1i]
  have hq10 : (7125 / 10000 : ℝ) * (9996 / 10000) < ac1_im * ac0_re :=
    mul_lt_mul'' hac1_im_lo hac0_re_lo (by norm_num) (by norm_num)
  have hq1i : ac1_re * ac0_im < (491 / 10000 : ℝ) * (801 / 10000) :=
    mul_lt_mul'' hac1_re_hi hac0_im_hi
      (by linarith only [hac1_re_lo]) (by linarith only [hac0_im_lo])
  have hp_im_lo : (708 / 1000 : ℝ) < p_im := by
    dsimp only [p_im]; linarith only [hq10, hq1i]
  let N_re : ℝ := D + 3 * s * p_im
  let N_im : ℝ := -(3 * s * p_re)
  have hsp_im : (1732 / 1000 : ℝ) * (708 / 1000) < s * p_im :=
    mul_lt_mul'' hs_lo hp_im_lo (by norm_num) (by norm_num)
  have hsp_re : (1732 / 1000 : ℝ) * (105 / 1000) < s * p_re :=
    mul_lt_mul'' hs_lo hp_re_lo (by norm_num) (by norm_num)
  have hN_re_lo : (5689 / 1000 : ℝ) < N_re := by
    dsimp only [N_re]; linarith only [hD_lo, hsp_im]
  have hN_im_lo : (545 / 1000 : ℝ) < -N_im := by
    dsimp only [N_im]; linarith only [hsp_re]
  have hNre2 : (5689 / 1000 : ℝ) ^ 2 < N_re ^ 2 :=
    pow_lt_pow_left₀ hN_re_lo (by norm_num) (by norm_num)
  have hNim2 : (545 / 1000 : ℝ) ^ 2 < N_im ^ 2 := by
    rw [← neg_sq N_im]
    exact pow_lt_pow_left₀ hN_im_lo (by norm_num) (by norm_num)
  have hNsq_lo : (3266 / 100 : ℝ) < N_re ^ 2 + N_im ^ 2 := by linarith only [hNre2, hNim2]
  have hrhs_hi : (35 / 8 + 3 * r * s / 2) * D ^ 2 < 3264 / 100 := by
    have hD2_hi : D ^ 2 < (2013 / 1000 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hD_hi (by linarith only [hD_lo]) (by norm_num)
    have hcoef_hi :
        35 / 8 + 3 * r * s / 2 < 35 / 8 + 3 * ((1415 / 1000 : ℝ) * (1733 / 1000)) / 2 := by
      linarith only [hrs_hi]
    have hmul : (35 / 8 + 3 * r * s / 2) * D ^ 2 <
        (35 / 8 + 3 * ((1415 / 1000 : ℝ) * (1733 / 1000)) / 2) * (2013 / 1000 : ℝ) ^ 2 :=
      mul_lt_mul'' hcoef_hi hD2_hi (by positivity) (by positivity)
    linarith only [hmul]
  have hpeak0 : ‖vectorRationalRW 2 c j0 0 0‖ / ampParam 2 j0 = 1 + 3 * r * s / 4 := by
    have hpeak := congrArg norm (caseB_even_middle_peak 0)
    have hsin_nn : 0 ≤ Real.sin (thetaParam (2 * (0 + 1)) ⟨0, by omega⟩) :=
      (sin_thetaParam_pos _ _).le
    change ‖vectorRationalRW 2 c j0 0 0 / (ampParam 2 j0 : ℂ)‖ = _ at hpeak
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha0_pos.le, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)] at hpeak
    have h3 : (2 * (((0 : ℕ) : ℝ) + 1) + 1) = 3 := by norm_num
    rw [h3, show thetaParam (2 * (0 + 1)) ⟨0, by omega⟩ = thetaParam 2 j0 from rfl,
      hsin0] at hpeak
    rw [hpeak]
    have hr_ne : r ≠ 0 := by positivity
    change 1 + 3 * (s / 2) / r = 1 + 3 * r * s / 4
    have hrsq : r * r = 2 := hr2
    field_simp [hr_ne]; linear_combination -6 * s * hrsq
  have hLHS_sq : (‖vectorRationalRW 2 c j0 0 0‖ / ampParam 2 j0) ^ 2 = 35 / 8 + 3 * r * s / 2 := by
    rw [hpeak0]; ring_nf
    rw [show r ^ 2 = 2 from Real.sq_sqrt (by norm_num),
      show s ^ 2 = 3 from Real.sq_sqrt (by norm_num)]
    ring
  have hRHS_sq : (‖vectorRationalRW 2 c j0 0 (-1 / 64)‖ / ampParam 2 j0) ^ 2 =
      (N_re ^ 2 + N_im ^ 2) / D ^ 2 := by
    have h6a : 2 * Complex.I * ((2 : ℂ) + 1) / (ampParam 2 j0 : ℂ) = 3 * Complex.I * (s : ℂ) := by
      have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      have haC : (ampParam 2 j0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0_pos.ne'
      rw [ha0]; dsimp only [si]; push_cast; field_simp [haC, hsC]
      have hs2C : (s : ℂ) ^ 2 = 3 := by
        rw [sq, ← Complex.ofReal_mul, hs2]; push_cast; rfl
      rw [hs2C]; ring
    have hac1_star : ac 1 * star (ac 0) = (p_re : ℂ) + Complex.I * (p_im : ℂ) := by
      rw [hac1, hac0]
      simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      dsimp only [p_re, p_im]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    have hnum_eq : ((D : ℂ) - (3 * Complex.I * (s : ℂ)) * (ac 1 * star (ac 0))) =
        (N_re : ℂ) + Complex.I * (N_im : ℂ) := by
      rw [hac1_star]; dsimp only [N_re, N_im]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    have hDC : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith only [hD_lo])
    have haC : (ampParam 2 j0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0_pos.ne'
    have hratio_eq : vectorRationalRW 2 c j0 0 (-1 / 64) / (ampParam 2 j0 : ℂ) =
        Complex.exp (Complex.I * (cwPhase (waveNumParam 2 j0)
          (cwFrequency (ampParam 2) (waveNumParam 2) j0) 0 (-1 / 64) : ℂ)) *
          (((N_re : ℂ) + Complex.I * (N_im : ℂ)) / (D : ℂ)) := by
      rw [vectorRationalRW_def]; dsimp only
      rw [bgBackground_def, cwBackground_def, mul_assoc (ampParam 2 j0 : ℂ),
        mul_div_cancel_left₀ _ haC]
      congr 1
      change (1 : ℂ) - 2 * Complex.I * ((2 : ℂ) + 1) / (ampParam 2 j0 : ℂ) *
          (ac 1 * star (ac 0)) / (D : ℂ) = _
      rw [h6a, ← hnum_eq, one_sub_div hDC]
    have hexp_norm : ‖Complex.exp (Complex.I * (cwPhase (waveNumParam 2 j0)
        (cwFrequency (ampParam 2) (waveNumParam 2) j0) 0 (-1 / 64) : ℂ))‖ = 1 := by
      rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I _
    rw [← Real.norm_of_nonneg ha0_pos.le, ← Complex.norm_real, ← norm_div, hratio_eq, norm_mul,
      hexp_norm, one_mul, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (by linarith only [hD_lo]), div_pow, ← Complex.normSq_eq_norm_sq]
    congr 1
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  have hsq_lt : (‖vectorRationalRW 2 c j0 0 0‖ / ampParam 2 j0) ^ 2 <
      (‖vectorRationalRW 2 c j0 0 (-1 / 64)‖ / ampParam 2 j0) ^ 2 := by
    rw [hLHS_sq, hRHS_sq, lt_div_iff₀ (by positivity)]; linarith only [hrhs_hi, hNsq_lo]
  have hdiv_lt : ‖vectorRationalRW 2 c j0 0 0‖ / ampParam 2 j0 <
      ‖vectorRationalRW 2 c j0 0 (-1 / 64)‖ / ampParam 2 j0 :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
  exact (div_lt_div_iff_of_pos_right ha0_pos).mp hdiv_lt

/-- Symmetric counterexample for the second middle component $q_1$ at $n = 2$, $(x, t) =
(0, 1/64)$, deduced by $\mathcal{PT}$-symmetry (`v48.tex:243,261-262`). -/
theorem caseB_even_origin_not_max_succ :
    ‖vectorRationalRW 2 (caseBEvenParam 0) ⟨1, by decide⟩ 0 0‖ <
      ‖vectorRationalRW 2 (caseBEvenParam 0) ⟨1, by decide⟩ 0 (1 / 64)‖ := by
  have hpt := caseBEvenParam_isPTSymmetric 0
  have h0 : ‖vectorRationalRW 2 (caseBEvenParam 0) ⟨1, by decide⟩ 0 0‖ =
      ‖vectorRationalRW 2 (caseBEvenParam 0) ⟨0, by decide⟩ 0 0‖ := by
    have h := congrArg norm (hpt ⟨0, by decide⟩ 0 0)
    simpa [ptOp_apply] using h
  have ht : ‖vectorRationalRW 2 (caseBEvenParam 0) ⟨1, by decide⟩ 0 (1 / 64)‖ =
      ‖vectorRationalRW 2 (caseBEvenParam 0) ⟨0, by decide⟩ 0 (-1 / 64)‖ := by
    have h := congrArg norm (hpt ⟨0, by decide⟩ 0 (-1 / 64))
    have hneg : (-(-1 / 64 : ℝ)) = 1 / 64 := by norm_num
    rw [ptOp_apply, norm_star, hneg] at h
    exact h
  rw [h0, ht]; exact caseB_even_origin_not_max

/-! ### 3. Exact Asymptotic Growth Order $Ra(n) = \Theta(\sqrt{n}/\ln n)$ -/

/-- Upper asymptotic bound $Ra(n) = O(\sqrt{n}/\ln n)$ as $n \to \infty$. -/
theorem caseA_ra_isBigO :
    (fun n : ℕ ↦ collectiveAmpRatio n (caseAParam n) 0 0) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt n / Real.log n) := by
  refine Asymptotics.IsBigO.of_bound (1 + Real.pi) ?_
  filter_upwards [Filter.eventually_ge_atTop 256] with n hn
  have h_ra_nonneg := ra_nonneg (by omega : 1 ≤ n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_cmp : Real.log (n : ℝ) / 2 ≤ Real.log ((n : ℝ) / 2) := by
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
    have h1 := Real.log_le_log (by positivity) (show (n : ℝ) ≤ ((n : ℝ) / 2) ^ 2 by nlinarith)
    rw [Real.log_pow] at h1; push_cast at h1; linarith
  have hone_le : 1 ≤ Real.sqrt n / Real.log n := by
    let u : ℝ := Real.sqrt (Real.sqrt n)
    have hu_sq : u ^ 2 = Real.sqrt n := Real.sq_sqrt (Real.sqrt_nonneg n)
    have h256 : (256 : ℝ) ≤ n := by exact_mod_cast hn
    have hsqrt_ge : 16 ≤ Real.sqrt n :=
      Real.le_sqrt_of_sq_le (by linarith [show (16 : ℝ) ^ 2 = 256 by norm_num])
    have hu_ge : 4 ≤ u := Real.le_sqrt_of_sq_le (by linarith)
    have hu4 : u ^ 4 = (n : ℝ) := by
      calc u ^ 4 = (u ^ 2) ^ 2 := by ring
        _ = (n : ℝ) := by rw [hu_sq, Real.sq_sqrt (Nat.cast_nonneg n)]
    have hlog_le : Real.log (n : ℝ) ≤ Real.sqrt n := by
      have hlu := Real.log_le_sub_one_of_pos (by linarith : 0 < u)
      calc Real.log (n : ℝ) = 4 * Real.log u := by rw [← hu4, Real.log_pow]; norm_num
        _ ≤ 4 * (u - 1) := by linarith
        _ ≤ u * u := by nlinarith
        _ = Real.sqrt n := by rw [← hu_sq]; ring
    exact (one_le_div hlogn_pos).mpr hlog_le
  have hub := caseA_ra_upper_bound n (by omega)
  have hterm_le : Real.sqrt n * Real.pi / (2 * Real.log ((n : ℝ) / 2)) ≤
      Real.pi * (Real.sqrt n / Real.log n) := by
    calc Real.sqrt n * Real.pi / (2 * Real.log ((n : ℝ) / 2))
        ≤ Real.sqrt n * Real.pi / (2 * (Real.log (n : ℝ) / 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
      _ = Real.pi * (Real.sqrt n / Real.log n) := by ring
  rw [Real.norm_of_nonneg h_ra_nonneg, Real.norm_of_nonneg (by positivity)]
  linarith

/-- Exact asymptotic growth order $Ra(n) = \Theta(\sqrt{n}/\ln n)$ as $n \to \infty$. -/
theorem caseA_ra_isTheta :
    (fun n : ℕ ↦ collectiveAmpRatio n (caseAParam n) 0 0) =Θ[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt n / Real.log n) := by
  refine caseA_ra_isBigO.antisymm (Asymptotics.IsBigO.of_bound 3 ?_)
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn
  have h_ra_nonneg := ra_nonneg (by omega : 1 ≤ n)
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_ge_one : 1 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlog_succ : Real.log ((n : ℝ) + 1) + 1 ≤ 3 * Real.log (n : ℝ) := by
    have h1 := Real.log_le_log (by positivity) (show (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 by nlinarith)
    rw [Real.log_pow] at h1; push_cast at h1; linarith
  have hlog1_pos : 0 < Real.log ((n : ℝ) + 1) + 1 := by
    have : 0 ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_nonneg (by linarith [show (1 : ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n)])
    linarith
  have hlb := caseA_ra_lower_bound n (by omega)
  have hdiv_le : Real.sqrt n / (3 * Real.log n) ≤ Real.sqrt n / (Real.log ((n : ℝ) + 1) + 1) :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg n) hlog1_pos hlog_succ
  have hmul : Real.sqrt n / Real.log n = 3 * (Real.sqrt n / (3 * Real.log n)) := by ring
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg h_ra_nonneg]
  linarith

end

end

end Papers.arxiv_2012_15538
