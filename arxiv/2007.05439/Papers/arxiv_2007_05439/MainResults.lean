module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Murugusundaramoorthy and Saurabh Porwal,
   "Univalent functions with positive coefficients involving Touchard polynomials",
   arXiv:2007.05439 (v1), https://arxiv.org/abs/2007.05439. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_05439.Basic
public import Papers.arxiv_2007_05439.DixitPal
public import Papers.arxiv_2007_05439.Subclasses

import PaperLib.Analysis.UnivalentFunctions.CloseToConvex

/-!
# Main Touchard Polynomial Subclass Theorems and Inclusion Results

Formalization of the main results of Murugusundaramoorthy and Porwal on membership of the
Touchard series $\Phi_m^\ell$ and integral operator $\mathcal{L}(\ell, m, z)$ in the mixed
upper-bounded starlike and convex positive-coefficient classes $\mathcal{M}^*(\lambda, \alpha)$
and $\mathcal{N}^*(\lambda, \alpha)$, together with the inclusion theorems from the Dixit–Pal
class $\mathcal{R}^\tau(A, B)$ under the Touchard convolution operator $\mathcal{I}(\ell, m)$
and explicit non-degenerate intended-domain witnesses.

## Main declarations

- `Papers.arxiv_2007_05439.touchardStarlikeMomentSum`,
  `Papers.arxiv_2007_05439.touchardConvexMomentSum`, and exact series-evaluation lemmas
  `Papers.arxiv_2007_05439.hasSum_touchardStarlikeWeight`,
  `Papers.arxiv_2007_05439.tsum_touchardStarlikeWeight_eq`,
  `Papers.arxiv_2007_05439.hasSum_touchardConvexWeight`,
  `Papers.arxiv_2007_05439.tsum_touchardConvexWeight_eq`.
- `Papers.arxiv_2007_05439.isUpperStarlikeMixedPos_touchardSeries_iff`,
  `Papers.arxiv_2007_05439.isUpperStarlikeMixedPos_touchardSeries_zero_iff`,
  `Papers.arxiv_2007_05439.isUpperStarlikeMixedPos_touchardSeries_ge_one_iff`,
  `Papers.arxiv_2007_05439.isUpperStarlikePos_touchardSeries_iff`: repaired sharp characterization
  of $\Phi_m^\ell \in \mathcal{M}^*(\lambda, \alpha)$ and $\mathcal{M}^*(\alpha)$.
- `Papers.arxiv_2007_05439.isUpperConvexMixedPos_touchardSeries_iff`,
  `Papers.arxiv_2007_05439.isUpperConvexMixedPos_touchardSeries_zero_iff`,
  `Papers.arxiv_2007_05439.isUpperConvexMixedPos_touchardSeries_ge_one_iff`,
  `Papers.arxiv_2007_05439.isUpperConvexPos_touchardSeries_iff`: repaired sharp characterization of
  $\Phi_m^\ell \in \mathcal{N}^*(\lambda, \alpha)$ and $\mathcal{N}^*(\alpha)$.
- `Papers.arxiv_2007_05439.isUpperConvexMixed_touchardOp_of_isDixitPal`,
  `Papers.arxiv_2007_05439.isUpperConvexMixedPos_touchardOp_of_isDixitPal`,
  `Papers.arxiv_2007_05439.isUpperConvexPos_touchardOp_of_isDixitPal`: repaired inclusion theorems
  for $\mathcal{I}(\ell, m) f$ when $f \in \mathcal{R}^\tau(A, B)$ (both in
  $\mathcal{N}(\lambda, \alpha)$ without positivity assumptions on $f$, and in
  $\mathcal{N}^*(\lambda, \alpha)$ when $f \in \mathcal{V}$).
- `Papers.arxiv_2007_05439.isUpperConvexMixedPos_touchardIntegralOp_iff`,
  `Papers.arxiv_2007_05439.isUpperConvexPos_touchardIntegralOp_iff`: repaired sharp
  characterization of $\mathcal{L}(\ell, m, z) \in \mathcal{N}^*(\lambda, \alpha)$ and
  $\mathcal{N}^*(\alpha)$.
- `Papers.arxiv_2007_05439.exists_isUpperStarlikeMixedPos_touchardSeries`,
  `Papers.arxiv_2007_05439.exists_isUpperConvexMixedPos_touchardSeries`,
  `Papers.arxiv_2007_05439.exists_isUpperConvexMixedPos_touchardOp_of_isDixitPal`,
  `Papers.arxiv_2007_05439.exists_isUpperConvexMixedPos_touchardIntegralOp`: non-degenerate
  intended-domain joint consistency and non-triviality witnesses.

## Source correspondence

In `main.tex` (`arXiv:2007.05439v1`, Sections 3–4):

- Section 3, Theorem 3.1, Equation (3.15):
  `Papers.arxiv_2007_05439.isUpperStarlikeMixedPos_touchardSeries_iff`,
  `Papers.arxiv_2007_05439.isUpperStarlikeMixedPos_touchardSeries_zero_iff`,
  `Papers.arxiv_2007_05439.isUpperStarlikeMixedPos_touchardSeries_ge_one_iff`,
  `Papers.arxiv_2007_05439.isUpperStarlikePos_touchardSeries_iff`.
- Section 3, Theorem 3.2, Equation (3.17):
  `Papers.arxiv_2007_05439.isUpperConvexMixedPos_touchardSeries_iff`,
  `Papers.arxiv_2007_05439.isUpperConvexMixedPos_touchardSeries_zero_iff`,
  `Papers.arxiv_2007_05439.isUpperConvexMixedPos_touchardSeries_ge_one_iff`,
  `Papers.arxiv_2007_05439.isUpperConvexPos_touchardSeries_iff`.
- Section 4, Theorem 4.3, Equation (4.2):
  `Papers.arxiv_2007_05439.isUpperConvexMixed_touchardOp_of_isDixitPal`,
  `Papers.arxiv_2007_05439.isUpperConvexMixedPos_touchardOp_of_isDixitPal`,
  `Papers.arxiv_2007_05439.isUpperConvexPos_touchardOp_of_isDixitPal`.
- Section 4, Theorem 4.4:
  `Papers.arxiv_2007_05439.isUpperConvexMixedPos_touchardIntegralOp_iff`,
  `Papers.arxiv_2007_05439.isUpperConvexPos_touchardIntegralOp_iff`.

## Formalization notes

In `arXiv:2007.05439v1`, Theorems 3.1, 3.2, 4.3, and 4.4 place an extraneous overall $e^{-m}$
factor on the $\ell \ge 1$ branch even though `poissonMoment` already includes $e^{-m}$, omit the
sharp upper bounds $\alpha \le 4 / (3 + \lambda)$ and $\alpha \le (3 + \lambda) / (2(1 + \lambda))$
inherited from Lemmas 2.1 and 2.2 (with Theorem 4.4 also citing Theorem 3.1 instead of Lemma 2.2),
and Theorem 4.3 requires $f \in \mathcal{V}$ for membership in $\mathcal{N}^*(\lambda, \alpha)$ and
holds only in the sufficiency direction. See `README.md` (`## Formalization Notes`) and
`ErrataCounterexamples.lean` for explicit counterexamples.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2007_05439

/-! ### Moment combinations for Theorems 3.1–4.4 -/

/-- Repaired real moment expression appearing on the left-hand side of Equations (3.15) and (4.2):
at `l = 0`, `Real.exp (-m) * ((1 - alpha * lam) * (m * Real.exp m) + (1 - alpha) *
(Real.exp m - 1))`, and at `l ≥ 1`, `(1 - alpha * lam) * poissonMoment (l + 1) m +
(1 - alpha) * poissonMoment l m`. -/
def touchardStarlikeMomentSum (l : ℕ) (m lam alpha : ℝ) : ℝ :=
  if l = 0 then
    Real.exp (-m) * ((1 - alpha * lam) * (m * Real.exp m) + (1 - alpha) * (Real.exp m - 1))
  else
    (1 - alpha * lam) * poissonMoment (l + 1) m + (1 - alpha) * poissonMoment l m

/-- Definitional formula for `touchardStarlikeMomentSum`. -/
theorem touchardStarlikeMomentSum_def (l : ℕ) (m lam alpha : ℝ) :
    touchardStarlikeMomentSum l m lam alpha =
      if l = 0 then
        Real.exp (-m) * ((1 - alpha * lam) * (m * Real.exp m) + (1 - alpha) * (Real.exp m - 1))
      else
        (1 - alpha * lam) * poissonMoment (l + 1) m +
          (1 - alpha) * poissonMoment l m := by
  rfl

/-- Evaluation of `touchardStarlikeMomentSum` at `l = 0`. -/
@[simp]
theorem touchardStarlikeMomentSum_zero (m lam alpha : ℝ) :
    touchardStarlikeMomentSum 0 m lam alpha =
      (1 - alpha * lam) * m + (1 - alpha) * (1 - Real.exp (-m)) := by
  rw [touchardStarlikeMomentSum_def]
  simp only [↓reduceIte]
  have hexp : Real.exp (-m) * Real.exp m = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc Real.exp (-m) * ((1 - alpha * lam) * (m * Real.exp m) + (1 - alpha) * (Real.exp m - 1))
      = (1 - alpha * lam) * m * (Real.exp (-m) * Real.exp m) +
          (1 - alpha) * (Real.exp (-m) * Real.exp m - Real.exp (-m)) := by ring
    _ = (1 - alpha * lam) * m + (1 - alpha) * (1 - Real.exp (-m)) := by rw [hexp]; ring

/-- Evaluation of `touchardStarlikeMomentSum` for `1 ≤ l`. -/
theorem touchardStarlikeMomentSum_of_one_le {l : ℕ} (hl : 1 ≤ l) (m lam alpha : ℝ) :
    touchardStarlikeMomentSum l m lam alpha =
      (1 - alpha * lam) * poissonMoment (l + 1) m + (1 - alpha) * poissonMoment l m := by
  have hl0 : l ≠ 0 := by omega
  rw [touchardStarlikeMomentSum_def]
  simp only [hl0, ↓reduceIte]

/-- Repaired real moment expression appearing on the left-hand side of Equation (3.17): at `l = 0`,
`Real.exp (-m) * ((1 - alpha * lam) * ((m ^ 2 + m) * Real.exp m) + (2 - alpha * lam - alpha) *
(m * Real.exp m) + (1 - alpha) * (Real.exp m - 1))`, and at `l ≥ 1`, `(1 - alpha * lam) *
poissonMoment (l + 2) m + (2 - alpha * lam - alpha) * poissonMoment (l + 1) m +
(1 - alpha) * poissonMoment l m`. -/
def touchardConvexMomentSum (l : ℕ) (m lam alpha : ℝ) : ℝ :=
  if l = 0 then
    Real.exp (-m) *
      ((1 - alpha * lam) * ((m ^ 2 + m) * Real.exp m) +
        (2 - alpha * lam - alpha) * (m * Real.exp m) +
        (1 - alpha) * (Real.exp m - 1))
  else
    (1 - alpha * lam) * poissonMoment (l + 2) m +
      (2 - alpha * lam - alpha) * poissonMoment (l + 1) m +
      (1 - alpha) * poissonMoment l m

/-- Definitional formula for `touchardConvexMomentSum`. -/
theorem touchardConvexMomentSum_def (l : ℕ) (m lam alpha : ℝ) :
    touchardConvexMomentSum l m lam alpha =
      if l = 0 then
        Real.exp (-m) *
          ((1 - alpha * lam) * ((m ^ 2 + m) * Real.exp m) +
            (2 - alpha * lam - alpha) * (m * Real.exp m) +
            (1 - alpha) * (Real.exp m - 1))
      else
        (1 - alpha * lam) * poissonMoment (l + 2) m +
          (2 - alpha * lam - alpha) * poissonMoment (l + 1) m +
          (1 - alpha) * poissonMoment l m := by
  rfl

/-- Evaluation of `touchardConvexMomentSum` at `l = 0`. -/
@[simp]
theorem touchardConvexMomentSum_zero (m lam alpha : ℝ) :
    touchardConvexMomentSum 0 m lam alpha =
      (1 - alpha * lam) * (m ^ 2 + m) + (2 - alpha * lam - alpha) * m +
        (1 - alpha) * (1 - Real.exp (-m)) := by
  rw [touchardConvexMomentSum_def]
  simp only [↓reduceIte]
  have hexp : Real.exp (-m) * Real.exp m = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc Real.exp (-m) *
        ((1 - alpha * lam) * ((m ^ 2 + m) * Real.exp m) +
          (2 - alpha * lam - alpha) * (m * Real.exp m) +
          (1 - alpha) * (Real.exp m - 1))
      = (1 - alpha * lam) * (m ^ 2 + m) * (Real.exp (-m) * Real.exp m) +
          (2 - alpha * lam - alpha) * m * (Real.exp (-m) * Real.exp m) +
          (1 - alpha) * (Real.exp (-m) * Real.exp m - Real.exp (-m)) := by ring
    _ = (1 - alpha * lam) * (m ^ 2 + m) + (2 - alpha * lam - alpha) * m +
          (1 - alpha) * (1 - Real.exp (-m)) := by rw [hexp]; ring

/-- Evaluation of `touchardConvexMomentSum` for `1 ≤ l`. -/
theorem touchardConvexMomentSum_of_one_le {l : ℕ} (hl : 1 ≤ l) (m lam alpha : ℝ) :
    touchardConvexMomentSum l m lam alpha =
      (1 - alpha * lam) * poissonMoment (l + 2) m +
        (2 - alpha * lam - alpha) * poissonMoment (l + 1) m +
        (1 - alpha) * poissonMoment l m := by
  have hl0 : l ≠ 0 := by omega
  rw [touchardConvexMomentSum_def]
  simp only [hl0, ↓reduceIte]

/-! ### Touchard coefficient series evaluations -/

section SeriesIdentities

private lemma taylorCoeffZero_touchardSeries_re (l : ℕ) (m : ℝ) (k : ℕ) :
    (taylorCoeffZero (touchardSeries l m) (k + 2)).re =
      ((k + 1 : ℕ) : ℝ) ^ l * m ^ (k + 1) / ((k + 1).factorial : ℝ) * Real.exp (-m) := by
  rw [taylorCoeffZero_touchardSeries_add_two, ofReal_re]

private lemma taylorCoeffZero_touchardIntegralOp_re (l : ℕ) (m : ℝ) (k : ℕ) :
    (taylorCoeffZero (touchardIntegralOp l m) (k + 2)).re =
      ((k + 1 : ℕ) : ℝ) ^ l * m ^ (k + 1) /
        (((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ)) * Real.exp (-m) := by
  rw [taylorCoeffZero_touchardIntegralOp_add_two, ofReal_re]

private lemma summable_exp_neg_mul_succ_pow_mul_pow_div_factorial (l : ℕ) (m : ℝ) :
    Summable (fun k : ℕ ↦
      ((k + 1 : ℕ) : ℝ) ^ l * m ^ (k + 1) / ((k + 1).factorial : ℝ) * Real.exp (-m)) := by
  have h := ((summable_pow_mul_pow_div_factorial l m).comp_injective
    Nat.succ_injective).mul_right (Real.exp (-m))
  refine h.congr fun k ↦ ?_
  rfl

private lemma hasSum_exp_neg_mul_succ_pow_mul_pow_div_factorial (l : ℕ) (m : ℝ) :
    HasSum (fun k : ℕ ↦
        ((k + 1 : ℕ) : ℝ) ^ l * m ^ (k + 1) / ((k + 1).factorial : ℝ) * Real.exp (-m))
      (if l = 0 then 1 - Real.exp (-m) else poissonMoment l m) := by
  have hs := summable_exp_neg_mul_succ_pow_mul_pow_div_factorial l m
  have heq := exp_neg_mul_tsum_succ_pow_mul_pow_div_factorial l m
  have hts : ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ l * m ^ (k + 1) / ((k + 1).factorial : ℝ) *
      Real.exp (-m) = if l = 0 then 1 - Real.exp (-m) else poissonMoment l m := by
    calc ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ l * m ^ (k + 1) / ((k + 1).factorial : ℝ) *
            Real.exp (-m)
        = (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ l * m ^ (k + 1) / ((k + 1).factorial : ℝ)) *
            Real.exp (-m) := tsum_mul_right
      _ = Real.exp (-m) * ∑' k : ℕ,
            ((k + 1 : ℕ) : ℝ) ^ l * m ^ (k + 1) / ((k + 1).factorial : ℝ) := mul_comm _ _
      _ = if l = 0 then 1 - Real.exp (-m) else poissonMoment l m := heq
  rw [← hts]
  exact hs.hasSum

/-- Series convergence for the starlike-weighted Touchard coefficient sum appearing in Lemma 2.1
applied to `touchardSeries l m`. -/
theorem hasSum_touchardStarlikeWeight (l : ℕ) (m lam alpha : ℝ) :
    HasSum (fun k : ℕ ↦
      (((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha) *
        (taylorCoeffZero (touchardSeries l m) (k + 2)).re)
      (touchardStarlikeMomentSum l m lam alpha) := by
  have hA := (hasSum_exp_neg_mul_succ_pow_mul_pow_div_factorial (l + 1) m).mul_left
    (1 - alpha * lam)
  have hB := (hasSum_exp_neg_mul_succ_pow_mul_pow_div_factorial l m).mul_left (1 - alpha)
  have hAB := hA.add hB
  have hrhs : (1 - alpha * lam) * (if l + 1 = 0 then 1 - Real.exp (-m) else
      poissonMoment (l + 1) m) +
      (1 - alpha) * (if l = 0 then 1 - Real.exp (-m) else poissonMoment l m) =
      touchardStarlikeMomentSum l m lam alpha := by
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rcases eq_or_ne l 0 with rfl | hl
    · simp [poissonMoment_one]
    · simp only [hl, ↓reduceIte]
      rw [touchardStarlikeMomentSum_of_one_le (Nat.one_le_iff_ne_zero.mpr hl)]
  rw [hrhs] at hAB
  refine hAB.congr_fun fun k ↦ ?_
  rw [taylorCoeffZero_touchardSeries_re]
  have hk2 : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  have hp : ((k + 1 : ℕ) : ℝ) ^ (l + 1) = ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ l := by
    rw [pow_succ']
  rw [hk2, hp]
  ring

/-- Closed form of the starlike-weighted Touchard coefficient series. -/
theorem tsum_touchardStarlikeWeight_eq (l : ℕ) (m lam alpha : ℝ) :
    ∑' k : ℕ, (((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha) *
      (taylorCoeffZero (touchardSeries l m) (k + 2)).re =
      touchardStarlikeMomentSum l m lam alpha :=
  (hasSum_touchardStarlikeWeight l m lam alpha).tsum_eq

/-- Series convergence for the convex-weighted Touchard coefficient sum appearing in Lemma 2.2
applied to `touchardSeries l m`. -/
theorem hasSum_touchardConvexWeight (l : ℕ) (m lam alpha : ℝ) :
    HasSum (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) *
      (((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha) *
        (taylorCoeffZero (touchardSeries l m) (k + 2)).re)
      (touchardConvexMomentSum l m lam alpha) := by
  have hA := (hasSum_exp_neg_mul_succ_pow_mul_pow_div_factorial (l + 2) m).mul_left
    (1 - alpha * lam)
  have hB := (hasSum_exp_neg_mul_succ_pow_mul_pow_div_factorial (l + 1) m).mul_left
    (2 - alpha * lam - alpha)
  have hC := (hasSum_exp_neg_mul_succ_pow_mul_pow_div_factorial l m).mul_left (1 - alpha)
  have hABC := (hA.add hB).add hC
  have hrhs : (1 - alpha * lam) * (if l + 2 = 0 then 1 - Real.exp (-m) else
      poissonMoment (l + 2) m) +
      (2 - alpha * lam - alpha) * (if l + 1 = 0 then 1 - Real.exp (-m) else
        poissonMoment (l + 1) m) +
      (1 - alpha) * (if l = 0 then 1 - Real.exp (-m) else poissonMoment l m) =
      touchardConvexMomentSum l m lam alpha := by
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, one_ne_zero, and_false, ↓reduceIte]
    rcases eq_or_ne l 0 with rfl | hl
    · simp [poissonMoment_one, poissonMoment_two]
    · simp only [hl, ↓reduceIte]
      rw [touchardConvexMomentSum_of_one_le (Nat.one_le_iff_ne_zero.mpr hl)]
  rw [hrhs] at hABC
  refine hABC.congr_fun fun k ↦ ?_
  rw [taylorCoeffZero_touchardSeries_re]
  have hk2 : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  have hp1 : ((k + 1 : ℕ) : ℝ) ^ (l + 1) = ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ l := by
    rw [pow_succ']
  have hp2 : ((k + 1 : ℕ) : ℝ) ^ (l + 2) =
      ((k + 1 : ℕ) : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ l := by
    rw [pow_add, mul_comm]
  rw [hk2, hp1, hp2]
  ring

/-- Closed form of the convex-weighted Touchard coefficient series. -/
theorem tsum_touchardConvexWeight_eq (l : ℕ) (m lam alpha : ℝ) :
    ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) *
      (((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha) *
        (taylorCoeffZero (touchardSeries l m) (k + 2)).re =
      touchardConvexMomentSum l m lam alpha :=
  (hasSum_touchardConvexWeight l m lam alpha).tsum_eq

end SeriesIdentities

/-! ### Theorems 3.1 and 3.2: Membership of $\Phi_m^\ell$ in $\mathcal{M}^*(\lambda, \alpha)$ and
$\mathcal{N}^*(\lambda, \alpha)$ -/

section Theorems31And32

/-- **Theorem 3.1 (repaired sharp characterization for $\Phi_m^\ell \in \mathcal{M}^*(\lambda,
\alpha)$).** For `0 < m`, `0 ≤ lam < 1`, and `1 < alpha ≤ 4 / (3 + lam)`,
`IsUpperStarlikeMixedPos lam alpha (touchardSeries l m)` holds if and only if
`touchardStarlikeMomentSum l m lam alpha ≤ alpha - 1`. -/
theorem isUpperStarlikeMixedPos_touchardSeries_iff {l : ℕ} {m lam alpha : ℝ} (hm : 0 < m)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (halpha1 : 1 < alpha) (halpha2 : alpha ≤ 4 / (3 + lam)) :
    IsUpperStarlikeMixedPos lam alpha (touchardSeries l m) ↔
      touchardStarlikeMomentSum l m lam alpha ≤ alpha - 1 := by
  have hpos := isPositiveCoeffAnalytic_touchardSeries hm.le (l := l)
  rw [isUpperStarlikeMixedPos_iff_tsum_le hlam0 hlam1 halpha1 halpha2 hpos]
  have hsum := hasSum_touchardStarlikeWeight l m lam alpha
  rw [hsum.tsum_eq]
  exact and_iff_right hsum.summable

/-- **Theorem 3.1 (`l = 0` specialization).** At `l = 0`, for `0 < m`, `0 ≤ lam < 1`, and
`1 < alpha ≤ 4 / (3 + lam)`, `IsUpperStarlikeMixedPos lam alpha (touchardSeries 0 m)` holds if and
only if `Real.exp (-m) * ((1 - alpha * lam) * (m * Real.exp m) + (1 - alpha) * (Real.exp m - 1))
≤ alpha - 1`. -/
theorem isUpperStarlikeMixedPos_touchardSeries_zero_iff {m lam alpha : ℝ} (hm : 0 < m)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (halpha1 : 1 < alpha) (halpha2 : alpha ≤ 4 / (3 + lam)) :
    IsUpperStarlikeMixedPos lam alpha (touchardSeries 0 m) ↔
      Real.exp (-m) * ((1 - alpha * lam) * (m * Real.exp m) + (1 - alpha) * (Real.exp m - 1)) ≤
        alpha - 1 := by
  simpa [touchardStarlikeMomentSum_def] using
    isUpperStarlikeMixedPos_touchardSeries_iff (l := 0) hm hlam0 hlam1 halpha1 halpha2

/-- **Theorem 3.1 (`1 ≤ l` specialization).** For `1 ≤ l`, `0 < m`, `0 ≤ lam < 1`, and
`1 < alpha ≤ 4 / (3 + lam)`, `IsUpperStarlikeMixedPos lam alpha (touchardSeries l m)` holds if and
only if `(1 - alpha * lam) * poissonMoment (l + 1) m + (1 - alpha) * poissonMoment l m ≤
alpha - 1`. -/
theorem isUpperStarlikeMixedPos_touchardSeries_ge_one_iff {l : ℕ} (hl : 1 ≤ l) {m lam alpha : ℝ}
    (hm : 0 < m) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (halpha1 : 1 < alpha)
    (halpha2 : alpha ≤ 4 / (3 + lam)) :
    IsUpperStarlikeMixedPos lam alpha (touchardSeries l m) ↔
      (1 - alpha * lam) * poissonMoment (l + 1) m + (1 - alpha) * poissonMoment l m ≤
        alpha - 1 := by
  rw [isUpperStarlikeMixedPos_touchardSeries_iff hm hlam0 hlam1 halpha1 halpha2,
    touchardStarlikeMomentSum_of_one_le hl]

/-- **Theorem 3.1 (`λ = 0` specialization for $\mathcal{M}^*(\alpha)$).** For `0 < m` and
`1 < alpha ≤ 4 / 3`, `IsUpperStarlikePos alpha (touchardSeries l m)` holds if and only if
`touchardStarlikeMomentSum l m 0 alpha ≤ alpha - 1`. -/
theorem isUpperStarlikePos_touchardSeries_iff {l : ℕ} {m alpha : ℝ} (hm : 0 < m)
    (halpha1 : 1 < alpha) (halpha2 : alpha ≤ 4 / 3) :
    IsUpperStarlikePos alpha (touchardSeries l m) ↔
      touchardStarlikeMomentSum l m 0 alpha ≤ alpha - 1 := by
  rw [← isUpperStarlikeMixedPos_zero_iff halpha2]
  exact isUpperStarlikeMixedPos_touchardSeries_iff hm le_rfl zero_lt_one halpha1
    (by linarith : alpha ≤ 4 / (3 + 0))

/-- **Theorem 3.2 (repaired sharp characterization for $\Phi_m^\ell \in \mathcal{N}^*(\lambda,
\alpha)$).** For `0 < m`, `0 ≤ lam < 1`, and `1 < alpha ≤ (3 + lam) / (2 * (1 + lam))`,
`IsUpperConvexMixedPos lam alpha (touchardSeries l m)` holds if and only if
`touchardConvexMomentSum l m lam alpha ≤ alpha - 1`. -/
theorem isUpperConvexMixedPos_touchardSeries_iff {l : ℕ} {m lam alpha : ℝ} (hm : 0 < m)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (halpha1 : 1 < alpha)
    (halpha2 : alpha ≤ (3 + lam) / (2 * (1 + lam))) :
    IsUpperConvexMixedPos lam alpha (touchardSeries l m) ↔
      touchardConvexMomentSum l m lam alpha ≤ alpha - 1 := by
  have hpos := isPositiveCoeffAnalytic_touchardSeries hm.le (l := l)
  rw [isUpperConvexMixedPos_iff_tsum_le hlam0 hlam1 halpha1 halpha2 hpos]
  have hsum := hasSum_touchardConvexWeight l m lam alpha
  rw [hsum.tsum_eq]
  exact and_iff_right hsum.summable

/-- **Theorem 3.2 (`l = 0` specialization).** At `l = 0`, for `0 < m`, `0 ≤ lam < 1`, and
`1 < alpha ≤ (3 + lam) / (2 * (1 + lam))`, `IsUpperConvexMixedPos lam alpha (touchardSeries 0 m)`
holds if and only if
`Real.exp (-m) * ((1 - alpha * lam) * ((m ^ 2 + m) * Real.exp m) + (2 - alpha * lam - alpha) *
(m * Real.exp m) + (1 - alpha) * (Real.exp m - 1)) ≤ alpha - 1`. -/
theorem isUpperConvexMixedPos_touchardSeries_zero_iff {m lam alpha : ℝ} (hm : 0 < m)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (halpha1 : 1 < alpha)
    (halpha2 : alpha ≤ (3 + lam) / (2 * (1 + lam))) :
    IsUpperConvexMixedPos lam alpha (touchardSeries 0 m) ↔
      Real.exp (-m) *
        ((1 - alpha * lam) * ((m ^ 2 + m) * Real.exp m) +
          (2 - alpha * lam - alpha) * (m * Real.exp m) +
          (1 - alpha) * (Real.exp m - 1)) ≤ alpha - 1 := by
  simpa [touchardConvexMomentSum_def] using
    isUpperConvexMixedPos_touchardSeries_iff (l := 0) hm hlam0 hlam1 halpha1 halpha2

/-- **Theorem 3.2 (`1 ≤ l` specialization).** For `1 ≤ l`, `0 < m`, `0 ≤ lam < 1`, and
`1 < alpha ≤ (3 + lam) / (2 * (1 + lam))`, `IsUpperConvexMixedPos lam alpha (touchardSeries l m)`
holds if and only if
`(1 - alpha * lam) * poissonMoment (l + 2) m +
(2 - alpha * lam - alpha) * poissonMoment (l + 1) m +
(1 - alpha) * poissonMoment l m ≤ alpha - 1`. -/
theorem isUpperConvexMixedPos_touchardSeries_ge_one_iff {l : ℕ} (hl : 1 ≤ l) {m lam alpha : ℝ}
    (hm : 0 < m) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (halpha1 : 1 < alpha)
    (halpha2 : alpha ≤ (3 + lam) / (2 * (1 + lam))) :
    IsUpperConvexMixedPos lam alpha (touchardSeries l m) ↔
      (1 - alpha * lam) * poissonMoment (l + 2) m +
        (2 - alpha * lam - alpha) * poissonMoment (l + 1) m +
        (1 - alpha) * poissonMoment l m ≤ alpha - 1 := by
  rw [isUpperConvexMixedPos_touchardSeries_iff hm hlam0 hlam1 halpha1 halpha2,
    touchardConvexMomentSum_of_one_le hl]

/-- **Theorem 3.2 (`λ = 0` specialization for $\mathcal{N}^*(\alpha)$).** For `0 < m` and
`1 < alpha ≤ 4 / 3`, `IsUpperConvexPos alpha (touchardSeries l m)` holds if and only if
`touchardConvexMomentSum l m 0 alpha ≤ alpha - 1`. -/
theorem isUpperConvexPos_touchardSeries_iff {l : ℕ} {m alpha : ℝ} (hm : 0 < m)
    (halpha1 : 1 < alpha) (halpha2 : alpha ≤ 4 / 3) :
    IsUpperConvexPos alpha (touchardSeries l m) ↔
      touchardConvexMomentSum l m 0 alpha ≤ alpha - 1 := by
  rw [← isUpperConvexMixedPos_zero_iff (by linarith : alpha ≤ 3 / 2)]
  exact isUpperConvexMixedPos_touchardSeries_iff hm le_rfl zero_lt_one halpha1
    (by linarith : alpha ≤ (3 + 0) / (2 * (1 + 0)))

end Theorems31And32

/-! ### Theorem 4.3: Action of $\mathcal{I}(\ell, m)$ on the Dixit–Pal class
$\mathcal{R}^\tau(A, B)$ -/

section Theorem43

private lemma re_lt_iff_norm_sub_one_lt_norm_sub {w : ℂ} {alpha : ℝ} (halpha : 1 < alpha) :
    w.re < alpha ↔ ‖w - 1‖ < ‖w - ((2 * alpha - 1 : ℝ) : ℂ)‖ := by
  have hpos : 0 < 4 * (alpha - 1) := by linarith
  have hsq : ‖w - 1‖ < ‖w - ((2 * alpha - 1 : ℝ) : ℂ)‖ ↔
      normSq (w - 1) < normSq (w - ((2 * alpha - 1 : ℝ) : ℂ)) := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
  rw [hsq, normSq_apply, normSq_apply]
  simp only [sub_re, sub_im, one_re, one_im, ofReal_re, ofReal_im, sub_zero]
  constructor <;> intro h <;> nlinarith

private lemma taylorCoeffZero_deriv_eq (g : ℂ → ℂ) (k : ℕ) :
    taylorCoeffZero (deriv g) k = ((k + 1 : ℕ) : ℂ) * taylorCoeffZero g (k + 1) := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, ← iteratedDeriv_succ', Nat.factorial_succ,
    Nat.cast_mul]
  field_simp [show ((k + 1 : ℕ) : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)]

private lemma complex_hasSum_deriv_sub {g : ℂ → ℂ} (hg : IsNormalizedAnalytic g)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦ ((k + 2 : ℕ) : ℂ) * taylorCoeffZero g (k + 2) * z ^ (k + 1))
      (deriv g z - 1) := by
  have hsum := hasSum_taylorCoeffZero_mul_pow (hg.differentiableOn.deriv isOpen_ball) hz
  have hshift := (hasSum_nat_add_iff' 1).mpr hsum
  have hprefix : ∑ i ∈ Finset.range 1, taylorCoeffZero (deriv g) i * z ^ i = 1 := by
    simp [hg.deriv_zero]
  rw [hprefix] at hshift
  refine hshift.congr_fun fun k ↦ ?_
  rw [taylorCoeffZero_deriv_eq g (k + 1)]

private lemma complex_hasSum_mul_deriv_deriv {g : ℂ → ℂ} (hg : IsNormalizedAnalytic g)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦
      ((k + 2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) * taylorCoeffZero g (k + 2) * z ^ (k + 1))
      (z * deriv (deriv g) z) := by
  have hd1 := hg.differentiableOn.deriv isOpen_ball
  have hsum := (hasSum_taylorCoeffZero_mul_pow (hd1.deriv isOpen_ball) hz).mul_left z
  refine hsum.congr_fun fun k ↦ ?_
  rw [taylorCoeffZero_deriv_eq (deriv g) k, taylorCoeffZero_deriv_eq g (k + 1), pow_succ']
  ring

private lemma isUpperConvexMixed_of_tsum_norm_le {lam alpha : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (halpha1 : 1 < alpha) (halpha2 : alpha ≤ (3 + lam) / (2 * (1 + lam))) {g : ℂ → ℂ}
    (hg : IsNormalizedAnalytic g)
    (hsumm : Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) *
      (((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha) *
        ‖taylorCoeffZero g (k + 2)‖))
    (hts_le : ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) *
      (((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha) *
        ‖taylorCoeffZero g (k + 2)‖ ≤ alpha - 1) :
    IsUpperConvexMixed lam alpha g := by
  have h1l : 0 < 1 + lam := by linarith
  have hk_nn : ∀ k : ℕ, 0 ≤ ‖taylorCoeffZero g (k + 2)‖ := fun _ ↦ norm_nonneg _
  have h2a : 2 * alpha - 1 ≤ 2 / (1 + lam) := by
    have h : 2 * alpha - 1 ≤ 2 * ((3 + lam) / (2 * (1 + lam))) - 1 := by linarith
    exact h.trans_eq (by field_simp [h1l.ne']; ring)
  have hu2v_nn : ∀ k : ℕ,
      0 ≤ ((k + 2 : ℕ) : ℝ) - (2 * alpha - 1) * (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) := fun k ↦ by
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hc2 : 0 ≤ 2 - (2 * alpha - 1) * (1 + lam) := by
      have hmul := mul_le_mul_of_nonneg_right h2a h1l.le
      rw [div_mul_cancel₀ _ h1l.ne'] at hmul; linarith
    have hslope : 0 ≤ 1 - (2 * alpha - 1) * lam := by
      have hmul := mul_le_mul_of_nonneg_right h2a hlam0
      have hle1 : (2 / (1 + lam)) * lam ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ h1l]; linarith
      linarith
    have hid : ((k + 2 : ℕ) : ℝ) - (2 * alpha - 1) * (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) =
        (k : ℝ) * (1 - (2 * alpha - 1) * lam) + (2 - (2 * alpha - 1) * (1 + lam)) := by
      push_cast; ring
    rw [hid]; nlinarith
  have hcoeff_pos : ∀ k : ℕ,
      0 < ((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha := fun k ↦ by
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hc2 : 0 < 2 - (1 + lam) * alpha := by
      have hmul := mul_le_mul_of_nonneg_left halpha2 h1l.le
      have hlt : (1 + lam) * ((3 + lam) / (2 * (1 + lam))) < 2 := by
        field_simp [h1l.ne']; linarith
      linarith
    have hslope : 0 < 1 - lam * alpha := by
      have hmul := mul_le_mul_of_nonneg_left halpha2 hlam0
      have hlt : lam * ((3 + lam) / (2 * (1 + lam))) < 1 := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
      linarith
    have hid : ((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha =
        (k : ℝ) * (1 - lam * alpha) + (2 - (1 + lam) * alpha) := by push_cast; ring
    rw [hid]; nlinarith
  let u : ℕ → ℝ := fun k ↦ ((k + 2 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)
  let v : ℕ → ℝ := fun k ↦ ((k + 2 : ℕ) : ℝ) * (1 + ((k + 2 : ℕ) : ℝ) * lam - lam)
  have hv_nn : ∀ k : ℕ, 0 ≤ v k := fun k ↦ by
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : 0 ≤ 1 + ((k + 2 : ℕ) : ℝ) * lam - lam := by
      have hid : 1 + ((k + 2 : ℕ) : ℝ) * lam - lam = 1 + ((k : ℝ) + 1) * lam := by
        push_cast; ring
      rw [hid]; nlinarith
    exact mul_nonneg (Nat.cast_nonneg _) h1
  have huv_nn : ∀ k : ℕ, 0 ≤ u k - v k := fun k ↦ by
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hid : u k - v k = ((k + 2 : ℕ) : ℝ) * (((k : ℝ) + 1) * (1 - lam)) := by
      dsimp [u, v]; push_cast; ring
    rw [hid]; exact mul_nonneg (Nat.cast_nonneg _) (by nlinarith)
  have hu2v_nn' : ∀ k : ℕ, 0 ≤ u k - (2 * alpha - 1) * v k := fun k ↦ by
    have hid : u k - (2 * alpha - 1) * v k = ((k + 2 : ℕ) : ℝ) *
        (((k + 2 : ℕ) : ℝ) - (2 * alpha - 1) * (1 + ((k + 2 : ℕ) : ℝ) * lam - lam)) := by
      dsimp [u, v]; ring
    rw [hid]; exact mul_nonneg (Nat.cast_nonneg _) (hu2v_nn k)
  have hle_v_term : ∀ k : ℕ, v k * ‖taylorCoeffZero g (k + 2)‖ ≤
      ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha) *
        ‖taylorCoeffZero g (k + 2)‖ / (alpha - 1) := fun k ↦ by
    rw [le_div_iff₀ (sub_pos.mpr halpha1)]
    have hk : (alpha - 1) * (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) ≤
        ((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha := by
      linarith [hu2v_nn k]
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (k + 2))) (hk_nn k)
    dsimp [v]; linarith
  have hsumm_v : Summable (fun k : ℕ ↦ v k * ‖taylorCoeffZero g (k + 2)‖) :=
    .of_nonneg_of_le (fun k ↦ mul_nonneg (hv_nn k) (hk_nn k)) hle_v_term
      (hsumm.div_const (alpha - 1))
  have hle_v : ∑' k : ℕ, v k * ‖taylorCoeffZero g (k + 2)‖ ≤ 1 := by
    have hts := hsumm_v.tsum_le_tsum hle_v_term (hsumm.div_const (alpha - 1))
    rw [tsum_div_const] at hts
    exact hts.trans ((div_le_one (sub_pos.mpr halpha1)).mpr hts_le)
  have hle_n_term : ∀ k : ℕ, ((k + 2 : ℕ) : ℝ) * ‖taylorCoeffZero g (k + 2)‖ ≤
      v k * ‖taylorCoeffZero g (k + 2)‖ := fun k ↦ by
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : 1 ≤ 1 + ((k + 2 : ℕ) : ℝ) * lam - lam := by
      have hid : 1 + ((k + 2 : ℕ) : ℝ) * lam - lam = 1 + ((k : ℝ) + 1) * lam := by
        push_cast; ring
      rw [hid]; nlinarith
    have hmul := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (k + 2))
    rw [mul_one] at hmul
    exact mul_le_mul_of_nonneg_right hmul (hk_nn k)
  have hsumm_n : Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * ‖taylorCoeffZero g (k + 2)‖) :=
    .of_nonneg_of_le (fun k ↦ mul_nonneg (Nat.cast_nonneg _) (hk_nn k)) hle_n_term hsumm_v
  have hle_n : ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * ‖taylorCoeffZero g (k + 2)‖ ≤ 1 :=
    (hsumm_n.tsum_le_tsum hle_n_term hsumm_v).trans hle_v
  have hsumm_u : Summable (fun k : ℕ ↦ u k * ‖taylorCoeffZero g (k + 2)‖) :=
    (hsumm.add (hsumm_v.mul_left alpha)).congr fun k ↦ by dsimp [u, v]; ring
  have hsumm_uv : Summable (fun k : ℕ ↦ (u k - v k) * ‖taylorCoeffZero g (k + 2)‖) :=
    (hsumm_u.sub hsumm_v).congr fun k ↦ by ring
  have hsumm_u2v : Summable (fun k : ℕ ↦
      (u k - (2 * alpha - 1) * v k) * ‖taylorCoeffZero g (k + 2)‖) :=
    (hsumm_u.sub (hsumm_v.mul_left (2 * alpha - 1))).congr fun k ↦ by ring
  by_cases hall : ∀ k : ℕ, taylorCoeffZero g (k + 2) = 0
  · have hg_id : Set.EqOn g id (Metric.ball 0 1) := fun z hz ↦ by
      have hs := hasSum_taylorCoeffZero_mul_pow hg.differentiableOn hz
      have hfin : HasSum (fun n : ℕ ↦ taylorCoeffZero g n * z ^ n)
          (∑ n ∈ Finset.range 2, taylorCoeffZero g n * z ^ n) :=
        hasSum_sum_of_ne_finset_zero fun n hn ↦ by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp (Finset.mem_range.not.mp hn))
          rw [hall k, zero_mul]
      have hid_sum : ∑ n ∈ Finset.range 2, taylorCoeffZero g n * z ^ n = z := by
        simp [Finset.sum_range_succ, hg.map_zero, hg.deriv_zero]
      rw [hid_sum] at hfin
      exact hs.unique hfin
    exact (isUpperConvexMixed_id lam halpha1).congr hg_id.symm
  push Not at hall
  obtain ⟨k₀, hk₀⟩ := hall
  have hk₀_pos : 0 < ‖taylorCoeffZero g (k₀ + 2)‖ := norm_pos_iff.mpr hk₀
  have hgS : IsSchlicht g := by
    refine isSchlicht_of_norm_deriv_sub_one_lt_one hg fun z hz ↦ ?_
    by_cases hz0 : z = 0
    · subst hz0; simp [hg.deriv_zero]
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hnorm_eq : ∀ k : ℕ, ‖((k + 2 : ℕ) : ℂ) * taylorCoeffZero g (k + 2) * z ^ (k + 1)‖ =
        ((k + 2 : ℕ) : ℝ) * ‖taylorCoeffZero g (k + 2)‖ * ‖z‖ ^ (k + 1) := fun k ↦ by
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
    have hsumm_zn : Summable (fun k : ℕ ↦
        ‖((k + 2 : ℕ) : ℂ) * taylorCoeffZero g (k + 2) * z ^ (k + 1)‖) :=
      .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
        rw [hnorm_eq k]
        exact mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) (hk_nn k))
          (pow_le_one₀ (norm_nonneg z) hz1.le)) hsumm_n
    have hle_norm : ‖deriv g z - 1‖ ≤
        ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * ‖taylorCoeffZero g (k + 2)‖ * ‖z‖ ^ (k + 1) := by
      rw [← (complex_hasSum_deriv_sub hg hz).tsum_eq]
      exact (norm_tsum_le_tsum_norm hsumm_zn).trans_eq (tsum_congr hnorm_eq)
    have hlt_ts : (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * ‖taylorCoeffZero g (k + 2)‖ * ‖z‖ ^ (k + 1)) <
        ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * ‖taylorCoeffZero g (k + 2)‖ := by
      have hlt := hsumm_zn.tsum_lt_tsum (i := k₀) (fun k ↦ by
        rw [hnorm_eq k]
        exact mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) (hk_nn k))
          (pow_le_one₀ (norm_nonneg z) hz1.le)) (by
        rw [hnorm_eq k₀]
        exact mul_lt_of_lt_one_right (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hk₀_pos)
          (pow_lt_one₀ (norm_nonneg z) hz1 (Nat.succ_ne_zero k₀))) hsumm_n
      rwa [tsum_congr hnorm_eq] at hlt
    exact hle_norm.trans_lt (hlt_ts.trans_le hle_n)
  have hN_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum
      (fun k : ℕ ↦ (u k : ℂ) * taylorCoeffZero g (k + 2) * z ^ (k + 1))
      ((deriv g z + z * deriv (deriv g) z) - 1) := fun z hz ↦ by
    have hs := (complex_hasSum_deriv_sub hg hz).add (complex_hasSum_mul_deriv_deriv hg hz)
    rw [show (deriv g z - 1) + z * deriv (deriv g) z =
        (deriv g z + z * deriv (deriv g) z) - 1 by ring] at hs
    refine hs.congr_fun fun k ↦ ?_
    dsimp [u]; push_cast; ring
  have hD_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum
      (fun k : ℕ ↦ (v k : ℂ) * taylorCoeffZero g (k + 2) * z ^ (k + 1))
      ((deriv g z + (lam : ℂ) * z * deriv (deriv g) z) - 1) := fun z hz ↦ by
    have hs := (complex_hasSum_deriv_sub hg hz).add
      ((complex_hasSum_mul_deriv_deriv hg hz).mul_left (lam : ℂ))
    have hrhs : (deriv g z - 1) + (lam : ℂ) * (z * deriv (deriv g) z) =
        (deriv g z + (lam : ℂ) * z * deriv (deriv g) z) - 1 := by ring
    rw [hrhs] at hs
    refine hs.congr_fun fun k ↦ ?_
    dsimp [v]; push_cast; ring
  have hD_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv g z + (lam : ℂ) * z * deriv (deriv g) z ≠ 0 := by
    intro z hz hD0
    by_cases hz0 : z = 0
    · subst hz0; simp [hg.deriv_zero] at hD0
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hnorm_eq : ∀ k : ℕ, ‖(v k : ℂ) * taylorCoeffZero g (k + 2) * z ^ (k + 1)‖ =
        v k * ‖taylorCoeffZero g (k + 2)‖ * ‖z‖ ^ (k + 1) := fun k ↦ by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hv_nn k), norm_pow]
    have hsumm_D : Summable (fun k : ℕ ↦
        ‖(v k : ℂ) * taylorCoeffZero g (k + 2) * z ^ (k + 1)‖) :=
      .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
        rw [hnorm_eq k]
        exact mul_le_of_le_one_right (mul_nonneg (hv_nn k) (hk_nn k))
          (pow_le_one₀ (norm_nonneg z) hz1.le)) hsumm_v
    have hle_norm : ‖(deriv g z + (lam : ℂ) * z * deriv (deriv g) z) - 1‖ ≤
        ∑' k : ℕ, v k * ‖taylorCoeffZero g (k + 2)‖ * ‖z‖ ^ (k + 1) := by
      rw [← (hD_sum z hz).tsum_eq]
      exact (norm_tsum_le_tsum_norm hsumm_D).trans_eq (tsum_congr hnorm_eq)
    have hvk₀_pos : 0 < v k₀ := by
      have : (0 : ℝ) ≤ (k₀ : ℝ) := Nat.cast_nonneg k₀
      have h1 : 0 < 1 + ((k₀ + 2 : ℕ) : ℝ) * lam - lam := by
        have hid : 1 + ((k₀ + 2 : ℕ) : ℝ) * lam - lam = 1 + ((k₀ : ℝ) + 1) * lam := by
          push_cast; ring
        rw [hid]; nlinarith
      exact mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) h1
    have hlt_ts : (∑' k : ℕ, v k * ‖taylorCoeffZero g (k + 2)‖ * ‖z‖ ^ (k + 1)) < 1 := by
      have hlt := hsumm_D.tsum_lt_tsum (i := k₀) (fun k ↦ by
        rw [hnorm_eq k]
        exact mul_le_of_le_one_right (mul_nonneg (hv_nn k) (hk_nn k))
          (pow_le_one₀ (norm_nonneg z) hz1.le)) (by
        rw [hnorm_eq k₀]
        exact mul_lt_of_lt_one_right (mul_pos hvk₀_pos hk₀_pos)
          (pow_lt_one₀ (norm_nonneg z) hz1 (Nat.succ_ne_zero k₀))) hsumm_v
      rw [tsum_congr hnorm_eq] at hlt
      exact hlt.trans_le hle_v
    rw [hD0, zero_sub, norm_neg, norm_one] at hle_norm
    linarith
  refine isUpperConvexMixed_iff.mpr ⟨hgS, hD_ne, fun z hz ↦ ?_⟩
  by_cases hz0 : z = 0
  · subst hz0; simpa [hg.deriv_zero] using halpha1
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let Nz : ℂ := deriv g z + z * deriv (deriv g) z
  let Dz : ℂ := deriv g z + (lam : ℂ) * z * deriv (deriv g) z
  have hNz_Dz : HasSum
      (fun k : ℕ ↦ ((u k - v k : ℝ) : ℂ) * taylorCoeffZero g (k + 2) * z ^ (k + 1))
      (Nz - Dz) := by
    have hs := (hN_sum z hz).sub (hD_sum z hz)
    rw [show (Nz - 1) - (Dz - 1) = Nz - Dz by ring] at hs
    exact hs.congr_fun fun k ↦ by push_cast; ring
  have hNz_2Dz : HasSum
      (fun k : ℕ ↦ ((u k - (2 * alpha - 1) * v k : ℝ) : ℂ) * taylorCoeffZero g (k + 2) *
        z ^ (k + 1))
      (Nz - ((2 * alpha - 1 : ℝ) : ℂ) * Dz + ((2 * alpha - 2 : ℝ) : ℂ)) := by
    have hs := (hN_sum z hz).sub ((hD_sum z hz).mul_left ((2 * alpha - 1 : ℝ) : ℂ))
    have hrhs : (Nz - 1) - ((2 * alpha - 1 : ℝ) : ℂ) * (Dz - 1) =
        Nz - ((2 * alpha - 1 : ℝ) : ℂ) * Dz + ((2 * alpha - 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hrhs] at hs
    exact hs.congr_fun fun k ↦ by push_cast; ring
  have hnorm_L : ∀ k : ℕ, ‖((u k - v k : ℝ) : ℂ) * taylorCoeffZero g (k + 2) * z ^ (k + 1)‖ =
      (u k - v k) * ‖taylorCoeffZero g (k + 2)‖ * ‖z‖ ^ (k + 1) := fun k ↦ by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (huv_nn k), norm_pow]
  have hnorm_R : ∀ k : ℕ,
      ‖((u k - (2 * alpha - 1) * v k : ℝ) : ℂ) * taylorCoeffZero g (k + 2) * z ^ (k + 1)‖ =
        (u k - (2 * alpha - 1) * v k) * ‖taylorCoeffZero g (k + 2)‖ * ‖z‖ ^ (k + 1) := fun k ↦ by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hu2v_nn' k), norm_pow]
  have hsumm_N : Summable (fun k : ℕ ↦
      ‖((u k - v k : ℝ) : ℂ) * taylorCoeffZero g (k + 2) * z ^ (k + 1)‖) :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
      rw [hnorm_L k]; exact mul_le_of_le_one_right (mul_nonneg (huv_nn k) (hk_nn k))
        (pow_le_one₀ (norm_nonneg z) hz1.le)) hsumm_uv
  have hsumm_R : Summable (fun k : ℕ ↦
      ‖((u k - (2 * alpha - 1) * v k : ℝ) : ℂ) * taylorCoeffZero g (k + 2) * z ^ (k + 1)‖) :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
      rw [hnorm_R k]; exact mul_le_of_le_one_right (mul_nonneg (hu2v_nn' k) (hk_nn k))
        (pow_le_one₀ (norm_nonneg z) hz1.le)) hsumm_u2v
  have hL_le : ‖Nz - Dz‖ ≤ ∑' k : ℕ, (u k - v k) * ‖taylorCoeffZero g (k + 2)‖ * ‖z‖ ^ (k + 1) :=
    by rw [← hNz_Dz.tsum_eq]; exact (norm_tsum_le_tsum_norm hsumm_N).trans_eq (tsum_congr hnorm_L)
  have hR_tri : 2 * (alpha - 1) -
      ∑' k : ℕ, (u k - (2 * alpha - 1) * v k) * ‖taylorCoeffZero g (k + 2)‖ * ‖z‖ ^ (k + 1) ≤
      ‖Nz - ((2 * alpha - 1 : ℝ) : ℂ) * Dz‖ := by
    have htail : ‖Nz - ((2 * alpha - 1 : ℝ) : ℂ) * Dz + ((2 * alpha - 2 : ℝ) : ℂ)‖ ≤
        ∑' k : ℕ, (u k - (2 * alpha - 1) * v k) * ‖taylorCoeffZero g (k + 2)‖ *
          ‖z‖ ^ (k + 1) := by
      rw [← hNz_2Dz.tsum_eq]; exact (norm_tsum_le_tsum_norm hsumm_R).trans_eq (tsum_congr hnorm_R)
    have h2a_norm : ‖((2 * alpha - 2 : ℝ) : ℂ)‖ = 2 * (alpha - 1) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; ring
    have hsub := norm_sub_le (Nz - ((2 * alpha - 1 : ℝ) : ℂ) * Dz + ((2 * alpha - 2 : ℝ) : ℂ))
      (Nz - ((2 * alpha - 1 : ℝ) : ℂ) * Dz)
    rw [add_sub_cancel_left, h2a_norm] at hsub
    linarith
  have hsumm_L : Summable (fun k : ℕ ↦
      (u k - v k) * ‖taylorCoeffZero g (k + 2)‖ * ‖z‖ ^ (k + 1)) :=
    hsumm_N.congr hnorm_L
  have hsumm_R' : Summable (fun k : ℕ ↦
      (u k - (2 * alpha - 1) * v k) * ‖taylorCoeffZero g (k + 2)‖ * ‖z‖ ^ (k + 1)) :=
    hsumm_R.congr hnorm_R
  have hstrict :
      (∑' k : ℕ, 2 * (((k + 2 : ℕ) : ℝ) *
        (((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha) *
          ‖taylorCoeffZero g (k + 2)‖) * ‖z‖ ^ (k + 1)) <
        ∑' k : ℕ, 2 * (((k + 2 : ℕ) : ℝ) *
          (((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha) *
            ‖taylorCoeffZero g (k + 2)‖) := by
    refine (hsumm_L.add hsumm_R' |>.congr fun k ↦ by dsimp [u, v]; ring).tsum_lt_tsum (i := k₀)
      (fun k ↦ mul_le_of_le_one_right (mul_nonneg zero_le_two
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hcoeff_pos k).le) (hk_nn k)))
        (pow_le_one₀ (norm_nonneg z) hz1.le))
      (mul_lt_of_lt_one_right (mul_pos two_pos
        (mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (hcoeff_pos k₀)) hk₀_pos))
        (pow_lt_one₀ (norm_nonneg z) hz1 (Nat.succ_ne_zero k₀)))
      (hsumm.mul_left 2)
  have hsum_add :
      (∑' k : ℕ, (u k - v k) * ‖taylorCoeffZero g (k + 2)‖ * ‖z‖ ^ (k + 1)) +
        (∑' k : ℕ, (u k - (2 * alpha - 1) * v k) * ‖taylorCoeffZero g (k + 2)‖ *
          ‖z‖ ^ (k + 1)) < 2 * (alpha - 1) := by
    rw [← hsumm_L.tsum_add hsumm_R']
    have hcong : (fun k : ℕ ↦ (u k - v k) * ‖taylorCoeffZero g (k + 2)‖ * ‖z‖ ^ (k + 1) +
        (u k - (2 * alpha - 1) * v k) * ‖taylorCoeffZero g (k + 2)‖ * ‖z‖ ^ (k + 1)) =
        fun k : ℕ ↦ 2 * (((k + 2 : ℕ) : ℝ) *
          (((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha) *
            ‖taylorCoeffZero g (k + 2)‖) * ‖z‖ ^ (k + 1) := by
      ext k; dsimp [u, v]; ring
    rw [hcong]
    have hts2 : ∑' k : ℕ, 2 * (((k + 2 : ℕ) : ℝ) *
        (((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha) *
          ‖taylorCoeffZero g (k + 2)‖) ≤ 2 * (alpha - 1) := by
      rw [tsum_mul_left]; linarith
    exact hstrict.trans_le hts2
  have hnorm_lt : ‖Nz - Dz‖ < ‖Nz - ((2 * alpha - 1 : ℝ) : ℂ) * Dz‖ := by linarith
  have hDz : Dz ≠ 0 := hD_ne z hz
  rw [re_lt_iff_norm_sub_one_lt_norm_sub halpha1]
  have h1 : Nz / Dz - 1 = (Nz - Dz) / Dz := by field_simp [hDz]
  have h2 : Nz / Dz - ((2 * alpha - 1 : ℝ) : ℂ) =
      (Nz - ((2 * alpha - 1 : ℝ) : ℂ) * Dz) / Dz := by field_simp [hDz]
  rw [h1, h2, norm_div, norm_div]
  exact div_lt_div_of_pos_right hnorm_lt (norm_pos_iff.mpr hDz)

/-- **Theorem 4.3 (repaired sufficiency for $\mathcal{N}(\lambda, \alpha)$ without positive
coefficient restriction on `f`).** If `f ∈ Complex.IsDixitPalClass τ A B`, `0 < m`, `0 ≤ lam < 1`,
`1 < alpha ≤ (3 + lam) / (2 * (1 + lam))`, and
`(A - B) * ‖τ‖ * touchardStarlikeMomentSum l m lam alpha ≤ alpha - 1`, then
`IsUpperConvexMixed lam alpha (touchardOp l m f)`. -/
theorem isUpperConvexMixed_touchardOp_of_isDixitPal {τ : ℂ} {A B m lam alpha : ℝ} {l : ℕ}
    {f : ℂ → ℂ} (hf : IsDixitPalClass τ A B f) (hm : 0 < m) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (halpha1 : 1 < alpha) (halpha2 : alpha ≤ (3 + lam) / (2 * (1 + lam)))
    (hineq : (A - B) * ‖τ‖ * touchardStarlikeMomentSum l m lam alpha ≤ alpha - 1) :
    IsUpperConvexMixed lam alpha (touchardOp l m f) := by
  have hg : IsNormalizedAnalytic (touchardOp l m f) :=
    isNormalizedAnalytic_touchardOp l m hf.isNormalizedAnalytic
  have h1l : 0 < 1 + lam := by linarith
  have hcoeff_nn : ∀ k : ℕ,
      0 ≤ ((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha := fun k ↦ by
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hc2 : 0 ≤ 2 - (1 + lam) * alpha := by
      have hmul := mul_le_mul_of_nonneg_left halpha2 h1l.le
      have hle : (1 + lam) * ((3 + lam) / (2 * (1 + lam))) ≤ 2 := by
        field_simp [h1l.ne']; linarith
      linarith
    have hslope : 0 ≤ 1 - lam * alpha := by
      have hmul := mul_le_mul_of_nonneg_left halpha2 hlam0
      have hle : lam * ((3 + lam) / (2 * (1 + lam))) ≤ 1 := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
      linarith
    have hid : ((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha =
        (k : ℝ) * (1 - lam * alpha) + (2 - (1 + lam) * alpha) := by push_cast; ring
    rw [hid]; nlinarith
  let C : ℝ := (A - B) * ‖τ‖
  have hC_nn : 0 ≤ C := mul_nonneg (sub_pos.mpr hf.B_lt_A).le (norm_nonneg τ)
  have hsum_phi := (hasSum_touchardStarlikeWeight l m lam alpha).mul_left C
  have hterm_le : ∀ k : ℕ, ((k + 2 : ℕ) : ℝ) *
      (((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha) *
        ‖taylorCoeffZero (touchardOp l m f) (k + 2)‖ ≤
      C * ((((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha) *
        (taylorCoeffZero (touchardSeries l m) (k + 2)).re) := fun k ↦ by
    have hcoeff_op : ‖taylorCoeffZero (touchardOp l m f) (k + 2)‖ =
        (taylorCoeffZero (touchardSeries l m) (k + 2)).re * ‖taylorCoeffZero f (k + 2)‖ := by
      rw [taylorCoeffZero_touchardOp_add_two l m hf.isNormalizedAnalytic.differentiableOn k,
        norm_mul, taylorCoeffZero_touchardSeries_re, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    have hbound := norm_taylorCoeffZero_le_of_isDixitPalClass hf (n := k + 2) (by omega)
    have hk2_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hmul_b : ((k + 2 : ℕ) : ℝ) * ‖taylorCoeffZero f (k + 2)‖ ≤ C := by
      rwa [le_div_iff₀ hk2_pos, mul_comm] at hbound
    have hphi_nn : 0 ≤ (taylorCoeffZero (touchardSeries l m) (k + 2)).re := by
      rw [taylorCoeffZero_touchardSeries_re]; exact by positivity
    rw [hcoeff_op]
    have h1 : ((k + 2 : ℕ) : ℝ) *
        (((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha) *
          ((taylorCoeffZero (touchardSeries l m) (k + 2)).re * ‖taylorCoeffZero f (k + 2)‖) =
        (((k + 2 : ℕ) : ℝ) * ‖taylorCoeffZero f (k + 2)‖) *
          ((((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha) *
            (taylorCoeffZero (touchardSeries l m) (k + 2)).re) := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right hmul_b (mul_nonneg (hcoeff_nn k) hphi_nn)
  have hsumm_g : Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) *
      (((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha) *
        ‖taylorCoeffZero (touchardOp l m f) (k + 2)‖) :=
    .of_nonneg_of_le (fun k ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hcoeff_nn k))
      (norm_nonneg _)) hterm_le hsum_phi.summable
  have hts_le_g : ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) *
      (((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha) *
        ‖taylorCoeffZero (touchardOp l m f) (k + 2)‖ ≤ alpha - 1 := by
    have hle := hsumm_g.tsum_le_tsum hterm_le hsum_phi.summable
    rw [hsum_phi.tsum_eq] at hle
    exact hle.trans hineq
  exact isUpperConvexMixed_of_tsum_norm_le hlam0 hlam1 halpha1 halpha2 hg hsumm_g hts_le_g

/-- **Theorem 4.3 (repaired sufficiency for $\mathcal{N}^*(\lambda, \alpha)$).** Under the
additional hypothesis `hfpos : IsPositiveCoeffAnalytic f` (so that $\mathcal{I}(\ell, m) f$ has
nonnegative Taylor coefficients), if `f ∈ Complex.IsDixitPalClass τ A B`, `0 < m`, `0 ≤ lam < 1`,
`1 < alpha ≤ (3 + lam) / (2 * (1 + lam))`, and
`(A - B) * ‖τ‖ * touchardStarlikeMomentSum l m lam alpha ≤ alpha - 1`, then
`IsUpperConvexMixedPos lam alpha (touchardOp l m f)`. -/
theorem isUpperConvexMixedPos_touchardOp_of_isDixitPal {τ : ℂ} {A B m lam alpha : ℝ} {l : ℕ}
    {f : ℂ → ℂ} (hf : IsDixitPalClass τ A B f) (hfpos : IsPositiveCoeffAnalytic f) (hm : 0 < m)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (halpha1 : 1 < alpha)
    (halpha2 : alpha ≤ (3 + lam) / (2 * (1 + lam)))
    (hineq : (A - B) * ‖τ‖ * touchardStarlikeMomentSum l m lam alpha ≤ alpha - 1) :
    IsUpperConvexMixedPos lam alpha (touchardOp l m f) :=
  isUpperConvexMixedPos_iff.mpr
    ⟨isUpperConvexMixed_touchardOp_of_isDixitPal hf hm hlam0 hlam1 halpha1 halpha2 hineq,
      hfpos.touchardOp l hm.le⟩

/-- **Theorem 4.3 (`λ = 0` specialization for $\mathcal{N}^*(\alpha)$).** For `f ∈
Complex.IsDixitPalClass τ A B ∩ IsPositiveCoeffAnalytic`, `0 < m`, `1 < alpha ≤ 4 / 3`, and
`(A - B) * ‖τ‖ * touchardStarlikeMomentSum l m 0 alpha ≤ alpha - 1`,
`IsUpperConvexPos alpha (touchardOp l m f)`. -/
theorem isUpperConvexPos_touchardOp_of_isDixitPal {τ : ℂ} {A B m alpha : ℝ} {l : ℕ}
    {f : ℂ → ℂ} (hf : IsDixitPalClass τ A B f) (hfpos : IsPositiveCoeffAnalytic f) (hm : 0 < m)
    (halpha1 : 1 < alpha) (halpha2 : alpha ≤ 4 / 3)
    (hineq : (A - B) * ‖τ‖ * touchardStarlikeMomentSum l m 0 alpha ≤ alpha - 1) :
    IsUpperConvexPos alpha (touchardOp l m f) :=
  (isUpperConvexMixedPos_zero_iff (by linarith : alpha ≤ 3 / 2)).mp
    (isUpperConvexMixedPos_touchardOp_of_isDixitPal hf hfpos hm le_rfl zero_lt_one halpha1
      (by linarith : alpha ≤ (3 + 0) / (2 * (1 + 0))) hineq)

end Theorem43

/-! ### Theorem 4.4: Integral operator $\mathcal{L}(\ell, m, z)$ in $\mathcal{N}^*(\lambda,
\alpha)$ -/

section Theorem44

/-- **Theorem 4.4 (repaired sharp characterization for $\mathcal{L}(\ell, m, z) \in
\mathcal{N}^*(\lambda, \alpha)$).** For `0 < m`, `0 ≤ lam < 1`, and
`1 < alpha ≤ (3 + lam) / (2 * (1 + lam))`, `IsUpperConvexMixedPos lam alpha (touchardIntegralOp
l m)` holds if and only if `touchardStarlikeMomentSum l m lam alpha ≤ alpha - 1`. -/
theorem isUpperConvexMixedPos_touchardIntegralOp_iff {l : ℕ} {m lam alpha : ℝ} (hm : 0 < m)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (halpha1 : 1 < alpha)
    (halpha2 : alpha ≤ (3 + lam) / (2 * (1 + lam))) :
    IsUpperConvexMixedPos lam alpha (touchardIntegralOp l m) ↔
      touchardStarlikeMomentSum l m lam alpha ≤ alpha - 1 := by
  have hpos := isPositiveCoeffAnalytic_touchardIntegralOp hm.le (l := l)
  rw [isUpperConvexMixedPos_iff_tsum_le hlam0 hlam1 halpha1 halpha2 hpos]
  have hcongr : (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) *
      (((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha) *
        (taylorCoeffZero (touchardIntegralOp l m) (k + 2)).re) =
      fun k : ℕ ↦ (((k + 2 : ℕ) : ℝ) - (1 + ((k + 2 : ℕ) : ℝ) * lam - lam) * alpha) *
        (taylorCoeffZero (touchardSeries l m) (k + 2)).re := by
    ext k
    rw [taylorCoeffZero_touchardIntegralOp_re, taylorCoeffZero_touchardSeries_re]
    have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    field_simp [hk2]
  rw [hcongr]
  have hsum := hasSum_touchardStarlikeWeight l m lam alpha
  rw [hsum.tsum_eq]
  exact and_iff_right hsum.summable

/-- **Theorem 4.4 (`λ = 0` specialization for $\mathcal{N}^*(\alpha)$).** For `0 < m` and
`1 < alpha ≤ 4 / 3`, `IsUpperConvexPos alpha (touchardIntegralOp l m)` holds if and only if
`touchardStarlikeMomentSum l m 0 alpha ≤ alpha - 1`. -/
theorem isUpperConvexPos_touchardIntegralOp_iff {l : ℕ} {m alpha : ℝ} (hm : 0 < m)
    (halpha1 : 1 < alpha) (halpha2 : alpha ≤ 4 / 3) :
    IsUpperConvexPos alpha (touchardIntegralOp l m) ↔
      touchardStarlikeMomentSum l m 0 alpha ≤ alpha - 1 := by
  rw [← isUpperConvexMixedPos_zero_iff (by linarith : alpha ≤ 3 / 2)]
  exact isUpperConvexMixedPos_touchardIntegralOp_iff hm le_rfl zero_lt_one halpha1
    (by linarith : alpha ≤ (3 + 0) / (2 * (1 + 0)))

end Theorem44

/-! ### Joint intended-domain non-vacuity and non-triviality witnesses -/

section IntendedDomainWitnesses

private lemma exp_neg_eighth_lt : Real.exp (-1 / 8 : ℝ) < 1 :=
  Real.exp_lt_one_iff.mpr (by norm_num)

private lemma exp_neg_fourth_lt : Real.exp (-1 / 4 : ℝ) < 1 :=
  Real.exp_lt_one_iff.mpr (by norm_num)

private lemma exp_neg_fourth_gt_zero : 0 < Real.exp (-1 / 4 : ℝ) :=
  Real.exp_pos _

private lemma taylorCoeffZero_id_two : taylorCoeffZero (id : ℂ → ℂ) 2 = 0 := by
  rw [taylorCoeffZero_def, iteratedDeriv_succ', show deriv (id : ℂ → ℂ) = fun _ ↦ 1 from
    funext deriv_id]
  simp [iteratedDeriv_const]

private lemma touchardSeries_ne_id {l : ℕ} {m : ℝ} (hm : 0 < m) :
    touchardSeries l m ≠ id := by
  intro heq
  have h1 : taylorCoeffZero (touchardSeries l m) 2 = taylorCoeffZero id 2 := by rw [heq]
  have hpos := taylorCoeffZero_touchardSeries_add_two l m 0
  rw [h1, taylorCoeffZero_id_two] at hpos
  have hre := congrArg Complex.re hpos
  rw [Complex.zero_re, Complex.ofReal_re] at hre
  have hval : 0 < ((0 + 1 : ℕ) : ℝ) ^ l * m ^ (0 + 1) / ((0 + 1).factorial : ℝ) *
      Real.exp (-m) := by positivity
  linarith

private lemma touchardIntegralOp_ne_id {l : ℕ} {m : ℝ} (hm : 0 < m) :
    touchardIntegralOp l m ≠ id := by
  intro heq
  have h1 : taylorCoeffZero (touchardIntegralOp l m) 2 = taylorCoeffZero id 2 := by rw [heq]
  have hpos := taylorCoeffZero_touchardIntegralOp_add_two l m 0
  rw [h1, taylorCoeffZero_id_two] at hpos
  have hre := congrArg Complex.re hpos
  rw [Complex.zero_re, Complex.ofReal_re] at hre
  have hval : 0 < ((0 + 1 : ℕ) : ℝ) ^ l * m ^ (0 + 1) /
      (((0 + 2 : ℕ) : ℝ) * ((0 + 1).factorial : ℝ)) * Real.exp (-m) := by positivity
  linarith

/-- Joint non-vacuity and non-triviality witness for Theorem 3.1 (both `l = 0` and `l = 1`):
non-identity `touchardSeries` belonging to `IsUpperStarlikeMixedPos`. -/
theorem exists_isUpperStarlikeMixedPos_touchardSeries :
    (IsUpperStarlikeMixedPos (1 / 2) (8 / 7) (touchardSeries 0 (1 / 4)) ∧
      touchardSeries 0 (1 / 4) ≠ id) ∧
    (IsUpperStarlikeMixedPos (1 / 2) (8 / 7) (touchardSeries 1 (1 / 8)) ∧
      touchardSeries 1 (1 / 8) ≠ id) := by
  have hm0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hm1 : (0 : ℝ) < 1 / 8 := by norm_num
  refine ⟨⟨(isUpperStarlikeMixedPos_touchardSeries_iff hm0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).mpr ?_, touchardSeries_ne_id hm0⟩,
    ⟨(isUpperStarlikeMixedPos_touchardSeries_ge_one_iff (l := 1) le_rfl hm1 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).mpr ?_, touchardSeries_ne_id hm1⟩⟩
  · rw [touchardStarlikeMomentSum_zero]
    linarith [Real.exp_pos (-1 / 4 : ℝ), exp_neg_fourth_lt]
  · rw [poissonMoment_two, poissonMoment_one]
    norm_num

/-- Joint non-vacuity and non-triviality witness for Theorem 3.2 (both `l = 0` and `l = 1`):
non-identity `touchardSeries` belonging to `IsUpperConvexMixedPos`. -/
theorem exists_isUpperConvexMixedPos_touchardSeries :
    (IsUpperConvexMixedPos (1 / 2) (7 / 6) (touchardSeries 0 (1 / 16)) ∧
      touchardSeries 0 (1 / 16) ≠ id) ∧
    (IsUpperConvexMixedPos (1 / 2) (7 / 6) (touchardSeries 1 (1 / 32)) ∧
      touchardSeries 1 (1 / 32) ≠ id) := by
  have hm0 : (0 : ℝ) < 1 / 16 := by norm_num
  have hm1 : (0 : ℝ) < 1 / 32 := by norm_num
  refine ⟨⟨(isUpperConvexMixedPos_touchardSeries_iff hm0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).mpr ?_, touchardSeries_ne_id hm0⟩,
    ⟨(isUpperConvexMixedPos_touchardSeries_ge_one_iff (l := 1) le_rfl hm1 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).mpr ?_, touchardSeries_ne_id hm1⟩⟩
  · rw [touchardConvexMomentSum_zero]
    have hexp : Real.exp (-1 / 16 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith [Real.exp_pos (-1 / 16 : ℝ), hexp]
  · rw [poissonMoment_three, poissonMoment_two, poissonMoment_one]
    norm_num

/-- Joint non-vacuity and non-triviality witness for Theorem 4.3:
with `τ = 1, A = 1/2, B = 0, l = 0, m = 1/4, lam = 1/2, alpha = 7/6`, the concrete quadratic
`f(z) = z + (1/8) z^2` satisfies `Complex.IsDixitPalClass 1 (1/2) 0 f` and
`IsPositiveCoeffAnalytic f`, yields `IsUpperConvexMixedPos (1/2) (7/6) (touchardOp 0 (1/4) f)`,
and satisfies `touchardOp 0 (1/4) f ≠ id`. -/
theorem exists_isUpperConvexMixedPos_touchardOp_of_isDixitPal :
    let f : ℂ → ℂ := fun z ↦ z + (1 / 8 : ℂ) * z ^ 2
    IsDixitPalClass 1 (1 / 2) 0 f ∧ IsPositiveCoeffAnalytic f ∧
      IsUpperConvexMixedPos (1 / 2) (7 / 6) (touchardOp 0 (1 / 4) f) ∧
      touchardOp 0 (1 / 4) f ≠ id := by
  intro f
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    differentiableOn_id.add ((differentiableOn_const _).mul (differentiableOn_id.pow 2))
  have hd : ∀ z : ℂ, deriv f z = 1 + (1 / 4 : ℂ) * z := fun z ↦ by
    have h := (hasDerivAt_id' z).add ((hasDerivAt_pow 2 z).const_mul (1 / 8 : ℂ))
    exact (h.congr_deriv (by ring)).deriv
  have hf_norm : IsNormalizedAnalytic f :=
    isNormalizedAnalytic_iff.mpr ⟨hf_diff, by simp [f], by simp [hd]⟩
  have hf_dp : IsDixitPalClass 1 (1 / 2) 0 f := by
    rw [isDixitPalClass_iff]
    refine ⟨hf_norm, one_ne_zero, by norm_num, by norm_num, by norm_num, fun z hz ↦ ?_⟩
    rw [hd z]
    simp only [sub_zero, mul_one, add_sub_cancel_left, ofReal_zero]
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    rw [show (1 / 4 : ℂ) * z = ((1 / 4 : ℝ) : ℂ) * z by norm_num, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num),
      show ((1 / 2 : ℝ) : ℂ) - 0 * (((1 / 4 : ℝ) : ℂ) * z) = ((1 / 2 : ℝ) : ℂ) by ring,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hf_pos : IsPositiveCoeffAnalytic f := by
    refine isPositiveCoeffAnalytic_iff_exists_hasSum.mpr
      ⟨fun k ↦ if k = 0 then (1 / 8 : ℝ) else 0,
        fun k ↦ by dsimp only; split_ifs <;> norm_num, fun z _ ↦ ?_⟩
    have hfin : HasSum (fun k : ℕ ↦ ((if k = 0 then (1 / 8 : ℝ) else 0 : ℝ) : ℂ) * z ^ (k + 2))
        (((if (0 : ℕ) = 0 then (1 / 8 : ℝ) else 0 : ℝ) : ℂ) * z ^ (0 + 2)) :=
      hasSum_single 0 fun k hk ↦ by simp [hk]
    simpa [f, add_sub_cancel_left] using hfin
  have hineq : ((1 / 2 : ℝ) - 0) * ‖(1 : ℂ)‖ *
      touchardStarlikeMomentSum 0 (1 / 4) (1 / 2) (7 / 6) ≤ 7 / 6 - 1 := by
    rw [norm_one, touchardStarlikeMomentSum_zero]
    linarith [Real.exp_pos (-1 / 4 : ℝ), exp_neg_fourth_lt]
  have hmain := isUpperConvexMixedPos_touchardOp_of_isDixitPal hf_dp hf_pos (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hineq
  have hne : touchardOp 0 (1 / 4) f ≠ id := by
    intro heq
    have hcoeff_eq : taylorCoeffZero (touchardOp 0 (1 / 4) f) 2 = taylorCoeffZero id 2 := by
      rw [heq]
    have hf2 : taylorCoeffZero f 2 = (1 / 8 : ℂ) := by
      let c : ℕ → ℂ := fun n ↦ match n with | 1 => 1 | 2 => (1 / 8 : ℂ) | _ => 0
      have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c n * z ^ n) (f z) :=
        fun z _ ↦ by
          have hfin : HasSum (fun n : ℕ ↦ c n * z ^ n) (∑ n ∈ Finset.range 3, c n * z ^ n) :=
            hasSum_sum_of_ne_finset_zero fun n hn ↦ by
              obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp (Finset.mem_range.not.mp hn))
              simp [c]
          simpa [Finset.sum_range_succ, c, f] using hfin
      simpa [c] using taylorCoeffZero_eq_of_hasSum_on_ball hsum 2
    have h0 := taylorCoeffZero_touchardOp_add_two 0 (1 / 4) hf_diff 0
    rw [hcoeff_eq, taylorCoeffZero_id_two, hf2] at h0
    have hre := congrArg Complex.re h0
    have hprod : 0 < ((((0 + 1 : ℕ) : ℝ) ^ 0 * (1 / 4 : ℝ) ^ (0 + 1) /
        ((0 + 1).factorial : ℝ) * Real.exp (-(1 / 4 : ℝ))) * (1 / 8 : ℝ)) := by positivity
    rw [Complex.zero_re, show (1 / 8 : ℂ) = ((1 / 8 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul,
      Complex.ofReal_re] at hre
    linarith
  exact ⟨hf_dp, hf_pos, hmain, hne⟩

/-- Joint non-vacuity and non-triviality witness for Theorem 4.4 (both `l = 0` and `l = 1`):
non-identity `touchardIntegralOp` belonging to `IsUpperConvexMixedPos`. -/
theorem exists_isUpperConvexMixedPos_touchardIntegralOp :
    (IsUpperConvexMixedPos (1 / 2) (7 / 6) (touchardIntegralOp 0 (1 / 4)) ∧
      touchardIntegralOp 0 (1 / 4) ≠ id) ∧
    (IsUpperConvexMixedPos (1 / 2) (7 / 6) (touchardIntegralOp 1 (1 / 8)) ∧
      touchardIntegralOp 1 (1 / 8) ≠ id) := by
  have hm0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hm1 : (0 : ℝ) < 1 / 8 := by norm_num
  refine ⟨⟨(isUpperConvexMixedPos_touchardIntegralOp_iff hm0 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).mpr ?_, touchardIntegralOp_ne_id hm0⟩,
    ⟨(isUpperConvexMixedPos_touchardIntegralOp_iff hm1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).mpr ?_, touchardIntegralOp_ne_id hm1⟩⟩
  · rw [touchardStarlikeMomentSum_zero]
    linarith [Real.exp_pos (-1 / 4 : ℝ), exp_neg_fourth_lt]
  · rw [touchardStarlikeMomentSum_of_one_le le_rfl, poissonMoment_two,
      poissonMoment_one]
    norm_num

end IntendedDomainWitnesses

end Papers.arxiv_2007_05439
