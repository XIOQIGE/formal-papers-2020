module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Francesc Aràndiga, Dionisio F. Yáñez, "General adaptive rational interpolation with maximum
   order close to discontinuities", arXiv:2010.00867 (v1), https://arxiv.org/abs/2010.00867, DOI:
   https://doi.org/10.1016/j.amc.2021.126795. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Papers.arxiv_2010_00867.OptimalWeights

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# General Order-`2r` Adaptive Rational Weights and Progressive Accuracy Near Discontinuities

General `(2r)`-point adaptive rational nonlinear weights, block-matrix and `ℓ¹`-normalized vector
equations, smooth and near-discontinuity weight asymptotics, progressive `O(h^{r + l₀})` midpoint
accuracy, and a counterexample to a printed superscript typo in F. Aràndiga and D. F. Yáñez,
*General adaptive rational interpolation with maximum order close to discontinuities*
(`arXiv:2010.00867v1`).

## Main declarations

* `Papers.arxiv_2010_00867.cellJumpIndicator`, `Papers.arxiv_2010_00867.adaptiveRationalAlpha`,
  `Papers.arxiv_2010_00867.adaptiveRationalWeight`,
  `Papers.arxiv_2010_00867.adaptiveRationalApprox`: cell-jump indicators `J_ξ`, weights `α_k`,
  `ω_k`, and midpoint approximation `\hat{f}_{j-1/2}`.
* `Papers.arxiv_2010_00867.sum_adaptiveRationalAlpha`,
  `Papers.arxiv_2010_00867.one_le_sum_adaptiveRationalAlpha`,
  `Papers.arxiv_2010_00867.adaptiveRationalAlpha_pos`,
  `Papers.arxiv_2010_00867.adaptiveRationalWeight_pos`,
  `Papers.arxiv_2010_00867.adaptiveRationalWeight_le_one`,
  `Papers.arxiv_2010_00867.sum_adaptiveRationalWeight`: column-sum identity, lower bound
  `1 ≤ ∑ α_k`, positivity, `ω_k ≤ 1`, and partition of unity.
* `Papers.arxiv_2010_00867.optimalWeightVec`, `Papers.arxiv_2010_00867.jumpIndicatorVec`,
  `Papers.arxiv_2010_00867.adaptiveWeightMatrixLeft`,
  `Papers.arxiv_2010_00867.adaptiveWeightMatrixRight`,
  `Papers.arxiv_2010_00867.adaptiveWeightMatrix`, `Papers.arxiv_2010_00867.adaptiveAlphaVec`,
  `Papers.arxiv_2010_00867.adaptiveWeightVec`,
  `Papers.arxiv_2010_00867.adaptiveWeightMatrixRight_eq_symm`,
  `Papers.arxiv_2010_00867.adaptiveAlphaVec_eq`,
  `Papers.arxiv_2010_00867.adaptiveWeightVec_eq_inv_norm_smul`: matrix form
  `𝔸^r = 𝕆^r + h^{-t} (A^r | \tilde{A}^r) 𝕁^r`, symmetry of `\tilde{A}^r`, and `ℓ¹` normalization
  `𝕎^r = ‖𝔸^r‖_{ℓ¹}⁻¹ • 𝔸^r`.
* `Papers.arxiv_2010_00867.adaptiveRationalWeight_smooth_isBigO`,
  `Papers.arxiv_2010_00867.adaptiveRationalWeight_rightJump_isBigO`,
  `Papers.arxiv_2010_00867.adaptiveRationalWeight_rightJump_open_isBigO`,
  `Papers.arxiv_2010_00867.adaptiveRationalWeight_leftJump_isBigO`,
  `Papers.arxiv_2010_00867.adaptiveRationalWeight_leftJump_open_isBigO`: `O(h^t)` weight
  asymptotics.
* `Papers.arxiv_2010_00867.adaptiveRationalApprox_smooth_isBigO`,
  `Papers.arxiv_2010_00867.adaptiveRationalApprox_rightJump_isBigO`,
  `Papers.arxiv_2010_00867.adaptiveRationalApprox_rightJump_open_isBigO`,
  `Papers.arxiv_2010_00867.adaptiveRationalApprox_leftJump_isBigO`,
  `Papers.arxiv_2010_00867.adaptiveRationalApprox_leftJump_open_isBigO`,
  `Papers.arxiv_2010_00867.not_adaptiveRationalWeight_leftJump_printed_superscript`: progressive
  `O(h^{2r})` / `O(h^{r + l₀})` accuracy and left-jump superscript counterexample.

## Source correspondence

* Section 4, Eqs. (27)–(29), lines 758–864: weights and matrix/`ℓ¹` representation.
* Section 4, Propositions 4.3, 4.4, and 4.5, lines 871–947: denominator identity and smooth/jump
  `O(h^t)` weight asymptotics.
* Section 4, Theorem 4.6, lines 949–1005: progressive `O(h^{2r})` and `O(h^{r + l₀})` accuracy.

## Formalization notes

See `README.md` (`## Formalization Notes`) for full details on source conventions and printed-text
discrepancies:

* Section 4, Proposition 4.5 (line 942) prints `C_{r-1, k}^{r - l₀ - 1}` instead of
  `C_{r-1, k}^{r + l₀ - 1}` for `r - l₀ ≤ k ≤ r - 1` (`l = r - 1 - l₀` in Eq. (28) gives
  `2r - l - 2 = r + l₀ - 1`). For `r = 4, l₀ = 2, k = 2`, `optimalWeight 4 1 3 2 = 0` whereas
  `ω_2 → 7 / 10 = optimalWeight 4 5 3 2`; verified in
  `Papers.arxiv_2010_00867.not_adaptiveRationalWeight_leftJump_printed_superscript` and proved with
  `r + l₀ - 1` in `Papers.arxiv_2010_00867.adaptiveRationalWeight_leftJump_isBigO`.
* Minor typographical notes in Section 4 (lines 820–998): line 820 writes `(2r) × (r - 1)` for
  `r × (2(r - 1))`; line 844 prints `C_{r-1, r-3}^{j + 2r - 4}` for `C_{r-1, r-3}^{2r - 4}`;
  Eq. (30) (line 881) leaves a free `k` after summing over `k`
  (`Papers.arxiv_2010_00867.sum_adaptiveRationalAlpha`); line 885 writes `J_{l-1}` for `J_l`;
  Proposition 4.4 (line 902) writes `l₀ ≤ k ≤ r` for `l₀ ≤ k ≤ r - 1`; and line 992 reverses the
  sign of `p_{l₀-1}^{r+l₀-1}(x_{j-1/2}) - f_{j-1/2}`.
-/

public section

open scoped Matrix Topology

namespace Papers.arxiv_2010_00867

/-! ### 1. Cell Jump Indicators and General Order-`2r` Adaptive Rational Weights -/

section AdaptiveWeights

/-- Powered cell-jump smoothness indicator `J_ξ = |f(x_{j+ξ}) - f(x_{j+ξ-1})|^{2t}`. -/
@[expose]
def cellJumpIndicator (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (t : ℕ) (ξ : ℤ) : ℝ :=
  |f (gridNode x₀ h (j + ξ)) - f (gridNode x₀ h (j + ξ - 1))| ^ (2 * t)
theorem cellJumpIndicator_def (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (t : ℕ) (ξ : ℤ) :
    cellJumpIndicator f x₀ h j t ξ =
      |f (gridNode x₀ h (j + ξ)) - f (gridNode x₀ h (j + ξ - 1))| ^ (2 * t) := rfl
/-- Every cell jump indicator `cellJumpIndicator f x₀ h j t ξ` is nonnegative. -/
theorem cellJumpIndicator_nonneg (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (t : ℕ) (ξ : ℤ) :
    0 ≤ cellJumpIndicator f x₀ h j t ξ := pow_nonneg (abs_nonneg _) _

/-- Unnormalized general order-`2r` adaptive rational weight `α_k`. -/
@[expose]
noncomputable def adaptiveRationalAlpha (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (r t k : ℕ) : ℝ :=
  optimalWeight r (2 * r - 1) (r - 1) k + (h ^ t)⁻¹ * ∑ l ∈ Finset.Ico (k + 1) r,
      optimalWeight r (r + l - 1) (l - 1) k * cellJumpIndicator f x₀ h j t (l : ℤ) +
    (h ^ t)⁻¹ * ∑ l ∈ Finset.range k, optimalWeight r (2 * r - l - 2) (r - 1) k *
      cellJumpIndicator f x₀ h j t (-(r : ℤ) + 1 + (l : ℤ))
theorem adaptiveRationalAlpha_def (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (r t k : ℕ) :
    adaptiveRationalAlpha f x₀ h j r t k = optimalWeight r (2 * r - 1) (r - 1) k +
      (h ^ t)⁻¹ * ∑ l ∈ Finset.Ico (k + 1) r,
        optimalWeight r (r + l - 1) (l - 1) k * cellJumpIndicator f x₀ h j t (l : ℤ) +
      (h ^ t)⁻¹ * ∑ l ∈ Finset.range k, optimalWeight r (2 * r - l - 2) (r - 1) k *
        cellJumpIndicator f x₀ h j t (-(r : ℤ) + 1 + (l : ℤ)) := rfl
/-- Equivalence of `adaptiveRationalAlpha` with negative integer powers `h ^ (-(t : ℤ))`. -/
theorem adaptiveRationalAlpha_eq_zpow (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (r t k : ℕ) :
    adaptiveRationalAlpha f x₀ h j r t k = optimalWeight r (2 * r - 1) (r - 1) k +
      h ^ (-(t : ℤ)) * ∑ l ∈ Finset.Ico (k + 1) r,
        optimalWeight r (r + l - 1) (l - 1) k * cellJumpIndicator f x₀ h j t (l : ℤ) +
      h ^ (-(t : ℤ)) * ∑ l ∈ Finset.range k, optimalWeight r (2 * r - l - 2) (r - 1) k *
        cellJumpIndicator f x₀ h j t (-(r : ℤ) + 1 + (l : ℤ)) := by
  rw [adaptiveRationalAlpha_def, zpow_neg, zpow_natCast]

/-- Normalized general order-`2r` adaptive rational weight `ω_k = α_k / ∑_{ξ=0}^{r-1} α_ξ`. -/
@[expose]
noncomputable def adaptiveRationalWeight (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (r t k : ℕ) : ℝ :=
  adaptiveRationalAlpha f x₀ h j r t k / ∑ ξ ∈ Finset.range r, adaptiveRationalAlpha f x₀ h j r t ξ
theorem adaptiveRationalWeight_def (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (r t k : ℕ) :
    adaptiveRationalWeight f x₀ h j r t k = adaptiveRationalAlpha f x₀ h j r t k /
      ∑ ξ ∈ Finset.range r, adaptiveRationalAlpha f x₀ h j r t ξ := rfl
/-- General order-`2r` adaptive rational midpoint approximation `\hat{f}_{j - 1/2}`. -/
@[expose]
noncomputable def adaptiveRationalApprox (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (r t : ℕ) : ℝ :=
  wenoApprox f x₀ h j r (adaptiveRationalWeight f x₀ h j r t)
theorem adaptiveRationalApprox_def (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (r t : ℕ) :
    adaptiveRationalApprox f x₀ h j r t =
      wenoApprox f x₀ h j r (adaptiveRationalWeight f x₀ h j r t) := rfl

variable {f : ℝ → ℝ} {x₀ h : ℝ} {j : ℤ} {r t k : ℕ}

private lemma adaptiveRationalAlpha_eq_symm_sum (hk : k < r) :
    adaptiveRationalAlpha f x₀ h j r t k = optimalWeight r (2 * r - 1) (r - 1) k +
      (h ^ t)⁻¹ * ∑ l ∈ Finset.Ico 1 r,
        (optimalWeight r (r + l - 1) (l - 1) k * cellJumpIndicator f x₀ h j t (l : ℤ) +
          optimalWeight r (r + l - 1) (r - 1) k * cellJumpIndicator f x₀ h j t (-(l : ℤ))) := by
  rw [adaptiveRationalAlpha_def]
  have hs₁ : (∑ l ∈ Finset.Ico (k + 1) r, optimalWeight r (r + l - 1) (l - 1) k *
      cellJumpIndicator f x₀ h j t (l : ℤ)) = ∑ l ∈ Finset.Ico 1 r,
        optimalWeight r (r + l - 1) (l - 1) k * cellJumpIndicator f x₀ h j t (l : ℤ) :=
    Finset.sum_subset (fun l hl ↦ by rw [Finset.mem_Ico] at hl ⊢; omega) fun l hl hnot ↦ by
      rw [Finset.mem_Ico] at hl hnot; rw [optimalWeight_eq_zero_of_gt (by omega), zero_mul]
  have hs₂ : (∑ l ∈ Finset.range k, optimalWeight r (2 * r - l - 2) (r - 1) k *
      cellJumpIndicator f x₀ h j t (-(r : ℤ) + 1 + (l : ℤ))) = ∑ l ∈ Finset.range (r - 1),
        optimalWeight r (2 * r - l - 2) (r - 1) k *
          cellJumpIndicator f x₀ h j t (-(r : ℤ) + 1 + (l : ℤ)) :=
    Finset.sum_subset (fun l hl ↦ by rw [Finset.mem_range] at hl ⊢; omega) fun l hl hnot ↦ by
      rw [Finset.mem_range] at hl hnot; rw [optimalWeight_eq_zero_of_lt (by omega), zero_mul]
  have hrev : (∑ l' ∈ Finset.range (r - 1), optimalWeight r (2 * r - l' - 2) (r - 1) k *
      cellJumpIndicator f x₀ h j t (-(r : ℤ) + 1 + (l' : ℤ))) = ∑ l ∈ Finset.Ico 1 r,
        optimalWeight r (r + l - 1) (r - 1) k * cellJumpIndicator f x₀ h j t (-(l : ℤ)) :=
    Finset.sum_bij' (fun l' _ ↦ r - 1 - l') (fun l _ ↦ r - 1 - l)
      (fun l' hl' ↦ by rw [Finset.mem_range] at hl'; rw [Finset.mem_Ico]; omega)
      (fun l hl ↦ by rw [Finset.mem_Ico] at hl; rw [Finset.mem_range]; omega)
      (fun l' hl' ↦ by rw [Finset.mem_range] at hl'; omega)
      (fun l hl ↦ by rw [Finset.mem_Ico] at hl; omega) fun l' hl' ↦ by
        rw [Finset.mem_range] at hl'
        rw [show 2 * r - l' - 2 = r + (r - 1 - l') - 1 from by omega,
          show -(r : ℤ) + 1 + (l' : ℤ) = -((r - 1 - l' : ℕ) : ℤ) from by omega]
  rw [hs₁, hs₂, hrev, Finset.sum_add_distrib]; ring

/-- Exact denominator column-sum identity: for `1 ≤ r`, summing `adaptiveRationalAlpha` over
`k ∈ Finset.range r` yields `1 + (h ^ t)⁻¹ * ∑_{l=1}^{r-1} (J_l + J_{-l})`. -/
theorem sum_adaptiveRationalAlpha (hr : 1 ≤ r) :
    ∑ k ∈ Finset.range r, adaptiveRationalAlpha f x₀ h j r t k = 1 + (h ^ t)⁻¹ *
      ∑ l ∈ Finset.Ico 1 r,
        (cellJumpIndicator f x₀ h j t (l : ℤ) + cellJumpIndicator f x₀ h j t (-(l : ℤ))) := by
  rw [Finset.sum_congr rfl fun k hk ↦ adaptiveRationalAlpha_eq_symm_sum (Finset.mem_range.mp hk),
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm,
    sum_optimalWeight_range hr (by omega) (by omega) (by omega)]
  congr 2; refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_Ico] at hl; rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    sum_optimalWeight_range hr (by omega) (by omega) (by omega),
    sum_optimalWeight_range hr (by omega) (by omega) (by omega), one_mul, one_mul]

/-- For `1 ≤ r` and `0 < h`, the denominator `∑_{k < r} α_k` is bounded below by `1`. -/
theorem one_le_sum_adaptiveRationalAlpha (hr : 1 ≤ r) (hh : 0 < h) :
    1 ≤ ∑ k ∈ Finset.range r, adaptiveRationalAlpha f x₀ h j r t k := by
  rw [sum_adaptiveRationalAlpha hr]
  have hsum := Finset.sum_nonneg fun l (_ : l ∈ Finset.Ico 1 r) ↦
    add_nonneg (cellJumpIndicator_nonneg f x₀ h j t (l : ℤ))
      (cellJumpIndicator_nonneg f x₀ h j t (-(l : ℤ)))
  linarith [mul_nonneg (inv_pos.mpr (pow_pos hh t)).le hsum]

/-- For `1 ≤ r`, `0 < h`, and `k < r`, `adaptiveRationalAlpha f x₀ h j r t k` is positive. -/
theorem adaptiveRationalAlpha_pos (hr : 1 ≤ r) (hh : 0 < h) (hk : k < r) :
    0 < adaptiveRationalAlpha f x₀ h j r t k := by
  rw [adaptiveRationalAlpha_eq_symm_sum hk]
  have hopt := optimalWeight_pos (r := r) (a := 2 * r - 1) (b := r - 1) (k := k)
    hr (by omega) (by omega) (by omega) (by omega) (by omega)
  have hs := Finset.sum_nonneg fun l (_ : l ∈ Finset.Ico 1 r) ↦ add_nonneg
    (mul_nonneg (optimalWeight_nonneg r (r + l - 1) (l - 1) k)
      (cellJumpIndicator_nonneg f x₀ h j t (l : ℤ)))
    (mul_nonneg (optimalWeight_nonneg r (r + l - 1) (r - 1) k)
      (cellJumpIndicator_nonneg f x₀ h j t (-(l : ℤ))))
  linarith [mul_nonneg (inv_pos.mpr (pow_pos hh t)).le hs]

/-- For `1 ≤ r`, `0 < h`, and `k < r`, `adaptiveRationalWeight f x₀ h j r t k` is positive. -/
theorem adaptiveRationalWeight_pos (hr : 1 ≤ r) (hh : 0 < h) (hk : k < r) :
    0 < adaptiveRationalWeight f x₀ h j r t k :=
  div_pos (adaptiveRationalAlpha_pos hr hh hk)
    (zero_lt_one.trans_le (one_le_sum_adaptiveRationalAlpha hr hh))
/-- For `1 ≤ r`, `0 < h`, and `k < r`, `adaptiveRationalWeight f x₀ h j r t k ≤ 1`. -/
theorem adaptiveRationalWeight_le_one (hr : 1 ≤ r) (hh : 0 < h) (hk : k < r) :
    adaptiveRationalWeight f x₀ h j r t k ≤ 1 := by
  rw [adaptiveRationalWeight_def,
    div_le_one (zero_lt_one.trans_le (one_le_sum_adaptiveRationalAlpha hr hh))]
  exact Finset.single_le_sum (fun ξ hξ ↦
    (adaptiveRationalAlpha_pos hr hh (Finset.mem_range.mp hξ)).le) (Finset.mem_range.mpr hk)
/-- Partition of unity: for `1 ≤ r` and `0 < h`, `adaptiveRationalWeight` sums to `1`. -/
theorem sum_adaptiveRationalWeight (hr : 1 ≤ r) (hh : 0 < h) :
    ∑ k ∈ Finset.range r, adaptiveRationalWeight f x₀ h j r t k = 1 := by
  simp only [adaptiveRationalWeight_def, ← Finset.sum_div]
  exact div_self (zero_lt_one.trans_le (one_le_sum_adaptiveRationalAlpha hr hh)).ne'

end AdaptiveWeights

/-! ### 2. Matrix and `ℓ¹`-Normalized Vector Formulation -/

section MatrixFormulation

/-- Centered `(2r)`-point optimal-weight vector `𝕆^r` indexed by `Fin r`. -/
@[expose]
noncomputable def optimalWeightVec (r : ℕ) : Fin r → ℝ :=
  fun k ↦ optimalWeight r (2 * r - 1) (r - 1) k.1
theorem optimalWeightVec_def (r : ℕ) :
    optimalWeightVec r = fun k : Fin r ↦ optimalWeight r (2 * r - 1) (r - 1) k.1 := rfl
@[simp, grind =] theorem optimalWeightVec_apply (r : ℕ) (k : Fin r) :
    optimalWeightVec r k = optimalWeight r (2 * r - 1) (r - 1) k.1 := rfl
/-- Ordered jump-indicator vector `𝕁^r = (J_{r-1}, …, J_1, J_{-1}, …, J_{-r+1})`. -/
@[expose]
def jumpIndicatorVec (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (r t : ℕ) : Fin (2 * (r - 1)) → ℝ :=
  fun idx ↦ if idx.1 < r - 1 then cellJumpIndicator f x₀ h j t (((r - 1 - idx.1 : ℕ) : ℤ))
    else cellJumpIndicator f x₀ h j t (-(((idx.1 - (r - 1) + 1 : ℕ) : ℤ)))
theorem jumpIndicatorVec_def (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (r t : ℕ) :
    jumpIndicatorVec f x₀ h j r t = fun idx : Fin (2 * (r - 1)) ↦
      if idx.1 < r - 1 then cellJumpIndicator f x₀ h j t (((r - 1 - idx.1 : ℕ) : ℤ))
      else cellJumpIndicator f x₀ h j t (-(((idx.1 - (r - 1) + 1 : ℕ) : ℤ))) := rfl
theorem jumpIndicatorVec_apply_of_lt (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (r t : ℕ)
    (idx : Fin (2 * (r - 1))) (hidx : idx.1 < r - 1) :
    jumpIndicatorVec f x₀ h j r t idx = cellJumpIndicator f x₀ h j t (((r - 1 - idx.1 : ℕ) : ℤ)) :=
  ite_eq_left_iff.mpr fun hn ↦ absurd hidx hn
theorem jumpIndicatorVec_apply_of_ge (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (r t : ℕ)
    (idx : Fin (2 * (r - 1))) (hidx : r - 1 ≤ idx.1) : jumpIndicatorVec f x₀ h j r t idx =
      cellJumpIndicator f x₀ h j t (-(((idx.1 - (r - 1) + 1 : ℕ) : ℤ))) :=
  ite_eq_right_iff.mpr fun hp ↦ absurd hp (Nat.not_lt.mpr hidx)
/-- Left `r × (r - 1)` optimal-weight block `A^r` multiplying `(J_{r-1}, …, J_1)`. -/
@[expose]
noncomputable def adaptiveWeightMatrixLeft (r : ℕ) : Matrix (Fin r) (Fin (r - 1)) ℝ :=
  Matrix.of fun k c ↦ optimalWeight r (2 * r - 2 - c.1) (r - 2 - c.1) k.1
theorem adaptiveWeightMatrixLeft_def (r : ℕ) : adaptiveWeightMatrixLeft r =
    Matrix.of fun k c ↦ optimalWeight r (2 * r - 2 - c.1) (r - 2 - c.1) k.1 := rfl
@[simp, grind =] theorem adaptiveWeightMatrixLeft_apply (r : ℕ) (k : Fin r) (c : Fin (r - 1)) :
    adaptiveWeightMatrixLeft r k c = optimalWeight r (2 * r - 2 - c.1) (r - 2 - c.1) k.1 := rfl
/-- Right `r × (r - 1)` optimal-weight block `\tilde{A}^r` multiplying `(J_{-1}, …, J_{-r+1})`. -/
@[expose]
noncomputable def adaptiveWeightMatrixRight (r : ℕ) : Matrix (Fin r) (Fin (r - 1)) ℝ :=
  Matrix.of fun k d ↦ optimalWeight r (r + d.1) (r - 1) k.1
theorem adaptiveWeightMatrixRight_def (r : ℕ) :
    adaptiveWeightMatrixRight r = Matrix.of fun k d ↦ optimalWeight r (r + d.1) (r - 1) k.1 := rfl
@[simp, grind =] theorem adaptiveWeightMatrixRight_apply (r : ℕ) (k : Fin r) (d : Fin (r - 1)) :
    adaptiveWeightMatrixRight r k d = optimalWeight r (r + d.1) (r - 1) k.1 := rfl
/-- Combined `r × (2 * (r - 1))` optimal-weight matrix `(A^r | \tilde{A}^r)`. -/
@[expose]
noncomputable def adaptiveWeightMatrix (r : ℕ) : Matrix (Fin r) (Fin (2 * (r - 1))) ℝ :=
  Matrix.of fun k idx ↦ if h : idx.1 < r - 1 then adaptiveWeightMatrixLeft r k ⟨idx.1, h⟩
    else adaptiveWeightMatrixRight r k ⟨idx.1 - (r - 1), by omega⟩
theorem adaptiveWeightMatrix_def (r : ℕ) : adaptiveWeightMatrix r = Matrix.of fun k idx ↦
    if h : idx.1 < r - 1 then adaptiveWeightMatrixLeft r k ⟨idx.1, h⟩
    else adaptiveWeightMatrixRight r k ⟨idx.1 - (r - 1), by omega⟩ := rfl
theorem adaptiveWeightMatrix_apply_of_lt (r : ℕ) (k : Fin r) (idx : Fin (2 * (r - 1)))
    (hidx : idx.1 < r - 1) :
    adaptiveWeightMatrix r k idx = adaptiveWeightMatrixLeft r k ⟨idx.1, hidx⟩ := by
  simp only [adaptiveWeightMatrix_def, Matrix.of_apply, hidx, ↓reduceDIte]
theorem adaptiveWeightMatrix_apply_of_ge (r : ℕ) (k : Fin r) (idx : Fin (2 * (r - 1)))
    (hidx : r - 1 ≤ idx.1) :
    adaptiveWeightMatrix r k idx = adaptiveWeightMatrixRight r k ⟨idx.1 - (r - 1), by omega⟩ := by
  have hnot : ¬idx.1 < r - 1 := Nat.not_lt.mpr hidx
  simp only [adaptiveWeightMatrix_def, Matrix.of_apply, hnot, ↓reduceDIte]
/-- Unnormalized adaptive weight vector `𝔸^r = (α_0, …, α_{r-1})`. -/
@[expose]
noncomputable def adaptiveAlphaVec (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (r t : ℕ) : Fin r → ℝ :=
  fun k ↦ adaptiveRationalAlpha f x₀ h j r t k.1
theorem adaptiveAlphaVec_def (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (r t : ℕ) :
    adaptiveAlphaVec f x₀ h j r t = fun k : Fin r ↦ adaptiveRationalAlpha f x₀ h j r t k.1 := rfl
@[simp, grind =] theorem adaptiveAlphaVec_apply (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (r t : ℕ)
    (k : Fin r) : adaptiveAlphaVec f x₀ h j r t k = adaptiveRationalAlpha f x₀ h j r t k.1 := rfl
/-- Normalized adaptive rational weight vector `𝕎^r = (ω_0, …, ω_{r-1})`. -/
@[expose]
noncomputable def adaptiveWeightVec (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (r t : ℕ) : Fin r → ℝ :=
  fun k ↦ adaptiveRationalWeight f x₀ h j r t k.1
theorem adaptiveWeightVec_def (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (r t : ℕ) :
    adaptiveWeightVec f x₀ h j r t = fun k : Fin r ↦ adaptiveRationalWeight f x₀ h j r t k.1 := rfl
@[simp, grind =] theorem adaptiveWeightVec_apply (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (r t : ℕ)
    (k : Fin r) : adaptiveWeightVec f x₀ h j r t k = adaptiveRationalWeight f x₀ h j r t k.1 := rfl

/-- Reflection-symmetry rewrite of `adaptiveWeightMatrixRight`. -/
theorem adaptiveWeightMatrixRight_eq_symm {r : ℕ} (k : Fin r) (d : Fin (r - 1)) :
    adaptiveWeightMatrixRight r k d =
      if r - 1 - d.1 ≤ k.1 then optimalWeight r (r + d.1) d.1 (r - 1 - k.1) else 0 := by
  rw [adaptiveWeightMatrixRight_apply]; have hd := d.2; have hk := k.2; split_ifs with hle
  · have hsymm := optimalWeight_sub_one_symm (r := r) (l := d.1 + 1) (k := r - 1 - k.1)
      (by omega) (by omega) (by omega)
    rwa [show r + (d.1 + 1) - 1 = r + d.1 from by omega, show d.1 + 1 - 1 = d.1 from by omega,
      show r - 1 - (r - 1 - k.1) = k.1 from by omega, eq_comm] at hsymm
  · exact optimalWeight_eq_zero_of_lt (by omega)

/-- Matrix-vector representation `𝔸^r = 𝕆^r + (h ^ t)⁻¹ • ((A^r | \tilde{A}^r) *ᵥ 𝕁^r)`. -/
theorem adaptiveAlphaVec_eq (f : ℝ → ℝ) (x₀ h : ℝ) (j : ℤ) (r t : ℕ) :
    adaptiveAlphaVec f x₀ h j r t = optimalWeightVec r +
      (h ^ t)⁻¹ • (adaptiveWeightMatrix r *ᵥ jumpIndicatorVec f x₀ h j r t) := by
  ext k; simp only [adaptiveAlphaVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    optimalWeightVec_apply, adaptiveRationalAlpha_eq_symm_sum k.2, Finset.sum_add_distrib,
    Matrix.mulVec, dotProduct]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun idx : Fin (2 * (r - 1)) ↦ idx.1 < r - 1)]
  congr 2; refine congrArg₂ (· + ·) (Eq.symm ?_) (Eq.symm ?_)
  · refine Finset.sum_bij' (fun idx _ ↦ r - 1 - idx.1)
      (fun l hl ↦ ⟨r - 1 - l, by rw [Finset.mem_Ico] at hl; omega⟩)
      (fun idx hidx ↦ Finset.mem_Ico.mpr ⟨by have := (Finset.mem_filter.mp hidx).2; omega,
        by have := (Finset.mem_filter.mp hidx).2; omega⟩)
      (fun l hl ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by dsimp; rw [Finset.mem_Ico] at hl; omega⟩)
      (fun idx hidx ↦ by have := (Finset.mem_filter.mp hidx).2; ext; dsimp; omega)
      (fun l hl ↦ by rw [Finset.mem_Ico] at hl; dsimp; omega) fun idx hidx ↦ ?_
    have hlt := (Finset.mem_filter.mp hidx).2
    rw [adaptiveWeightMatrix_apply_of_lt r k idx hlt, adaptiveWeightMatrixLeft_apply,
      jumpIndicatorVec_apply_of_lt _ _ _ _ _ _ idx hlt,
      show 2 * r - 2 - idx.1 = r + (r - 1 - idx.1) - 1 from by omega,
      show r - 2 - idx.1 = r - 1 - idx.1 - 1 from by omega]
  · refine Finset.sum_bij' (fun idx _ ↦ idx.1 - (r - 1) + 1)
      (fun l hl ↦ ⟨r - 2 + l, by rw [Finset.mem_Ico] at hl; omega⟩)
      (fun idx hidx ↦ Finset.mem_Ico.mpr ⟨by omega,
        by have := (Finset.mem_filter.mp hidx).2; have := idx.2; omega⟩)
      (fun l hl ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by dsimp; rw [Finset.mem_Ico] at hl; omega⟩)
      (fun idx hidx ↦ by have := (Finset.mem_filter.mp hidx).2; have := idx.2; ext; dsimp; omega)
      (fun l hl ↦ by rw [Finset.mem_Ico] at hl; dsimp; omega) fun idx hidx ↦ ?_
    have hge := Nat.le_of_not_lt (Finset.mem_filter.mp hidx).2; have := idx.2
    rw [adaptiveWeightMatrix_apply_of_ge r k idx hge, adaptiveWeightMatrixRight_apply,
      jumpIndicatorVec_apply_of_ge _ _ _ _ _ _ idx hge,
      show r + (idx.1 - (r - 1)) = r + (idx.1 - (r - 1) + 1) - 1 from by omega]

/-- For `0 < h`, the `ℓ¹` norm of `adaptiveAlphaVec` equals `∑_{ξ < r} α_ξ`. -/
theorem norm_toLp_one_adaptiveAlphaVec {f : ℝ → ℝ} {x₀ h : ℝ} {j : ℤ} {r t : ℕ} (hh : 0 < h) :
    ‖WithLp.toLp 1 (adaptiveAlphaVec f x₀ h j r t)‖ =
      ∑ ξ ∈ Finset.range r, adaptiveRationalAlpha f x₀ h j r t ξ := by
  rw [PiLp.norm_eq_of_L1, ← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  have hpos := adaptiveRationalAlpha_pos (f := f) (x₀ := x₀) (j := j) (t := t)
    (by have := ξ.2; omega) hh ξ.2
  simp only [adaptiveAlphaVec_apply, Real.norm_eq_abs, abs_of_pos hpos]

/-- `ℓ¹`-normalized vector equation `𝕎^r = ‖𝔸^r‖_{ℓ¹}⁻¹ • 𝔸^r` for `0 < h`. -/
theorem adaptiveWeightVec_eq_inv_norm_smul {f : ℝ → ℝ} {x₀ h : ℝ} {j : ℤ} {r t : ℕ} (hh : 0 < h) :
    adaptiveWeightVec f x₀ h j r t =
      (‖WithLp.toLp 1 (adaptiveAlphaVec f x₀ h j r t)‖)⁻¹ • adaptiveAlphaVec f x₀ h j r t := by
  ext k; rw [adaptiveWeightVec_apply, Pi.smul_apply, smul_eq_mul, norm_toLp_one_adaptiveAlphaVec hh,
    adaptiveAlphaVec_apply, adaptiveRationalWeight_def, div_eq_inv_mul]

end MatrixFormulation

/-! ### 3. Smooth and Near-Discontinuity Weight Asymptotics -/

section WeightAsymptotics
private lemma isBigO_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ) (g : ℝ → ℝ)
    (hF : ∀ i ∈ s, F i =O[𝓝[>] (0 : ℝ)] g) : (fun h ↦ ∑ i ∈ s, F i h) =O[𝓝[>] (0 : ℝ)] g :=
  (Asymptotics.IsBigO.sum hF).congr_left fun h ↦ Finset.sum_apply h s F
private lemma pow_ge_isBigO_pow {p q : ℕ} (hpq : q ≤ p) :
    (fun h : ℝ ↦ h ^ p) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ q := by
  refine Asymptotics.IsBigO.of_bound 1 ?_; filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h hh
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hh.1 p),
    abs_of_pos (pow_pos hh.1 q), one_mul]; exact pow_le_pow_of_le_one hh.1.le hh.2.le hpq
private lemma isBigO_one_of_isBigO_pow {t : ℕ} {g : ℝ → ℝ}
    (hg : g =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ t) : g =O[𝓝[>] (0 : ℝ)] fun _ ↦ (1 : ℝ) :=
  (hg.trans (pow_ge_isBigO_pow (Nat.zero_le t))).congr_right fun _ ↦ pow_zero _
private lemma inv_pow_mul_cellJumpIndicator_isBigO {f g : ℝ → ℝ} {A B : ℝ} {t : ℕ} {ξ : ℤ}
    {x₀ : ℝ → ℝ} {j : ℝ → ℤ} (hAB : A < B) (hg : ContDiffOn ℝ 1 g (Set.Icc A B))
    (hev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      gridNode (x₀ h) h (j h + ξ - 1) ∈ Set.Icc A B ∧ gridNode (x₀ h) h (j h + ξ) ∈ Set.Icc A B ∧
        f (gridNode (x₀ h) h (j h + ξ - 1)) = g (gridNode (x₀ h) h (j h + ξ - 1)) ∧
        f (gridNode (x₀ h) h (j h + ξ)) = g (gridNode (x₀ h) h (j h + ξ))) :
    (fun h ↦ (h ^ t)⁻¹ * cellJumpIndicator f (x₀ h) h (j h) t ξ) =O[𝓝[>] (0 : ℝ)]
      fun h ↦ h ^ t := by
  obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hAB.le)
    (hg.continuousOn_derivWithin (uniqueDiffOn_Icc hAB) le_rfl).norm
  set M := ‖derivWithin g (Set.Icc A B) y₀‖; refine Asymptotics.IsBigO.of_bound (M ^ (2 * t)) ?_
  filter_upwards [self_mem_nhdsWithin, hev] with h hh ⟨hx₁, hx₂, hfg₁, hfg₂⟩
  have hdiff : |f (gridNode (x₀ h) h (j h + ξ)) - f (gridNode (x₀ h) h (j h + ξ - 1))| ≤ M * h := by
    rw [hfg₁, hfg₂]; have hmvt := (convex_Icc A B).norm_image_sub_le_of_norm_derivWithin_le
      (hg.differentiableOn one_ne_zero) (fun z hz ↦ isMaxOn_iff.mp hy₀ z hz) hx₁ hx₂
    simp only [Real.norm_eq_abs, gridNode_sub_gridNode] at hmvt; exact hmvt.trans_eq (by
      rw [show ((j h + ξ : ℤ) : ℝ) - ((j h + ξ - 1 : ℤ) : ℝ) = 1 from by push_cast; ring,
        one_mul, abs_of_pos hh, ← Real.norm_eq_abs])
  have hJ : cellJumpIndicator f (x₀ h) h (j h) t ξ ≤ M ^ (2 * t) * h ^ (2 * t) := by
    rw [cellJumpIndicator_def, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff (2 * t)
  have hht_pos : 0 < h ^ t := pow_pos hh t; rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hht_pos.le) (cellJumpIndicator_nonneg _ _ _ _ _ _)),
    abs_of_pos hht_pos]
  calc (h ^ t)⁻¹ * cellJumpIndicator f (x₀ h) h (j h) t ξ
      ≤ (h ^ t)⁻¹ * (M ^ (2 * t) * h ^ (2 * t)) :=
        mul_le_mul_of_nonneg_left hJ (inv_nonneg.mpr hht_pos.le)
    _ = M ^ (2 * t) * h ^ t := by
        rw [show 2 * t = t + t from by omega, pow_add]; field_simp [hht_pos.ne']; ring
private lemma sum_pair_jump_isBigO (s : Finset ℕ) (w₁ w₂ : ℕ → ℝ)
    {f : ℝ → ℝ} {t : ℕ} {x₀ : ℝ → ℝ} {j : ℝ → ℤ}
    (hJ₁ : ∀ l ∈ s, (fun h ↦ (h ^ t)⁻¹ * cellJumpIndicator f (x₀ h) h (j h) t (l : ℤ))
      =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ t)
    (hJ₂ : ∀ l ∈ s, (fun h ↦ (h ^ t)⁻¹ * cellJumpIndicator f (x₀ h) h (j h) t (-(l : ℤ)))
      =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ t) :
    (fun h ↦ (h ^ t)⁻¹ * ∑ l ∈ s, (w₁ l * cellJumpIndicator f (x₀ h) h (j h) t (l : ℤ) +
      w₂ l * cellJumpIndicator f (x₀ h) h (j h) t (-(l : ℤ)))) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ t := by
  refine (isBigO_finset_sum s (fun l h ↦
      w₁ l * ((h ^ t)⁻¹ * cellJumpIndicator f (x₀ h) h (j h) t (l : ℤ)) +
        w₂ l * ((h ^ t)⁻¹ * cellJumpIndicator f (x₀ h) h (j h) t (-(l : ℤ))))
      (fun h ↦ h ^ t) fun l hl ↦
        ((hJ₁ l hl).const_mul_left (w₁ l)).add ((hJ₂ l hl).const_mul_left (w₂ l))).congr_left
    fun h ↦ ?_; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Smooth-stencil weight asymptotics: if `f` is `C^1` on `[A, B]` and `[x_{j-r}, x_{j+r-1}]` is
eventually contained in `[A, B]`, then `adaptiveRationalWeight f (x₀ h) h (j h) r t k` approaches
`optimalWeight r (2 * r - 1) (r - 1) k` at rate `O(h ^ t)` for every `k < r`. -/
theorem adaptiveRationalWeight_smooth_isBigO {f : ℝ → ℝ} {A B : ℝ} {r t : ℕ}
    {x₀ : ℝ → ℝ} {j : ℝ → ℤ} (hr : 1 ≤ r) (hAB : A < B) (hf : ContDiffOn ℝ 1 f (Set.Icc A B))
    (hsub : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      Set.Icc (gridNode (x₀ h) h (j h - (r : ℤ))) (gridNode (x₀ h) h (j h + (r : ℤ) - 1)) ⊆
        Set.Icc A B) : ∀ k < r, (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) r t k -
        optimalWeight r (2 * r - 1) (r - 1) k) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ t := by
  have hcell : ∀ ξ : ℤ, -(r : ℤ) + 1 ≤ ξ → ξ ≤ (r : ℤ) - 1 →
      (fun h ↦ (h ^ t)⁻¹ * cellJumpIndicator f (x₀ h) h (j h) t ξ) =O[𝓝[>] (0 : ℝ)]
        fun h ↦ h ^ t := fun ξ hξ₁ hξ₂ ↦ by
    refine inv_pow_mul_cellJumpIndicator_isBigO hAB hf ?_
    filter_upwards [self_mem_nhdsWithin, hsub] with h hh hsub_h
    exact ⟨hsub_h ⟨gridNode_mono hh.le (by omega), gridNode_mono hh.le (by omega)⟩,
      hsub_h ⟨gridNode_mono hh.le (by omega), gridNode_mono hh.le (by omega)⟩, rfl, rfl⟩
  have hpos : ∀ l ∈ Finset.Ico 1 r, (fun h ↦ (h ^ t)⁻¹ *
      cellJumpIndicator f (x₀ h) h (j h) t (l : ℤ)) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ t :=
    fun l hl ↦ by rw [Finset.mem_Ico] at hl; exact hcell (l : ℤ) (by omega) (by omega)
  have hneg : ∀ l ∈ Finset.Ico 1 r, (fun h ↦ (h ^ t)⁻¹ *
      cellJumpIndicator f (x₀ h) h (j h) t (-(l : ℤ))) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ t :=
    fun l hl ↦ by rw [Finset.mem_Ico] at hl; exact hcell (-(l : ℤ)) (by omega) (by omega)
  have hden_sub : (fun h ↦ (∑ ξ ∈ Finset.range r, adaptiveRationalAlpha f (x₀ h) h (j h) r t ξ) - 1)
      =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ t :=
    (sum_pair_jump_isBigO (Finset.Ico 1 r) (fun _ ↦ 1) (fun _ ↦ 1) hpos hneg).congr_left fun h ↦ by
      rw [sum_adaptiveRationalAlpha hr]; simp only [one_mul, add_sub_cancel_left]
  have hinv_D : (fun h ↦ (∑ ξ ∈ Finset.range r, adaptiveRationalAlpha f (x₀ h) h (j h) r t ξ)⁻¹)
      =O[𝓝[>] (0 : ℝ)] fun _ ↦ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_; filter_upwards [self_mem_nhdsWithin] with h hh
    have hD := one_le_sum_adaptiveRationalAlpha (f := f) (x₀ := x₀ h) (j := j h) (t := t) hr hh
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, one_mul,
      abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le hD))]; exact inv_le_one_of_one_le₀ hD
  intro k hk; have hnum : (fun h ↦ adaptiveRationalAlpha f (x₀ h) h (j h) r t k -
      optimalWeight r (2 * r - 1) (r - 1) k) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ t :=
    (sum_pair_jump_isBigO (Finset.Ico 1 r) (fun l ↦ optimalWeight r (r + l - 1) (l - 1) k)
      (fun l ↦ optimalWeight r (r + l - 1) (r - 1) k) hpos hneg).congr_left fun h ↦ by
        rw [adaptiveRationalAlpha_eq_symm_sum hk, add_sub_cancel_left]
  refine (((hnum.sub (hden_sub.const_mul_left (optimalWeight r (2 * r - 1) (r - 1) k))).mul
    hinv_D).congr_right fun _ ↦ mul_one _).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with h hh; have hDp := zero_lt_one.trans_le
    (one_le_sum_adaptiveRationalAlpha (f := f) (x₀ := x₀ h) (j := j h) (t := t) hr hh)
  rw [adaptiveRationalWeight_def, ← div_eq_mul_inv, eq_comm, eq_div_iff hDp.ne', sub_mul,
    div_mul_cancel₀ _ hDp.ne']; ring
/-- Specialization of `adaptiveRationalWeight_smooth_isBigO` to `t = 2 * r - 1`. -/
theorem adaptiveRationalWeight_smooth_maxOrder_isBigO {f : ℝ → ℝ} {A B : ℝ} {r : ℕ}
    {x₀ : ℝ → ℝ} {j : ℝ → ℤ} (hr : 1 ≤ r) (hAB : A < B) (hf : ContDiffOn ℝ 1 f (Set.Icc A B))
    (hsub : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      Set.Icc (gridNode (x₀ h) h (j h - (r : ℤ))) (gridNode (x₀ h) h (j h + (r : ℤ) - 1)) ⊆
        Set.Icc A B) : ∀ k < r, (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) r (2 * r - 1) k -
        optimalWeight r (2 * r - 1) (r - 1) k) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ (2 * r - 1) :=
  adaptiveRationalWeight_smooth_isBigO hr hAB hf hsub

private lemma eventually_branches_of_jump_cell {f f_L f_R : ℝ → ℝ} {A B x_d : ℝ} {r n : ℕ} {m : ℤ}
    {x₀ : ℝ → ℝ} {j : ℝ → ℤ} (hxd_AB : x_d ∈ Set.Ioo A B)
    (hfL : ContDiffOn ℝ n f_L (Set.Icc A B)) (hfR : ContDiffOn ℝ n f_R (Set.Icc A B))
    (heqL : Set.EqOn f f_L (Set.Ico A x_d)) (heqR : Set.EqOn f f_R (Set.Ioc x_d B))
    (hm₁ : -(r : ℤ) + 1 ≤ m) (hm₂ : m ≤ (r : ℤ) - 1) (hcell : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      let a := gridNode (x₀ h) h (j h + m - 1); let b := gridNode (x₀ h) h (j h + m)
      x_d ∈ Set.Icc a b ∧ ContinuousWithinAt f (Set.Iic a) a ∧ ContinuousWithinAt f (Set.Ici b) b) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), A < gridNode (x₀ h) h (j h - (r : ℤ)) ∧
      gridNode (x₀ h) h (j h + (r : ℤ) - 1) < B ∧
      Set.EqOn f f_L (Set.Icc A (gridNode (x₀ h) h (j h + m - 1))) ∧
      Set.EqOn f f_R (Set.Icc (gridNode (x₀ h) h (j h + m)) B) := by
  set W : ℝ := 2 * (r : ℝ) + 1; have hW : 0 < W := by positivity
  filter_upwards [Ioo_mem_nhdsGT (lt_min (div_pos (sub_pos.mpr hxd_AB.1) hW)
    (div_pos (sub_pos.mpr hxd_AB.2) hW)), hcell] with h ⟨hh, hhδ⟩ ⟨hxd_h, hca, hcb⟩
  have hWh_L := (mul_lt_mul_of_pos_left (hhδ.trans_le (min_le_left _ _)) hW).trans_eq
    (mul_div_cancel₀ _ hW.ne')
  have hWh_R := (mul_lt_mul_of_pos_left (hhδ.trans_le (min_le_right _ _)) hW).trans_eq
    (mul_div_cancel₀ _ hW.ne')
  have hspan : ∀ p q : ℤ, p - q ≤ 2 * (r : ℤ) →
      gridNode (x₀ h) h p - gridNode (x₀ h) h q ≤ W * h := fun p q hpq ↦ by
    rw [gridNode_sub_gridNode]; refine mul_le_mul_of_nonneg_right ?_ hh.le
    have hc := Int.cast_le (R := ℝ).mpr hpq; push_cast at hc ⊢; dsimp only [W]; linarith
  have hAL : A < gridNode (x₀ h) h (j h - (r : ℤ)) := by
    linarith [hspan (j h + m) (j h - (r : ℤ)) (by omega), hxd_h.2]
  have hRB : gridNode (x₀ h) h (j h + (r : ℤ) - 1) < B := by
    linarith [hspan (j h + (r : ℤ) - 1) (j h + m - 1) (by omega), hxd_h.1]
  set a := gridNode (x₀ h) h (j h + m - 1); set b := gridNode (x₀ h) h (j h + m)
  have hAa : A < a := hAL.trans_le (gridNode_mono hh.le (by omega))
  have hab : a < b := gridNode_strictMono hh (by omega)
  have hbB : b < B := (gridNode_mono hh.le (by omega)).trans_lt hRB
  have ha_AB : a ∈ Set.Icc A B := ⟨hAa.le, (hab.trans hbB).le⟩
  have hb_AB : b ∈ Set.Icc A B := ⟨(hAa.trans hab).le, hbB.le⟩
  have hIcc_L : Set.Icc A B ∈ 𝓝[<] a :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT hAa) fun y hy ↦ ⟨hy.1.le, hy.2.le.trans ha_AB.2⟩
  have hIcc_R : Set.Icc A B ∈ 𝓝[>] b :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT hbB) fun y hy ↦ ⟨hb_AB.1.trans hy.1.le, hy.2.le⟩
  have hfa := tendsto_nhds_unique (hca.mono Set.Iio_subset_Iic_self).tendsto
    (((hfL.continuousOn.continuousWithinAt ha_AB).mono_of_mem_nhdsWithin hIcc_L).tendsto.congr'
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT hAa)
        fun y hy ↦ (heqL ⟨hy.1.le, hy.2.trans_le hxd_h.1⟩).symm))
  have hfb := tendsto_nhds_unique (hcb.mono Set.Ioi_subset_Ici_self).tendsto
    (((hfR.continuousOn.continuousWithinAt hb_AB).mono_of_mem_nhdsWithin hIcc_R).tendsto.congr'
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT hbB)
        fun y hy ↦ (heqR ⟨hxd_h.2.trans_lt hy.1, hy.2.le⟩).symm))
  exact ⟨hAL, hRB,
    fun x hx ↦ (eq_or_lt_of_le hx.2).elim (fun e ↦ e ▸ hfa) fun l ↦ heqL ⟨hx.1, l.trans_le hxd_h.1⟩,
    fun x hx ↦ (eq_or_lt_of_le hx.1).elim (fun e ↦ e ▸ hfb) fun l ↦ heqR ⟨hxd_h.2.trans_lt l, hx.2⟩⟩
private lemma jump_cell_indicator_asymptotics {f : ℝ → ℝ} {A B x_d : ℝ} {r t : ℕ} {m : ℤ}
    {x₀ : ℝ → ℝ} {j : ℝ → ℤ} (hf : HasIsolatedStencilJump f A B x_d 1)
    (hm₁ : -(r : ℤ) + 1 ≤ m) (hm₂ : m ≤ (r : ℤ) - 1) (hcell : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      let a := gridNode (x₀ h) h (j h + m - 1); let b := gridNode (x₀ h) h (j h + m)
      x_d ∈ Set.Icc a b ∧ ContinuousWithinAt f (Set.Iic a) a ∧ ContinuousWithinAt f (Set.Ici b) b) :
    (∃ c₀ > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), c₀ ≤ cellJumpIndicator f (x₀ h) h (j h) t m) ∧
      ∀ ξ : ℤ, -(r : ℤ) + 1 ≤ ξ → ξ ≤ (r : ℤ) - 1 → ξ ≠ m →
        (fun h ↦ (h ^ t)⁻¹ * cellJumpIndicator f (x₀ h) h (j h) t ξ) =O[𝓝[>] (0 : ℝ)]
          fun h ↦ h ^ t := by
  rcases hasIsolatedStencilJump_iff.mp hf with ⟨hAB, hxd_AB, f_L, f_R, hfL, hfR, hne, heqL, heqR, _⟩
  have hbranches := eventually_branches_of_jump_cell hxd_AB hfL hfR heqL heqR hm₁ hm₂ hcell
  refine ⟨?_, fun ξ hξ₁ hξ₂ hξm ↦ ?_⟩
  · set Δ : ℝ := |f_R x_d - f_L x_d|; have hΔ : 0 < Δ := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
    refine ⟨(Δ / 2) ^ (2 * t), pow_pos (half_pos hΔ) _, ?_⟩
    have hcontL := hfL.continuousOn.continuousAt (Icc_mem_nhds hxd_AB.1 hxd_AB.2)
    have hcontR := hfR.continuousOn.continuousAt (Icc_mem_nhds hxd_AB.1 hxd_AB.2)
    have ha_lim : Filter.Tendsto (fun h ↦ gridNode (x₀ h) h (j h + m - 1))
        (𝓝[>] (0 : ℝ)) (𝓝 x_d) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [Ioo_mem_nhdsGT hε, hcell] with h ⟨hh, hhε⟩ ⟨hxd_h, _, _⟩
      have hspan : gridNode (x₀ h) h (j h + m) - gridNode (x₀ h) h (j h + m - 1) = h := by
        rw [gridNode_sub_gridNode]; push_cast; ring
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hxd_h.1, hxd_h.2], by linarith [hxd_h.1, hxd_h.2]⟩
    have hb_lim : Filter.Tendsto (fun h ↦ gridNode (x₀ h) h (j h + m)) (𝓝[>] (0 : ℝ)) (𝓝 x_d) := by
      have hid : Filter.Tendsto (fun h : ℝ ↦ h) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        (continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa only [add_zero] using (ha_lim.add hid).congr fun h ↦ by
        simp only [gridNode_apply]; push_cast; ring
    have hev_gt := (((hcontR.tendsto.comp hb_lim).sub (hcontL.tendsto.comp ha_lim)).abs).eventually
      (Ioi_mem_nhds (half_lt_self hΔ))
    filter_upwards [self_mem_nhdsWithin, hbranches, hev_gt] with h hh ⟨hAL, hRB, hEqL, hEqR⟩ hgt
    rw [cellJumpIndicator_def, hEqR ⟨le_rfl, ((gridNode_mono hh.le (by omega)).trans_lt hRB).le⟩,
      hEqL ⟨(hAL.trans_le (gridNode_mono hh.le (by omega))).le, le_rfl⟩]
    exact pow_le_pow_left₀ (half_pos hΔ).le hgt.le (2 * t)
  · rcases lt_or_gt_of_ne hξm with hlt | hgt
    · refine inv_pow_mul_cellJumpIndicator_isBigO hAB hfL ?_
      filter_upwards [self_mem_nhdsWithin, hbranches] with h hh ⟨hAL, hRB, hEqL, _⟩
      have hmB := (gridNode_mono (x₀ := x₀ h) hh.le
        (by omega : j h + m - 1 ≤ j h + (r : ℤ) - 1)).trans hRB.le
      have h₁ : gridNode (x₀ h) h (j h + ξ - 1) ∈ Set.Icc A (gridNode (x₀ h) h (j h + m - 1)) :=
        ⟨hAL.le.trans (gridNode_mono hh.le (by omega)), gridNode_mono hh.le (by omega)⟩
      have h₂ : gridNode (x₀ h) h (j h + ξ) ∈ Set.Icc A (gridNode (x₀ h) h (j h + m - 1)) :=
        ⟨hAL.le.trans (gridNode_mono hh.le (by omega)), gridNode_mono hh.le (by omega)⟩
      exact ⟨⟨h₁.1, h₁.2.trans hmB⟩, ⟨h₂.1, h₂.2.trans hmB⟩, hEqL h₁, hEqL h₂⟩
    · refine inv_pow_mul_cellJumpIndicator_isBigO hAB hfR ?_
      filter_upwards [self_mem_nhdsWithin, hbranches] with h hh ⟨hAL, hRB, _, hEqR⟩
      have hmA := hAL.le.trans (gridNode_mono hh.le (by omega : j h - (r : ℤ) ≤ j h + m))
      have h₁ : gridNode (x₀ h) h (j h + ξ - 1) ∈ Set.Icc (gridNode (x₀ h) h (j h + m)) B :=
        ⟨gridNode_mono hh.le (by omega), (gridNode_mono hh.le (by omega)).trans hRB.le⟩
      have h₂ : gridNode (x₀ h) h (j h + ξ) ∈ Set.Icc (gridNode (x₀ h) h (j h + m)) B :=
        ⟨gridNode_mono hh.le (by omega), (gridNode_mono hh.le (by omega)).trans hRB.le⟩
      exact ⟨⟨hmA.trans h₁.1, h₁.2⟩, ⟨hmA.trans h₂.1, h₂.2⟩, hEqR h₁, hEqR h₂⟩
private lemma weight_isolated_jump_limit {f : ℝ → ℝ} {A B x_d : ℝ} {r l₀ t : ℕ} (posSign : Bool)
    (k : ℕ) {x₀ : ℝ → ℝ} {j : ℝ → ℤ} (hl₁ : 1 ≤ l₀) (hlr : l₀ ≤ r - 1) (hk : k < r)
    (hf : HasIsolatedStencilJump f A B x_d 1) (hcell : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      let m := if posSign then (l₀ : ℤ) else -(l₀ : ℤ)
      let a := gridNode (x₀ h) h (j h + m - 1); let b := gridNode (x₀ h) h (j h + m)
      x_d ∈ Set.Icc a b ∧ ContinuousWithinAt f (Set.Iic a) a ∧ ContinuousWithinAt f (Set.Ici b) b) :
    (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) r t k -
      optimalWeight r (r + l₀ - 1) (if posSign then l₀ - 1 else r - 1) k)
      =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ t := by
  have hr : 1 ≤ r := by omega
  have hl₀_mem : l₀ ∈ Finset.Ico 1 r := Finset.mem_Ico.mpr ⟨hl₁, by omega⟩
  set m : ℤ := if posSign then (l₀ : ℤ) else -(l₀ : ℤ)
  set m_opp : ℤ := if posSign then -(l₀ : ℤ) else (l₀ : ℤ)
  obtain ⟨⟨c₀, hc₀, hJ⟩, hrest⟩ := jump_cell_indicator_asymptotics (r := r) (t := t) (m := m) hf
    (by cases posSign <;> simp [m] <;> omega) (by cases posSign <;> simp [m] <;> omega) hcell
  set C : ℝ := optimalWeight r (r + l₀ - 1) (if posSign then l₀ - 1 else r - 1) k
  set C_opp : ℝ := optimalWeight r (r + l₀ - 1) (if posSign then r - 1 else l₀ - 1) k
  have hrem_O1 : ∀ C₀ c_opp : ℝ, ∀ w₁ w₂ : ℕ → ℝ,
      (fun h ↦ C₀ + (c_opp * ((h ^ t)⁻¹ * cellJumpIndicator f (x₀ h) h (j h) t m_opp) +
        (h ^ t)⁻¹ * ∑ l ∈ (Finset.Ico 1 r).erase l₀,
          (w₁ l * cellJumpIndicator f (x₀ h) h (j h) t (l : ℤ) +
            w₂ l * cellJumpIndicator f (x₀ h) h (j h) t (-(l : ℤ)))))
      =O[𝓝[>] (0 : ℝ)] fun _ ↦ (1 : ℝ) := fun C₀ c_opp w₁ w₂ ↦ by
    have hopp := hrest m_opp (by cases posSign <;> simp [m_opp] <;> omega)
      (by cases posSign <;> simp [m_opp] <;> omega) (by cases posSign <;> simp [m, m_opp] <;> omega)
    have her := sum_pair_jump_isBigO ((Finset.Ico 1 r).erase l₀) w₁ w₂
      (fun l hl ↦ by
        rw [Finset.mem_erase, Finset.mem_Ico] at hl
        exact hrest (l : ℤ) (by omega) (by omega) (by cases posSign <;> simp [m] <;> omega))
      (fun l hl ↦ by
        rw [Finset.mem_erase, Finset.mem_Ico] at hl
        exact hrest (-(l : ℤ)) (by omega) (by omega) (by cases posSign <;> simp [m] <;> omega))
    exact (((Asymptotics.isBigO_refl (fun _ : ℝ ↦ (1 : ℝ)) _).const_mul_left C₀).congr_left
      fun _ ↦ mul_one _).add (isBigO_one_of_isBigO_pow ((hopp.const_mul_left c_opp).add her))
  set R_α : ℝ → ℝ := fun h ↦ adaptiveRationalAlpha f (x₀ h) h (j h) r t k -
    (h ^ t)⁻¹ * (C * cellJumpIndicator f (x₀ h) h (j h) t m)
  set R_D : ℝ → ℝ := fun h ↦
    (∑ ξ ∈ Finset.range r, adaptiveRationalAlpha f (x₀ h) h (j h) r t ξ) -
      (h ^ t)⁻¹ * cellJumpIndicator f (x₀ h) h (j h) t m
  have hRD_exp : ∀ h : ℝ, R_D h = 1 +
      (1 * ((h ^ t)⁻¹ * cellJumpIndicator f (x₀ h) h (j h) t m_opp) +
        (h ^ t)⁻¹ * ∑ l ∈ (Finset.Ico 1 r).erase l₀,
          (1 * cellJumpIndicator f (x₀ h) h (j h) t (l : ℤ) +
            1 * cellJumpIndicator f (x₀ h) h (j h) t (-(l : ℤ)))) := fun h ↦ by
    dsimp only [R_D, m, m_opp]
    rw [sum_adaptiveRationalAlpha hr, ← Finset.add_sum_erase _ _ hl₀_mem]
    cases posSign <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul] <;> ring
  have hRα : R_α =O[𝓝[>] (0 : ℝ)] fun _ ↦ (1 : ℝ) :=
    (hrem_O1 (optimalWeight r (2 * r - 1) (r - 1) k) C_opp
      (fun l ↦ optimalWeight r (r + l - 1) (l - 1) k)
      (fun l ↦ optimalWeight r (r + l - 1) (r - 1) k)).congr_left fun h ↦ by
      dsimp only [R_α, C, C_opp, m, m_opp]
      rw [adaptiveRationalAlpha_eq_symm_sum hk, ← Finset.add_sum_erase _ _ hl₀_mem]
      cases posSign <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
  have hRD : R_D =O[𝓝[>] (0 : ℝ)] fun _ ↦ (1 : ℝ) :=
    (hrem_O1 1 1 (fun _ ↦ 1) (fun _ ↦ 1)).congr_left fun h ↦ (hRD_exp h).symm
  have hinv_htD : (fun h ↦ (h ^ t * ∑ ξ ∈ Finset.range r,
      adaptiveRationalAlpha f (x₀ h) h (j h) r t ξ)⁻¹) =O[𝓝[>] (0 : ℝ)] fun _ ↦ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound c₀⁻¹ ?_
    filter_upwards [self_mem_nhdsWithin, hJ] with h hh hJh
    have hht := pow_pos hh t
    have hRD_nn : 0 ≤ R_D h := by
      rw [hRD_exp h]; simp only [one_mul]; refine add_nonneg zero_le_one (add_nonneg
        (mul_nonneg (inv_nonneg.mpr hht.le) (cellJumpIndicator_nonneg _ _ _ _ _ _))
        (mul_nonneg (inv_nonneg.mpr hht.le) (Finset.sum_nonneg fun _ _ ↦ add_nonneg
          (cellJumpIndicator_nonneg _ _ _ _ _ _) (cellJumpIndicator_nonneg _ _ _ _ _ _))))
    have hc_le : c₀ ≤ h ^ t * ∑ ξ ∈ Finset.range r,
        adaptiveRationalAlpha f (x₀ h) h (j h) r t ξ := by
      have hD_eq : (∑ ξ ∈ Finset.range r, adaptiveRationalAlpha f (x₀ h) h (j h) r t ξ) =
          (h ^ t)⁻¹ * cellJumpIndicator f (x₀ h) h (j h) t m + R_D h := by dsimp only [R_D]; ring
      rw [hD_eq, mul_add, mul_inv_cancel_left₀ hht.ne']; linarith [mul_nonneg hht.le hRD_nn]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one,
      abs_of_pos (inv_pos.mpr (hc₀.trans_le hc_le))]; exact inv_anti₀ hc₀ hc_le
  have hnum : (fun h ↦ h ^ t * (R_α h - C * R_D h)) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ t :=
    ((Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ t) _).mul
      (hRα.sub (hRD.const_mul_left C))).congr_right fun _ ↦ mul_one _
  refine ((hnum.mul hinv_htD).congr_right fun _ ↦ mul_one _).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hht := pow_pos hh t
  have hDp := zero_lt_one.trans_le
    (one_le_sum_adaptiveRationalAlpha (f := f) (x₀ := x₀ h) (j := j h) (t := t) hr hh)
  have hcancel : R_α h - C * R_D h = adaptiveRationalAlpha f (x₀ h) h (j h) r t k -
      C * ∑ ξ ∈ Finset.range r, adaptiveRationalAlpha f (x₀ h) h (j h) r t ξ := by
    dsimp only [R_α, R_D]; ring
  rw [← div_eq_mul_inv, hcancel, mul_div_mul_left _ _ hht.ne', sub_div,
    mul_div_cancel_right₀ C hDp.ne', adaptiveRationalWeight_def]

section JumpWeights
variable {f : ℝ → ℝ} {A B x_d : ℝ} {r l₀ t : ℕ} {x₀ : ℝ → ℝ} {j : ℝ → ℤ}

private lemma eventually_Icc_and_cont_of_mem_Ioo {n : ℕ} {m : ℤ}
    (hf : HasIsolatedStencilJump f A B x_d n)
    (hopen : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      x_d ∈ Set.Ioo (gridNode (x₀ h) h (j h + m - 1)) (gridNode (x₀ h) h (j h + m))) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      let a := gridNode (x₀ h) h (j h + m - 1); let b := gridNode (x₀ h) h (j h + m)
      x_d ∈ Set.Icc a b ∧ ContinuousWithinAt f (Set.Iic a) a ∧
        ContinuousWithinAt f (Set.Ici b) b := by
  have hxd_AB : x_d ∈ Set.Ioo A B := (hasIsolatedStencilJump_iff.mp hf).2.1
  filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.mpr hxd_AB.1) (sub_pos.mpr hxd_AB.2)), hopen]
    with h ⟨hh, hhδ⟩ hxd_h
  have hspan : gridNode (x₀ h) h (j h + m) - gridNode (x₀ h) h (j h + m - 1) = h := by
    rw [gridNode_sub_gridNode]; push_cast; ring
  exact hf.continuousWithinAt_of_mem_Ioo (by linarith [hhδ.trans_le (min_le_left _ _), hxd_h.2])
    (by linarith [hhδ.trans_le (min_le_right _ _), hxd_h.1]) hxd_h

/-- Right-discontinuity weight asymptotics (`Icc` version): if `1 ≤ l₀ ≤ r - 1`, `f` has an
isolated jump at `x_d` on `[A, B]`, and `x_d` eventually lies in `[x_{j+l₀-1}, x_{j+l₀}]` with
exterior one-sided continuity, then `ω_k = C_{l₀-1, k}^{r+l₀-1} + O(h^t)` for `k ≤ l₀ - 1` and
`ω_k = O(h^t)` for `l₀ ≤ k < r`. -/
theorem adaptiveRationalWeight_rightJump_isBigO (hl₁ : 1 ≤ l₀) (hlr : l₀ ≤ r - 1)
    (hf : HasIsolatedStencilJump f A B x_d 1) (hcell : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      let a := gridNode (x₀ h) h (j h + (l₀ : ℤ) - 1); let b := gridNode (x₀ h) h (j h + (l₀ : ℤ))
      x_d ∈ Set.Icc a b ∧ ContinuousWithinAt f (Set.Iic a) a ∧ ContinuousWithinAt f (Set.Ici b) b) :
    (∀ k ≤ l₀ - 1, (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) r t k -
        optimalWeight r (r + l₀ - 1) (l₀ - 1) k) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ t) ∧
      (∀ k, l₀ ≤ k → k < r → (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) r t k)
        =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ t) :=
  ⟨fun k hk ↦ weight_isolated_jump_limit true k hl₁ hlr (by omega) hf hcell,
    fun k _ hk₂ ↦ (weight_isolated_jump_limit true k hl₁ hlr hk₂ hf hcell).congr_left fun _ ↦ by
      simp only [↓reduceIte, optimalWeight_eq_zero_of_gt (by omega : l₀ - 1 < k), sub_zero]⟩
/-- Specialization of `adaptiveRationalWeight_rightJump_isBigO` to `t = 2 * r - 1`. -/
theorem adaptiveRationalWeight_rightJump_maxOrder_isBigO (hl₁ : 1 ≤ l₀) (hlr : l₀ ≤ r - 1)
    (hf : HasIsolatedStencilJump f A B x_d 1) (hcell : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      let a := gridNode (x₀ h) h (j h + (l₀ : ℤ) - 1); let b := gridNode (x₀ h) h (j h + (l₀ : ℤ))
      x_d ∈ Set.Icc a b ∧ ContinuousWithinAt f (Set.Iic a) a ∧ ContinuousWithinAt f (Set.Ici b) b) :
    (∀ k ≤ l₀ - 1, (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) r (2 * r - 1) k -
        optimalWeight r (r + l₀ - 1) (l₀ - 1) k) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ (2 * r - 1)) ∧
      (∀ k, l₀ ≤ k → k < r → (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) r (2 * r - 1) k)
        =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ (2 * r - 1)) :=
  adaptiveRationalWeight_rightJump_isBigO hl₁ hlr hf hcell
/-- Open-cell right-discontinuity weight asymptotics (`x_d ∈ (x_{j+l₀-1}, x_{j+l₀})`). -/
theorem adaptiveRationalWeight_rightJump_open_isBigO (hl₁ : 1 ≤ l₀) (hlr : l₀ ≤ r - 1)
    (hf : HasIsolatedStencilJump f A B x_d 1) (hopen : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      x_d ∈ Set.Ioo (gridNode (x₀ h) h (j h + (l₀ : ℤ) - 1)) (gridNode (x₀ h) h (j h + (l₀ : ℤ)))) :
    (∀ k ≤ l₀ - 1, (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) r t k -
        optimalWeight r (r + l₀ - 1) (l₀ - 1) k) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ t) ∧
      (∀ k, l₀ ≤ k → k < r → (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) r t k)
        =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ t) :=
  adaptiveRationalWeight_rightJump_isBigO hl₁ hlr hf (eventually_Icc_and_cont_of_mem_Ioo hf hopen)
/-- Specialization of `adaptiveRationalWeight_rightJump_open_isBigO` to `t = 2 * r - 1`. -/
theorem adaptiveRationalWeight_rightJump_open_maxOrder_isBigO (hl₁ : 1 ≤ l₀) (hlr : l₀ ≤ r - 1)
    (hf : HasIsolatedStencilJump f A B x_d 1) (hopen : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      x_d ∈ Set.Ioo (gridNode (x₀ h) h (j h + (l₀ : ℤ) - 1)) (gridNode (x₀ h) h (j h + (l₀ : ℤ)))) :
    (∀ k ≤ l₀ - 1, (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) r (2 * r - 1) k -
        optimalWeight r (r + l₀ - 1) (l₀ - 1) k) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ (2 * r - 1)) ∧
      (∀ k, l₀ ≤ k → k < r → (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) r (2 * r - 1) k)
        =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ (2 * r - 1)) :=
  adaptiveRationalWeight_rightJump_open_isBigO hl₁ hlr hf hopen
/-- Left-discontinuity weight asymptotics (`Icc` version): if `1 ≤ l₀ ≤ r - 1`, `f` has an
isolated jump at `x_d` on `[A, B]`, and `x_d` eventually lies in `[x_{j-l₀-1}, x_{j-l₀}]` with
exterior one-sided continuity, then `ω_k = O(h^t)` for `k ≤ r - l₀ - 1` and
`ω_k = C_{r-1, k}^{r+l₀-1} + O(h^t)` for `r - l₀ ≤ k < r`. -/
theorem adaptiveRationalWeight_leftJump_isBigO (hl₁ : 1 ≤ l₀) (hlr : l₀ ≤ r - 1)
    (hf : HasIsolatedStencilJump f A B x_d 1) (hcell : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      let a := gridNode (x₀ h) h (j h - (l₀ : ℤ) - 1); let b := gridNode (x₀ h) h (j h - (l₀ : ℤ))
      x_d ∈ Set.Icc a b ∧ ContinuousWithinAt f (Set.Iic a) a ∧ ContinuousWithinAt f (Set.Ici b) b) :
    (∀ k ≤ r - l₀ - 1,
      (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) r t k) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ t) ∧
      (∀ k, r - l₀ ≤ k → k < r → (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) r t k -
          optimalWeight r (r + l₀ - 1) (r - 1) k) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ t) := by
  have hcell' : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      let m := if false then (l₀ : ℤ) else -(l₀ : ℤ)
      let a := gridNode (x₀ h) h (j h + m - 1); let b := gridNode (x₀ h) h (j h + m)
      x_d ∈ Set.Icc a b ∧ ContinuousWithinAt f (Set.Iic a) a ∧ ContinuousWithinAt f (Set.Ici b) b :=
    by simpa only [Bool.false_eq_true, ↓reduceIte, sub_eq_add_neg] using hcell
  refine ⟨fun k hk ↦ (weight_isolated_jump_limit false k hl₁ hlr (by omega) hf hcell').congr_left
      fun _ ↦ ?_, fun k _ hk₂ ↦ weight_isolated_jump_limit false k hl₁ hlr hk₂ hf hcell'⟩
  simp only [Bool.false_eq_true, ↓reduceIte,
    optimalWeight_eq_zero_of_lt (by omega : r - 1 > r + l₀ - 1 - r + k), sub_zero]
/-- Specialization of `adaptiveRationalWeight_leftJump_isBigO` to `t = 2 * r - 1`. -/
theorem adaptiveRationalWeight_leftJump_maxOrder_isBigO (hl₁ : 1 ≤ l₀) (hlr : l₀ ≤ r - 1)
    (hf : HasIsolatedStencilJump f A B x_d 1) (hcell : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      let a := gridNode (x₀ h) h (j h - (l₀ : ℤ) - 1); let b := gridNode (x₀ h) h (j h - (l₀ : ℤ))
      x_d ∈ Set.Icc a b ∧ ContinuousWithinAt f (Set.Iic a) a ∧ ContinuousWithinAt f (Set.Ici b) b) :
    (∀ k ≤ r - l₀ - 1, (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) r (2 * r - 1) k)
        =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ (2 * r - 1)) ∧
      (∀ k, r - l₀ ≤ k → k < r → (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) r (2 * r - 1) k -
          optimalWeight r (r + l₀ - 1) (r - 1) k) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ (2 * r - 1)) :=
  adaptiveRationalWeight_leftJump_isBigO hl₁ hlr hf hcell
/-- Open-cell left-discontinuity weight asymptotics (`x_d ∈ (x_{j-l₀-1}, x_{j-l₀})`). -/
theorem adaptiveRationalWeight_leftJump_open_isBigO (hl₁ : 1 ≤ l₀) (hlr : l₀ ≤ r - 1)
    (hf : HasIsolatedStencilJump f A B x_d 1) (hopen : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      x_d ∈ Set.Ioo (gridNode (x₀ h) h (j h - (l₀ : ℤ) - 1)) (gridNode (x₀ h) h (j h - (l₀ : ℤ)))) :
    (∀ k ≤ r - l₀ - 1,
      (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) r t k) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ t) ∧
      (∀ k, r - l₀ ≤ k → k < r → (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) r t k -
          optimalWeight r (r + l₀ - 1) (r - 1) k) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ t) := by
  have hc := eventually_Icc_and_cont_of_mem_Ioo (m := -(l₀ : ℤ)) hf
    (by simpa only [sub_eq_add_neg] using hopen)
  exact adaptiveRationalWeight_leftJump_isBigO hl₁ hlr hf (by simpa only [sub_eq_add_neg] using hc)
/-- Specialization of `adaptiveRationalWeight_leftJump_open_isBigO` to `t = 2 * r - 1`. -/
theorem adaptiveRationalWeight_leftJump_open_maxOrder_isBigO (hl₁ : 1 ≤ l₀) (hlr : l₀ ≤ r - 1)
    (hf : HasIsolatedStencilJump f A B x_d 1) (hopen : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      x_d ∈ Set.Ioo (gridNode (x₀ h) h (j h - (l₀ : ℤ) - 1)) (gridNode (x₀ h) h (j h - (l₀ : ℤ)))) :
    (∀ k ≤ r - l₀ - 1, (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) r (2 * r - 1) k)
        =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ (2 * r - 1)) ∧
      (∀ k, r - l₀ ≤ k → k < r → (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) r (2 * r - 1) k -
          optimalWeight r (r + l₀ - 1) (r - 1) k) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ (2 * r - 1)) :=
  adaptiveRationalWeight_leftJump_open_isBigO hl₁ hlr hf hopen
end JumpWeights
end WeightAsymptotics

/-! ### 4. Central Progressive Accuracy Theorem -/
section ProgressiveAccuracy
private lemma exists_abs_le_of_hasIsolatedStencilJump {f : ℝ → ℝ} {A B x_d : ℝ} {n : ℕ}
    (hf : HasIsolatedStencilJump f A B x_d n) : ∃ M ≥ 0, ∀ x ∈ Set.Icc A B, |f x| ≤ M := by
  rcases hasIsolatedStencilJump_iff.mp hf with ⟨hAB, _, f_L, f_R, hfL, hfR, _, heqL, heqR, hval⟩
  obtain ⟨yL, _, hyL⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hAB.le) hfL.continuousOn.abs
  obtain ⟨yR, _, hyR⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hAB.le) hfR.continuousOn.abs
  refine ⟨max |f_L yL| |f_R yR|, le_max_of_le_left (abs_nonneg _), fun x hx ↦ ?_⟩
  rcases lt_trichotomy x x_d with hlt | rfl | hgt
  · rw [heqL ⟨hx.1, hlt⟩]; exact (isMaxOn_iff.mp hyL x hx).trans (le_max_left _ _)
  · exact hval.elim (fun hL ↦ hL ▸ (isMaxOn_iff.mp hyL x hx).trans (le_max_left _ _))
      (fun hR ↦ hR ▸ (isMaxOn_iff.mp hyR x hx).trans (le_max_right _ _))
  · rw [heqR ⟨hgt, hx.2⟩]; exact (isMaxOn_iff.mp hyR x hx).trans (le_max_right _ _)
private lemma stencilPoly_sub_eval_midpoint_isBigO_one {f : ℝ → ℝ} {A B x_d : ℝ} {r n k : ℕ}
    {x₀ : ℝ → ℝ} {j : ℝ → ℤ} (hk : k < r) (hf : HasIsolatedStencilJump f A B x_d n)
    (hsten : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      A < gridNode (x₀ h) h (j h - (r : ℤ)) ∧ gridNode (x₀ h) h (j h + (r : ℤ) - 1) < B) :
    (fun h ↦ (stencilPoly f (x₀ h) h (j h) r k).eval (gridMidpoint (x₀ h) h (j h)) -
        f (gridMidpoint (x₀ h) h (j h))) =O[𝓝[>] (0 : ℝ)] fun _ ↦ (1 : ℝ) := by
  obtain ⟨M, _, hM⟩ := exists_abs_le_of_hasIsolatedStencilJump hf
  refine Asymptotics.IsBigO.of_bound ((stencilMidpointLebesgue r k + 1) * M) ?_
  filter_upwards [self_mem_nhdsWithin, hsten] with h hh ⟨hAL, hRB⟩
  have hpoly := abs_stencilPoly_eval_midpoint_le (f := f) (x₀ := x₀ h) (j := j h) (a := r) (b := k)
    hh.ne' fun s hs ↦ by
      rw [mem_stencilIndex] at hs
      exact hM _ ⟨hAL.le.trans (gridNode_mono hh.le (by omega)),
        (gridNode_mono hh.le (by omega)).trans hRB.le⟩
  have hmid : |f (gridMidpoint (x₀ h) h (j h))| ≤ M := hM _
    ⟨(hAL.trans_le (gridNode_mono hh.le (by omega : j h - (r : ℤ) ≤ j h - 1))).le.trans
      (gridNode_sub_one_lt_gridMidpoint hh (j h)).le,
      (gridMidpoint_lt_gridNode hh (j h)).le.trans
        ((gridNode_mono hh.le (by omega : j h ≤ j h + (r : ℤ) - 1)).trans_lt hRB).le⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one]
  linarith [abs_sub ((stencilPoly f (x₀ h) h (j h) r k).eval (gridMidpoint (x₀ h) h (j h)))
    (f (gridMidpoint (x₀ h) h (j h)))]
/-- Smooth-branch maximum-order theorem (`Ω = ∅`): if `1 ≤ r`, `f` is `C^{2r}` on `[A, B]`, and
`[x_{j-r}, x_{j+r-1}]` is eventually contained in `[A, B]`, then `adaptiveRationalApprox` with
`t = 2 * r - 1` achieves `O(h^{2r})` midpoint accuracy. -/
theorem adaptiveRationalApprox_smooth_isBigO {f : ℝ → ℝ} {A B : ℝ} {r : ℕ}
    {x₀ : ℝ → ℝ} {j : ℝ → ℤ} (hr : 1 ≤ r) (hAB : A < B)
    (hf : ContDiffOn ℝ (2 * r) f (Set.Icc A B)) (hsub : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      Set.Icc (gridNode (x₀ h) h (j h - (r : ℤ))) (gridNode (x₀ h) h (j h + (r : ℤ) - 1)) ⊆
        Set.Icc A B) :
    (fun h ↦ adaptiveRationalApprox f (x₀ h) h (j h) r (2 * r - 1) -
        f (gridMidpoint (x₀ h) h (j h))) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ (2 * r) := by
  have hf1 : ContDiffOn ℝ 1 f (Set.Icc A B) :=
    hf.of_le (by exact_mod_cast (show 1 ≤ 2 * r from by omega))
  have hsum : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ∑ k ∈ Finset.range r, adaptiveRationalWeight f (x₀ h) h (j h) r (2 * r - 1) k = 1 := by
    filter_upwards [self_mem_nhdsWithin] with _ hh using sum_adaptiveRationalWeight hr hh
  have hω : ∀ k < r, (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) r (2 * r - 1) k -
      optimalWeight r (2 * r - 1) (r - 1) k) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ (r - 1) :=
    fun k hk ↦ (adaptiveRationalWeight_smooth_maxOrder_isBigO hr hAB hf1 hsub k hk).trans
      (pow_ge_isBigO_pow (by omega))
  exact (wenoApprox_smooth_maxOrder_isBigO hr hAB hf hsub hsum hω).neg_left.congr_left
    fun h ↦ by rw [adaptiveRationalApprox_def]; ring
private lemma approx_isolated_jump_isBigO {f : ℝ → ℝ} {A B x_d : ℝ} {r l₀ : ℕ} (posSign : Bool)
    {x₀ : ℝ → ℝ} {j : ℝ → ℤ} (hl₁ : 1 ≤ l₀) (hlr : l₀ ≤ r - 1)
    (hf : HasIsolatedStencilJump f A B x_d (r + l₀)) (hcell : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      let m := if posSign then (l₀ : ℤ) else -(l₀ : ℤ)
      let a := gridNode (x₀ h) h (j h + m - 1); let b := gridNode (x₀ h) h (j h + m)
      x_d ∈ Set.Icc a b ∧ ContinuousWithinAt f (Set.Iic a) a ∧ ContinuousWithinAt f (Set.Ici b) b) :
    (fun h ↦ adaptiveRationalApprox f (x₀ h) h (j h) r (2 * r - 1) -
        f (gridMidpoint (x₀ h) h (j h))) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ (r + l₀) := by
  have hr : 1 ≤ r := by omega
  set m : ℤ := if posSign then (l₀ : ℤ) else -(l₀ : ℤ)
  set a_deg : ℕ := r + l₀ - 1; set b_idx : ℕ := if posSign then l₀ - 1 else r - 1
  have hω : ∀ k < r, (fun h ↦ adaptiveRationalWeight f (x₀ h) h (j h) r (2 * r - 1) k -
      optimalWeight r a_deg b_idx k) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ (2 * r - 1) :=
    fun k hk ↦ weight_isolated_jump_limit posSign k hl₁ hlr hk (hf.of_le (by omega)) hcell
  rcases hasIsolatedStencilJump_iff.mp hf with ⟨hAB, hxd_AB, f_L, f_R, hfL, hfR, _, heqL, heqR, _⟩
  have hbr := eventually_branches_of_jump_cell (r := r) (m := m) hxd_AB hfL hfR heqL heqR
    (by cases posSign <;> simp [m] <;> omega) (by cases posSign <;> simp [m] <;> omega) hcell
  set g : ℝ → ℝ := if posSign then f_L else f_R
  have hg : ContDiffOn ℝ ((a_deg : ℕ) + 1) g (Set.Icc A B) := by
    have hle : ((a_deg : ℕ) + 1 : WithTop ℕ∞) ≤ ((r + l₀ : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast (show a_deg + 1 ≤ r + l₀ by omega)
    cases posSign <;> simp only [g, Bool.false_eq_true, ↓reduceIte]
    · exact hfR.of_le hle
    · exact hfL.of_le hle
  obtain ⟨K, _, hK⟩ := exists_stencilPoly_midpoint_error_bound (a := a_deg) (b := b_idx) hAB
    (by omega) (by cases posSign <;> dsimp [a_deg, b_idx] <;> omega) hg
  have hmain : (fun h ↦ (stencilPoly f (x₀ h) h (j h) a_deg b_idx).eval
      (gridMidpoint (x₀ h) h (j h)) - f (gridMidpoint (x₀ h) h (j h)))
        =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ (r + l₀) := by
    refine Asymptotics.IsBigO.of_bound K ?_
    filter_upwards [self_mem_nhdsWithin, hbr] with h hh ⟨hAL, hRB, hEqL, hEqR⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm, abs_of_pos (pow_pos hh (r + l₀)),
      show r + l₀ = a_deg + 1 from by omega]
    cases posSign <;>
      simp only [g, m, a_deg, b_idx, Bool.false_eq_true, ↓reduceIte] at hEqL hEqR hK ⊢
    · have hL : j h + ((r - 1 : ℕ) : ℤ) - ((r + l₀ - 1 : ℕ) : ℤ) = j h + -(l₀ : ℤ) := by omega
      have hR : j h + ((r - 1 : ℕ) : ℤ) = j h + (r : ℤ) - 1 := by omega
      have hbA : A ≤ gridNode (x₀ h) h (j h + -(l₀ : ℤ)) :=
        hAL.le.trans (gridNode_mono hh.le (by omega))
      rw [stencilPoly_congr hh.le (by rw [hL, hR]; exact fun y hy ↦ hEqR ⟨hy.1, hy.2.trans hRB.le⟩),
        hEqR ⟨(gridNode_mono hh.le (by omega : j h + -(l₀ : ℤ) ≤ j h - 1)).trans
          (gridNode_sub_one_lt_gridMidpoint hh (j h)).le,
          (gridMidpoint_lt_gridNode hh (j h)).le.trans
            ((gridNode_mono hh.le (by omega : j h ≤ j h + (r : ℤ) - 1)).trans hRB.le)⟩]
      exact hK (x₀ h) h (j h) hh
        (by rw [hL, hR]; exact fun y hy ↦ ⟨hbA.trans hy.1, hy.2.trans hRB.le⟩)
    · have hL : j h + ((l₀ - 1 : ℕ) : ℤ) - ((r + l₀ - 1 : ℕ) : ℤ) = j h - (r : ℤ) := by omega
      have hR : j h + ((l₀ - 1 : ℕ) : ℤ) = j h + (l₀ : ℤ) - 1 := by omega
      have haB : gridNode (x₀ h) h (j h + (l₀ : ℤ) - 1) ≤ B :=
        (gridNode_mono hh.le (by omega)).trans hRB.le
      rw [stencilPoly_congr hh.le (by rw [hL, hR]; exact fun y hy ↦ hEqL ⟨hAL.le.trans hy.1, hy.2⟩),
        hEqL ⟨(hAL.trans_le (gridNode_mono hh.le (by omega : j h - (r : ℤ) ≤ j h - 1))).le.trans
          (gridNode_sub_one_lt_gridMidpoint hh (j h)).le,
          (gridMidpoint_lt_gridNode hh (j h)).le.trans
            (gridNode_mono hh.le (by omega : j h ≤ j h + (l₀ : ℤ) - 1))⟩]
      exact hK (x₀ h) h (j h) hh
        (by rw [hL, hR]; exact fun y hy ↦ ⟨hAL.le.trans hy.1, hy.2.trans haB⟩)
  have hp_O1 := fun {k : ℕ} (hk : k < r) ↦
    stencilPoly_sub_eval_midpoint_isBigO_one hk hf (hbr.mono fun _ hh ↦ ⟨hh.1, hh.2.1⟩)
  have hsum := (isBigO_finset_sum (Finset.range r) (fun k h ↦
      (adaptiveRationalWeight f (x₀ h) h (j h) r (2 * r - 1) k - optimalWeight r a_deg b_idx k) *
        ((stencilPoly f (x₀ h) h (j h) r k).eval (gridMidpoint (x₀ h) h (j h)) -
          f (gridMidpoint (x₀ h) h (j h)))) (fun h ↦ h ^ (2 * r - 1)) fun k hk ↦
      ((hω k (Finset.mem_range.mp hk)).mul (hp_O1 (Finset.mem_range.mp hk))).congr_right
        fun _ ↦ mul_one _).trans (pow_ge_isBigO_pow (q := r + l₀) (by omega))
  refine (hsum.add hmain).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hsum_ω := sum_adaptiveRationalWeight (f := f) (x₀ := x₀ h) (j := j h)
    (t := 2 * r - 1) hr hh
  have harb : a_deg - r ≤ b_idx := by cases posSign <;> dsimp [a_deg, b_idx] <;> omega
  have hbr_le : b_idx ≤ r - 1 := by cases posSign <;> dsimp [b_idx] <;> omega
  have hsum_C := sum_optimalWeight_range hr (by omega : r ≤ a_deg) harb hbr_le
  have hdecomp := stencilPoly_eval_midpoint_eq_sum_optimalWeight f (x₀ h) h (j h)
    hr (by omega : r ≤ a_deg) harb hbr_le hh.ne'
  rw [adaptiveRationalApprox_def, wenoApprox_def, hdecomp]
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_ω, hsum_C]; ring

section JumpAccuracy
variable {f : ℝ → ℝ} {A B x_d : ℝ} {r l₀ : ℕ} {x₀ : ℝ → ℝ} {j : ℝ → ℤ}

/-- Right-discontinuity progressive accuracy theorem (`Icc` version): if `1 ≤ l₀ ≤ r - 1`, `f` has
an isolated jump of piecewise smoothness `C^{r + l₀}` at `x_d` on `[A, B]`, and `x_d` eventually
lies in `[x_{j+l₀-1}, x_{j+l₀}]` with exterior one-sided continuity, then `adaptiveRationalApprox`
with `t = 2 * r - 1` achieves `O(h^{r + l₀})` midpoint accuracy. -/
theorem adaptiveRationalApprox_rightJump_isBigO (hl₁ : 1 ≤ l₀) (hlr : l₀ ≤ r - 1)
    (hf : HasIsolatedStencilJump f A B x_d (r + l₀))
    (hcell : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      let a := gridNode (x₀ h) h (j h + (l₀ : ℤ) - 1); let b := gridNode (x₀ h) h (j h + (l₀ : ℤ))
      x_d ∈ Set.Icc a b ∧ ContinuousWithinAt f (Set.Iic a) a ∧ ContinuousWithinAt f (Set.Ici b) b) :
    (fun h ↦ adaptiveRationalApprox f (x₀ h) h (j h) r (2 * r - 1) -
        f (gridMidpoint (x₀ h) h (j h))) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ (r + l₀) :=
  approx_isolated_jump_isBigO true hl₁ hlr hf hcell

/-- Open-cell right-discontinuity progressive accuracy theorem (`x_d ∈ (x_{j+l₀-1}, x_{j+l₀})`). -/
theorem adaptiveRationalApprox_rightJump_open_isBigO (hl₁ : 1 ≤ l₀) (hlr : l₀ ≤ r - 1)
    (hf : HasIsolatedStencilJump f A B x_d (r + l₀))
    (hopen : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      x_d ∈ Set.Ioo (gridNode (x₀ h) h (j h + (l₀ : ℤ) - 1)) (gridNode (x₀ h) h (j h + (l₀ : ℤ)))) :
    (fun h ↦ adaptiveRationalApprox f (x₀ h) h (j h) r (2 * r - 1) -
        f (gridMidpoint (x₀ h) h (j h))) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ (r + l₀) :=
  adaptiveRationalApprox_rightJump_isBigO hl₁ hlr hf (eventually_Icc_and_cont_of_mem_Ioo hf hopen)

/-- Left-discontinuity progressive accuracy theorem (`Icc` version): if `1 ≤ l₀ ≤ r - 1`, `f` has
an isolated jump of piecewise smoothness `C^{r + l₀}` at `x_d` on `[A, B]`, and `x_d` eventually
lies in `[x_{j-l₀-1}, x_{j-l₀}]` with exterior one-sided continuity, then `adaptiveRationalApprox`
with `t = 2 * r - 1` achieves `O(h^{r + l₀})` midpoint accuracy. -/
theorem adaptiveRationalApprox_leftJump_isBigO (hl₁ : 1 ≤ l₀) (hlr : l₀ ≤ r - 1)
    (hf : HasIsolatedStencilJump f A B x_d (r + l₀))
    (hcell : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      let a := gridNode (x₀ h) h (j h - (l₀ : ℤ) - 1); let b := gridNode (x₀ h) h (j h - (l₀ : ℤ))
      x_d ∈ Set.Icc a b ∧ ContinuousWithinAt f (Set.Iic a) a ∧ ContinuousWithinAt f (Set.Ici b) b) :
    (fun h ↦ adaptiveRationalApprox f (x₀ h) h (j h) r (2 * r - 1) -
        f (gridMidpoint (x₀ h) h (j h))) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ (r + l₀) :=
  approx_isolated_jump_isBigO false hl₁ hlr hf
    (by simpa only [Bool.false_eq_true, ↓reduceIte, sub_eq_add_neg] using hcell)

/-- Open-cell left-discontinuity progressive accuracy theorem (`x_d ∈ (x_{j-l₀-1}, x_{j-l₀})`). -/
theorem adaptiveRationalApprox_leftJump_open_isBigO (hl₁ : 1 ≤ l₀) (hlr : l₀ ≤ r - 1)
    (hf : HasIsolatedStencilJump f A B x_d (r + l₀))
    (hopen : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      x_d ∈ Set.Ioo (gridNode (x₀ h) h (j h - (l₀ : ℤ) - 1)) (gridNode (x₀ h) h (j h - (l₀ : ℤ)))) :
    (fun h ↦ adaptiveRationalApprox f (x₀ h) h (j h) r (2 * r - 1) -
        f (gridMidpoint (x₀ h) h (j h))) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ (r + l₀) := by
  have hc := eventually_Icc_and_cont_of_mem_Ioo (m := -(l₀ : ℤ)) hf
    (by simpa only [sub_eq_add_neg] using hopen)
  exact adaptiveRationalApprox_leftJump_isBigO hl₁ hlr hf (by simpa only [sub_eq_add_neg] using hc)
end JumpAccuracy
end ProgressiveAccuracy

/-! ### 5. Printed-Formula Counterexample -/
section FormalizationNotes

/-- Refutes the printed superscript `r - l₀ - 1` for left-discontinuity weights: for `r = 4`,
`l₀ = 2`, `k = 2`, and `t = 7` on `f(x) = if x ≤ 0 then 0 else 1` (`HasIsolatedStencilJump f (-2)
2 0 8`) with `x₀(h) = (5 / 2) * h` and `j = 0` (`0 ∈ (x_{-3}, x_{-2})`), the difference
`adaptiveRationalWeight f (x₀ h) h 0 4 7 2 - optimalWeight 4 (4 - 2 - 1) 3 2` tends to `7 / 10`
as `h → 0+` and is therefore not `O(h ^ 7)`. -/
theorem not_adaptiveRationalWeight_leftJump_printed_superscript :
    let f : ℝ → ℝ := fun x ↦ if x ≤ 0 then 0 else 1
    let x₀ : ℝ → ℝ := fun h ↦ (5 / 2 : ℝ) * h
    HasIsolatedStencilJump f (-2) 2 0 8 ∧
      (∀ᶠ h in 𝓝[>] (0 : ℝ), (0 : ℝ) ∈ Set.Ioo (gridNode (x₀ h) h (0 - (2 : ℤ) - 1))
        (gridNode (x₀ h) h (0 - (2 : ℤ)))) ∧
      Filter.Tendsto (fun h ↦ adaptiveRationalWeight f (x₀ h) h 0 4 7 2 -
          optimalWeight 4 (4 - 2 - 1) 3 2) (𝓝[>] (0 : ℝ)) (𝓝 (7 / 10 : ℝ)) ∧
      ¬((fun h ↦ adaptiveRationalWeight f (x₀ h) h 0 4 7 2 -
          optimalWeight 4 (4 - 2 - 1) 3 2) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 7) := by
  dsimp only; set f : ℝ → ℝ := fun x ↦ if x ≤ 0 then 0 else 1
  set x₀ : ℝ → ℝ := fun h ↦ (5 / 2 : ℝ) * h
  have hf : HasIsolatedStencilJump f (-2) 2 0 8 := by
    rw [hasIsolatedStencilJump_iff]
    refine ⟨by norm_num, ⟨by norm_num, by norm_num⟩, fun _ ↦ 0, fun _ ↦ 1, contDiffOn_const,
      contDiffOn_const, by norm_num, fun x hx ↦ ite_eq_left_iff.mpr fun hn ↦ absurd hx.2.le hn,
      fun x hx ↦ ite_eq_right_iff.mpr fun hp ↦ absurd hp (not_le.mpr hx.1),
      Or.inl (ite_eq_left_iff.mpr fun hn ↦ absurd le_rfl hn)⟩
  have hopen : ∀ᶠ h in 𝓝[>] (0 : ℝ), (0 : ℝ) ∈ Set.Ioo (gridNode (x₀ h) h (0 - (2 : ℤ) - 1))
      (gridNode (x₀ h) h (0 - (2 : ℤ))) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [Set.mem_Ioi] at hh; simp only [gridNode_apply, x₀]; push_cast
    exact ⟨by linarith, by linarith⟩
  have htrue : (fun h ↦ adaptiveRationalWeight f (x₀ h) h 0 4 7 2 -
      optimalWeight 4 5 3 2) =O[𝓝[>] (0 : ℝ)] fun h ↦ h ^ 7 :=
    (adaptiveRationalWeight_leftJump_open_maxOrder_isBigO (r := 4) (l₀ := 2)
      (j := fun _ ↦ 0) (by omega) (by omega) (hf.of_le (by omega)) hopen).2 2 (by omega) (by omega)
  have hopt_true : optimalWeight 4 5 3 2 = 7 / 10 := optimalWeight_r4_values.2.2.2.2.2.2.1
  have hopt_print : optimalWeight 4 (4 - 2 - 1) 3 2 = 0 := by
    rw [optimalWeight_def, ite_eq_right_iff]; omega
  have hpow_lim : Filter.Tendsto (fun h : ℝ ↦ h ^ 7) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_pow (by positivity : 7 ≠ 0)] using
      ((continuous_pow 7).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have htend : Filter.Tendsto
      (fun h ↦ adaptiveRationalWeight f (x₀ h) h 0 4 7 2 - optimalWeight 4 (4 - 2 - 1) 3 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (7 / 10 : ℝ)) := by
    have hadd := (htrue.trans_tendsto hpow_lim).add (tendsto_const_nhds (x := (7 / 10 : ℝ)))
    rw [zero_add] at hadd; exact hadd.congr fun _ ↦ by rw [hopt_true, hopt_print]; ring
  refine ⟨hf, hopen, htend, fun hbigO ↦ ?_⟩
  have heq : (7 / 10 : ℝ) = 0 := tendsto_nhds_unique htend (hbigO.trans_tendsto hpow_lim)
  norm_num at heq
end FormalizationNotes
end Papers.arxiv_2010_00867
