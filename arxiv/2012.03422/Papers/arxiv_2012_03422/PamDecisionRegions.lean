module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh V. Pham, Thang V. Nguyen, Anh T.
   Pham, "A General Conditional BER Expression of Rectangular QAM in the Presence of Phase
   Noise", arXiv:2012.03422 (v1), https://arxiv.org/abs/2012.03422v1. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2012_03422.GaussianErrorProb
public import Papers.arxiv_2012_03422.GrayCode

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Perm.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# M-PAM Constellation Levels, Decision Regions, and Gray-Coded Bit Positions

This module formalizes the $M$-ary pulse-amplitude modulation ($M$-PAM, $M = 2^K$) constellation
levels and average energy relation (Section II.A, Eqs. (1)–(2)), the analytical boundary function
$\Delta(x, K, k)$ and decision-region index vectors $\mathbf{p}_k^{(1)}, \mathbf{p}_k^{(0)}$
(Section II.B.2, Eqs. (5)–(12)), and the modified index vectors $\overline{\mathbf{p}}_k$,
$\overline{\mathbf{p}}_k^{(1)}, \overline{\mathbf{p}}_k^{(0)}$, region lengths
$l([\overline{\mathbf{p}}_k]_i, K, k)$, and bit positions $A_{K, k}^{(1)}, A_{K, k}^{(0)}$
(Section II.C, Eqs. (14)–(17)), together with exact partition and permutation theorems.

## Main declarations

- `pamLevel`, `pamHalfDist`, `pamHalfDist_pos`, `pam_avgSymbolEnergy`: normalized $M$-PAM
  amplitudes $\{\pm 1, \pm 3, \dots, \pm (M - 1)\}$, adjacent half-distance
  $d = \sqrt{3 \log_2(M) E_b / (M^2 - 1)}$, and average symbol energy $E_s = K E_b$.
- `deltaReal`, `deltaEReal`, `deltaInt`: extended-real boundary map $\Delta(x, K, k)$ (Eq. (6)).
- `pOne`, `pZero`, `deltaLowerOne`, `deltaUpperOne`, `deltaLowerZero`, `deltaUpperZero`,
  `inBitOneRegion`, `inBitZeroRegion`: decision region bounds (Eqs. (7)–(12)) and membership
  predicates (Eq. (5)).
- `pBar`, `pBarOne`, `pBarZero`, `regionLength`, `jRange`, `bitOnePos`, `bitZeroPos`: modified
  index vectors, region lengths, and bit positions (Eqs. (14)–(17)).
- `inBitOneRegion_iff_not_inBitZeroRegion`, `inBitOneRegion_pairwise_disjoint`,
  `inBitZeroRegion_pairwise_disjoint`, `bitOnePos_perm`, `bitZeroPos_perm`: exact decision-region
  partition and bijective enumeration of bit-`1` and bit-`0` constellation levels.

## Source correspondence

- `2020.08.14.thanh-working-first-draft-pham-DONE.tex`
  (`arXiv:2012.03422v1`, Section II.A–II.C, Eqs. (1)–(17)):
  - Eqs. (1)–(2): `pamLevel`, `pamHalfDist`, `pam_avgSymbolEnergy`.
  - Eqs. (5)–(12): `deltaEReal`, `pOne`, `pZero`, `deltaLowerOne`, `deltaUpperOne`,
    `deltaLowerZero`, `deltaUpperZero`, `inBitOneRegion`, `inBitZeroRegion`.
  - Eqs. (14)–(17): `pBar`, `pBarOne`, `pBarZero`, `regionLength`, `jRange`, `bitOnePos`,
    `bitZeroPos`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2012_03422

/-! ### M-PAM constellation levels and energy normalization -/

/-- Normalized integer amplitude `2 * i + 1 - 2 ^ K ∈ {±1, ±3, ..., ±(2 ^ K - 1)}` of the `i`-th
symbol in $2^K$-PAM. -/
def pamLevel (K : ℕ) (i : Fin (2 ^ K)) : ℤ :=
  2 * (i.val : ℤ) + 1 - (2 ^ K : ℤ)

/-- Defining formula for `pamLevel`. -/
theorem pamLevel_def (K : ℕ) (i : Fin (2 ^ K)) :
    pamLevel K i = 2 * (i.val : ℤ) + 1 - (2 ^ K : ℤ) := rfl

/-- `pamLevel` is strictly injective on `Fin (2 ^ K)`. -/
theorem pamLevel_injective (K : ℕ) : Function.Injective (pamLevel K) := by
  intro i j hij
  ext
  simp only [pamLevel_def] at hij
  omega

/-- Half-distance $d = \sqrt{\frac{3 \log_2(M) E_b}{M^2 - 1}}$ between adjacent $M$-PAM symbols
(Eq. (2)). -/
noncomputable def pamHalfDist (M : ℕ) (E_b : ℝ) : ℝ :=
  Real.sqrt (3 * Real.logb 2 (M : ℝ) * E_b / ((M : ℝ) ^ 2 - 1))

/-- Defining formula for `pamHalfDist`. -/
theorem pamHalfDist_def (M : ℕ) (E_b : ℝ) :
    pamHalfDist M E_b = Real.sqrt (3 * Real.logb 2 (M : ℝ) * E_b / ((M : ℝ) ^ 2 - 1)) := rfl

/-- For `1 ≤ K` (`M = 2 ^ K ≥ 2`) and `0 < E_b`, the adjacent PAM half-distance `d` is strictly
positive. -/
theorem pamHalfDist_pos {K : ℕ} (hK : 1 ≤ K) {E_b : ℝ} (hEb : 0 < E_b) :
    0 < pamHalfDist (2 ^ K) E_b := by
  rw [pamHalfDist_def, Real.sqrt_pos]
  have h2K_ge : 2 ≤ 2 ^ K := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
  have hM_gt_one : (1 : ℝ) < ((2 ^ K : ℕ) : ℝ) := by exact_mod_cast (by linarith : 1 < 2 ^ K)
  have hlog : 0 < Real.logb 2 ((2 ^ K : ℕ) : ℝ) := Real.logb_pos (by norm_num) hM_gt_one
  have hden : 0 < (((2 ^ K : ℕ) : ℝ) ^ 2 - 1) := by nlinarith
  positivity

/-- Sum of squared normalized PAM levels: $\sum_{i=0}^{2^K - 1} (2i + 1 - 2^K)^2 =
2^K (2^{2K} - 1) / 3$. -/
theorem pam_sum_sq_levels (K : ℕ) :
    (∑ i : Fin (2 ^ K), ((pamLevel K i : ℝ) ^ 2)) =
      (2 : ℝ) ^ K * ((2 : ℝ) ^ (2 * K) - 1) / 3 := by
  induction K with
  | zero =>
    simp [pamLevel_def]
  | succ K ih =>
    have hpow : 2 ^ (K + 1) = 2 ^ K + 2 ^ K := by rw [pow_succ', two_mul]
    let e : Fin (2 ^ K + 2 ^ K) ≃ Fin (2 ^ (K + 1)) := finCongr hpow.symm
    rw [← Equiv.sum_comp e, Fin.sum_univ_add]
    have hleft : ∀ j : Fin (2 ^ K),
        (pamLevel (K + 1) (e (Fin.castAdd (2 ^ K) j)) : ℝ) =
          (pamLevel K j : ℝ) - (2 : ℝ) ^ K := by
      intro j
      have hv : (e (Fin.castAdd (2 ^ K) j)).val = j.val := by simp [e]
      simp only [pamLevel_def, hv, pow_succ']
      push_cast
      ring
    have hright : ∀ j : Fin (2 ^ K),
        (pamLevel (K + 1) (e (Fin.natAdd (2 ^ K) j)) : ℝ) =
          (pamLevel K j : ℝ) + (2 : ℝ) ^ K := by
      intro j
      have hv : (e (Fin.natAdd (2 ^ K) j)).val = 2 ^ K + j.val := by simp [e, Nat.add_comm]
      simp only [pamLevel_def, hv, pow_succ']
      push_cast
      ring
    simp_rw [hleft, hright]
    rw [← Finset.sum_add_distrib]
    have hpair : ∀ j : Fin (2 ^ K),
        ((pamLevel K j : ℝ) - (2 : ℝ) ^ K) ^ 2 + ((pamLevel K j : ℝ) + (2 : ℝ) ^ K) ^ 2 =
          2 * ((pamLevel K j : ℝ) ^ 2) + 2 * ((2 : ℝ) ^ K) ^ 2 := by
      intro j; ring
    simp_rw [hpair, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ih]
    push_cast
    have h2K1 : (2 : ℝ) ^ (K + 1) = 2 * (2 : ℝ) ^ K := by rw [pow_succ']
    have h2K2 : (2 : ℝ) ^ (2 * (K + 1)) = 4 * ((2 : ℝ) ^ K) ^ 2 := by
      rw [show 2 * (K + 1) = K + K + 2 by ring, pow_add, pow_add]
      ring
    have h2K_sq : (2 : ℝ) ^ (2 * K) = ((2 : ℝ) ^ K) ^ 2 := by
      rw [two_mul, pow_add]; ring
    rw [h2K1, h2K2, h2K_sq]
    ring

/-- Average symbol energy of $2^K$-PAM with half-distance $d = \mathrm{pamHalfDist}(2^K, E_b)$
equals $K E_b$. -/
theorem pam_avgSymbolEnergy {K : ℕ} (hK : 1 ≤ K) {E_b : ℝ} (hEb : 0 ≤ E_b) :
    ((2 : ℝ) ^ K)⁻¹ *
        ∑ i : Fin (2 ^ K), ((pamLevel K i : ℝ) * pamHalfDist (2 ^ K) E_b) ^ 2 =
      (K : ℝ) * E_b := by
  have h2K_ge : 2 ≤ 2 ^ K := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
  have hM_gt_one : (1 : ℝ) < ((2 ^ K : ℕ) : ℝ) := by exact_mod_cast (by linarith : 1 < 2 ^ K)
  have hlog : Real.logb 2 ((2 ^ K : ℕ) : ℝ) = (K : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hden_pos : 0 < (((2 ^ K : ℕ) : ℝ) ^ 2 - 1) := by nlinarith
  have hnum_nonneg : 0 ≤ 3 * Real.logb 2 ((2 ^ K : ℕ) : ℝ) * E_b := by
    rw [hlog]; positivity
  have hd_sq : (pamHalfDist (2 ^ K) E_b) ^ 2 =
      3 * (K : ℝ) * E_b / (((2 : ℝ) ^ K) ^ 2 - 1) := by
    rw [pamHalfDist_def, Real.sq_sqrt (div_nonneg hnum_nonneg hden_pos.le), hlog]
    push_cast
    rfl
  simp_rw [mul_pow, ← Finset.sum_mul, pam_sum_sq_levels, hd_sq]
  have h2K_ne : (2 : ℝ) ^ K ≠ 0 := pow_ne_zero K (by norm_num)
  have h2K_sq : (2 : ℝ) ^ (2 * K) = ((2 : ℝ) ^ K) ^ 2 := by rw [two_mul, pow_add]; ring
  have hsub_ne : ((2 : ℝ) ^ K) ^ 2 - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast h2K_ge
    nlinarith
  rw [h2K_sq]
  field_simp [h2K_ne, hsub_ne]

/-! ### Analytical boundary function Δ(x, K, k) and decision regions -/

/-- Interior real formula $-2^K (1 - 2^{-(k-1)}) + x \cdot 2^{K - k + 2}$ for $\Delta(x, K, k)$
(Eq. (6)). -/
noncomputable def deltaReal (x : ℚ) (K k : ℕ) : ℝ :=
  -(2 : ℝ) ^ K * (1 - 1 / (2 : ℝ) ^ (k - 1)) + (x : ℝ) * (2 : ℝ) ^ (K - k + 2)

/-- Extended-real boundary map $\Delta(x, K, k) \in \mathrm{EReal}$ with
$\Delta(-1, K, k) = -\infty$ and $\Delta(2^{k-1}, K, k) = +\infty$ (Eq. (6)). -/
noncomputable def deltaEReal (x : ℚ) (K k : ℕ) : EReal :=
  if x = -1 then ⊥
  else if x = (2 : ℚ) ^ (k - 1) then ⊤
  else (deltaReal x K k : EReal)

/-- Exact integer grid formula `-2 ^ K + 2 ^ (K - k + 1) + x2 * 2 ^ (K - k + 1)` where
`x2 = 2 * x` (so `x2 = 2 * m` for integer `x = m`, and `x2 = -1` for `x = -1 / 2`). -/
def deltaInt (x2 : ℤ) (K k : ℕ) : ℤ :=
  -(2 : ℤ) ^ K + (2 : ℤ) ^ (K - k + 1) + x2 * (2 : ℤ) ^ (K - k + 1)

/-- For `1 ≤ k ≤ K` and `m : ℤ`, `deltaReal m K k` equals `(deltaInt (2 * m) K k : ℝ)`. -/
theorem deltaInt_two_mul_cast {K k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) (m : ℤ) :
    (deltaInt (2 * m) K k : ℝ) = deltaReal (m : ℚ) K k := by
  simp only [deltaInt, deltaReal, Rat.cast_intCast]
  push_cast
  have hK_eq : K = (K - k + 1) + (k - 1) := by omega
  have hpow1 : (2 : ℝ) ^ K = (2 : ℝ) ^ (K - k + 1) * (2 : ℝ) ^ (k - 1) := by
    conv_lhs => rw [hK_eq, pow_add]
  have hpow2 : (2 : ℝ) ^ (K - k + 2) = 2 * (2 : ℝ) ^ (K - k + 1) := by
    rw [show K - k + 2 = (K - k + 1) + 1 by omega, pow_succ']
  have hne : (2 : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hpow1, hpow2]
  field_simp [hne]
  ring

/-- For `1 ≤ k ≤ K`, `deltaInt (-1) K k = -(2 : ℤ) ^ K`. -/
theorem deltaInt_neg_one_eq {K k : ℕ} (_hk1 : 1 ≤ k) (_hkK : k ≤ K) :
    deltaInt (-1) K k = -(2 : ℤ) ^ K := by
  simp only [deltaInt]
  ring

/-- Real cast equality `(deltaInt (-1) K k : ℝ) = deltaReal (-1 / 2) K k`. -/
theorem deltaInt_neg_one_cast {K k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    (deltaInt (-1) K k : ℝ) = deltaReal (-1 / 2 : ℚ) K k := by
  rw [deltaInt_neg_one_eq hk1 hkK]
  simp only [deltaReal, Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat]
  have hK_eq : K = (K - k + 1) + (k - 1) := by omega
  have hpow1 : (2 : ℝ) ^ K = (2 : ℝ) ^ (K - k + 1) * (2 : ℝ) ^ (k - 1) := by
    conv_lhs => rw [hK_eq, pow_add]
  have hpow2 : (2 : ℝ) ^ (K - k + 2) = 2 * (2 : ℝ) ^ (K - k + 1) := by
    rw [show K - k + 2 = (K - k + 1) + 1 by omega, pow_succ']
  have hne : (2 : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  push_cast
  rw [hpow1, hpow2]
  field_simp [hne]
  ring

/-- Index vector $\mathbf{p}_k^{(1)}$ for bit `1` decision regions (Eq. (11)):
`[-1]` for `k = 1`, and `[-1, 0, ..., 2 ^ (k - 2) - 1]` for `k ≥ 2`. -/
def pOne (k : ℕ) : List ℤ :=
  if k = 1 then [-1]
  else (List.range (2 ^ (k - 2) + 1)).map fun m : ℕ ↦ (m : ℤ) - 1

/-- Index vector $\mathbf{p}_k^{(0)}$ for bit `0` decision regions (Eq. (12)):
`[-1]` for `k = 1`, and `[-1, 0, ..., 2 ^ (k - 2) - 2]` for `k ≥ 2`. -/
def pZero (k : ℕ) : List ℤ :=
  if k = 1 then [-1]
  else (List.range (2 ^ (k - 2))).map fun m : ℕ ↦ (m : ℤ) - 1

/-- Lower decision boundary $\delta^{p^{(1)}, l}_{K, k} = \Delta(2p^{(1)} + 1, K, k)$ (Eq. (7)). -/
noncomputable def deltaLowerOne (K k : ℕ) (p : ℤ) : EReal :=
  deltaEReal (2 * (p : ℚ) + 1) K k

/-- Upper decision boundary $\delta^{p^{(1)}, u}_{K, k} = \Delta(2p^{(1)} + 2, K, k)$ (Eq. (8)). -/
noncomputable def deltaUpperOne (K k : ℕ) (p : ℤ) : EReal :=
  deltaEReal (2 * (p : ℚ) + 2) K k

/-- Lower decision boundary $\delta^{p^{(0)}, l}_{K, k} = \Delta(2p^{(0)} + 2, K, k)$ (Eq. (9)). -/
noncomputable def deltaLowerZero (K k : ℕ) (p : ℤ) : EReal :=
  deltaEReal (2 * (p : ℚ) + 2) K k

/-- Upper decision boundary $\delta^{p^{(0)}, u}_{K, k} = \Delta(2p^{(0)} + 3, K, k)$ (Eq. (10)).
-/
noncomputable def deltaUpperZero (K k : ℕ) (p : ℤ) : EReal :=
  deltaEReal (2 * (p : ℚ) + 3) K k

/-- Membership $r \odot \mathcal{R}^{(1)}_{K, k}$ of received sample `r` in the union of bit-`1`
decision intervals for bit position `k` (`1 ≤ k ≤ K`) and step size `d > 0` (Eq. (5)). -/
def inBitOneRegion (K k : ℕ) (d r : ℝ) : Prop :=
  ∃ p ∈ pOne k, inScaledIco (deltaLowerOne K k p) (deltaUpperOne K k p) d r

/-- Membership $r \odot \mathcal{R}^{(0)}_{K, k}$ of received sample `r` in the union of bit-`0`
decision intervals for bit position `k` (`1 ≤ k ≤ K`) and step size `d > 0` (Eq. (5)). -/
def inBitZeroRegion (K k : ℕ) (d r : ℝ) : Prop :=
  ∃ p ∈ pZero k, inScaledIco (deltaLowerZero K k p) (deltaUpperZero K k p) d r

/-! ### Modified index vectors, region lengths, and bit positions -/

/-- Extended boundary index vector
$\overline{\mathbf{p}}_k = [-1/2, 0, 1, \dots, 2^{k-1} - 1, 2^{k-1} - 1/2]$ (Section II.C). -/
def pBar (k : ℕ) : List ℚ :=
  [-1 / 2] ++ (List.range (2 ^ (k - 1))).map (fun m : ℕ ↦ (m : ℚ)) ++
    [(2 : ℚ) ^ (k - 1) - 1 / 2]

/-- Modified index vector $\overline{\mathbf{p}}_k^{(1)}$ for bit `1` positions (Eq. (14)):
`[-3/4]` for `k = 1`, and `[-3/4, 0, ..., 2 ^ (k - 2) - 1]` for `k ≥ 2`. -/
def pBarOne (k : ℕ) : List ℚ :=
  if k = 1 then [-3 / 4]
  else [-3 / 4] ++ (List.range (2 ^ (k - 2))).map fun m : ℕ ↦ (m : ℚ)

/-- Modified index vector $\overline{\mathbf{p}}_k^{(0)}$ for bit `0` positions, equal to
$\mathbf{p}_k^{(0)}$ (Section II.C, line 239). -/
def pBarZero (k : ℕ) : List ℚ :=
  (pZero k).map fun z : ℤ ↦ (z : ℚ)

/-- Length $l(y, K, k)$ of the signal-space interval starting at $\Delta(y, K, k)$ for
$y \in \overline{\mathbf{p}}_k$ (Eq. (15)): $2^{K - k + 1}$ at the two extreme blocks
$y \in \{-1/2, 2^{k-1} - 1\}$ and $2^{K - k + 2}$ on interior blocks. -/
def regionLength (y : ℚ) (K k : ℕ) : ℕ :=
  if y = -1 / 2 ∨ y = (2 : ℚ) ^ (k - 1) - 1 then 2 ^ (K - k + 1)
  else 2 ^ (K - k + 2)

/-- Region length identity $l(y, K, k) = \Delta(y', K, k) - \Delta(y, K, k) =
(y' - y) \cdot 2^{K - k + 2}$ for consecutive elements `y, y'` of $\overline{\mathbf{p}}_k$
(Eq. (15)). -/
theorem regionLength_eq_delta_sub {K k : ℕ} (_hk1 : 1 ≤ k) (_hkK : k ≤ K) {y y' : ℚ}
    (hy : (y = -1 / 2 ∧ y' = 0) ∨ (y = (2 : ℚ) ^ (k - 1) - 1 ∧ y' = (2 : ℚ) ^ (k - 1) - 1 / 2) ∨
      (y ≠ -1 / 2 ∧ y ≠ (2 : ℚ) ^ (k - 1) - 1 ∧ y' = y + 1)) :
    (regionLength y K k : ℝ) = deltaReal y' K k - deltaReal y K k := by
  have h2pow : (2 : ℝ) ^ (K - k + 2) = 2 * (2 : ℝ) ^ (K - k + 1) := by
    rw [show K - k + 2 = (K - k + 1) + 1 by omega, pow_succ']
  rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hne1, hne2, rfl⟩
  · simp only [regionLength, true_or, ↓reduceIte, deltaReal, Rat.cast_zero, Rat.cast_div,
      Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat]
    push_cast
    rw [h2pow]
    ring
  · simp only [regionLength, or_true, ↓reduceIte, deltaReal, Rat.cast_sub, Rat.cast_pow,
      Rat.cast_ofNat, Rat.cast_one, Rat.cast_div]
    push_cast
    rw [h2pow]
    ring
  · simp only [regionLength, hne1, hne2, or_self, ↓reduceIte, deltaReal, Rat.cast_add,
      Rat.cast_one]
    push_cast
    ring

/-- Within-region symbol index list
$\mathbf{j}^y_{K, k} = [0, 1, \dots, l(y, K, k) / 2 - 1]$ (Section II.C, line 257). -/
def jRange (y : ℚ) (K k : ℕ) : List ℕ :=
  List.range (regionLength y K k / 2)

/-- Bit-`1` within-region index list
$\mathbf{j}^{\overline{p}^{(1)}}_{K, k} = \mathbf{j}^{2 \overline{p}^{(1)} + 1}_{K, k}$
(Section II.C, line 257). -/
def jRangeOne (p : ℚ) (K k : ℕ) : List ℕ :=
  jRange (2 * p + 1) K k

/-- Bit-`0` within-region index list
$\mathbf{j}^{\overline{p}^{(0)}}_{K, k} = \mathbf{j}^{2 \overline{p}^{(0)} + 2}_{K, k}$
(Section II.C, line 257). -/
def jRangeZero (p : ℚ) (K k : ℕ) : List ℕ :=
  jRange (2 * p + 2) K k

/-- Integer amplitude $A^{\overline{p}^{(1)}, j^{(1)}}_{K, k} =
\Delta(2 \overline{p}^{(1)} + 1, K, k) + 2 j^{(1)} + 1$ of the $j^{(1)}$-th bit-`1` symbol in
block $\overline{p}^{(1)}$ (Eq. (16)). -/
def bitOnePos (K k : ℕ) (p : ℚ) (j : ℕ) : ℤ :=
  if p = -3 / 4 then -(2 : ℤ) ^ K + 2 * (j : ℤ) + 1
  else deltaInt (2 * (2 * p.num + 1)) K k + 2 * (j : ℤ) + 1

/-- Integer amplitude $A^{\overline{p}^{(0)}, j^{(0)}}_{K, k} =
\Delta(2 \overline{p}^{(0)} + 2, K, k) + 2 j^{(0)} + 1$ of the $j^{(0)}$-th bit-`0` symbol in
block $\overline{p}^{(0)}$ (Eq. (17)). -/
def bitZeroPos (K k : ℕ) (p : ℚ) (j : ℕ) : ℤ :=
  deltaInt (2 * (2 * p.num + 2)) K k + 2 * (j : ℤ) + 1

theorem pZero_one : pZero 1 = [-1] := rfl

theorem pOne_one : pOne 1 = [-1] := rfl

theorem pBarZero_one : pBarZero 1 = [(-1 : ℚ)] := rfl

theorem pBarOne_one : pBarOne 1 = [-3 / 4] := rfl

theorem jRangeZero_one_one : jRangeZero (-1) 1 1 = [0] := by
  simp [jRangeZero, jRange, regionLength]

theorem jRangeOne_one_one : jRangeOne (-3 / 4) 1 1 = [0] := by
  have h : (2 : ℚ) * (-3 / 4) + 1 = -1 / 2 := by norm_num
  simp [jRangeOne, jRange, regionLength, h]

theorem bitZeroPos_one_one : bitZeroPos 1 1 (-1) 0 = 1 := by
  simp [bitZeroPos, deltaInt]

theorem bitOnePos_one_one : bitOnePos 1 1 (-3 / 4) 0 = -1 := by
  simp [bitOnePos]

theorem deltaLowerOne_one_one : deltaLowerOne 1 1 (-1) = ⊥ := by
  simp only [deltaLowerOne, deltaEReal]
  split_ifs with h1 h2
  · rfl
  · norm_num at h1
  · norm_num at h1

theorem deltaUpperOne_one_one : deltaUpperOne 1 1 (-1) = 0 := by
  simp only [deltaUpperOne, deltaEReal]
  split_ifs with h1 h2
  · norm_num at h1
  · norm_num at h2
  · have hr : deltaReal (2 * ((-1 : ℤ) : ℚ) + 2) 1 1 = 0 := by
      simp only [deltaReal]
      norm_num
    rw [hr, EReal.coe_zero]

theorem deltaLowerZero_one_one : deltaLowerZero 1 1 (-1) = 0 :=
  deltaUpperOne_one_one

theorem deltaUpperZero_one_one : deltaUpperZero 1 1 (-1) = ⊤ := by
  simp only [deltaUpperZero, deltaEReal]
  split_ifs with h1 h2
  · norm_num at h1
  · rfl
  · norm_num at h2

/-- Real-valued agreement of `bitOnePos` with Eq. (16) for every
$p \in \overline{\mathbf{p}}_k^{(1)}$ and $1 \le k \le K$. -/
theorem bitOnePos_cast_eq {K k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) {p : ℚ} (hp : p ∈ pBarOne k)
    (j : ℕ) :
    (bitOnePos K k p j : ℝ) = deltaReal (2 * p + 1) K k + 2 * (j : ℝ) + 1 := by
  by_cases hp0 : p = -3 / 4
  · subst hp0
    simp only [bitOnePos, ↓reduceIte]
    have h2p : (2 : ℚ) * (-3 / 4) + 1 = -1 / 2 := by norm_num
    rw [h2p, ← deltaInt_neg_one_cast hk1 hkK, deltaInt_neg_one_eq hk1 hkK]
    push_cast
    ring
  · have hm : ∃ m : ℕ, p = (m : ℚ) := by
      simp only [pBarOne] at hp
      split_ifs at hp with hk
      · simp [hp0] at hp
      · simp only [List.singleton_append, List.mem_cons, List.mem_map, List.mem_range] at hp
        rcases hp with rfl | ⟨m, _, rfl⟩
        · exact False.elim (hp0 rfl)
        · exact ⟨m, rfl⟩
    obtain ⟨m, rfl⟩ := hm
    simp only [bitOnePos, hp0, ↓reduceIte, Rat.num_natCast]
    have h2m : (2 : ℚ) * (m : ℚ) + 1 = ((2 * (m : ℤ) + 1 : ℤ) : ℚ) := by push_cast; ring
    rw [h2m, ← deltaInt_two_mul_cast hk1 hkK]
    push_cast
    ring

/-- Real-valued agreement of `bitZeroPos` with Eq. (17) for every
$p \in \overline{\mathbf{p}}_k^{(0)}$ and $1 \le k \le K$. -/
theorem bitZeroPos_cast_eq {K k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) {p : ℚ} (hp : p ∈ pBarZero k)
    (j : ℕ) :
    (bitZeroPos K k p j : ℝ) = deltaReal (2 * p + 2) K k + 2 * (j : ℝ) + 1 := by
  simp only [pBarZero, List.mem_map] at hp
  obtain ⟨z, _, rfl⟩ := hp
  simp only [bitZeroPos, Rat.num_intCast]
  have h2z : (2 : ℚ) * (z : ℚ) + 2 = ((2 * z + 2 : ℤ) : ℚ) := by push_cast; ring
  rw [h2z, ← deltaInt_two_mul_cast hk1 hkK]
  push_cast
  ring

/-! ### Exact decision-region partition and bit-position enumeration -/

private lemma deltaEReal_eq_coe_of_bounds {K k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) {x : ℤ}
    (hx_lo : 0 ≤ x) (hx_hi : x < (2 : ℤ) ^ (k - 1)) :
    deltaEReal (x : ℚ) K k = ((deltaInt (2 * x) K k : ℝ) : EReal) := by
  have hne1 : (x : ℚ) ≠ -1 := by exact_mod_cast (by omega : x ≠ -1)
  have hne2 : (x : ℚ) ≠ (2 : ℚ) ^ (k - 1) := by
    have hx_ne : x ≠ (2 : ℤ) ^ (k - 1) := by omega
    exact_mod_cast hx_ne
  simp only [deltaEReal, hne1, hne2, ↓reduceIte, deltaInt_two_mul_cast hk1 hkK]

private lemma deltaInt_strictMono {K k : ℕ} (_hk1 : 1 ≤ k) (_hkK : k ≤ K) {x y : ℤ}
    (hxy : x < y) : deltaInt (2 * x) K k < deltaInt (2 * y) K k := by
  simp only [deltaInt]
  have hpos : (0 : ℤ) < (2 : ℤ) ^ (K - k + 1) := by positivity
  nlinarith

/-- Decision-region boundary ordering: for `1 ≤ k ≤ K` and every `p ∈ pOne k`,
`deltaLowerOne K k p ≤ deltaUpperOne K k p` and
`(deltaLowerOne K k p, deltaUpperOne K k p) ≠ (⊥, ⊤)`. -/
theorem deltaOne_bounds {K k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) {p : ℤ} (hp : p ∈ pOne k) :
    deltaLowerOne K k p ≤ deltaUpperOne K k p ∧
      ¬ (deltaLowerOne K k p = ⊥ ∧ deltaUpperOne K k p = ⊤) := by
  by_cases hk : k = 1
  · subst hk
    simp only [pOne, ↓reduceIte, List.mem_singleton] at hp
    subst hp
    simp only [deltaLowerOne, deltaUpperOne, deltaEReal]
    norm_num
  · simp only [pOne, hk, ↓reduceIte, List.mem_map, List.mem_range] at hp
    obtain ⟨m, hm, rfl⟩ := hp
    have h2k : (2 : ℤ) ^ (k - 1) = 2 * (2 : ℤ) ^ (k - 2) := by
      conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
    by_cases hm0 : m = 0
    · subst hm0
      have hm_eq : ((0 : ℕ) : ℤ) - 1 = -1 := by norm_num
      rw [hm_eq]
      have hlo : deltaLowerOne K k (-1) = ⊥ := by
        simp only [deltaLowerOne, deltaEReal]; norm_num
      have hhi : deltaUpperOne K k (-1) = ((deltaInt 0 K k : ℝ) : EReal) := by
        have h0 : (2 : ℚ) * ((-1 : ℤ) : ℚ) + 2 = ((0 : ℤ) : ℚ) := by norm_num
        have hpos : (0 : ℤ) < (2 : ℤ) ^ (k - 1) := by positivity
        simp only [deltaUpperOne, h0]
        rw [deltaEReal_eq_coe_of_bounds hk1 hkK le_rfl hpos, mul_zero]
      rw [hlo, hhi]
      exact ⟨bot_le, by simp⟩
    · by_cases hm_top : m = 2 ^ (k - 2)
      · subst hm_top
        have hlo : deltaLowerOne K k (((2 ^ (k - 2) : ℕ) : ℤ) - 1) =
            ((deltaInt (2 * ((2 : ℤ) ^ (k - 1) - 1)) K k : ℝ) : EReal) := by
          have h1 : (2 : ℚ) * ((((2 ^ (k - 2) : ℕ) : ℤ) - 1 : ℤ) : ℚ) + 1 =
              (((2 : ℤ) ^ (k - 1) - 1 : ℤ) : ℚ) := by
            rw [h2k]; push_cast; ring
          simp only [deltaLowerOne, h1]
          rw [deltaEReal_eq_coe_of_bounds hk1 hkK (by
            have : (1 : ℤ) ≤ (2 : ℤ) ^ (k - 1) := one_le_pow₀ (by norm_num)
            omega) (by omega)]
        have hhi : deltaUpperOne K k (((2 ^ (k - 2) : ℕ) : ℤ) - 1) = ⊤ := by
          have h2 : (2 : ℚ) * ((((2 ^ (k - 2) : ℕ) : ℤ) - 1 : ℤ) : ℚ) + 2 =
              (2 : ℚ) ^ (k - 1) := by
            have h2q : (2 : ℚ) ^ (k - 1) = 2 * (2 : ℚ) ^ (k - 2) := by
              conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
            rw [h2q]; push_cast; ring
          have hne : (2 : ℚ) ^ (k - 1) ≠ -1 := by
            have hpow : (0 : ℚ) < (2 : ℚ) ^ (k - 1) := by positivity
            linarith
          simp only [deltaUpperOne, h2, deltaEReal, hne, ↓reduceIte]
        rw [hlo, hhi]
        exact ⟨le_top, by simp⟩
      · have hm_ge1 : 1 ≤ m := by omega
        have hm_lt : m < 2 ^ (k - 2) := by omega
        have hlo_x : 0 ≤ 2 * ((m : ℤ) - 1) + 1 := by omega
        have hhi_x : 2 * ((m : ℤ) - 1) + 2 < (2 : ℤ) ^ (k - 1) := by
          have : (m : ℤ) < (2 : ℤ) ^ (k - 2) := by exact_mod_cast hm_lt
          omega
        have hlo : deltaLowerOne K k ((m : ℤ) - 1) =
            ((deltaInt (2 * (2 * ((m : ℤ) - 1) + 1)) K k : ℝ) : EReal) := by
          have h1 : (2 : ℚ) * (((m : ℤ) - 1 : ℤ) : ℚ) + 1 =
              ((2 * ((m : ℤ) - 1) + 1 : ℤ) : ℚ) := by push_cast; ring
          simp only [deltaLowerOne, h1]
          exact deltaEReal_eq_coe_of_bounds hk1 hkK hlo_x (by omega)
        have hhi : deltaUpperOne K k ((m : ℤ) - 1) =
            ((deltaInt (2 * (2 * ((m : ℤ) - 1) + 2)) K k : ℝ) : EReal) := by
          have h2 : (2 : ℚ) * (((m : ℤ) - 1 : ℤ) : ℚ) + 2 =
              ((2 * ((m : ℤ) - 1) + 2 : ℤ) : ℚ) := by push_cast; ring
          simp only [deltaUpperOne, h2]
          exact deltaEReal_eq_coe_of_bounds hk1 hkK (by omega) hhi_x
        rw [hlo, hhi, EReal.coe_le_coe_iff]
        have hlt_int : deltaInt (2 * (2 * ((m : ℤ) - 1) + 1)) K k ≤
            deltaInt (2 * (2 * ((m : ℤ) - 1) + 2)) K k :=
          (deltaInt_strictMono hk1 hkK (by omega)).le
        refine ⟨?_, by simp⟩
        exact_mod_cast hlt_int

/-- Decision-region boundary ordering: for `1 ≤ k ≤ K` and every `p ∈ pZero k`,
`deltaLowerZero K k p ≤ deltaUpperZero K k p` and
`(deltaLowerZero K k p, deltaUpperZero K k p) ≠ (⊥, ⊤)`. -/
theorem deltaZero_bounds {K k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) {p : ℤ} (hp : p ∈ pZero k) :
    deltaLowerZero K k p ≤ deltaUpperZero K k p ∧
      ¬ (deltaLowerZero K k p = ⊥ ∧ deltaUpperZero K k p = ⊤) := by
  by_cases hk : k = 1
  · subst hk
    simp only [pZero, ↓reduceIte, List.mem_singleton] at hp
    subst hp
    have hlo : deltaLowerZero K 1 (-1) = ((0 : ℝ) : EReal) := by
      simp only [deltaLowerZero, deltaEReal, deltaReal]; norm_num
    have hhi : deltaUpperZero K 1 (-1) = ⊤ := by
      simp only [deltaUpperZero, deltaEReal]; norm_num
    rw [hlo, hhi]
    exact ⟨le_top, by simp⟩
  · simp only [pZero, hk, ↓reduceIte, List.mem_map, List.mem_range] at hp
    obtain ⟨m, hm, rfl⟩ := hp
    have h2k : (2 : ℤ) ^ (k - 1) = 2 * (2 : ℤ) ^ (k - 2) := by
      conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
    have hm_lt : (m : ℤ) < (2 : ℤ) ^ (k - 2) := by exact_mod_cast hm
    have hlo_x : 0 ≤ 2 * ((m : ℤ) - 1) + 2 := by omega
    have hhi_x : 2 * ((m : ℤ) - 1) + 3 < (2 : ℤ) ^ (k - 1) := by omega
    have hlo : deltaLowerZero K k ((m : ℤ) - 1) =
        ((deltaInt (2 * (2 * ((m : ℤ) - 1) + 2)) K k : ℝ) : EReal) := by
      have h1 : (2 : ℚ) * (((m : ℤ) - 1 : ℤ) : ℚ) + 2 =
          ((2 * (m : ℤ) : ℤ) : ℚ) := by push_cast; ring
      have h2z : 2 * (2 * ((m : ℤ) - 1) + 2) = 2 * (2 * (m : ℤ)) := by ring
      simp only [deltaLowerZero, h1, h2z]
      exact deltaEReal_eq_coe_of_bounds hk1 hkK (by omega) (by omega)
    have hhi : deltaUpperZero K k ((m : ℤ) - 1) =
        ((deltaInt (2 * (2 * ((m : ℤ) - 1) + 3)) K k : ℝ) : EReal) := by
      have h2 : (2 : ℚ) * (((m : ℤ) - 1 : ℤ) : ℚ) + 3 =
          ((2 * (m : ℤ) + 1 : ℤ) : ℚ) := by push_cast; ring
      have h2z : 2 * (2 * ((m : ℤ) - 1) + 3) = 2 * (2 * (m : ℤ) + 1) := by ring
      simp only [deltaUpperZero, h2, h2z]
      exact deltaEReal_eq_coe_of_bounds hk1 hkK (by omega) (by omega)
    rw [hlo, hhi, EReal.coe_le_coe_iff]
    have hlt_int : deltaInt (2 * (2 * ((m : ℤ) - 1) + 2)) K k ≤
        deltaInt (2 * (2 * ((m : ℤ) - 1) + 3)) K k :=
      (deltaInt_strictMono hk1 hkK (by omega)).le
    refine ⟨?_, by simp⟩
    exact_mod_cast hlt_int

/-- Explicit `k = 1` characterization of `inBitOneRegion`: `r < 0`. -/
theorem inBitOneRegion_one_iff {K : ℕ} (_hK : 1 ≤ K) {d r : ℝ} (hd : 0 < d) :
    inBitOneRegion K 1 d r ↔ r < 0 := by
  simp only [inBitOneRegion, pOne, ↓reduceIte, List.mem_singleton, exists_eq_left]
  have hlo : deltaLowerOne K 1 (-1) = ⊥ := by
    simp only [deltaLowerOne, deltaEReal]; norm_num
  have hhi : deltaUpperOne K 1 (-1) = ((0 : ℝ) : EReal) := by
    simp only [deltaUpperOne, deltaEReal, deltaReal]; norm_num
  rw [hlo, hhi, inScaledIco_bot_coe hd, zero_mul]

/-- Explicit `k = 1` characterization of `inBitZeroRegion`: `0 ≤ r`. -/
theorem inBitZeroRegion_one_iff {K : ℕ} (_hK : 1 ≤ K) {d r : ℝ} (hd : 0 < d) :
    inBitZeroRegion K 1 d r ↔ 0 ≤ r := by
  simp only [inBitZeroRegion, pZero, ↓reduceIte, List.mem_singleton, exists_eq_left]
  have hlo : deltaLowerZero K 1 (-1) = ((0 : ℝ) : EReal) := by
    simp only [deltaLowerZero, deltaEReal, deltaReal]; norm_num
  have hhi : deltaUpperZero K 1 (-1) = ⊤ := by
    simp only [deltaUpperZero, deltaEReal]; norm_num
  rw [hlo, hhi, inScaledIco_coe_top hd, zero_mul]

private lemma inBitOneRegion_of_two_le_iff {K k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ K)
    {d r : ℝ} (hd : 0 < d) :
    inBitOneRegion K k d r ↔
      r < (deltaInt 0 K k : ℝ) * d ∨
      ((deltaInt (2 * ((2 : ℤ) ^ (k - 1) - 1)) K k : ℝ) * d ≤ r) ∨
      ∃ m ∈ List.range (2 ^ (k - 2) - 1),
        (deltaInt (2 * (2 * (m : ℤ) + 1)) K k : ℝ) * d ≤ r ∧
        r < (deltaInt (2 * (2 * (m : ℤ) + 2)) K k : ℝ) * d := by
  have hk1 : 1 ≤ k := by omega
  have hk_ne : k ≠ 1 := by omega
  have h2k : (2 : ℤ) ^ (k - 1) = 2 * (2 : ℤ) ^ (k - 2) := by
    conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
  have h2k_pos : 1 ≤ 2 ^ (k - 2) := Nat.one_le_two_pow
  simp only [inBitOneRegion, pOne, hk_ne, ↓reduceIte, List.mem_map, List.mem_range,
    exists_exists_and_eq_and]
  constructor
  · rintro ⟨m, hm, hico⟩
    by_cases hm0 : m = 0
    · subst hm0
      left
      have hm_eq : ((0 : ℕ) : ℤ) - 1 = -1 := by norm_num
      rw [hm_eq] at hico
      have hlo : deltaLowerOne K k (-1) = ⊥ := by
        simp only [deltaLowerOne, deltaEReal]; norm_num
      have hhi : deltaUpperOne K k (-1) = ((deltaInt 0 K k : ℝ) : EReal) := by
        have h2 : (2 : ℚ) * ((-1 : ℤ) : ℚ) + 2 = ((0 : ℤ) : ℚ) := by norm_num
        have hpos : (0 : ℤ) < (2 : ℤ) ^ (k - 1) := by positivity
        simp only [deltaUpperOne, h2]
        rw [deltaEReal_eq_coe_of_bounds hk1 hkK le_rfl hpos, mul_zero]
      rw [hlo, hhi, inScaledIco_bot_coe hd] at hico
      exact hico
    · by_cases hm_end : m = 2 ^ (k - 2)
      · subst hm_end
        right; left
        have hlo : deltaLowerOne K k (((2 ^ (k - 2) : ℕ) : ℤ) - 1) =
            ((deltaInt (2 * ((2 : ℤ) ^ (k - 1) - 1)) K k : ℝ) : EReal) := by
          have h1 : (2 : ℚ) * ((((2 ^ (k - 2) : ℕ) : ℤ) - 1 : ℤ) : ℚ) + 1 =
              (((2 : ℤ) ^ (k - 1) - 1 : ℤ) : ℚ) := by
            rw [h2k]; push_cast; ring
          simp only [deltaLowerOne, h1]
          rw [deltaEReal_eq_coe_of_bounds hk1 hkK (by
            have : (1 : ℤ) ≤ (2 : ℤ) ^ (k - 1) := one_le_pow₀ (by norm_num)
            omega) (by omega)]
        have hhi : deltaUpperOne K k (((2 ^ (k - 2) : ℕ) : ℤ) - 1) = ⊤ := by
          have h2 : (2 : ℚ) * ((((2 ^ (k - 2) : ℕ) : ℤ) - 1 : ℤ) : ℚ) + 2 =
              (2 : ℚ) ^ (k - 1) := by
            have h2q : (2 : ℚ) ^ (k - 1) = 2 * (2 : ℚ) ^ (k - 2) := by
              conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
            rw [h2q]; push_cast; ring
          have hne : (2 : ℚ) ^ (k - 1) ≠ -1 := by
            have hpow : (0 : ℚ) < (2 : ℚ) ^ (k - 1) := by positivity
            linarith
          simp only [deltaUpperOne, h2, deltaEReal, hne, ↓reduceIte]
        rw [hlo, hhi, inScaledIco_coe_top hd] at hico
        exact hico
      · right; right
        refine ⟨m - 1, by omega, ?_⟩
        have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
        have hm_lt : (m : ℤ) < (2 : ℤ) ^ (k - 2) := by exact_mod_cast (by omega : m < 2 ^ (k - 2))
        have hlo : deltaLowerOne K k ((m : ℤ) - 1) =
            ((deltaInt (2 * (2 * ((m - 1 : ℕ) : ℤ) + 1)) K k : ℝ) : EReal) := by
          have h1 : (2 : ℚ) * (((m : ℤ) - 1 : ℤ) : ℚ) + 1 =
              ((2 * ((m - 1 : ℕ) : ℤ) + 1 : ℤ) : ℚ) := by rw [hm1]; push_cast; ring
          simp only [deltaLowerOne, h1]
          exact deltaEReal_eq_coe_of_bounds hk1 hkK (by omega) (by omega)
        have hhi : deltaUpperOne K k ((m : ℤ) - 1) =
            ((deltaInt (2 * (2 * ((m - 1 : ℕ) : ℤ) + 2)) K k : ℝ) : EReal) := by
          have h2 : (2 : ℚ) * (((m : ℤ) - 1 : ℤ) : ℚ) + 2 =
              ((2 * ((m - 1 : ℕ) : ℤ) + 2 : ℤ) : ℚ) := by rw [hm1]; push_cast; ring
          simp only [deltaUpperOne, h2]
          exact deltaEReal_eq_coe_of_bounds hk1 hkK (by omega) (by omega)
        rw [hlo, hhi, inScaledIco_coe_coe hd] at hico
        exact hico
  · rintro (hleft | hright | ⟨j, hj, hmid⟩)
    · refine ⟨0, by omega, ?_⟩
      have hm_eq : ((0 : ℕ) : ℤ) - 1 = -1 := by norm_num
      rw [hm_eq]
      have hlo : deltaLowerOne K k (-1) = ⊥ := by
        simp only [deltaLowerOne, deltaEReal]; norm_num
      have hhi : deltaUpperOne K k (-1) = ((deltaInt 0 K k : ℝ) : EReal) := by
        have h2 : (2 : ℚ) * ((-1 : ℤ) : ℚ) + 2 = ((0 : ℤ) : ℚ) := by norm_num
        have hpos : (0 : ℤ) < (2 : ℤ) ^ (k - 1) := by positivity
        simp only [deltaUpperOne, h2]
        rw [deltaEReal_eq_coe_of_bounds hk1 hkK le_rfl hpos, mul_zero]
      rw [hlo, hhi, inScaledIco_bot_coe hd]
      exact hleft
    · refine ⟨2 ^ (k - 2), by omega, ?_⟩
      have hlo : deltaLowerOne K k (((2 ^ (k - 2) : ℕ) : ℤ) - 1) =
          ((deltaInt (2 * ((2 : ℤ) ^ (k - 1) - 1)) K k : ℝ) : EReal) := by
        have h1 : (2 : ℚ) * ((((2 ^ (k - 2) : ℕ) : ℤ) - 1 : ℤ) : ℚ) + 1 =
            (((2 : ℤ) ^ (k - 1) - 1 : ℤ) : ℚ) := by
          rw [h2k]; push_cast; ring
        simp only [deltaLowerOne, h1]
        rw [deltaEReal_eq_coe_of_bounds hk1 hkK (by
          have : (1 : ℤ) ≤ (2 : ℤ) ^ (k - 1) := one_le_pow₀ (by norm_num)
          omega) (by omega)]
      have hhi : deltaUpperOne K k (((2 ^ (k - 2) : ℕ) : ℤ) - 1) = ⊤ := by
        have h2 : (2 : ℚ) * ((((2 ^ (k - 2) : ℕ) : ℤ) - 1 : ℤ) : ℚ) + 2 =
            (2 : ℚ) ^ (k - 1) := by
          have h2q : (2 : ℚ) ^ (k - 1) = 2 * (2 : ℚ) ^ (k - 2) := by
            conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
          rw [h2q]; push_cast; ring
        have hne : (2 : ℚ) ^ (k - 1) ≠ -1 := by
          have hpow : (0 : ℚ) < (2 : ℚ) ^ (k - 1) := by positivity
          linarith
        simp only [deltaUpperOne, h2, deltaEReal, hne, ↓reduceIte]
      rw [hlo, hhi, inScaledIco_coe_top hd]
      exact hright
    · refine ⟨j + 1, by omega, ?_⟩
      have hj_lt : (j : ℤ) + 1 < (2 : ℤ) ^ (k - 2) := by
        exact_mod_cast (by omega : j + 1 < 2 ^ (k - 2))
      have hm1 : (((j + 1 : ℕ) : ℤ) - 1) = (j : ℤ) := by push_cast; ring
      have hlo : deltaLowerOne K k (((j + 1 : ℕ) : ℤ) - 1) =
          ((deltaInt (2 * (2 * (j : ℤ) + 1)) K k : ℝ) : EReal) := by
        have h1 : (2 : ℚ) * ((((j + 1 : ℕ) : ℤ) - 1 : ℤ) : ℚ) + 1 =
            ((2 * (j : ℤ) + 1 : ℤ) : ℚ) := by rw [hm1]; push_cast; ring
        simp only [deltaLowerOne, h1]
        exact deltaEReal_eq_coe_of_bounds hk1 hkK (by omega) (by omega)
      have hhi : deltaUpperOne K k (((j + 1 : ℕ) : ℤ) - 1) =
          ((deltaInt (2 * (2 * (j : ℤ) + 2)) K k : ℝ) : EReal) := by
        have h2 : (2 : ℚ) * ((((j + 1 : ℕ) : ℤ) - 1 : ℤ) : ℚ) + 2 =
            ((2 * (j : ℤ) + 2 : ℤ) : ℚ) := by rw [hm1]; push_cast; ring
        simp only [deltaUpperOne, h2]
        exact deltaEReal_eq_coe_of_bounds hk1 hkK (by omega) (by omega)
      rw [hlo, hhi, inScaledIco_coe_coe hd]
      exact hmid

private lemma inBitZeroRegion_of_two_le_iff {K k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ K)
    {d r : ℝ} (hd : 0 < d) :
    inBitZeroRegion K k d r ↔
      ∃ m ∈ List.range (2 ^ (k - 2)),
        (deltaInt (2 * (2 * (m : ℤ))) K k : ℝ) * d ≤ r ∧
        r < (deltaInt (2 * (2 * (m : ℤ) + 1)) K k : ℝ) * d := by
  have hk1 : 1 ≤ k := by omega
  have hk_ne : k ≠ 1 := by omega
  have h2k : (2 : ℤ) ^ (k - 1) = 2 * (2 : ℤ) ^ (k - 2) := by
    conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
  simp only [inBitZeroRegion, pZero, hk_ne, ↓reduceIte, List.mem_map, List.mem_range,
    exists_exists_and_eq_and]
  constructor <;> rintro ⟨m, hm, hico⟩ <;> refine ⟨m, hm, ?_⟩
  · have hm_lt : (m : ℤ) < (2 : ℤ) ^ (k - 2) := by exact_mod_cast hm
    have hlo : deltaLowerZero K k ((m : ℤ) - 1) =
        ((deltaInt (2 * (2 * (m : ℤ))) K k : ℝ) : EReal) := by
      have h1 : (2 : ℚ) * (((m : ℤ) - 1 : ℤ) : ℚ) + 2 =
          ((2 * (m : ℤ) : ℤ) : ℚ) := by push_cast; ring
      simp only [deltaLowerZero, h1]
      exact deltaEReal_eq_coe_of_bounds hk1 hkK (by omega) (by omega)
    have hhi : deltaUpperZero K k ((m : ℤ) - 1) =
        ((deltaInt (2 * (2 * (m : ℤ) + 1)) K k : ℝ) : EReal) := by
      have h2 : (2 : ℚ) * (((m : ℤ) - 1 : ℤ) : ℚ) + 3 =
          ((2 * (m : ℤ) + 1 : ℤ) : ℚ) := by push_cast; ring
      simp only [deltaUpperZero, h2]
      exact deltaEReal_eq_coe_of_bounds hk1 hkK (by omega) (by omega)
    rw [hlo, hhi, inScaledIco_coe_coe hd] at hico
    exact hico
  · have hm_lt : (m : ℤ) < (2 : ℤ) ^ (k - 2) := by exact_mod_cast hm
    have hlo : deltaLowerZero K k ((m : ℤ) - 1) =
        ((deltaInt (2 * (2 * (m : ℤ))) K k : ℝ) : EReal) := by
      have h1 : (2 : ℚ) * (((m : ℤ) - 1 : ℤ) : ℚ) + 2 =
          ((2 * (m : ℤ) : ℤ) : ℚ) := by push_cast; ring
      simp only [deltaLowerZero, h1]
      exact deltaEReal_eq_coe_of_bounds hk1 hkK (by omega) (by omega)
    have hhi : deltaUpperZero K k ((m : ℤ) - 1) =
        ((deltaInt (2 * (2 * (m : ℤ) + 1)) K k : ℝ) : EReal) := by
      have h2 : (2 : ℚ) * (((m : ℤ) - 1 : ℤ) : ℚ) + 3 =
          ((2 * (m : ℤ) + 1 : ℤ) : ℚ) := by push_cast; ring
      simp only [deltaUpperZero, h2]
      exact deltaEReal_eq_coe_of_bounds hk1 hkK (by omega) (by omega)
    rw [hlo, hhi, inScaledIco_coe_coe hd]
    exact hico

/-- **Exact Decision-Region Partition**: For `1 ≤ k ≤ K` and `0 < d`, every received real value
`r : ℝ` falls into a bit-`1` decision region if and only if it does not fall into a bit-`0`
decision region. -/
theorem inBitOneRegion_iff_not_inBitZeroRegion {K k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K)
    {d r : ℝ} (hd : 0 < d) :
    inBitOneRegion K k d r ↔ ¬ inBitZeroRegion K k d r := by
  by_cases hk : k = 1
  · subst hk
    rw [inBitOneRegion_one_iff hkK hd, inBitZeroRegion_one_iff hkK hd, not_le]
  · have hk2 : 2 ≤ k := by omega
    rw [inBitOneRegion_of_two_le_iff hk2 hkK hd, inBitZeroRegion_of_two_le_iff hk2 hkK hd]
    have hmono : ∀ {x y : ℤ}, x < y →
        (deltaInt (2 * x) K k : ℝ) * d < (deltaInt (2 * y) K k : ℝ) * d := by
      intro x y hxy
      exact mul_lt_mul_of_pos_right (by exact_mod_cast deltaInt_strictMono hk1 hkK hxy) hd
    have h2k : (2 : ℤ) ^ (k - 1) = 2 * (2 : ℤ) ^ (k - 2) := by
      conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
    have h2k_nat : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
      conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
    constructor
    · rintro (hleft | hright | ⟨j, hj, hlo, hhi⟩) ⟨m, hm, hlo0, hhi0⟩
      · rw [List.mem_range] at hm
        have hle : (deltaInt 0 K k : ℝ) * d ≤ (deltaInt (2 * (2 * (m : ℤ))) K k : ℝ) * d := by
          rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hpos
          · simp
          · exact (hmono (show (0 : ℤ) < 2 * (m : ℤ) by omega)).le
        linarith
      · rw [List.mem_range] at hm
        have hm_lt : (m : ℤ) < (2 : ℤ) ^ (k - 2) := by exact_mod_cast hm
        have hle : (deltaInt (2 * (2 * (m : ℤ) + 1)) K k : ℝ) * d ≤
            (deltaInt (2 * ((2 : ℤ) ^ (k - 1) - 1)) K k : ℝ) * d := by
          rcases eq_or_lt_of_le (by omega : 2 * (m : ℤ) + 1 ≤ (2 : ℤ) ^ (k - 1) - 1) with heq | hlt
          · rw [heq]
          · exact (hmono hlt).le
        linarith
      · rw [List.mem_range] at hj hm
        have hm_lt : (m : ℤ) < (2 : ℤ) ^ (k - 2) := by exact_mod_cast hm
        rcases lt_trichotomy m j with hlt | rfl | hgt
        · have hlt' : (m : ℤ) < (j : ℤ) := by exact_mod_cast hlt
          have hle : (deltaInt (2 * (2 * (m : ℤ) + 1)) K k : ℝ) * d ≤
              (deltaInt (2 * (2 * (j : ℤ) + 1)) K k : ℝ) * d :=
            (hmono (show 2 * (m : ℤ) + 1 < 2 * (j : ℤ) + 1 by omega)).le
          linarith
        · have hlt := hmono (show 2 * (m : ℤ) < 2 * (m : ℤ) + 1 by omega)
          linarith
        · have hgt' : (j : ℤ) < (m : ℤ) := by exact_mod_cast hgt
          have hle : (deltaInt (2 * (2 * (j : ℤ) + 2)) K k : ℝ) * d ≤
              (deltaInt (2 * (2 * (m : ℤ))) K k : ℝ) * d := by
            rcases eq_or_lt_of_le (by omega : 2 * (j : ℤ) + 2 ≤ 2 * (m : ℤ)) with heq | hlt
            · rw [heq]
            · exact (hmono hlt).le
          linarith
    · intro hnot
      by_cases hleft : r < (deltaInt 0 K k : ℝ) * d
      · exact Or.inl hleft
      · push Not at hleft
        by_cases hright : (deltaInt (2 * ((2 : ℤ) ^ (k - 1) - 1)) K k : ℝ) * d ≤ r
        · exact Or.inr (Or.inl hright)
        · push Not at hright
          right; right
          classical
          let S : Finset ℕ := (Finset.range (2 ^ (k - 1))).filter
            fun x : ℕ ↦ (deltaInt (2 * (x : ℤ)) K k : ℝ) * d ≤ r
          have h0_mem : 0 ∈ S := by
            simp only [S, Finset.mem_filter, Finset.mem_range]
            refine ⟨by positivity, ?_⟩
            simpa using hleft
          have hne : S.Nonempty := ⟨0, h0_mem⟩
          let xmax : ℕ := S.max' hne
          have hxmax_mem : xmax ∈ S := Finset.max'_mem S hne
          simp only [S, Finset.mem_filter, Finset.mem_range] at hxmax_mem
          obtain ⟨hxmax_lt, hxmax_le⟩ := hxmax_mem
          have hxmax_ne : xmax ≠ 2 ^ (k - 1) - 1 := by
            intro heq
            have hxmax_le' := hxmax_le
            rw [heq] at hxmax_le'
            have hcast : (((2 ^ (k - 1) - 1 : ℕ) : ℤ)) = (2 : ℤ) ^ (k - 1) - 1 := by
              rw [Nat.cast_sub Nat.one_le_two_pow]
              push_cast
              rfl
            rw [hcast] at hxmax_le'
            linarith
          have hsucc_lt : r < (deltaInt (2 * ((xmax : ℤ) + 1)) K k : ℝ) * d := by
            by_contra hge
            push Not at hge
            have hsucc_mem : xmax + 1 ∈ S := by
              simp only [S, Finset.mem_filter, Finset.mem_range]
              refine ⟨by omega, ?_⟩
              push_cast
              exact hge
            have hle_max := Finset.le_max' S (xmax + 1) hsucc_mem
            omega
          rcases Nat.even_or_odd xmax with ⟨j, hxmax_eq⟩ | ⟨j, hxmax_eq⟩
          · exfalso
            apply hnot
            have h2k_pos : 1 ≤ 2 ^ (k - 2) := Nat.one_le_two_pow
            have hj_lt_nat : j < 2 ^ (k - 2) := by omega
            refine ⟨j, List.mem_range.mpr hj_lt_nat, ?_, ?_⟩
            · have hcast : (((j + j : ℕ) : ℤ)) = 2 * (j : ℤ) := by push_cast; ring
              rw [← hcast, ← hxmax_eq]
              exact hxmax_le
            · have hcast : (((j + j : ℕ) : ℤ) + 1) = 2 * (j : ℤ) + 1 := by push_cast; ring
              rw [← hcast, ← hxmax_eq]
              exact hsucc_lt
          · have h2k_pos : 1 ≤ 2 ^ (k - 2) := Nat.one_le_two_pow
            have hj_lt_nat : j < 2 ^ (k - 2) - 1 := by omega
            refine ⟨j, List.mem_range.mpr hj_lt_nat, ?_, ?_⟩
            · have hcast : (((2 * j + 1 : ℕ) : ℤ)) = 2 * (j : ℤ) + 1 := by push_cast; ring
              rw [← hcast, ← hxmax_eq]
              exact hxmax_le
            · have hcast : (((2 * j + 1 : ℕ) : ℤ) + 1) = 2 * (j : ℤ) + 2 := by push_cast; ring
              rw [← hcast, ← hxmax_eq]
              exact hsucc_lt

/-- Pairwise disjointness of the constituent intervals in `pOne k`. -/
theorem inBitOneRegion_pairwise_disjoint {K k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K)
    {d : ℝ} (hd : 0 < d) :
    (pOne k).Pairwise fun p₁ p₂ ↦
      Disjoint
        {r : ℝ | inScaledIco (deltaLowerOne K k p₁) (deltaUpperOne K k p₁) d r}
        {r : ℝ | inScaledIco (deltaLowerOne K k p₂) (deltaUpperOne K k p₂) d r} := by
  by_cases hk : k = 1
  · subst hk
    simp [pOne]
  · have hk2 : 2 ≤ k := by omega
    have h2k : (2 : ℤ) ^ (k - 1) = 2 * (2 : ℤ) ^ (k - 2) := by
      conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
    simp only [pOne, hk, ↓reduceIte, List.pairwise_map]
    refine List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_
    simp only [List.length_range, List.getElem_range] at hi hj hij ⊢
    have hi_lt : (i : ℤ) < (2 : ℤ) ^ (k - 2) := by exact_mod_cast (by omega : i < 2 ^ (k - 2))
    have hj_le : (j : ℤ) ≤ (2 : ℤ) ^ (k - 2) := by exact_mod_cast (by omega : j ≤ 2 ^ (k - 2))
    have hupper : deltaUpperOne K k ((i : ℤ) - 1) =
        ((deltaInt (2 * (2 * (i : ℤ))) K k : ℝ) : EReal) := by
      have h2 : (2 : ℚ) * (((i : ℤ) - 1 : ℤ) : ℚ) + 2 = ((2 * (i : ℤ) : ℤ) : ℚ) := by
        push_cast; ring
      simp only [deltaUpperOne, h2]
      exact deltaEReal_eq_coe_of_bounds hk1 hkK (by omega) (by omega)
    have hlower : deltaLowerOne K k ((j : ℤ) - 1) =
        ((deltaInt (2 * (2 * (j : ℤ) - 1)) K k : ℝ) : EReal) := by
      have h1 : (2 : ℚ) * (((j : ℤ) - 1 : ℤ) : ℚ) + 1 = ((2 * (j : ℤ) - 1 : ℤ) : ℚ) := by
        push_cast; ring
      simp only [deltaLowerOne, h1]
      exact deltaEReal_eq_coe_of_bounds hk1 hkK (by omega) (by omega)
    rw [Set.disjoint_left]
    intro r hr1 hr2
    simp only [Set.mem_ofPred_eq, inScaledIco_def, hupper, hlower] at hr1 hr2
    have hlt_r : r < (deltaInt (2 * (2 * (i : ℤ))) K k : ℝ) * d :=
      (div_lt_iff₀ hd).mp (EReal.coe_lt_coe_iff.mp hr1.2)
    have hle_r : (deltaInt (2 * (2 * (j : ℤ) - 1)) K k : ℝ) * d ≤ r :=
      (le_div_iff₀ hd).mp (EReal.coe_le_coe_iff.mp hr2.1)
    have hmono : (deltaInt (2 * (2 * (i : ℤ))) K k : ℝ) * d <
        (deltaInt (2 * (2 * (j : ℤ) - 1)) K k : ℝ) * d := by
      have hlt_int : 2 * (i : ℤ) < 2 * (j : ℤ) - 1 := by omega
      exact mul_lt_mul_of_pos_right (by exact_mod_cast deltaInt_strictMono hk1 hkK hlt_int) hd
    linarith

/-- Pairwise disjointness of the constituent intervals in `pZero k`. -/
theorem inBitZeroRegion_pairwise_disjoint {K k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K)
    {d : ℝ} (hd : 0 < d) :
    (pZero k).Pairwise fun p₁ p₂ ↦
      Disjoint
        {r : ℝ | inScaledIco (deltaLowerZero K k p₁) (deltaUpperZero K k p₁) d r}
        {r : ℝ | inScaledIco (deltaLowerZero K k p₂) (deltaUpperZero K k p₂) d r} := by
  by_cases hk : k = 1
  · subst hk
    simp [pZero]
  · have hk2 : 2 ≤ k := by omega
    have h2k : (2 : ℤ) ^ (k - 1) = 2 * (2 : ℤ) ^ (k - 2) := by
      conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
    simp only [pZero, hk, ↓reduceIte, List.pairwise_map]
    refine List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_
    simp only [List.length_range, List.getElem_range] at hi hj hij ⊢
    have hi_lt : (i : ℤ) < (2 : ℤ) ^ (k - 2) := by exact_mod_cast hi
    have hj_lt : (j : ℤ) < (2 : ℤ) ^ (k - 2) := by exact_mod_cast hj
    have hupper : deltaUpperZero K k ((i : ℤ) - 1) =
        ((deltaInt (2 * (2 * (i : ℤ) + 1)) K k : ℝ) : EReal) := by
      have h2 : (2 : ℚ) * (((i : ℤ) - 1 : ℤ) : ℚ) + 3 = ((2 * (i : ℤ) + 1 : ℤ) : ℚ) := by
        push_cast; ring
      simp only [deltaUpperZero, h2]
      exact deltaEReal_eq_coe_of_bounds hk1 hkK (by omega) (by omega)
    have hlower : deltaLowerZero K k ((j : ℤ) - 1) =
        ((deltaInt (2 * (2 * (j : ℤ))) K k : ℝ) : EReal) := by
      have h1 : (2 : ℚ) * (((j : ℤ) - 1 : ℤ) : ℚ) + 2 = ((2 * (j : ℤ) : ℤ) : ℚ) := by
        push_cast; ring
      simp only [deltaLowerZero, h1]
      exact deltaEReal_eq_coe_of_bounds hk1 hkK (by omega) (by omega)
    rw [Set.disjoint_left]
    intro r hr1 hr2
    simp only [Set.mem_ofPred_eq, inScaledIco_def, hupper, hlower] at hr1 hr2
    have hlt_r : r < (deltaInt (2 * (2 * (i : ℤ) + 1)) K k : ℝ) * d :=
      (div_lt_iff₀ hd).mp (EReal.coe_lt_coe_iff.mp hr1.2)
    have hle_r : (deltaInt (2 * (2 * (j : ℤ))) K k : ℝ) * d ≤ r :=
      (le_div_iff₀ hd).mp (EReal.coe_le_coe_iff.mp hr2.1)
    have hmono : (deltaInt (2 * (2 * (i : ℤ) + 1)) K k : ℝ) * d <
        (deltaInt (2 * (2 * (j : ℤ))) K k : ℝ) * d := by
      have hlt_int : 2 * (i : ℤ) + 1 < 2 * (j : ℤ) := by omega
      exact mul_lt_mul_of_pos_right (by exact_mod_cast deltaInt_strictMono hk1 hkK hlt_int) hd
    linarith

private lemma eq_of_pairwise_lt {l₁ l₂ : List ℤ}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs => nomatch (hmem b).mpr List.mem_cons_self
  | cons a as ih =>
    cases l₂ with
    | nil => nomatch (hmem a).mp List.mem_cons_self
    | cons b bs =>
      rw [List.pairwise_cons] at h₁ h₂
      have hab : a = b := by
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · rcases List.mem_cons.mp ((hmem a).mp List.mem_cons_self) with rfl | ha_bs
          · exact (lt_irrefl a hlt).elim
          · exact ((lt_asymm hlt) (h₂.1 a ha_bs)).elim
        · rfl
        · rcases List.mem_cons.mp ((hmem b).mpr List.mem_cons_self) with rfl | hb_as
          · exact (lt_irrefl b hgt).elim
          · exact ((lt_asymm hgt) (h₁.1 b hb_as)).elim
      subst hab
      congr 1
      refine ih h₁.2 h₂.2 fun x ↦ ?_
      constructor
      · intro hx
        rcases List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx)) with rfl | h
        · exact ((lt_irrefl x) (h₁.1 x hx)).elim
        · exact h
      · intro hx
        rcases List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx)) with rfl | h
        · exact ((lt_irrefl x) (h₂.1 x hx)).elim
        · exact h

private lemma pairwise_lt_range (n : ℕ) : (List.range n).Pairwise (· < ·) :=
  List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by
    simp only [List.length_range, List.getElem_range] at hi hj hij ⊢
    exact hij

private lemma pairwise_lt_finRange (n : ℕ) : (List.finRange n).Pairwise (· < ·) :=
  List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by
    simp only [List.length_finRange, List.getElem_finRange] at hi hj hij ⊢
    exact hij

private lemma pairwise_lt_filter_pamLevel (K : ℕ) (P : Fin (2 ^ K) → Bool) :
    (((List.finRange (2 ^ K)).filter P).map (pamLevel K)).Pairwise (· < ·) := by
  refine List.Pairwise.map (pamLevel K) (fun {i j} hij ↦ ?_)
    ((pairwise_lt_finRange (2 ^ K)).filter P)
  simp only [pamLevel_def]
  have hv : (i.val : ℤ) < (j.val : ℤ) := by exact_mod_cast hij
  omega

private lemma deltaInt_mul_two_eq {K k : ℕ} (_hkK : k ≤ K) (z : ℤ) :
    deltaInt (2 * z) K k = -(2 : ℤ) ^ K + (2 * z + 1) * 2 * (2 : ℤ) ^ (K - k) := by
  have h2pow : (2 : ℤ) ^ (K - k + 1) = 2 * (2 : ℤ) ^ (K - k) := by
    rw [pow_succ']
  simp only [deltaInt, h2pow]
  ring

private lemma jRangeOne_neg_three_fourths (K k : ℕ) :
    jRangeOne (-3 / 4) K k = List.range (2 ^ (K - k)) := by
  have h2y : (2 : ℚ) * (-3 / 4) + 1 = -1 / 2 := by norm_num
  have hdiv : 2 ^ (K - k + 1) / 2 = 2 ^ (K - k) := by
    rw [pow_succ', Nat.mul_div_cancel_left _ (by norm_num)]
  simp only [jRangeOne, jRange, regionLength, h2y, true_or, ↓reduceIte, hdiv]

private lemma jRangeOne_nat_eq {K k m : ℕ} (hk2 : 2 ≤ k) (hm : m < 2 ^ (k - 2)) :
    jRangeOne (m : ℚ) K k =
      if m = 2 ^ (k - 2) - 1 then List.range (2 ^ (K - k)) else List.range (2 ^ (K - k + 1)) := by
  have h2k : (2 : ℚ) ^ (k - 1) = 2 * (2 : ℚ) ^ (k - 2) := by
    conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
  have hne1 : (2 : ℚ) * (m : ℚ) + 1 ≠ -1 / 2 := by
    have hm0 : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
    linarith
  have hdiv1 : 2 ^ (K - k + 1) / 2 = 2 ^ (K - k) := by
    rw [pow_succ', Nat.mul_div_cancel_left _ (by norm_num)]
  have hdiv2 : 2 ^ (K - k + 2) / 2 = 2 ^ (K - k + 1) := by
    rw [pow_succ', Nat.mul_div_cancel_left _ (by norm_num)]
  have hiff : ((2 : ℚ) * (m : ℚ) + 1 = (2 : ℚ) ^ (k - 1) - 1) ↔ m = 2 ^ (k - 2) - 1 := by
    have hpow_pos : 1 ≤ 2 ^ (k - 2) := Nat.one_le_two_pow
    have hsub : (((2 ^ (k - 2) - 1 : ℕ) : ℚ)) = (2 : ℚ) ^ (k - 2) - 1 := by
      rw [Nat.cast_sub hpow_pos]
      push_cast
      rfl
    rw [h2k]
    constructor
    · intro h
      have hmq : (m : ℚ) = (2 : ℚ) ^ (k - 2) - 1 := by linarith
      exact_mod_cast (hmq.trans hsub.symm)
    · rintro rfl
      rw [hsub]
      ring
  simp only [jRangeOne, jRange, regionLength, hne1, false_or, hiff]
  split_ifs <;> simp [hdiv1, hdiv2]

private lemma jRangeZero_neg_one_one (K : ℕ) :
    jRangeZero (-1) K 1 = List.range (2 ^ (K - 1 + 1) / 2) := by
  have h2y : (2 : ℚ) * (-1) + 2 = (2 : ℚ) ^ (1 - 1) - 1 := by norm_num
  simp only [jRangeZero, jRange, regionLength, h2y, or_true, ↓reduceIte]

private lemma jRangeZero_of_two_le {K k : ℕ} (hk2 : 2 ≤ k) {z : ℤ} (hz0 : -1 ≤ z) :
    jRangeZero (z : ℚ) K k = List.range (2 ^ (K - k + 1)) := by
  have hne1 : (2 : ℚ) * (z : ℚ) + 2 ≠ -1 / 2 := by
    have : (-1 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hz0
    linarith
  have h2k : (2 : ℤ) ^ (k - 1) = 2 * (2 : ℤ) ^ (k - 2) := by
    conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']
  have hne2 : (2 : ℚ) * (z : ℚ) + 2 ≠ (2 : ℚ) ^ (k - 1) - 1 := by
    intro heq
    have heq_int : 2 * z + 2 = (2 : ℤ) ^ (k - 1) - 1 := by exact_mod_cast heq
    have : (1 : ℤ) ≤ (2 : ℤ) ^ (k - 1) := one_le_pow₀ (by norm_num)
    omega
  have hdiv2 : 2 ^ (K - k + 2) / 2 = 2 ^ (K - k + 1) := by
    rw [pow_succ', Nat.mul_div_cancel_left _ (by norm_num)]
  simp only [jRangeZero, jRange, regionLength, hne1, hne2, or_self, ↓reduceIte, hdiv2]

/-- **Exact Bit-`1` Level Enumeration**: Flattening the block-indexed amplitudes
`bitOnePos K k p j` over `p ∈ pBarOne k` and `j ∈ jRangeOne p K k` yields the exact list of
`pamLevel K i` values for codewords whose `k`-th bit is `1` (Eqs. (14)–(16)). -/
theorem bitOnePos_eq_filter_pamLevel {K k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    ((pBarOne k).flatMap fun p ↦ (jRangeOne p K k).map fun j ↦ bitOnePos K k p j) =
      ((List.finRange (2 ^ K)).filter fun i ↦ bitSequence K k hk1 hkK i).map (pamLevel K) := by
  by_cases hk : k = 1
  · subst hk
    have h2K : 2 ^ K = 2 ^ (K - 1) + 2 ^ (K - 1) := by
      conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ', two_mul]
    simp only [pBarOne, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      jRangeOne_neg_three_fourths, bitOnePos]
    refine eq_of_pairwise_lt ?_ (pairwise_lt_filter_pamLevel K _) fun x ↦ ?_
    · refine List.Pairwise.map _ (fun {a b} hab ↦ ?_) (pairwise_lt_range _)
      have hab' : (a : ℤ) < (b : ℤ) := by exact_mod_cast hab
      omega
    · simp only [List.mem_map, List.mem_range, List.mem_filter, List.mem_finRange, true_and,
        bitSequence_one K hkK, decide_eq_true_eq, pamLevel_def]
      constructor
      · rintro ⟨j, hj, rfl⟩
        refine ⟨⟨j, by omega⟩, hj, ?_⟩
        ring
      · rintro ⟨i, hi, rfl⟩
        refine ⟨i.val, hi, ?_⟩
        ring
  · have hk2 : 2 ≤ k := by omega
    have h2K : 2 ^ K = 2 ^ k * 2 ^ (K - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkK]
    have h2k : 2 ^ k = 4 * 2 ^ (k - 2) := by
      conv_lhs => rw [show k = (k - 2) + 2 by omega, pow_add]
      ring
    have hmem_iff : ∀ x : ℤ,
        x ∈ ((pBarOne k).flatMap fun p ↦ (jRangeOne p K k).map fun j ↦ bitOnePos K k p j) ↔
          x ∈ (((List.finRange (2 ^ K)).filter fun i ↦ bitSequence K k hk1 hkK i).map
            (pamLevel K)) := by
      intro x
      simp only [pBarOne, hk, ↓reduceIte, List.singleton_append, List.flatMap_cons,
        List.flatMap_map, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map,
        List.mem_filter, List.mem_finRange, true_and, bitSequence_apply_of_two_le hk2 hkK,
        decide_eq_true_eq]
      constructor
      · rintro (⟨j, hj, rfl⟩ | ⟨m, hm, j, hj, rfl⟩)
        · rw [jRangeOne_neg_three_fourths, List.mem_range] at hj
          have hidx_lt : j < 2 ^ K := by
            have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
            nlinarith
          refine ⟨⟨j, hidx_lt⟩, ?_, ?_⟩
          · rw [Nat.div_eq_of_lt hj]
          · simp [bitOnePos, pamLevel_def]; ring
        · rw [jRangeOne_nat_eq hk2 hm] at hj
          have hm_ne : (m : ℚ) ≠ -3 / 4 := by
            have hm0 : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
            linarith
          have hidx_lt : (4 * m + 3) * 2 ^ (K - k) + j < 2 ^ K := by
            have hB_pos : 1 ≤ 2 ^ (K - k) := Nat.one_le_two_pow
            have hpow_eq : 2 ^ (K - k + 1) = 2 * 2 ^ (K - k) := by rw [pow_succ']
            split_ifs at hj with hm_top
            · rw [List.mem_range] at hj
              nlinarith
            · rw [List.mem_range] at hj
              have hm2 : (m + 2) * 2 ^ (K - k) ≤ 2 ^ (k - 2) * 2 ^ (K - k) :=
                Nat.mul_le_mul_right _ (by omega)
              nlinarith
          have heq_pos : bitOnePos K k (m : ℚ) j =
              pamLevel K ⟨(4 * m + 3) * 2 ^ (K - k) + j, hidx_lt⟩ := by
            simp only [bitOnePos, hm_ne, ↓reduceIte, Rat.num_natCast,
              deltaInt_mul_two_eq hkK, pamLevel_def]
            push_cast
            ring
          refine ⟨⟨(4 * m + 3) * 2 ^ (K - k) + j, hidx_lt⟩, ?_, heq_pos.symm⟩
          set B := 2 ^ (K - k)
          have hB : 0 < B := Nat.two_pow_pos _
          split_ifs at hj with hm_top <;> rw [List.mem_range] at hj
          · have hdiv : ((4 * m + 3) * B + j) / B = 4 * m + 3 := by
              rw [mul_comm _ B, Nat.mul_add_div hB, Nat.div_eq_of_lt hj, add_zero]
            rw [hdiv]
            omega
          · by_cases hjB : j < B
            · have hdiv : ((4 * m + 3) * B + j) / B = 4 * m + 3 := by
                rw [mul_comm _ B, Nat.mul_add_div hB, Nat.div_eq_of_lt hjB, add_zero]
              rw [hdiv]
              omega
            · have hjB' : j - B < B := by
                have hpow_eq : 2 ^ (K - k + 1) = 2 * B := by rw [pow_succ']
                omega
              have hsplit : (4 * m + 3) * B + j = (4 * m + 4) * B + (j - B) := by
                have : (4 * m + 4) * B = (4 * m + 3) * B + B := by ring
                omega
              have hdiv : ((4 * m + 3) * B + j) / B = 4 * m + 4 := by
                rw [hsplit, mul_comm _ B, Nat.mul_add_div hB, Nat.div_eq_of_lt hjB', add_zero]
              rw [hdiv]
              omega
      · rintro ⟨i, hbit, rfl⟩
        set B := 2 ^ (K - k)
        have hB : 0 < B := Nat.two_pow_pos _
        set q := i.val / B
        set r := i.val % B
        have hi_eq : i.val = q * B + r := by rw [mul_comm]; exact (Nat.div_add_mod i.val B).symm
        have hr_lt : r < B := Nat.mod_lt i.val hB
        have hq_lt : q < 2 ^ k := by
          have hi_lt := i.isLt
          rw [hi_eq, h2K] at hi_lt
          nlinarith
        have hmod4 : q % 4 = 0 ∨ q % 4 = 3 := by omega
        rcases hmod4 with hq0 | hq3
        · by_cases hq_zero : q = 0
          · left
            rw [jRangeOne_neg_three_fourths]
            refine ⟨r, List.mem_range.mpr hr_lt, ?_⟩
            have hi_r : i.val = r := by rw [hi_eq, hq_zero]; ring
            simp [bitOnePos, pamLevel_def, hi_r]
            ring
          · right
            have hq_ge4 : 4 ≤ q := by
              rcases q with _ | _ | _ | _ | q'
              · exact (hq_zero rfl).elim
              · simp at hq0
              · simp at hq0
              · simp at hq0
              · omega
            have hq_div : q / 4 < 2 ^ (k - 2) :=
              Nat.div_lt_of_lt_mul (by omega : q < 4 * 2 ^ (k - 2))
            set m := q / 4 - 1
            have hm_lt : m < 2 ^ (k - 2) - 1 := by omega
            have hm_lt' : m < 2 ^ (k - 2) := by omega
            refine ⟨m, hm_lt', B + r, ?_, ?_⟩
            · have hm_ne_top : m ≠ 2 ^ (k - 2) - 1 := by omega
              rw [jRangeOne_nat_eq hk2 hm_lt', ite_eq_right_iff.mpr (fun h ↦ (hm_ne_top h).elim),
                List.mem_range]
              have hpow_eq : 2 ^ (K - k + 1) = 2 * B := by rw [pow_succ']
              omega
            · have hm_ne : (m : ℚ) ≠ -3 / 4 := by
                have hm0 : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
                linarith
              have hi_m : i.val = (4 * m + 4) * B + r := by
                have hq_eq : q = 4 * m + 4 := by omega
                rw [hi_eq, hq_eq]
              simp only [bitOnePos, hm_ne, ↓reduceIte, Rat.num_natCast,
                deltaInt_mul_two_eq hkK, pamLevel_def, hi_m]
              dsimp only [B]
              push_cast
              ring
        · right
          set m := q / 4
          have hm_lt : m < 2 ^ (k - 2) := Nat.div_lt_of_lt_mul (by omega : q < 4 * 2 ^ (k - 2))
          refine ⟨m, hm_lt, r, ?_, ?_⟩
          · rw [jRangeOne_nat_eq hk2 hm_lt]
            split_ifs <;> rw [List.mem_range]
            · exact hr_lt
            · have hpow_eq : 2 ^ (K - k + 1) = 2 * B := by rw [pow_succ']
              omega
          · have hm_ne : (m : ℚ) ≠ -3 / 4 := by
              have hm0 : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
              linarith
            have hi_m : i.val = (4 * m + 3) * B + r := by
              have hq_eq : q = 4 * m + 3 := by omega
              rw [hi_eq, hq_eq]
            simp only [bitOnePos, hm_ne, ↓reduceIte, Rat.num_natCast,
              deltaInt_mul_two_eq hkK, pamLevel_def, hi_m]
            dsimp only [B]
            push_cast
            ring
    refine eq_of_pairwise_lt ?_ (pairwise_lt_filter_pamLevel K _) hmem_iff
    simp only [pBarOne, hk, ↓reduceIte, List.singleton_append, List.flatMap_cons,
      List.flatMap_map, List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [jRangeOne_neg_three_fourths]
      refine List.Pairwise.map _ (fun {a b} hab ↦ ?_) (pairwise_lt_range _)
      have hab' : (a : ℤ) < (b : ℤ) := by exact_mod_cast hab
      simp only [bitOnePos, ↓reduceIte]
      omega
    · refine List.pairwise_flatMap.mpr ⟨fun m hm ↦ ?_, ?_⟩
      · rw [List.mem_range] at hm
        have hm_ne : (m : ℚ) ≠ -3 / 4 := by
          have hm0 : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
          linarith
        refine List.Pairwise.map _ (fun {a b} hab ↦ ?_) (pairwise_lt_range _)
        have hab' : (a : ℤ) < (b : ℤ) := by exact_mod_cast hab
        simp only [bitOnePos, hm_ne, ↓reduceIte]
        omega
      · refine List.pairwise_iff_getElem.mpr fun m₁ m₂ hm₁ hm₂ hm₁₂ x hx y hy ↦ ?_
        simp only [List.length_range, List.getElem_range] at hm₁ hm₂ hm₁₂ hx hy ⊢
        rw [List.mem_map, jRangeOne_nat_eq hk2 hm₁] at hx
        rw [List.mem_map, jRangeOne_nat_eq hk2 hm₂] at hy
        obtain ⟨j₁, hj₁, rfl⟩ := hx
        obtain ⟨j₂, hj₂, rfl⟩ := hy
        have hne1 : (m₁ : ℚ) ≠ -3 / 4 := by
          have hm0 : (0 : ℚ) ≤ (m₁ : ℚ) := Nat.cast_nonneg m₁
          linarith
        have hne2 : (m₂ : ℚ) ≠ -3 / 4 := by
          have hm0 : (0 : ℚ) ≤ (m₂ : ℚ) := Nat.cast_nonneg m₂
          linarith
        have hj₁_lt : (j₁ : ℤ) < 2 * (2 : ℤ) ^ (K - k) := by
          have hpow_eq : 2 ^ (K - k + 1) = 2 * 2 ^ (K - k) := by rw [pow_succ']
          split_ifs at hj₁ with htop
          · rw [List.mem_range] at hj₁
            exact_mod_cast (by omega : j₁ < 2 * 2 ^ (K - k))
          · rw [List.mem_range] at hj₁
            exact_mod_cast (by omega : j₁ < 2 * 2 ^ (K - k))
        simp only [bitOnePos, hne1, hne2, ↓reduceIte, Rat.num_natCast, deltaInt_mul_two_eq hkK]
        have hm_lt : (m₁ : ℤ) < (m₂ : ℤ) := by exact_mod_cast hm₁₂
        have hB_pos : (0 : ℤ) < (2 : ℤ) ^ (K - k) := by positivity
        nlinarith
    · intro x hx y hy
      rw [jRangeOne_neg_three_fourths, List.mem_map] at hx
      rw [List.mem_flatMap] at hy
      obtain ⟨j₁, hj₁, rfl⟩ := hx
      obtain ⟨m, hm, hy'⟩ := hy
      rw [List.mem_range] at hm
      rw [List.mem_map] at hy'
      obtain ⟨j₂, _, rfl⟩ := hy'
      have hne : (m : ℚ) ≠ -3 / 4 := by
        have hm0 : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
        linarith
      have hj₁_lt : (j₁ : ℤ) < (2 : ℤ) ^ (K - k) := by exact_mod_cast List.mem_range.mp hj₁
      simp only [bitOnePos, hne, ↓reduceIte, Rat.num_natCast, deltaInt_mul_two_eq hkK]
      have hB_pos : (0 : ℤ) < (2 : ℤ) ^ (K - k) := by positivity
      nlinarith

/-- **Exact Bit-`0` Level Enumeration**: Flattening the block-indexed amplitudes
`bitZeroPos K k p j` over `p ∈ pBarZero k` and `j ∈ jRangeZero p K k` yields the exact list of
`pamLevel K i` values for codewords whose `k`-th bit is `0` (Eq. (17)). -/
theorem bitZeroPos_eq_filter_pamLevel {K k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    ((pBarZero k).flatMap fun p ↦ (jRangeZero p K k).map fun j ↦ bitZeroPos K k p j) =
      ((List.finRange (2 ^ K)).filter fun i ↦ !bitSequence K k hk1 hkK i).map (pamLevel K) := by
  by_cases hk : k = 1
  · subst hk
    have h2K : 2 ^ K = 2 ^ (K - 1) + 2 ^ (K - 1) := by
      conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ', two_mul]
    have h2K_int : (2 : ℤ) ^ K = (2 : ℤ) ^ (K - 1) + (2 : ℤ) ^ (K - 1) := by exact_mod_cast h2K
    have hK_eq : K - 1 + 1 = K := by omega
    have hdiv : 2 ^ (K - 1 + 1) / 2 = 2 ^ (K - 1) := by
      rw [pow_succ', Nat.mul_div_cancel_left _ (by norm_num)]
    simp only [pBarZero, pZero, ↓reduceIte, List.map_cons, List.map_nil, Int.cast_neg,
      Int.cast_one, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      jRangeZero_neg_one_one, hdiv]
    refine eq_of_pairwise_lt ?_ (pairwise_lt_filter_pamLevel K _) fun x ↦ ?_
    · refine List.Pairwise.map _ (fun {a b} hab ↦ ?_) (pairwise_lt_range _)
      have hab' : (a : ℤ) < (b : ℤ) := by exact_mod_cast hab
      simp only [bitZeroPos]
      omega
    · simp only [List.mem_map, List.mem_range, List.mem_filter, List.mem_finRange, true_and,
        bitSequence_one K hkK, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, pamLevel_def]
      have h0 : deltaInt (2 * (2 * (-1 : ℚ).num + 2)) K 1 = 0 := by
        have hnum : (-1 : ℚ).num = -1 := by norm_num
        rw [hnum]
        simp [deltaInt, hK_eq]
      constructor
      · rintro ⟨j, hj, rfl⟩
        refine ⟨⟨2 ^ (K - 1) + j, by omega⟩, ?_, ?_⟩
        · simp
        · simp only [bitZeroPos, h0, zero_add]
          push_cast
          rw [h2K_int]
          ring
      · rintro ⟨i, hi, rfl⟩
        refine ⟨i.val - 2 ^ (K - 1), by omega, ?_⟩
        simp only [bitZeroPos, h0, zero_add]
        have hi_sub : ((i.val - 2 ^ (K - 1) : ℕ) : ℤ) = (i.val : ℤ) - (2 : ℤ) ^ (K - 1) := by
          rw [Nat.cast_sub hi]
          push_cast
          rfl
        rw [hi_sub, h2K_int]
        ring
  · have hk2 : 2 ≤ k := by omega
    have h2K : 2 ^ K = 2 ^ k * 2 ^ (K - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkK]
    have h2k : 2 ^ k = 4 * 2 ^ (k - 2) := by
      conv_lhs => rw [show k = (k - 2) + 2 by omega, pow_add]
      ring
    have hmem_iff : ∀ x : ℤ,
        x ∈ ((pBarZero k).flatMap fun p ↦ (jRangeZero p K k).map fun j ↦ bitZeroPos K k p j) ↔
          x ∈ (((List.finRange (2 ^ K)).filter fun i ↦ !bitSequence K k hk1 hkK i).map
            (pamLevel K)) := by
      intro x
      simp only [pBarZero, pZero, hk, ↓reduceIte, List.map_map, List.flatMap_map, List.mem_flatMap,
        List.mem_range, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        bitSequence_apply_of_two_le hk2 hkK, Bool.not_eq_true', decide_eq_false_iff_not,
        Function.comp_apply]
      constructor
      · rintro ⟨m, hm, j, hj, rfl⟩
        rw [jRangeZero_of_two_le hk2 (by omega), List.mem_range] at hj
        set B := 2 ^ (K - k)
        have hB : 0 < B := Nat.two_pow_pos _
        have hpow_eq : 2 ^ (K - k + 1) = 2 * B := by rw [pow_succ']
        have hidx_lt : (4 * m + 1) * B + j < 2 ^ K := by nlinarith
        have hpos_eq : bitZeroPos K k (((m : ℤ) - 1 : ℤ) : ℚ) j =
            pamLevel K ⟨(4 * m + 1) * B + j, hidx_lt⟩ := by
          simp only [bitZeroPos, Rat.num_intCast]
          have h2z : 2 * (2 * ((m : ℤ) - 1) + 2) = 2 * (2 * (m : ℤ)) := by ring
          rw [h2z, deltaInt_mul_two_eq hkK, pamLevel_def]
          dsimp only [B]
          push_cast
          ring
        refine ⟨⟨(4 * m + 1) * B + j, hidx_lt⟩, ?_, hpos_eq.symm⟩
        by_cases hjB : j < B
        · have hdiv : ((4 * m + 1) * B + j) / B = 4 * m + 1 := by
            rw [mul_comm _ B, Nat.mul_add_div hB, Nat.div_eq_of_lt hjB, add_zero]
          rw [hdiv]
          omega
        · have hjB' : j - B < B := by omega
          have hsplit : (4 * m + 1) * B + j = (4 * m + 2) * B + (j - B) := by
            have : (4 * m + 2) * B = (4 * m + 1) * B + B := by ring
            omega
          have hdiv : ((4 * m + 1) * B + j) / B = 4 * m + 2 := by
            rw [hsplit, mul_comm _ B, Nat.mul_add_div hB, Nat.div_eq_of_lt hjB', add_zero]
          rw [hdiv]
          omega
      · rintro ⟨i, hbit, rfl⟩
        set B := 2 ^ (K - k)
        have hB : 0 < B := Nat.two_pow_pos _
        set q := i.val / B
        set r := i.val % B
        have hi_eq : i.val = q * B + r := by rw [mul_comm]; exact (Nat.div_add_mod i.val B).symm
        have hr_lt : r < B := Nat.mod_lt i.val hB
        have hq_lt : q < 2 ^ k := by
          have hi_lt := i.isLt
          rw [hi_eq, h2K] at hi_lt
          nlinarith
        have hmod4 : q % 4 = 1 ∨ q % 4 = 2 := by omega
        set m := q / 4
        have hm0 : -1 ≤ (m : ℤ) - 1 := by
          have : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg m
          linarith
        have hm_lt : m < 2 ^ (k - 2) := Nat.div_lt_of_lt_mul (by omega : q < 4 * 2 ^ (k - 2))
        rcases hmod4 with hq1 | hq2
        · refine ⟨m, hm_lt, r, ?_, ?_⟩
          · rw [jRangeZero_of_two_le hk2 hm0, List.mem_range]
            have hpow_eq : 2 ^ (K - k + 1) = 2 * B := by rw [pow_succ']
            omega
          · have hi_m : i.val = (4 * m + 1) * B + r := by
              have hq_eq : q = 4 * m + 1 := by omega
              rw [hi_eq, hq_eq]
            simp only [bitZeroPos, Rat.num_intCast]
            have h2z : 2 * (2 * ((m : ℤ) - 1) + 2) = 2 * (2 * (m : ℤ)) := by ring
            rw [h2z, deltaInt_mul_two_eq hkK, pamLevel_def, hi_m]
            dsimp only [B]
            push_cast
            ring
        · refine ⟨m, hm_lt, B + r, ?_, ?_⟩
          · rw [jRangeZero_of_two_le hk2 hm0, List.mem_range]
            have hpow_eq : 2 ^ (K - k + 1) = 2 * B := by rw [pow_succ']
            omega
          · have hi_m : i.val = (4 * m + 2) * B + r := by
              have hq_eq : q = 4 * m + 2 := by omega
              rw [hi_eq, hq_eq]
            simp only [bitZeroPos, Rat.num_intCast]
            have h2z : 2 * (2 * ((m : ℤ) - 1) + 2) = 2 * (2 * (m : ℤ)) := by ring
            rw [h2z, deltaInt_mul_two_eq hkK, pamLevel_def, hi_m]
            dsimp only [B]
            push_cast
            ring
    refine eq_of_pairwise_lt ?_ (pairwise_lt_filter_pamLevel K _) hmem_iff
    simp only [pBarZero, pZero, hk, ↓reduceIte, List.map_map, List.flatMap_map, Function.comp_apply]
    refine List.pairwise_flatMap.mpr ⟨fun m hm ↦ ?_, ?_⟩
    · refine List.Pairwise.map _ (fun {a b} hab ↦ ?_) (pairwise_lt_range _)
      have hab' : (a : ℤ) < (b : ℤ) := by exact_mod_cast hab
      simp only [bitZeroPos]
      omega
    · refine List.pairwise_iff_getElem.mpr fun m₁ m₂ hm₁ hm₂ hm₁₂ x hx y hy ↦ ?_
      simp only [List.length_range, List.getElem_range] at hm₁ hm₂ hm₁₂ hx hy ⊢
      have hm₁_lt : (m₁ : ℤ) < (2 : ℤ) ^ (k - 2) := by exact_mod_cast hm₁
      have hm₂_lt : (m₂ : ℤ) < (2 : ℤ) ^ (k - 2) := by exact_mod_cast hm₂
      rw [List.mem_map, jRangeZero_of_two_le hk2 (by omega)] at hx
      rw [List.mem_map, jRangeZero_of_two_le hk2 (by omega)] at hy
      obtain ⟨j₁, hj₁, rfl⟩ := hx
      obtain ⟨j₂, hj₂, rfl⟩ := hy
      rw [List.mem_range] at hj₁ hj₂
      have hj₁_lt : (j₁ : ℤ) < 2 * (2 : ℤ) ^ (K - k) := by
        have hpow_eq : 2 ^ (K - k + 1) = 2 * 2 ^ (K - k) := by rw [pow_succ']
        exact_mod_cast (by omega : j₁ < 2 * 2 ^ (K - k))
      simp only [bitZeroPos, Rat.num_intCast]
      have h2z₁ : 2 * (2 * ((m₁ : ℤ) - 1) + 2) = 2 * (2 * (m₁ : ℤ)) := by ring
      have h2z₂ : 2 * (2 * ((m₂ : ℤ) - 1) + 2) = 2 * (2 * (m₂ : ℤ)) := by ring
      rw [h2z₁, h2z₂, deltaInt_mul_two_eq hkK, deltaInt_mul_two_eq hkK]
      have hm_lt : (m₁ : ℤ) < (m₂ : ℤ) := by exact_mod_cast hm₁₂
      have hB_pos : (0 : ℤ) < (2 : ℤ) ^ (K - k) := by positivity
      nlinarith

end Papers.arxiv_2012_03422
