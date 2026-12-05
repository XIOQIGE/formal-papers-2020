module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, "On uniqueness of two
   meromorphic functions sharing three sets with finite weights", arXiv:2005.05780v1,
   https://arxiv.org/abs/2005.05780v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Nevanlinna.FourValue
public import PaperLib.Analysis.Nevanlinna.HyperbolicLogDeriv
public import PaperLib.Analysis.Nevanlinna.MeromorphicSMT
public import PaperLib.Analysis.Nevanlinna.TruncatedCounting
public import PaperLib.Analysis.Nevanlinna.Uniqueness
public import PaperLib.Analysis.Nevanlinna.WeightedDeficiency
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.FieldTheory.Separable

import PaperLib.Analysis.MeromorphicDifference.Valiron
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Meromorphic.RCLike
import TauCeti.Analysis.Meromorphic.Multiset

/-!
# Definitions, Target Sets, and Auxiliary Functions for Three-Set Weighted Uniqueness

This module sets up the algebraic and Nevanlinna-theoretic definitions for Ahamed's three-set
uniqueness theorem on `ℂ`:

1. **Parameters and polynomials**: `deltaParam` (`b * (1 - n) / (n * a)`), `polyP`
   (`a * X ^ n + b * X ^ (n - 1) + c`), and the quadratic quotient `polyQDelta` of
   `polyP - C (P.eval deltaParam)` by `(X - C deltaParam) ^ 2`, together with separability,
   degree, root-distinctness, and nonvanishing properties.
2. **Shared sets**: the three sets `S1`, `S2`, `S3` in `WithTop ℂ` and the finset bridge
   `S2Finset` for `S2`.
3. **Auxiliary meromorphic functions**: `auxF`, `auxH`, and `auxPsi`, along with Valiron
   characteristic asymptotics, small-error equivalence, pole and `1`-point multiplicity formulas,
   truncated counting sum identities, weighted set-to-value sharing equivalences, and the linear
   counting inequality `half_filtered_le_one_add_reduced_ge_two_add_two_mul_ge_succ_le`.

## Main declarations

* `Papers.arxiv_2005_05780.deltaParam`, `Papers.arxiv_2005_05780.polyP`,
  `Papers.arxiv_2005_05780.polyQDelta`
* `Papers.arxiv_2005_05780.S1`, `Papers.arxiv_2005_05780.S2`,
  `Papers.arxiv_2005_05780.S3`, `Papers.arxiv_2005_05780.S2Finset`
* `Papers.arxiv_2005_05780.auxF`, `Papers.arxiv_2005_05780.auxH`,
  `Papers.arxiv_2005_05780.auxPsi`
* `Papers.arxiv_2005_05780.isBigO_characteristic_auxF_sub`,
  `Papers.arxiv_2005_05780.isSmallError_auxF_iff`,
  `Papers.arxiv_2005_05780.valueMultiplicity_auxF_top_eq`,
  `Papers.arxiv_2005_05780.valueMultiplicity_auxF_one_eq`,
  `Papers.arxiv_2005_05780.sum_truncatedLogCounting_S2Finset_eq`,
  `Papers.arxiv_2005_05780.shareSetWithWeight_S2_iff_shareValueWithWeight_auxF`,
  `Papers.arxiv_2005_05780.shareSetWithWeight_S1_zero_iff`,
  `Papers.arxiv_2005_05780.shareSetWithWeight_S3_iff`,
  `Papers.arxiv_2005_05780.half_filtered_le_one_add_reduced_ge_two_add_two_mul_ge_succ_le`

## Source correspondence

* `main.tex` (`arXiv:2005.05780v1`):
  - Section 1: `deltaParam`, `polyP`, `S1`, `S2`, `S3`.
  - Section 2, `(2.1)`, `(2.2)`, `(2.3)`:
    `auxF`, `auxH`, `auxPsi`.
  - Section 3, `(3.4)`–`(3.5)` (–):
    `half_filtered_le_one_add_reduced_ge_two_add_two_mul_ge_succ_le`.

## Formalization Notes

None in the definitions formalized in this module.
-/

@[expose] public section

open Asymptotics Filter MeromorphicOn Polynomial Set Topology ValueDistribution

namespace Papers.arxiv_2005_05780

/-! ### Section 1: Parameters, Polynomial `P`, and Quadratic Quotient `Q` -/

section Polynomials

/-- Critical point parameter `b * (1 - n) / (n * a)` of `polyP a b c n`. -/
noncomputable def deltaParam (a b : ℂ) (n : ℕ) : ℂ :=
  b * (1 - (n : ℂ)) / ((n : ℂ) * a)

/-- Definitional formula for `deltaParam`. -/
theorem deltaParam_def (a b : ℂ) (n : ℕ) :
    deltaParam a b n = b * (1 - (n : ℂ)) / ((n : ℂ) * a) := rfl

/-- For `a ≠ 0`, `b ≠ 0`, and `3 ≤ n`, `deltaParam a b n ≠ 0`. -/
theorem deltaParam_ne_zero {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) {n : ℕ} (hn : 3 ≤ n) :
    deltaParam a b n ≠ 0 := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1n : (1 : ℂ) - (n : ℂ) ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hnat : 1 = n := by exact_mod_cast h
    omega
  rw [deltaParam_def]
  exact div_ne_zero (mul_ne_zero hb h1n) (mul_ne_zero hn0 ha)

/-- For `a ≠ 0`, `b ≠ 0`, and `3 ≤ n`, `deltaParam a b n ≠ -(b / a)`. -/
theorem deltaParam_ne_neg_div {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) {n : ℕ} (hn : 3 ≤ n) :
    deltaParam a b n ≠ -(b / a) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  intro heq
  rw [deltaParam_def] at heq
  have h1 := congrArg (· * ((n : ℂ) * a)) heq
  field_simp [ha, hb, hn0] at h1
  have hzero : (1 : ℂ) = 0 := by linear_combination h1
  exact one_ne_zero hzero

/-- Explicit formula `deltaParam a b 3 = -2 * b / (3 * a)` for degree three. -/
theorem deltaParam_deg_three (a b : ℂ) :
    deltaParam a b 3 = -2 * b / (3 * a) := by
  rw [deltaParam_def]
  push_cast
  ring

/-- The polynomial `a * X ^ n + b * X ^ (n - 1) + c` over `ℂ`. -/
noncomputable def polyP (a b c : ℂ) (n : ℕ) : Polynomial ℂ :=
  Polynomial.C a * Polynomial.X ^ n + Polynomial.C b * Polynomial.X ^ (n - 1) + Polynomial.C c

/-- Definitional formula for `polyP`. -/
theorem polyP_def (a b c : ℂ) (n : ℕ) :
    polyP a b c n =
      Polynomial.C a * Polynomial.X ^ n + Polynomial.C b * Polynomial.X ^ (n - 1) +
        Polynomial.C c := rfl

/-- Evaluation of `polyP a b c n` at `z : ℂ`. -/
theorem polyP_eval (a b c : ℂ) (n : ℕ) (z : ℂ) :
    (polyP a b c n).eval z = a * z ^ n + b * z ^ (n - 1) + c := by
  simp [polyP_def]

/-- Factored evaluation of `polyP a b c n` when `1 ≤ n`. -/
theorem polyP_eval_eq_mul_add (a b c : ℂ) {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    (polyP a b c n).eval z = z ^ (n - 1) * (a * z + b) + c := by
  rw [polyP_eval]
  have hpow : z ^ n = z ^ (n - 1) * z := by
    conv_lhs => rw [show n = n - 1 + 1 from (Nat.sub_add_cancel hn).symm, pow_succ]
  rw [hpow]
  ring

/-- For `a ≠ 0` and `1 ≤ n`, `polyP a b c n ≠ 0`. -/
theorem polyP_ne_zero {a : ℂ} (ha : a ≠ 0) (b c : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    polyP a b c n ≠ 0 := by
  intro h0
  have hcoeff := congrArg (fun p : Polynomial ℂ ↦ p.coeff n) h0
  have hnm1 : n ≠ n - 1 := by omega
  have hn0 : n ≠ 0 := by omega
  have hcoeff' : a = 0 := by
    simpa [polyP_def, Polynomial.coeff_X_pow, Polynomial.coeff_C, hnm1, hn0] using hcoeff
  exact ha hcoeff'

/-- For `a ≠ 0` and `2 ≤ n`, `(polyP a b c n).natDegree = n`. -/
theorem polyP_natDegree {a : ℂ} (ha : a ≠ 0) (b c : ℂ) {n : ℕ} (hn : 2 ≤ n) :
    (polyP a b c n).natDegree = n := by
  have hca : Polynomial.C a * Polynomial.X ^ n ≠ 0 := by
    simp [ha]
  have hlead : (Polynomial.C a * Polynomial.X ^ n).natDegree = n := by
    rw [Polynomial.natDegree_C_mul_X_pow n a ha]
  have htail : (Polynomial.C b * Polynomial.X ^ (n - 1) + Polynomial.C c).natDegree < n := by
    refine (Polynomial.natDegree_add_le _ _).trans_lt ?_
    refine max_lt ((Polynomial.natDegree_C_mul_X_pow_le b (n - 1)).trans_lt (by omega)) ?_
    simpa using (by omega : 0 < n)
  have hlt : (Polynomial.C b * Polynomial.X ^ (n - 1) + Polynomial.C c).degree <
      (Polynomial.C a * Polynomial.X ^ n).degree := by
    rw [Polynomial.degree_eq_natDegree hca, Polynomial.natDegree_C_mul_X_pow n a ha]
    exact (Polynomial.degree_le_natDegree).trans_lt (WithBot.coe_lt_coe.mpr htail)
  rw [polyP_def, add_assoc, Polynomial.natDegree_add_eq_left_of_degree_lt hlt, hlead]

/-- For `a ≠ 0` and `2 ≤ n`, `(polyP a b c n).leadingCoeff = a`. -/
theorem polyP_leadingCoeff {a : ℂ} (ha : a ≠ 0) (b c : ℂ) {n : ℕ} (hn : 2 ≤ n) :
    (polyP a b c n).leadingCoeff = a := by
  rw [Polynomial.leadingCoeff, polyP_natDegree ha b c hn]
  have hnm1 : n ≠ n - 1 := by omega
  have hn0 : n ≠ 0 := by omega
  simp [polyP_def, Polynomial.coeff_X_pow, Polynomial.coeff_C, hnm1, hn0]

/-- Evaluation of `polyP a b c n` at `0` equals `c` when `2 ≤ n`. -/
theorem polyP_eval_zero (a b c : ℂ) {n : ℕ} (hn : 2 ≤ n) :
    (polyP a b c n).eval 0 = c := by
  have hn0 : n ≠ 0 := by omega
  have hnm1 : n - 1 ≠ 0 := by omega
  simp [polyP_eval, zero_pow hn0, zero_pow hnm1]

/-- Evaluation of `polyP a b c n` at `deltaParam a b n` when `a ≠ 0` and `1 ≤ n`. -/
theorem polyP_eval_deltaParam {a : ℂ} (ha : a ≠ 0) (b c : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    (polyP a b c n).eval (deltaParam a b n) =
      c + (b / (n : ℂ)) * (deltaParam a b n) ^ (n - 1) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [polyP_eval_eq_mul_add a b c hn, deltaParam_def]
  have hlin : a * (b * (1 - (n : ℂ)) / ((n : ℂ) * a)) + b = b / (n : ℂ) := by
    field_simp [ha, hn0]
    ring
  rw [hlin]
  ring

/-- For `a ≠ 0`, `b ≠ 0`, and `3 ≤ n`, `(polyP a b c n).eval (deltaParam a b n) ≠ c`. -/
theorem polyP_eval_deltaParam_ne_coe {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (c : ℂ) {n : ℕ}
    (hn : 3 ≤ n) : (polyP a b c n).eval (deltaParam a b n) ≠ c := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [polyP_eval_deltaParam ha b c (by omega)]
  have hnz : (b / (n : ℂ)) * (deltaParam a b n) ^ (n - 1) ≠ 0 :=
    mul_ne_zero (div_ne_zero hb hn0) (pow_ne_zero _ (deltaParam_ne_zero ha hb hn))
  intro heq
  apply hnz
  linear_combination heq

/-- If `c ≠ -(b / (2 * n)) * deltaParam a b n ^ (n - 1)`, then
`(polyP a b c n).eval (deltaParam a b n) ≠ -c`. -/
theorem polyP_eval_deltaParam_ne_neg {a : ℂ} (ha : a ≠ 0) (b : ℂ) {c : ℂ} {n : ℕ}
    (hn : 3 ≤ n) (hc : c ≠ -(b / (2 * (n : ℂ))) * (deltaParam a b n) ^ (n - 1)) :
    (polyP a b c n).eval (deltaParam a b n) ≠ -c := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [polyP_eval_deltaParam ha b c (by omega)]
  intro heq
  apply hc
  have h2c : (2 : ℂ) * c = -(b / (n : ℂ)) * (deltaParam a b n) ^ (n - 1) := by
    linear_combination heq
  have h1 : c = (-(b / (n : ℂ)) * (deltaParam a b n) ^ (n - 1)) / 2 := by
    linear_combination h2c / 2
  rw [h1]
  field_simp [hn0]

/-- Factored form of the derivative of `polyP a b c n` when `a ≠ 0` and `2 ≤ n`. -/
theorem polyP_derivative_eq {a : ℂ} (ha : a ≠ 0) (b c : ℂ) {n : ℕ} (hn : 2 ≤ n) :
    (polyP a b c n).derivative =
      Polynomial.C ((n : ℂ) * a) * Polynomial.X ^ (n - 2) *
        (Polynomial.X - Polynomial.C (deltaParam a b n)) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow1 : (Polynomial.X : Polynomial ℂ) ^ (n - 1) =
      Polynomial.X ^ (n - 2) * Polynomial.X := by
    conv_lhs => rw [show n - 1 = n - 2 + 1 from by omega, pow_succ]
  have hcoeff : b * ((n - 1 : ℕ) : ℂ) = -((n : ℂ) * a * deltaParam a b n) := by
    rw [deltaParam_def, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    field_simp [ha, hn0]
    ring
  rw [polyP_def]
  simp only [Polynomial.derivative_add, Polynomial.derivative_C_mul_X_pow,
    Polynomial.derivative_C, add_zero]
  rw [show n - 1 - 1 = n - 2 from by omega, hpow1, hcoeff]
  simp only [map_neg, map_mul, map_natCast]
  ring

/-- If `polyP a b c n` is separable (`a ≠ 0`, `2 ≤ n`), then `deltaParam a b n` is not a root. -/
theorem polyP_eval_deltaParam_ne_zero {a : ℂ} (ha : a ≠ 0) {b c : ℂ} {n : ℕ} (hn : 2 ≤ n)
    (hsep : (polyP a b c n).Separable) :
    (polyP a b c n).eval (deltaParam a b n) ≠ 0 := by
  intro h0
  have hder := hsep.eval₂_derivative_ne_zero (RingHom.id ℂ) (by simpa using h0)
  rw [Polynomial.eval₂_id, polyP_derivative_eq ha b c hn] at hder
  simp at hder

/-- For `a ≠ 0` and `2 ≤ n`, `polyP a b c n` is separable iff its multiset of roots has no
duplicates. -/
theorem polyP_separable_iff_nodup {a : ℂ} (ha : a ≠ 0) (b c : ℂ) {n : ℕ} (hn : 2 ≤ n) :
    (polyP a b c n).Separable ↔ (polyP a b c n).roots.Nodup :=
  (Polynomial.nodup_roots_iff_of_splits (polyP_ne_zero ha b c (by omega))
    (IsAlgClosed.splits _)).symm

private lemma separable_iff_forall_eval_derivative_ne_zero {P : Polynomial ℂ} (hP : P ≠ 0) :
    P.Separable ↔ ∀ z : ℂ, P.eval z = 0 → P.derivative.eval z ≠ 0 := by
  constructor
  · intro hsep z hz
    simpa using hsep.eval₂_derivative_ne_zero (RingHom.id ℂ) (by simpa using hz)
  · intro hderiv
    rw [← Polynomial.nodup_roots_iff_of_splits hP (IsAlgClosed.splits P),
      Multiset.nodup_iff_count_le_one]
    intro z
    by_contra! hgt
    have hz_mem : z ∈ P.roots := Multiset.count_pos.mp (by omega)
    have hz_eval : P.eval z = 0 := (Polynomial.mem_roots hP).mp hz_mem
    have hmult : 2 ≤ P.rootMultiplicity z := by
      rw [← Polynomial.count_roots P]
      omega
    have hdvd2 : (Polynomial.X - Polynomial.C z) ^ 2 ∣ P :=
      (pow_dvd_pow _ hmult).trans (P.pow_rootMultiplicity_dvd z)
    have hdvd1 : Polynomial.X - Polynomial.C z ∣ P.derivative := by
      simpa using Polynomial.pow_sub_one_dvd_derivative_of_pow_dvd hdvd2
    exact hderiv z hz_eval (Polynomial.dvd_iff_isRoot.mp hdvd1)

/-- For `a ≠ 0` and `2 ≤ n`, `polyP a b c n` is separable iff `polyP` and its derivative have no
common root in `ℂ`. -/
theorem polyP_separable_iff_forall_eval_derivative_ne_zero {a : ℂ} (ha : a ≠ 0) (b c : ℂ)
    {n : ℕ} (hn : 2 ≤ n) :
    (polyP a b c n).Separable ↔
      ∀ z : ℂ, (polyP a b c n).eval z = 0 → (polyP a b c n).derivative.eval z ≠ 0 :=
  separable_iff_forall_eval_derivative_ne_zero (polyP_ne_zero ha b c (by omega))

/-- `(X - C (deltaParam a b n)) ^ 2` divides `polyP a b c n - C (P.eval (deltaParam a b n))`. -/
theorem sq_sub_deltaParam_dvd_polyP_sub {a : ℂ} (ha : a ≠ 0) (b c : ℂ) {n : ℕ} (hn : 3 ≤ n) :
    (Polynomial.X - Polynomial.C (deltaParam a b n)) ^ 2 ∣
      polyP a b c n - Polynomial.C ((polyP a b c n).eval (deltaParam a b n)) := by
  set δ := deltaParam a b n
  set R := polyP a b c n - Polynomial.C ((polyP a b c n).eval δ)
  have hR_eval : R.eval δ = 0 := by simp [R]
  have hdvd1 : Polynomial.X - Polynomial.C δ ∣ R := Polynomial.dvd_iff_isRoot.mpr hR_eval
  set S := R /ₘ (Polynomial.X - Polynomial.C δ)
  have hmon : (Polynomial.X - Polynomial.C δ).Monic := Polynomial.monic_X_sub_C δ
  have hRS : (Polynomial.X - Polynomial.C δ) * S = R := by
    have hmod := Polynomial.modByMonic_add_div R (Polynomial.X - Polynomial.C δ)
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd hmon).mpr hdvd1, zero_add] at hmod
    exact hmod
  have hR' : R.derivative = (polyP a b c n).derivative := by
    simp [R]
  have hS' := congrArg Polynomial.derivative hRS
  rw [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul, hR'] at hS'
  have hS_eval : S.eval δ = 0 := by
    have hev := congrArg (Polynomial.eval δ) hS'
    rw [polyP_derivative_eq ha b c (by omega)] at hev
    simp only [δ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_pow, sub_self, mul_zero, zero_mul, add_zero] at hev
    simpa [δ] using hev
  have hdvd2 : Polynomial.X - Polynomial.C δ ∣ S := Polynomial.dvd_iff_isRoot.mpr hS_eval
  obtain ⟨T, hST⟩ := hdvd2
  refine ⟨T, ?_⟩
  rw [← hRS, hST, pow_two]
  ring

/-- The quotient of `polyP a b c n - C (P.eval (deltaParam a b n))` by
`(X - C (deltaParam a b n)) ^ 2`. -/
noncomputable def polyQDelta (a b c : ℂ) (n : ℕ) : Polynomial ℂ :=
  (polyP a b c n - Polynomial.C ((polyP a b c n).eval (deltaParam a b n))) /ₘ
    ((Polynomial.X - Polynomial.C (deltaParam a b n)) ^ 2)

/-- Definitional formula for `polyQDelta`. -/
theorem polyQDelta_def (a b c : ℂ) (n : ℕ) :
    polyQDelta a b c n =
      (polyP a b c n - Polynomial.C ((polyP a b c n).eval (deltaParam a b n))) /ₘ
        ((Polynomial.X - Polynomial.C (deltaParam a b n)) ^ 2) := rfl

private lemma monic_sq_sub_deltaParam (a b : ℂ) (n : ℕ) :
    ((Polynomial.X - Polynomial.C (deltaParam a b n)) ^ 2).Monic :=
  (Polynomial.monic_X_sub_C _).pow 2

/-- Multiplicative factorization `(X - C δ) ^ 2 * polyQDelta = polyP - C (P.eval δ)`. -/
theorem mul_polyQDelta_eq {a : ℂ} (ha : a ≠ 0) (b c : ℂ) {n : ℕ} (hn : 3 ≤ n) :
    (Polynomial.X - Polynomial.C (deltaParam a b n)) ^ 2 * polyQDelta a b c n =
      polyP a b c n - Polynomial.C ((polyP a b c n).eval (deltaParam a b n)) := by
  have hmod := Polynomial.modByMonic_add_div
    (polyP a b c n - Polynomial.C ((polyP a b c n).eval (deltaParam a b n)))
    ((Polynomial.X - Polynomial.C (deltaParam a b n)) ^ 2)
  rw [(Polynomial.modByMonic_eq_zero_iff_dvd (monic_sq_sub_deltaParam a b n)).mpr
    (sq_sub_deltaParam_dvd_polyP_sub ha b c hn), zero_add] at hmod
  exact hmod

private lemma polyP_sub_C_eq (a b c k : ℂ) (n : ℕ) :
    polyP a b c n - Polynomial.C k = polyP a b (c - k) n := by
  simp [polyP_def, add_sub_assoc]

/-- For `a ≠ 0` and `3 ≤ n`, `(polyQDelta a b c n).natDegree = n - 2`. -/
theorem polyQDelta_natDegree {a : ℂ} (ha : a ≠ 0) (b c : ℂ) {n : ℕ} (hn : 3 ≤ n) :
    (polyQDelta a b c n).natDegree = n - 2 := by
  rw [polyQDelta_def, Polynomial.natDegree_divByMonic _ (monic_sq_sub_deltaParam a b n),
    polyP_sub_C_eq, polyP_natDegree ha b _ (by omega)]
  simp [Polynomial.natDegree_pow]

/-- For `a ≠ 0` and `3 ≤ n`, `polyQDelta a b c n ≠ 0`. -/
theorem polyQDelta_ne_zero {a : ℂ} (ha : a ≠ 0) (b c : ℂ) {n : ℕ} (hn : 3 ≤ n) :
    polyQDelta a b c n ≠ 0 := by
  intro h0
  have hfac := mul_polyQDelta_eq ha b c hn
  rw [h0, mul_zero, polyP_sub_C_eq] at hfac
  exact polyP_ne_zero ha b _ (by omega) hfac.symm

/-- For `a ≠ 0`, `b ≠ 0`, and `3 ≤ n`, `(polyQDelta a b c n).eval (deltaParam a b n) ≠ 0`. -/
theorem polyQDelta_eval_deltaParam_ne_zero {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (c : ℂ)
    {n : ℕ} (hn : 3 ≤ n) : (polyQDelta a b c n).eval (deltaParam a b n) ≠ 0 := by
  set δ := deltaParam a b n
  set Q := polyQDelta a b c n
  have h1 := congrArg Polynomial.derivative (mul_polyQDelta_eq ha b c hn)
  have hR' : (polyP a b c n - Polynomial.C ((polyP a b c n).eval δ)).derivative =
      (polyP a b c n).derivative := by simp
  have hsq' : ((Polynomial.X - Polynomial.C δ) ^ 2).derivative =
      Polynomial.C (2 : ℂ) * (Polynomial.X - Polynomial.C δ) := by
    rw [Polynomial.derivative_pow, Polynomial.derivative_X_sub_C, pow_one, mul_one]
    simp
  rw [Polynomial.derivative_mul, hsq', hR', polyP_derivative_eq ha b c (by omega)] at h1
  have h2 := congrArg Polynomial.derivative h1
  simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
    zero_mul, zero_add, Polynomial.derivative_X_sub_C, mul_one] at h2
  rw [hsq'] at h2
  have hev := congrArg (Polynomial.eval δ) h2
  simp only [δ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_pow, sub_self, mul_zero, zero_mul, add_zero, zero_add,
    zero_pow two_ne_zero] at hev
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrhs : (n : ℂ) * a * δ ^ (n - 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hn0 ha) (pow_ne_zero _ (deltaParam_ne_zero ha hb hn))
  intro hQ0
  rw [show Q = polyQDelta a b c n from rfl] at hQ0
  rw [hQ0, mul_zero] at hev
  exact hrhs hev.symm

/-- For `a ≠ 0`, `b ≠ 0`, and `3 ≤ n`, `(polyQDelta a b c n).eval 0 ≠ 0`. -/
theorem polyQDelta_eval_zero_ne_zero {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (c : ℂ) {n : ℕ}
    (hn : 3 ≤ n) : (polyQDelta a b c n).eval 0 ≠ 0 := by
  have hev := congrArg (Polynomial.eval 0) (mul_polyQDelta_eq ha b c hn)
  rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
    polyP_eval_zero a b c (by omega)] at hev
  intro h0
  rw [h0, mul_zero] at hev
  exact polyP_eval_deltaParam_ne_coe ha hb c hn (sub_eq_zero.mp hev.symm).symm

/-- For `a ≠ 0`, `b ≠ 0`, and `3 ≤ n`, `polyQDelta a b c n` has no repeated roots. -/
theorem polyQDelta_nodup_roots {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (c : ℂ) {n : ℕ}
    (hn : 3 ≤ n) : (polyQDelta a b c n).roots.Nodup := by
  set δ := deltaParam a b n
  set Q := polyQDelta a b c n
  have hQ0 : Q ≠ 0 := polyQDelta_ne_zero ha b c hn
  rw [Polynomial.nodup_roots_iff_of_splits hQ0 (IsAlgClosed.splits Q),
    separable_iff_forall_eval_derivative_ne_zero hQ0]
  intro z hz hdz
  have h1 := congrArg Polynomial.derivative (mul_polyQDelta_eq ha b c hn)
  have hR' : (polyP a b c n - Polynomial.C ((polyP a b c n).eval δ)).derivative =
      (polyP a b c n).derivative := by simp
  have hsq' : ((Polynomial.X - Polynomial.C δ) ^ 2).derivative =
      Polynomial.C (2 : ℂ) * (Polynomial.X - Polynomial.C δ) := by
    rw [Polynomial.derivative_pow, Polynomial.derivative_X_sub_C, pow_one, mul_one]
    simp
  rw [Polynomial.derivative_mul, hsq', hR', polyP_derivative_eq ha b c (by omega)] at h1
  have hev := congrArg (Polynomial.eval z) h1
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_pow] at hev
  change (2 : ℂ) * (z - δ) * Q.eval z + (z - δ) ^ 2 * Q.derivative.eval z =
    (n : ℂ) * a * z ^ (n - 2) * (z - δ) at hev
  rw [hz, hdz, mul_zero, mul_zero, add_zero] at hev
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases mul_eq_zero.mp hev.symm with hfac | hzd
  · rcases mul_eq_zero.mp hfac with hna | hzpow
    · exact absurd hna (mul_ne_zero hn0 ha)
    · rcases eq_or_ne z 0 with hz0 | hz0
      · rw [hz0] at hz
        exact polyQDelta_eval_zero_ne_zero ha hb c hn hz
      · exact absurd hzpow (pow_ne_zero _ hz0)
  · have hzd' : z = δ := sub_eq_zero.mp hzd
    rw [hzd'] at hz
    exact polyQDelta_eval_deltaParam_ne_zero ha hb c hn hz

/-- Explicit linear formula for `polyQDelta a b c 3` when `a ≠ 0`. -/
theorem polyQDelta_deg_three {a : ℂ} (ha : a ≠ 0) (b c : ℂ) :
    polyQDelta a b c 3 = Polynomial.C a * Polynomial.X - Polynomial.C (b / 3) := by
  have hfac : (Polynomial.X - Polynomial.C (deltaParam a b 3)) ^ 2 *
      (Polynomial.C a * Polynomial.X - Polynomial.C (b / 3)) =
      polyP a b c 3 - Polynomial.C ((polyP a b c 3).eval (deltaParam a b 3)) := by
    rw [polyP_eval_deltaParam ha b c (by omega), deltaParam_deg_three, polyP_def]
    have hexp : ∀ z : ℂ,
        ((Polynomial.X - Polynomial.C (-2 * b / (3 * a))) ^ 2 *
          (Polynomial.C a * Polynomial.X - Polynomial.C (b / 3))).eval z =
        (Polynomial.C a * Polynomial.X ^ 3 + Polynomial.C b * Polynomial.X ^ (3 - 1) +
          Polynomial.C c -
          Polynomial.C (c + b / 3 * (-2 * b / (3 * a)) ^ (3 - 1))).eval z := fun z ↦ by
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_add]
      norm_num
      field_simp [ha]
      ring
    exact Polynomial.funext hexp
  rw [polyQDelta_def, ← hfac]
  exact Polynomial.mul_divByMonic_cancel_left _ (monic_sq_sub_deltaParam a b 3)

end Polynomials

/-! ### Section 2: Shared Sets `S1`, `S2`, `S3` and Finset Bridge `S2Finset` -/

section SharedSets

/-- The two-point critical set `{0, deltaParam a b n}` in `WithTop ℂ`. -/
noncomputable def S1 (a b : ℂ) (n : ℕ) : Set (WithTop ℂ) :=
  {(0 : WithTop ℂ), ((deltaParam a b n : ℂ) : WithTop ℂ)}

/-- The root set `{w : WithTop ℂ | ∃ z : ℂ, w = z ∧ a * z ^ n + b * z ^ (n - 1) + c = 0}`. -/
def S2 (a b c : ℂ) (n : ℕ) : Set (WithTop ℂ) :=
  {w : WithTop ℂ | ∃ z : ℂ, w = (z : WithTop ℂ) ∧ a * z ^ n + b * z ^ (n - 1) + c = 0}

/-- The singleton pole set `{⊤}` in `WithTop ℂ`. -/
def S3 : Set (WithTop ℂ) := {⊤}

/-- Definitional formula for `S1`. -/
theorem S1_def (a b : ℂ) (n : ℕ) :
    S1 a b n = {(0 : WithTop ℂ), ((deltaParam a b n : ℂ) : WithTop ℂ)} := rfl

/-- Definitional formula for `S2`. -/
theorem S2_def (a b c : ℂ) (n : ℕ) :
    S2 a b c n =
      {w : WithTop ℂ | ∃ z : ℂ, w = (z : WithTop ℂ) ∧ a * z ^ n + b * z ^ (n - 1) + c = 0} :=
  rfl

/-- Definitional formula for `S3`. -/
theorem S3_def : S3 = {(⊤ : WithTop ℂ)} := rfl

/-- Membership characterization for `S1`. -/
theorem mem_S1_iff (a b : ℂ) (n : ℕ) (w : WithTop ℂ) :
    w ∈ S1 a b n ↔ w = 0 ∨ w = (deltaParam a b n : ℂ) := by
  simp [S1_def]

/-- Membership characterization for `S2`. -/
theorem mem_S2_iff (a b c : ℂ) (n : ℕ) (w : WithTop ℂ) :
    w ∈ S2 a b c n ↔ ∃ z : ℂ, w = (z : WithTop ℂ) ∧ a * z ^ n + b * z ^ (n - 1) + c = 0 :=
  Iff.rfl

/-- Membership characterization for `S3`. -/
theorem mem_S3_iff (w : WithTop ℂ) : w ∈ S3 ↔ w = ⊤ :=
  Iff.rfl

/-- Finite subset of `WithTop ℂ` formed by coercing the distinct roots of `polyP a b c n`. -/
noncomputable def S2Finset (a b c : ℂ) (n : ℕ) : Finset (WithTop ℂ) :=
  (polyP a b c n).roots.toFinset.image (fun z : ℂ ↦ (z : WithTop ℂ))

/-- Definitional formula for `S2Finset`. -/
theorem S2Finset_def (a b c : ℂ) (n : ℕ) :
    S2Finset a b c n = (polyP a b c n).roots.toFinset.image (fun z : ℂ ↦ (z : WithTop ℂ)) :=
  rfl

/-- For `a ≠ 0` and `2 ≤ n`, the coercion of `S2Finset a b c n` to `Set (WithTop ℂ)` equals
`S2 a b c n`. -/
theorem coe_S2Finset {a : ℂ} (ha : a ≠ 0) (b c : ℂ) {n : ℕ} (hn : 2 ≤ n) :
    (S2Finset a b c n : Set (WithTop ℂ)) = S2 a b c n := by
  have hP0 : polyP a b c n ≠ 0 := polyP_ne_zero ha b c (by omega)
  ext w
  simp only [S2Finset_def, Finset.coe_image, Set.mem_image, Finset.mem_coe,
    Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def, polyP_eval,
    mem_S2_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, rfl, hz⟩
  · rintro ⟨z, rfl, hz⟩
    exact ⟨z, hz, rfl⟩

/-- When `a ≠ 0`, `2 ≤ n`, and `polyP a b c n` is separable, `(S2Finset a b c n).card = n`. -/
theorem S2Finset_card {a : ℂ} (ha : a ≠ 0) {b c : ℂ} {n : ℕ} (hn : 2 ≤ n)
    (hsep : (polyP a b c n).Separable) : (S2Finset a b c n).card = n := by
  rw [S2Finset_def, Finset.card_image_of_injective _ (fun _ _ h ↦ WithTop.coe_eq_coe.mp h),
    Multiset.toFinset_card_of_nodup ((polyP_separable_iff_nodup ha b c hn).mp hsep),
    IsAlgClosed.card_roots_eq_natDegree, polyP_natDegree ha b c hn]

/-- When `c ≠ 0` and `2 ≤ n`, `0 ∉ S2Finset a b c n`. -/
theorem zero_notMem_S2Finset (a b : ℂ) {c : ℂ} (hc : c ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    (0 : WithTop ℂ) ∉ S2Finset a b c n := by
  simp only [S2Finset_def, Finset.mem_image, Multiset.mem_toFinset, Polynomial.mem_roots',
    Polynomial.IsRoot.def]
  rintro ⟨z, ⟨_, hzeval⟩, hz0⟩
  have hz : z = 0 := WithTop.coe_eq_coe.mp (hz0.trans WithTop.coe_zero.symm)
  rw [hz, polyP_eval_zero a b c hn] at hzeval
  exact hc hzeval

/-- When `a ≠ 0`, `2 ≤ n`, and `polyP a b c n` is separable,
`((deltaParam a b n : ℂ) : WithTop ℂ) ∉ S2Finset a b c n`. -/
theorem deltaParam_notMem_S2Finset {a : ℂ} (ha : a ≠ 0) {b c : ℂ} {n : ℕ} (hn : 2 ≤ n)
    (hsep : (polyP a b c n).Separable) :
    ((deltaParam a b n : ℂ) : WithTop ℂ) ∉ S2Finset a b c n := by
  simp only [S2Finset_def, Finset.mem_image, Multiset.mem_toFinset, Polynomial.mem_roots',
    Polynomial.IsRoot.def]
  rintro ⟨z, ⟨_, hzeval⟩, hzd⟩
  have hz : z = deltaParam a b n := WithTop.coe_eq_coe.mp hzd
  rw [hz] at hzeval
  exact polyP_eval_deltaParam_ne_zero ha hn hsep hzeval

/-- `⊤ ∉ S2Finset a b c n`. -/
theorem top_notMem_S2Finset (a b c : ℂ) (n : ℕ) :
    (⊤ : WithTop ℂ) ∉ S2Finset a b c n := by
  simp only [S2Finset_def, Finset.mem_image]
  rintro ⟨z, _, htop⟩
  exact WithTop.coe_ne_top htop

end SharedSets

/-! ### Section 3: Auxiliary Functions and Nevanlinna Bridge -/

section AuxiliaryFunctions

/-- Auxiliary function `f ^ (n - 1) * (a * f + b) / (-c)`. -/
noncomputable def auxF (a b c : ℂ) (n : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  f z ^ (n - 1) * (a * f z + b) / (-c)

/-- Auxiliary hyperbolic logarithmic-derivative difference formed from `auxF` on `f` and `g`. -/
noncomputable def auxH (a b c : ℂ) (n : ℕ) (f g : ℂ → ℂ) (z : ℂ) : ℂ :=
  ValueDistribution.hyperbolicLogDerivDiff (auxF a b c n f) (auxF a b c n g) z

/-- Auxiliary `1`-shifted logarithmic-derivative difference formed from `auxF` on `f` and `g`. -/
noncomputable def auxPsi (a b c : ℂ) (n : ℕ) (f g : ℂ → ℂ) (z : ℂ) : ℂ :=
  ValueDistribution.logDerivDiff (auxF a b c n f) (auxF a b c n g) 1 z

/-- Definitional formula for `auxF`. -/
theorem auxF_def (a b c : ℂ) (n : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    auxF a b c n f z = f z ^ (n - 1) * (a * f z + b) / (-c) := rfl

/-- Definitional formula for `auxH`. -/
theorem auxH_def (a b c : ℂ) (n : ℕ) (f g : ℂ → ℂ) (z : ℂ) :
    auxH a b c n f g z =
      ValueDistribution.hyperbolicLogDerivDiff (auxF a b c n f) (auxF a b c n g) z := rfl

/-- Definitional formula for `auxPsi`. -/
theorem auxPsi_def (a b c : ℂ) (n : ℕ) (f g : ℂ → ℂ) (z : ℂ) :
    auxPsi a b c n f g z =
      ValueDistribution.logDerivDiff (auxF a b c n f) (auxF a b c n g) 1 z := rfl

/-- When `1 ≤ n` and `c ≠ 0`, `auxF a b c n f z - 1 = (polyP a b c n).eval (f z) / (-c)`. -/
theorem auxF_sub_one_eq (a b : ℂ) {c : ℂ} (hc : c ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (f : ℂ → ℂ) (z : ℂ) :
    auxF a b c n f z - 1 = (polyP a b c n).eval (f z) / (-c) := by
  have hnc : -c ≠ 0 := neg_ne_zero.mpr hc
  rw [auxF_def, polyP_eval_eq_mul_add a b c hn]
  field_simp [hnc]
  ring

private lemma auxF_eq_poly_eval (a b : ℂ) {c : ℂ} (hc : c ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (f : ℂ → ℂ) :
    auxF a b c n f = fun z ↦ (Polynomial.C (-c)⁻¹ * polyP a b 0 n).eval (f z) := by
  ext z
  have hnc : -c ≠ 0 := neg_ne_zero.mpr hc
  simp only [auxF_def, Polynomial.eval_mul, Polynomial.eval_C, polyP_eval_eq_mul_add a b 0 hn,
    add_zero]
  field_simp [hnc]

private lemma poly_auxF_ne_zero {a : ℂ} (ha : a ≠ 0) (b : ℂ) {c : ℂ} (hc : c ≠ 0) {n : ℕ}
    (hn : 1 ≤ n) : Polynomial.C (-c)⁻¹ * polyP a b 0 n ≠ 0 :=
  mul_ne_zero (Polynomial.C_ne_zero.mpr (inv_ne_zero (neg_ne_zero.mpr hc)))
    (polyP_ne_zero ha b 0 hn)

private lemma poly_auxF_natDegree {a : ℂ} (ha : a ≠ 0) (b : ℂ) {c : ℂ} (hc : c ≠ 0) {n : ℕ}
    (hn : 2 ≤ n) : (Polynomial.C (-c)⁻¹ * polyP a b 0 n).natDegree = n := by
  rw [Polynomial.natDegree_C_mul (inv_ne_zero (neg_ne_zero.mpr hc)), polyP_natDegree ha b 0 hn]

/-- `auxF a b c n f` is meromorphic whenever `f` is meromorphic. -/
@[fun_prop]
theorem meromorphic_auxF (a b c : ℂ) (n : ℕ) {f : ℂ → ℂ} (hf : Meromorphic f) :
    Meromorphic (auxF a b c n f) := fun z ↦
  (((hf z).pow (n - 1)).mul (((MeromorphicAt.const a z).mul (hf z)).add
    (MeromorphicAt.const b z))).div (MeromorphicAt.const (-c) z)

/-- If `f` is meromorphic and not codiscretely constant, `a ≠ 0`, `c ≠ 0`, and `3 ≤ n`, then
`auxF a b c n f` is not codiscretely constant. -/
theorem not_const_auxF {a : ℂ} (ha : a ≠ 0) (b : ℂ) {c : ℂ} (hc : c ≠ 0) {n : ℕ}
    (hn : 3 ≤ n) {f : ℂ → ℂ} (hf : Meromorphic f)
    (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) :
    ¬ ∃ w : ℂ, auxF a b c n f =ᶠ[codiscrete ℂ] fun _ ↦ w := by
  rintro ⟨w, hw⟩
  have hnc : -c ≠ 0 := neg_ne_zero.mpr hc
  have hP0 : polyP a b (c * w) n ≠ 0 := polyP_ne_zero ha b (c * w) (by omega)
  have hne := ValueDistribution.codiscrete_polynomial_comp_ne_zero hP0 hf hnf
  have hsub : ∀ z : ℂ, auxF a b c n f z - w = (polyP a b (c * w) n).eval (f z) / (-c) :=
    fun z ↦ by
      rw [auxF_def, polyP_eval_eq_mul_add a b (c * w) (by omega)]
      field_simp [hnc]
      ring
  have h0_nhds : ∀ᶠ z in 𝓝[≠] (0 : ℂ), False := by
    have h1 : auxF a b c n f =ᶠ[𝓝[≠] (0 : ℂ)] fun _ ↦ w :=
      mem_codiscrete_iff_forall_mem_nhdsNE.mp hw 0
    have h2 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (polyP a b (c * w) n).eval (f z) ≠ 0 :=
      mem_codiscrete_iff_forall_mem_nhdsNE.mp hne 0
    filter_upwards [h1, h2] with z hz1 hz2
    apply hz2
    have hzero := sub_eq_zero.mpr hz1
    rw [hsub z] at hzero
    exact (div_eq_zero_iff.mp hzero).resolve_right hnc
  exact h0_nhds.exists.elim fun _ h ↦ h

/-- Valiron characteristic relation `T(r, auxF a b c n f) - n * T(r, f) = O(1)`. -/
theorem isBigO_characteristic_auxF_sub {a : ℂ} (ha : a ≠ 0) (b : ℂ) {c : ℂ} (hc : c ≠ 0)
    {n : ℕ} (hn : 2 ≤ n) {f : ℂ → ℂ} (hf : Meromorphic f) :
    (fun r ↦ ValueDistribution.characteristic (auxF a b c n f) ⊤ r -
      (n : ℝ) * ValueDistribution.characteristic f ⊤ r) =O[atTop] (1 : ℝ → ℝ) := by
  rw [auxF_eq_poly_eval a b hc (by omega)]
  have hO := ValueDistribution.isBigO_characteristic_polynomial_comp_sub
    (poly_auxF_ne_zero ha b hc (n := n) (by omega)) hf
  rwa [poly_auxF_natDegree ha b hc hn] at hO

/-- Equivalence of small error terms `IsSmallError (auxF a b c n f) S ↔ IsSmallError f S`. -/
theorem isSmallError_auxF_iff {a : ℂ} (ha : a ≠ 0) (b : ℂ) {c : ℂ} (hc : c ≠ 0)
    {n : ℕ} (hn : 3 ≤ n) {f : ℂ → ℂ} (hf : Meromorphic f)
    (hnf : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) (S : ℝ → ℝ) :
    ValueDistribution.IsSmallError (auxF a b c n f) S ↔ ValueDistribution.IsSmallError f S := by
  have hF := meromorphic_auxF a b c n hf
  have hnF := not_const_auxF ha b hc hn hf hnf
  obtain ⟨C, _, hC⟩ :=
    (isBigO_characteristic_auxF_sub ha b hc (n := n) (by omega) hf).exists_pos
  have hTf_lim := ValueDistribution.tendsto_characteristic_top_atTop hf hnf
  have hTF_lim := ValueDistribution.tendsto_characteristic_top_atTop hF hnF
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  constructor
  · intro hS
    refine ValueDistribution.IsSmallError.of_characteristic_le_mul hn1_pos
      ⟨∅, ValueDistribution.hasZeroUpperDensity_empty, ?_⟩ hS
    filter_upwards [hC.bound, hTf_lim.eventually_ge_atTop C] with r hrC hrT _
    rw [Real.norm_eq_abs, Pi.one_apply, norm_one, mul_one] at hrC
    linarith [(abs_le.mp hrC).2]
  · intro hS
    refine ValueDistribution.IsSmallError.of_characteristic_le_mul two_pos
      ⟨∅, ValueDistribution.hasZeroUpperDensity_empty, ?_⟩ hS
    filter_upwards [eventually_ge_atTop (1 : ℝ), hC.bound,
      hTF_lim.eventually_ge_atTop C] with r hr1 hrC hrT _
    rw [Real.norm_eq_abs, Pi.one_apply, norm_one, mul_one] at hrC
    have hf_le_n : ValueDistribution.characteristic f ⊤ r ≤
        (n : ℝ) * ValueDistribution.characteristic f ⊤ r :=
      le_mul_of_one_le_left (ValueDistribution.characteristic_nonneg hr1) hn_ge1
    linarith [(abs_le.mp hrC).1]

private lemma meromorphicOrderAt_sub_const_lt_zero {f : ℂ → ℂ} {z : ℂ}
    (hord : meromorphicOrderAt f z < 0) (α : ℂ) :
    meromorphicOrderAt (fun w ↦ f w - α) z = meromorphicOrderAt f z := by
  have hsub : (fun w ↦ f w - α) = f + fun _ ↦ -α := by ext w; simp [sub_eq_add_neg]
  rw [hsub]
  exact meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const (-α) z)
    (hord.trans_le analyticAt_const.meromorphicOrderAt_nonneg)

/-- Exact pole multiplicity: `poleMultiplicity (auxF a b c n f) z = n * poleMultiplicity f z`. -/
theorem valueMultiplicity_auxF_top_eq {a : ℂ} (ha : a ≠ 0) (b : ℂ) {c : ℂ} (hc : c ≠ 0)
    {n : ℕ} (hn : 3 ≤ n) {f : ℂ → ℂ} (hf : Meromorphic f) (z : ℂ) :
    ValueDistribution.poleMultiplicity (auxF a b c n f) z =
      n * ValueDistribution.poleMultiplicity f z := by
  let P₀ := Polynomial.C (-c)⁻¹ * polyP a b 0 n
  have hP0 : P₀ ≠ 0 := poly_auxF_ne_zero ha b hc (by omega)
  have hdeg : P₀.natDegree = n := poly_auxF_natDegree ha b hc (by omega)
  have hF_eq : auxF a b c n f = fun w ↦ P₀.eval (f w) := auxF_eq_poly_eval a b hc (by omega) f
  have hFm : Meromorphic (auxF a b c n f) := meromorphic_auxF a b c n hf
  rw [ValueDistribution.poleMultiplicity_def, ValueDistribution.poleMultiplicity_def,
    divisor_apply hFm.meromorphicOn (mem_univ z), divisor_apply hf.meromorphicOn (mem_univ z)]
  rcases lt_or_ge (meromorphicOrderAt f z) 0 with hneg | hnonneg
  · have hPord : meromorphicOrderAt (auxF a b c n f) z = n • meromorphicOrderAt f z := by
      have hcomp : (fun w ↦ P₀.eval (f w)) =
          P₀.leadingCoeff • (P₀.roots.map fun α : ℂ ↦ fun w ↦ f w - α).prod := by
        ext w
        rw [(IsAlgClosed.splits P₀).eval_eq_prod_roots, Pi.smul_apply, smul_eq_mul,
          Pi.multiset_prod_apply, Multiset.map_map]
        rfl
      have hlc : P₀.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
      rw [hF_eq, hcomp, meromorphicOrderAt_const_smul_eq_meromorphicOrderAt hlc,
        meromorphicOrderAt_multisetProd (fun α _ ↦ (hf z).fun_sub (MeromorphicAt.const α z))]
      have hcard : P₀.roots.card = n := by
        rw [IsAlgClosed.card_roots_eq_natDegree, hdeg]
      have hmap : P₀.roots.map (fun α : ℂ ↦ meromorphicOrderAt (fun w ↦ f w - α) z) =
          Multiset.replicate n (meromorphicOrderAt f z) := by
        rw [← hcard, ← Multiset.map_const]
        exact Multiset.map_congr rfl fun α _ ↦ meromorphicOrderAt_sub_const_lt_zero hneg α
      rw [hmap, Multiset.sum_replicate]
    lift meromorphicOrderAt f z to ℤ using hneg.ne_top with m hm
    have hPord' : meromorphicOrderAt (auxF a b c n f) z =
        (((n : ℤ) * m : ℤ) : WithTop ℤ) := by
      rw [hPord]
      norm_cast
    rw [hPord', WithTop.untop₀_coe, WithTop.untop₀_coe]
    have hm_neg : m < 0 := by simpa [← hm] using hneg
    have hmul_eq : -((n : ℤ) * m) = (n : ℤ) * (-m) := by ring
    rw [hmul_eq, Int.toNat_mul (by omega) (by omega), Int.toNat_natCast]
  · obtain ⟨g, (hg_an : AnalyticAt ℂ g z), hfg⟩ := (hf z).meromorphicOrderAt_nonneg_iff.mp hnonneg
    have hP_nonneg : 0 ≤ meromorphicOrderAt (auxF a b c n f) z := by
      rw [hF_eq, meromorphicOrderAt_congr (hfg.mono fun _ hw ↦ congr_arg P₀.eval hw)]
      exact (hg_an.aeval_polynomial P₀).meromorphicOrderAt_nonneg
    have h1 : (-(meromorphicOrderAt (auxF a b c n f) z).untop₀).toNat = 0 := by
      have := WithTop.untop₀_nonneg.mpr hP_nonneg
      omega
    have h2 : (-(meromorphicOrderAt f z).untop₀).toNat = 0 := by
      have := WithTop.untop₀_nonneg.mpr hnonneg
      omega
    rw [h1, h2, mul_zero]

private lemma polyP_eval_eq_prod_toFinset {a : ℂ} (ha : a ≠ 0) {b c : ℂ} {n : ℕ} (hn : 2 ≤ n)
    (hsep : (polyP a b c n).Separable) (u : ℂ) :
    (polyP a b c n).eval u = a * ∏ α ∈ (polyP a b c n).roots.toFinset, (u - α) := by
  have hsplit := IsAlgClosed.splits (polyP a b c n)
  rw [hsplit.eval_eq_prod_roots, polyP_leadingCoeff ha b c hn]
  congr 1
  have hnodup : (polyP a b c n).roots.Nodup := (polyP_separable_iff_nodup ha b c hn).mp hsep
  rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hnodup.dedup]

/-- Exact `1`-point multiplicity formula for `auxF a b c n f` when `polyP a b c n` is separable. -/
theorem valueMultiplicity_auxF_one_eq {a : ℂ} (ha : a ≠ 0) {b c : ℂ} (hc : c ≠ 0)
    {n : ℕ} (hn : 2 ≤ n) (hsep : (polyP a b c n).Separable) {f : ℂ → ℂ} (hf : Meromorphic f)
    (z : ℂ) :
    ValueDistribution.valueMultiplicity (auxF a b c n f) (1 : ℂ) z =
      ∑ α ∈ (polyP a b c n).roots.toFinset,
        ValueDistribution.valueMultiplicity f (α : WithTop ℂ) z := by
  by_cases hconst : ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w
  · obtain ⟨w, hw⟩ := hconst
    have hF_const : auxF a b c n f =ᶠ[codiscrete ℂ] fun _ ↦ auxF a b c n (fun _ ↦ w) 0 :=
      hw.mono fun u hu ↦ by simp [auxF_def, hu]
    rw [ValueDistribution.valueMultiplicity_congr_codiscrete hF_const _ z,
      ValueDistribution.valueMultiplicity_const]
    symm
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [ValueDistribution.valueMultiplicity_congr_codiscrete hw _ z,
      ValueDistribution.valueMultiplicity_const]
  · have hFm : Meromorphic (auxF a b c n f) := meromorphic_auxF a b c n hf
    have hsub_ntop : ∀ α : ℂ, meromorphicOrderAt (fun w ↦ f w - α) z ≠ ⊤ := fun α htop ↦ by
      have hsub_m : Meromorphic (fun w ↦ f w - α) := hf.fun_sub (Meromorphic.const α)
      have h0 := hsub_m.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, htop⟩
      exact hconst ⟨α, h0.mono fun _ hw ↦ sub_eq_zero.mp hw⟩
    have hfac : (fun w ↦ auxF a b c n f w - 1) =
        (a / (-c)) • fun w ↦ ∏ α ∈ (polyP a b c n).roots.toFinset, (f w - α) := by
      ext w
      rw [auxF_sub_one_eq a b hc (by omega), polyP_eval_eq_prod_toFinset ha hn hsep (f w),
        Pi.smul_apply, smul_eq_mul]
      ring
    have hac : a / (-c) ≠ 0 := div_ne_zero ha (neg_ne_zero.mpr hc)
    have hord_eq : meromorphicOrderAt (fun w ↦ auxF a b c n f w - 1) z =
        ∑ α ∈ (polyP a b c n).roots.toFinset, meromorphicOrderAt (fun w ↦ f w - α) z := by
      rw [hfac, meromorphicOrderAt_const_smul_eq_meromorphicOrderAt hac,
        meromorphicOrderAt_fun_prod fun α _ ↦ (hf z).fun_sub (MeromorphicAt.const α z)]
    rcases lt_or_ge (meromorphicOrderAt f z) 0 with hneg | hnonneg
    · have hF_le : meromorphicOrderAt (fun w ↦ auxF a b c n f w - 1) z ≤ 0 := by
        rw [hord_eq]
        exact Finset.sum_nonpos fun α _ ↦ by
          rw [meromorphicOrderAt_sub_const_lt_zero hneg α]
          exact hneg.le
      have hF_zero : ValueDistribution.valueMultiplicity (auxF a b c n f) (1 : ℂ) z = 0 := by
        rw [ValueDistribution.valueMultiplicity_coe,
          divisor_apply (hFm.fun_sub (Meromorphic.const 1)).meromorphicOn (mem_univ z)]
        have := WithTop.untop₀_le_untop₀ WithTop.zero_ne_top hF_le
        simp only [WithTop.untop₀_zero] at this
        omega
      rw [hF_zero]
      symm
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      rw [ValueDistribution.valueMultiplicity_coe,
        divisor_apply (hf.fun_sub (Meromorphic.const α)).meromorphicOn (mem_univ z),
        meromorphicOrderAt_sub_const_lt_zero hneg α]
      have := WithTop.untop₀_le_untop₀ WithTop.zero_ne_top hneg.le
      simp only [WithTop.untop₀_zero] at this
      omega
    · have hsub_nn : ∀ α : ℂ, 0 ≤ meromorphicOrderAt (fun w ↦ f w - α) z := fun α ↦ by
        rw [show (fun w ↦ f w - α) = f + fun _ ↦ -α from funext fun w ↦ sub_eq_add_neg _ _]
        exact (le_min hnonneg analyticAt_const.meromorphicOrderAt_nonneg).trans
          (meromorphicOrderAt_add (hf z) (MeromorphicAt.const (-α) z))
      have hterm : ∀ α : ℂ,
          meromorphicOrderAt (fun w ↦ f w - α) z =
            (ValueDistribution.valueMultiplicity f (α : WithTop ℂ) z : WithTop ℤ) := fun α ↦ by
        rw [ValueDistribution.valueMultiplicity_coe,
          divisor_apply (hf.fun_sub (Meromorphic.const α)).meromorphicOn (mem_univ z)]
        cases ho : meromorphicOrderAt (fun w ↦ f w - α) z with
        | top => exact absurd ho (hsub_ntop α)
        | coe m =>
          have hm : 0 ≤ m := WithTop.coe_le_coe.mp (ho ▸ hsub_nn α)
          rw [WithTop.untop₀_coe]
          exact_mod_cast (Int.toNat_of_nonneg hm).symm
      have hF_ord : meromorphicOrderAt (fun w ↦ auxF a b c n f w - 1) z =
          ((((∑ α ∈ (polyP a b c n).roots.toFinset,
            ValueDistribution.valueMultiplicity f (α : WithTop ℂ) z : ℕ) : ℤ) :
              WithTop ℤ)) := by
        rw [hord_eq]
        simp_rw [hterm]
        norm_cast
      rw [ValueDistribution.valueMultiplicity_coe,
        divisor_apply (hFm.fun_sub (Meromorphic.const 1)).meromorphicOn (mem_univ z), hF_ord,
        WithTop.untop₀_coe, Int.toNat_natCast]

/-- Truncated divisor identity: the sum over `S2Finset a b c n` of `(valueDivisor f α).truncate₁`
equals `(valueDivisor (auxF a b c n f) 1).truncate₁`. -/
theorem sum_truncatedDivisor_S2Finset_eq {a : ℂ} (ha : a ≠ 0) {b c : ℂ} (hc : c ≠ 0)
    {n : ℕ} (hn : 2 ≤ n) (hsep : (polyP a b c n).Separable) {f : ℂ → ℂ} (hf : Meromorphic f) :
    ∑ α ∈ S2Finset a b c n, (ValueDistribution.valueDivisor f α).truncate₁ =
      (ValueDistribution.valueDivisor (auxF a b c n f) (1 : ℂ)).truncate₁ := by
  ext z
  rw [Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply, S2Finset_def,
    Finset.sum_image (fun _ _ _ _ h ↦ WithTop.coe_eq_coe.mp h),
    Function.locallyFinsuppWithin.truncate_apply, ValueDistribution.valueDivisor_apply,
    valueMultiplicity_auxF_one_eq ha hc hn hsep hf z]
  by_cases hex : ∃ α ∈ (polyP a b c n).roots.toFinset,
      0 < ValueDistribution.valueMultiplicity f (α : WithTop ℂ) z
  · obtain ⟨α₀, hα₀_mem, hα₀_pos⟩ := hex
    have huniq : ∀ α ∈ (polyP a b c n).roots.toFinset, α ≠ α₀ →
        ValueDistribution.valueMultiplicity f (α : WithTop ℂ) z = 0 := fun α _ hne ↦ by
      by_contra hnz
      have hpos := Nat.pos_of_ne_zero hnz
      have heq := ValueDistribution.valueMultiplicity_eq_of_pos_of_pos hf hpos hα₀_pos
      exact hne (WithTop.coe_eq_coe.mp heq)
    have hsum1 : ∑ α ∈ (polyP a b c n).roots.toFinset,
        (ValueDistribution.valueDivisor f (α : WithTop ℂ)).truncate₁ z = 1 := by
      rw [Finset.sum_eq_single α₀]
      · rw [Function.locallyFinsuppWithin.truncate_apply, ValueDistribution.valueDivisor_apply]
        exact min_eq_right (by omega)
      · intro α hα hne
        rw [Function.locallyFinsuppWithin.truncate_apply, ValueDistribution.valueDivisor_apply,
          huniq α hα hne]
        simp
      · intro hnot
        exact absurd hα₀_mem hnot
    have hsum2 : ∑ α ∈ (polyP a b c n).roots.toFinset,
        ValueDistribution.valueMultiplicity f (α : WithTop ℂ) z =
        ValueDistribution.valueMultiplicity f (α₀ : WithTop ℂ) z := by
      rw [Finset.sum_eq_single α₀]
      · intro α hα hne
        exact huniq α hα hne
      · intro hnot
        exact absurd hα₀_mem hnot
    rw [hsum1, hsum2, min_eq_right (by omega)]
  · push Not at hex
    have hzero : ∀ α ∈ (polyP a b c n).roots.toFinset,
        ValueDistribution.valueMultiplicity f (α : WithTop ℂ) z = 0 :=
      fun α hα ↦ Nat.eq_zero_of_le_zero (hex α hα)
    have hsum1 : ∑ α ∈ (polyP a b c n).roots.toFinset,
        (ValueDistribution.valueDivisor f (α : WithTop ℂ)).truncate₁ z = 0 :=
      Finset.sum_eq_zero fun α hα ↦ by
        rw [Function.locallyFinsuppWithin.truncate_apply, ValueDistribution.valueDivisor_apply,
          hzero α hα]
        simp
    have hsum2 : ∑ α ∈ (polyP a b c n).roots.toFinset,
        ValueDistribution.valueMultiplicity f (α : WithTop ℂ) z = 0 :=
      Finset.sum_eq_zero hzero
    rw [hsum1, hsum2]
    simp

/-- Truncated counting sum identity
`∑ α ∈ S2Finset a b c n, truncatedLogCounting f α r = truncatedLogCounting (auxF a b c n f) 1 r`.
-/
theorem sum_truncatedLogCounting_S2Finset_eq {a : ℂ} (ha : a ≠ 0) {b c : ℂ} (hc : c ≠ 0)
    {n : ℕ} (hn : 2 ≤ n) (hsep : (polyP a b c n).Separable) {f : ℂ → ℂ} (hf : Meromorphic f)
    (r : ℝ) :
    ∑ α ∈ S2Finset a b c n, ValueDistribution.truncatedLogCounting f α r =
      ValueDistribution.truncatedLogCounting (auxF a b c n f) (1 : ℂ) r := by
  have hdiv := congrArg (fun D : Function.locallyFinsupp ℂ ℤ ↦ D.logCounting r)
    (sum_truncatedDivisor_S2Finset_eq ha hc hn hsep hf)
  simpa [map_sum, ValueDistribution.logCounting_valueDivisor_truncate₁] using hdiv

private lemma weightedSetPreimage_S2_eq_weightedPreimage_auxF {a : ℂ} (ha : a ≠ 0)
    {b c : ℂ} (hc : c ≠ 0) {n : ℕ} (hn : 2 ≤ n) (hsep : (polyP a b c n).Separable)
    {f : ℂ → ℂ} (hf : Meromorphic f) (k : ℕ∞) :
    ValueDistribution.weightedSetPreimage f (S2 a b c n) k =
      ValueDistribution.weightedPreimage (auxF a b c n f) (1 : ℂ) k := by
  ext ⟨z, j⟩
  rw [ValueDistribution.mem_weightedSetPreimage, ValueDistribution.mem_weightedPreimage,
    ← coe_S2Finset ha b c hn, valueMultiplicity_auxF_one_eq ha hc hn hsep hf z]
  dsimp only
  constructor
  · rintro ⟨w, hw, hj1, hjmin⟩
    simp only [Finset.mem_coe, S2Finset_def, Finset.mem_image, Multiset.mem_toFinset] at hw
    obtain ⟨α, hα, rfl⟩ := hw
    refine ⟨hj1, hjmin.trans (min_le_min_right _ ?_)⟩
    exact_mod_cast Finset.single_le_sum (f := fun β : ℂ ↦
        ValueDistribution.valueMultiplicity f (β : WithTop ℂ) z)
      (fun _ _ ↦ Nat.zero_le _) (Multiset.mem_toFinset.mpr hα)
  · rintro ⟨hj1, hjmin⟩
    have hsum_pos : 0 < ∑ α ∈ (polyP a b c n).roots.toFinset,
        ValueDistribution.valueMultiplicity f (α : WithTop ℂ) z := by
      have h1 : (1 : ℕ∞) ≤ (j : ℕ∞) := by exact_mod_cast hj1
      have h2 : (1 : ℕ∞) ≤
          ((∑ α ∈ (polyP a b c n).roots.toFinset,
            ValueDistribution.valueMultiplicity f (α : WithTop ℂ) z : ℕ) : ℕ∞) :=
        h1.trans (hjmin.trans (min_le_left _ _))
      exact_mod_cast h2
    have hex : ∃ α₀ ∈ (polyP a b c n).roots.toFinset,
        0 < ValueDistribution.valueMultiplicity f (α₀ : WithTop ℂ) z := by
      by_contra! hall
      have h0 : ∑ α ∈ (polyP a b c n).roots.toFinset,
          ValueDistribution.valueMultiplicity f (α : WithTop ℂ) z = 0 :=
        Finset.sum_eq_zero fun α hα ↦ Nat.eq_zero_of_le_zero (hall α hα)
      omega
    obtain ⟨α₀, hα₀, hα₀_pos⟩ := hex
    have hsum_eq : ∑ α ∈ (polyP a b c n).roots.toFinset,
        ValueDistribution.valueMultiplicity f (α : WithTop ℂ) z =
        ValueDistribution.valueMultiplicity f (α₀ : WithTop ℂ) z := by
      rw [Finset.sum_eq_single α₀]
      · intro α _ hne
        by_contra hnz
        have heq := ValueDistribution.valueMultiplicity_eq_of_pos_of_pos hf
          (Nat.pos_of_ne_zero hnz) hα₀_pos
        exact hne (WithTop.coe_eq_coe.mp heq)
      · intro hnot
        exact absurd hα₀ hnot
    refine ⟨(α₀ : WithTop ℂ), ?_, hj1, by rwa [← hsum_eq]⟩
    simp only [Finset.mem_coe, S2Finset_def, Finset.mem_image, Multiset.mem_toFinset]
    exact ⟨α₀, Multiset.mem_toFinset.mp hα₀, rfl⟩

/-- Sharing the set `S2 a b c n` with weight `k` is equivalent to `auxF a b c n f` and
`auxF a b c n g` sharing `1` with weight `k`. -/
theorem shareSetWithWeight_S2_iff_shareValueWithWeight_auxF {a : ℂ} (ha : a ≠ 0) {b c : ℂ}
    (hc : c ≠ 0) {n : ℕ} (hn : 2 ≤ n) (hsep : (polyP a b c n).Separable)
    {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g) (k : ℕ∞) :
    ValueDistribution.ShareSetWithWeight f g (S2 a b c n) k ↔
      ValueDistribution.ShareValueWithWeight (auxF a b c n f) (auxF a b c n g) (1 : ℂ) k := by
  rw [ValueDistribution.shareSetWithWeight_def, ValueDistribution.shareValueWithWeight_def,
    weightedSetPreimage_S2_eq_weightedPreimage_auxF ha hc hn hsep hf k,
    weightedSetPreimage_S2_eq_weightedPreimage_auxF ha hc hn hsep hg k]

/-- Sharing `S1 a b n` with weight `0` (IM) means `f` and `g` have the same union of `0`-points
and `deltaParam a b n`-points. -/
theorem shareSetWithWeight_S1_zero_iff (a b : ℂ) (n : ℕ) (f g : ℂ → ℂ) :
    ValueDistribution.ShareSetWithWeight f g (S1 a b n) 0 ↔
      ∀ z : ℂ,
        (0 < ValueDistribution.valueMultiplicity f 0 z ∨
          0 < ValueDistribution.valueMultiplicity f (deltaParam a b n : ℂ) z) ↔
        (0 < ValueDistribution.valueMultiplicity g 0 z ∨
          0 < ValueDistribution.valueMultiplicity g (deltaParam a b n : ℂ) z) := by
  have hmem : ∀ (u : ℂ → ℂ) (z : ℂ) (j : ℕ),
      (z, j) ∈ ValueDistribution.weightedSetPreimage u (S1 a b n) 0 ↔
        j = 1 ∧ (0 < ValueDistribution.valueMultiplicity u 0 z ∨
          0 < ValueDistribution.valueMultiplicity u (deltaParam a b n : ℂ) z) := by
    intro u z j
    rw [ValueDistribution.mem_weightedSetPreimage]
    simp only [mem_S1_iff, ValueDistribution.mem_weightedPreimage, zero_add, le_min_iff]
    constructor
    · rintro ⟨w, hw, hj1, hjm, hjle1⟩
      have hj_eq : j = 1 := by
        have hle : j ≤ 1 := by exact_mod_cast hjle1
        omega
      subst hj_eq
      refine ⟨rfl, ?_⟩
      rcases hw with rfl | rfl
      · exact Or.inl (by exact_mod_cast hjm)
      · exact Or.inr (by exact_mod_cast hjm)
    · rintro ⟨rfl, hu⟩
      rcases hu with hu0 | hud
      · exact ⟨0, Or.inl rfl, le_rfl, by exact_mod_cast hu0, le_rfl⟩
      · exact ⟨(deltaParam a b n : ℂ), Or.inr rfl, le_rfl, by exact_mod_cast hud, le_rfl⟩
  constructor
  · intro h z
    have hiff := Set.ext_iff.mp h (z, 1)
    simpa [hmem] using hiff
  · intro h
    ext ⟨z, j⟩
    simp only [hmem]
    rw [h z]

/-- Sharing `S3 = {⊤}` with weight `k` is equivalent to sharing `⊤` with weight `k`. -/
theorem shareSetWithWeight_S3_iff (f g : ℂ → ℂ) (k : ℕ∞) :
    ValueDistribution.ShareSetWithWeight f g S3 k ↔
      ValueDistribution.ShareValueWithWeight f g ⊤ k :=
  ValueDistribution.shareSetWithWeight_singleton f g ⊤ k

/-- For `3 ≤ n` and `1 ≤ r`, the weighted combination
`filteredLogCounting f a (· ≤ 1) r / 2 + reducedFilteredLogCounting f a (2 ≤ ·) r +
2 * reducedFilteredLogCounting f a (n + 1 ≤ ·) r` is bounded above by
`(1 / 2 + 1 / (n + 1)) * logCounting f a r`. -/
theorem half_filtered_le_one_add_reduced_ge_two_add_two_mul_ge_succ_le (f : ℂ → ℂ)
    (a : WithTop ℂ) {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : 1 ≤ r) :
    filteredLogCounting f a (· ≤ 1) r / 2 + reducedFilteredLogCounting f a (2 ≤ ·) r +
        2 * reducedFilteredLogCounting f a (n + 1 ≤ ·) r ≤
      (1 / 2 + 1 / ((n : ℝ) + 1)) * logCounting f a r := by
  have hnsmul : ∀ (k : ℕ) (D : Function.locallyFinsupp ℂ ℤ) (z : ℂ),
      (k • D) z = (k : ℤ) * D z := fun k D z ↦ by
    rw [Function.locallyFinsuppWithin.coe_nsmul, Pi.smul_apply, nsmul_eq_mul]
  have hdiv :
      (n + 1) • filterDivisor (valueDivisor f a) (fun _ y ↦ 0 < y ∧ y.toNat ≤ 1) +
        (2 * (n + 1)) • reducedFilterDivisor (valueDivisor f a) (2 ≤ ·) +
        (4 * (n + 1)) • reducedFilterDivisor (valueDivisor f a) (n + 1 ≤ ·) ≤
      (n + 3) • valueDivisor f a := fun z ↦ by
    rw [Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
      Function.locallyFinsuppWithin.coe_add, Pi.add_apply, hnsmul, hnsmul, hnsmul, hnsmul,
      filterDivisor_valueDivisor_apply (P := (· ≤ 1)), reducedFilterDivisor_valueDivisor_apply,
      reducedFilterDivisor_valueDivisor_apply, valueDivisor_apply]
    set m := valueMultiplicity f a z
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · simp [hm0]
    · rcases Nat.eq_or_lt_of_le hmpos with hm1 | hm2
      · have h1 : m = 1 := hm1.symm
        have hn1 : ¬ (2 ≤ 1) := by omega
        have hn2 : ¬ (n + 1 ≤ 1) := by omega
        simp only [h1, Nat.zero_lt_one, le_refl, and_self, ↓reduceIte, hn1, and_false, hn2,
          mul_one, mul_zero, add_zero, Nat.cast_one]
        omega
      · have hle1 : ¬ (m ≤ 1) := by omega
        have hge2 : 2 ≤ m := hm2
        by_cases hmn : n + 1 ≤ m
        · simp only [hmpos, hle1, and_false, ↓reduceIte, hge2, and_self, hmn, mul_zero,
            zero_add, mul_one]
          have hnat : 2 * (n + 1) + 4 * (n + 1) ≤ (n + 3) * m := by nlinarith
          exact_mod_cast hnat
        · simp only [hmpos, hle1, and_false, ↓reduceIte, hge2, and_self, hmn, mul_zero,
            add_zero, mul_one, zero_add]
          have hnat : 2 * (n + 1) ≤ (n + 3) * m := by nlinarith
          exact_mod_cast hnat
  have hlog := Function.locallyFinsuppWithin.logCounting_le hdiv hr
  simp only [map_add, map_nsmul, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul,
    logCounting_valueDivisor] at hlog
  change ((n + 1 : ℕ) : ℝ) * filteredLogCounting f a (· ≤ 1) r +
      ((2 * (n + 1) : ℕ) : ℝ) * reducedFilteredLogCounting f a (2 ≤ ·) r +
      ((4 * (n + 1) : ℕ) : ℝ) * reducedFilteredLogCounting f a (n + 1 ≤ ·) r ≤
    ((n + 3 : ℕ) : ℝ) * logCounting f a r at hlog
  push_cast at hlog
  have hden : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  have hscaled :
      (2 * ((n : ℝ) + 1)) * (filteredLogCounting f a (· ≤ 1) r / 2 +
        reducedFilteredLogCounting f a (2 ≤ ·) r +
        2 * reducedFilteredLogCounting f a (n + 1 ≤ ·) r) ≤
      (2 * ((n : ℝ) + 1)) * ((1 / 2 + 1 / ((n : ℝ) + 1)) * logCounting f a r) := by
    have hlhs :
        (2 * ((n : ℝ) + 1)) * (filteredLogCounting f a (· ≤ 1) r / 2 +
          reducedFilteredLogCounting f a (2 ≤ ·) r +
          2 * reducedFilteredLogCounting f a (n + 1 ≤ ·) r) =
        ((n : ℝ) + 1) * filteredLogCounting f a (· ≤ 1) r +
          2 * ((n : ℝ) + 1) * reducedFilteredLogCounting f a (2 ≤ ·) r +
          4 * ((n : ℝ) + 1) * reducedFilteredLogCounting f a (n + 1 ≤ ·) r := by ring
    have hrhs :
        (2 * ((n : ℝ) + 1)) * ((1 / 2 + 1 / ((n : ℝ) + 1)) * logCounting f a r) =
          ((n : ℝ) + 3) * logCounting f a r := by
      have hn0 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hn0]; ring
    linarith
  exact le_of_mul_le_mul_left hscaled hden

end AuxiliaryFunctions

end Papers.arxiv_2005_05780
