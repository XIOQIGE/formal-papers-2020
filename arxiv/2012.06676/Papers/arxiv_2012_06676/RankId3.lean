module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Garvan, "A new approach to the Dyson
   rank conjectures", arXiv:2012.06676, https://arxiv.org/abs/2012.06676, DOI:
   https://doi.org/10.1007/s11139-021-00530-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_06676.Defs

import Mathlib.Algebra.Polynomial.Roots
import Papers.arxiv_2012_06676.AppellLerchBasic
import Papers.arxiv_2012_06676.AppellLerchRank
import Papers.arxiv_2012_06676.HickersonMortenson
import Papers.arxiv_2012_06676.JbaPowerSeries
import Papers.arxiv_2012_06676.RankGenFuncBasic
import Papers.arxiv_2012_06676.RankLambert

/-!
# Hecke–Rogers Dyson Rank Identity (`eq:rankid3`) and Rogers's Identity (`eq:HRE12`)

This module proves Garvan's third Hecke–Rogers double-sum identity for the Dyson rank generating
function $R(z; q)$ (`thm:rankids`, Eq. `(eq:rankid3)`) in both analytic and formal power series
forms, together with its $z = 1$ specialization yielding L. J. Rogers's Hecke–Rogers identity
for $(q; q)_\infty^2$ (Eqs. `(eq:HReta2)` and `(eq:HRE12)`), from Frank Garvan's paper
*"A new approach to the Dyson rank conjectures"* (`arXiv:2012.06676`). All proofs use standard
Lean axioms only.

## Main definitions and results

* `heckeVInt`, `heckeV`: the quadratic exponent $\frac{1}{2}(n^2 - 3j^2 + n - j)$ appearing in
  Garvan's Hecke–Rogers series.
* `eq_fHRid`: reindexing of $f_{1,2,1}(z^{-1} q, z^{-2} q, q) + z f_{1,2,1}(z q, z^2 q, q)$ as a
  Hecke–Rogers double sum (Eq. `(eq:fHRid)`).
* `eq_fgjzmid`: expression of the same combination in terms of $j(z^2; q)$ and two base-$q^3$
  Appell–Lerch sums via Hickerson–Mortenson's theorem and Lemma `lem:jzqm` (Eq. `(eq:fgjzmid)`).
* `rankid3_analytic`: analytic form of Eq. `(eq:rankid3)` on $\{0 < |q| < 1\}$.
* `rankid3_ps`: formal power series form of Eq. `(eq:rankid3)` in
  $\mathbb{C}\llbracket X \rrbracket$ for all $z \in \mathbb{C}^\times$.
* `eq_HRE12`: L. J. Rogers's Hecke–Rogers identity for $(X; X)_\infty^2$ (Eq. `(eq:HRE12)`).
-/

namespace Papers.arxiv_2012_06676

open scoped BigOperators PowerSeries.WithPiTopology
open Complex Filter PowerSeries Topology

public section

/-! ### Section 1: Hecke–Rogers Quadratic Exponent `heckeV` -/

/-- Signed Hecke–Rogers quadratic exponent $(n^2 - 3 j^2 + n - j) / 2$. -/
def heckeVInt (n j : ℤ) : ℤ :=
  (n ^ 2 - 3 * j ^ 2 + n - j) / 2

theorem heckeVInt_def (n j : ℤ) :
    heckeVInt n j = (n ^ 2 - 3 * j ^ 2 + n - j) / 2 := by rfl

/-- Natural-number Hecke–Rogers quadratic exponent $\frac{1}{2}(n^2 - 3 j^2 + n - j)$
for $n \in \mathbb{N}$ and $|j| \le \lfloor n / 2 \rfloor$. -/
def heckeV (n : ℕ) (j : ℤ) : ℕ :=
  (heckeVInt (n : ℤ) j).toNat

theorem heckeV_def (n : ℕ) (j : ℤ) :
    heckeV n j = (heckeVInt (n : ℤ) j).toNat := by rfl

@[simp]
theorem heckeV_zero_zero : heckeV 0 0 = 0 := by
  simp [heckeV_def, heckeVInt_def]

theorem two_mul_heckeVInt (n j : ℤ) :
    2 * heckeVInt n j = n ^ 2 - 3 * j ^ 2 + n - j := by
  rw [heckeVInt_def]
  rcases Int.even_or_odd n with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases Int.even_or_odd j with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · have h : (a + a) ^ 2 - 3 * (b + b) ^ 2 + (a + a) - (b + b) =
        2 * (2 * a ^ 2 - 6 * b ^ 2 + a - b) := by ring
    omega
  · have h : (a + a) ^ 2 - 3 * (2 * b + 1) ^ 2 + (a + a) - (2 * b + 1) =
        2 * (2 * a ^ 2 - 6 * b ^ 2 - 7 * b + a - 2) := by ring
    omega
  · have h : (2 * a + 1) ^ 2 - 3 * (b + b) ^ 2 + (2 * a + 1) - (b + b) =
        2 * (2 * a ^ 2 + 3 * a - 6 * b ^ 2 - b + 1) := by ring
    omega
  · have h : (2 * a + 1) ^ 2 - 3 * (2 * b + 1) ^ 2 + (2 * a + 1) - (2 * b + 1) =
        2 * (2 * a ^ 2 + 3 * a - 6 * b ^ 2 - 7 * b - 1) := by ring
    omega

theorem heckeVInt_lower_bound {n : ℕ} {j : ℤ}
    (hj : j ∈ Finset.Icc (-((n / 2 : ℕ) : ℤ)) ((n / 2 : ℕ) : ℤ)) :
    (n : ℤ) ^ 2 + 2 * (n : ℤ) ≤ 8 * heckeVInt (n : ℤ) j := by
  rw [Finset.mem_Icc] at hj
  have h2j_le : 2 * j ≤ (n : ℤ) := by omega
  have h2j_ge : -(n : ℤ) ≤ 2 * j := by omega
  have hsq : 4 * j ^ 2 ≤ (n : ℤ) ^ 2 := by nlinarith
  have htwo := two_mul_heckeVInt (n : ℤ) j
  nlinarith

theorem heckeVInt_nonneg {n : ℕ} {j : ℤ}
    (hj : j ∈ Finset.Icc (-((n / 2 : ℕ) : ℤ)) ((n / 2 : ℕ) : ℤ)) :
    0 ≤ heckeVInt (n : ℤ) j := by
  have h := heckeVInt_lower_bound hj
  have hn : (0 : ℤ) ≤ (n : ℤ) ^ 2 + 2 * (n : ℤ) := by positivity
  linarith

theorem heckeV_cast {n : ℕ} {j : ℤ}
    (hj : j ∈ Finset.Icc (-((n / 2 : ℕ) : ℤ)) ((n / 2 : ℕ) : ℤ)) :
    (heckeV n j : ℤ) = heckeVInt (n : ℤ) j := by
  rw [heckeV_def, Int.toNat_of_nonneg (heckeVInt_nonneg hj)]

theorem heckeV_lower_bound {n : ℕ} {j : ℤ}
    (hj : j ∈ Finset.Icc (-((n / 2 : ℕ) : ℤ)) ((n / 2 : ℕ) : ℤ)) :
    n ^ 2 + 2 * n ≤ 8 * heckeV n j := by
  have h := heckeVInt_lower_bound hj
  rw [← heckeV_cast hj] at h
  exact_mod_cast h

theorem heckeV_pos {n : ℕ} (hn : 0 < n) {j : ℤ}
    (hj : j ∈ Finset.Icc (-((n / 2 : ℕ) : ℤ)) ((n / 2 : ℕ) : ℤ)) :
    0 < heckeV n j := by
  have h := heckeV_lower_bound hj
  nlinarith

/-! ### Section 2: Reindexing `heckeF 1 2 1` and Proof of Eq. `(eq:fHRid)` -/

private abbrev heckeIdx (n : ℕ) : Finset ℤ :=
  Finset.Icc (-((n / 2 : ℕ) : ℤ)) ((n / 2 : ℕ) : ℤ)

private abbrev heckePosIdx (n : ℕ) : Finset ℤ :=
  Finset.Icc (0 : ℤ) ((n / 2 : ℕ) : ℤ)

private abbrev heckeNegIdx (n : ℕ) : Finset ℤ :=
  Finset.Icc (-((n / 2 : ℕ) : ℤ)) (-1 : ℤ)

private lemma heckeIdx_eq_union (n : ℕ) :
    heckeIdx n = heckeNegIdx n ∪ heckePosIdx n := by
  ext j
  simp only [heckeIdx, heckeNegIdx, heckePosIdx, Finset.mem_union, Finset.mem_Icc]
  omega

private lemma heckeIdx_disjoint (n : ℕ) :
    Disjoint (heckeNegIdx n) (heckePosIdx n) := by
  rw [Finset.disjoint_left]
  intro j h1 h2
  simp only [heckeNegIdx, heckePosIdx, Finset.mem_Icc] at h1 h2
  omega

private lemma heckePosIdx_subset (n : ℕ) : heckePosIdx n ⊆ heckeIdx n := by
  rw [heckeIdx_eq_union]
  exact Finset.subset_union_right

private lemma heckeNegIdx_subset (n : ℕ) : heckeNegIdx n ⊆ heckeIdx n := by
  rw [heckeIdx_eq_union]
  exact Finset.subset_union_left

private lemma summable_norm_hecke_sigma {q : ℂ} (hq1 : ‖q‖ < 1) (B : ℝ) (hB : 0 ≤ B) :
    Summable fun p : Σ n : ℕ, { j : ℤ // j ∈ heckeIdx n } =>
      B ^ p.1 * ‖q‖ ^ heckeV p.1 p.2.1 := by
  have hq0 : 0 ≤ ‖q‖ := norm_nonneg q
  have hB1 : 0 < max 1 B := lt_of_lt_of_le zero_lt_one (le_max_left 1 B)
  have htend : Tendsto (fun k : ℕ => ‖q‖ ^ k * (2 * max 1 B)) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (2 * max 1 B)
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htend (1 / 2) (by norm_num)).imp
    fun K hK => hK K le_rfl
  have hKb : ‖q‖ ^ K * (2 * max 1 B) ≤ 1 / 2 := by
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (pow_nonneg hq0 K) (by positivity))] at hK
    exact hK.le
  rw [summable_sigma_of_nonneg fun p => mul_nonneg (pow_nonneg hB p.1) (pow_nonneg hq0 _)]
  refine ⟨fun n => (hasSum_fintype _).summable, ?_⟩
  have hgeom : Summable fun n : ℕ => (1 / 2 : ℝ) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  rw [← summable_nat_add_iff (8 * K + 1)]
  refine (hgeom.comp_injective (add_left_injective (8 * K + 1))).of_nonneg_of_le
    (fun n => tsum_nonneg fun j => mul_nonneg (pow_nonneg hB _) (pow_nonneg hq0 _)) fun n => ?_
  dsimp only [Function.comp_apply]
  set m : ℕ := n + (8 * K + 1)
  have hm_card : ((heckeIdx m).card : ℝ) ≤ (2 : ℝ) ^ m := by
    have hcard : (heckeIdx m).card ≤ m + 1 := by
      rw [heckeIdx, Int.card_Icc]
      omega
    have hpow : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
    exact_mod_cast le_trans hcard hpow
  have hterm : ∀ j : { j : ℤ // j ∈ heckeIdx m },
      B ^ m * ‖q‖ ^ heckeV m j.1 ≤ (max 1 B) ^ m * ‖q‖ ^ (K * m) := by
    intro j
    have hlb := heckeV_lower_bound j.2
    have hm_ge : 8 * K ≤ m := by omega
    have hKm : K * m ≤ heckeV m j.1 := by nlinarith
    exact mul_le_mul (pow_le_pow_left₀ hB (le_max_right 1 B) m)
      (pow_le_pow_of_le_one hq0 hq1.le hKm) (pow_nonneg hq0 _) (pow_nonneg hB1.le m)
  rw [tsum_fintype]
  calc ∑ j : { j : ℤ // j ∈ heckeIdx m }, B ^ m * ‖q‖ ^ heckeV m j.1
      ≤ ∑ _j : { j : ℤ // j ∈ heckeIdx m }, (max 1 B) ^ m * ‖q‖ ^ (K * m) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = ((heckeIdx m).card : ℝ) * ((max 1 B) ^ m * ‖q‖ ^ (K * m)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ m * ((max 1 B) ^ m * ‖q‖ ^ (K * m)) :=
        mul_le_mul_of_nonneg_right hm_card (mul_nonneg (pow_nonneg hB1.le m) (pow_nonneg hq0 _))
    _ = (‖q‖ ^ K * (2 * max 1 B)) ^ m := by
        rw [pow_mul, mul_pow, mul_pow]; ring
    _ ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) hKb m

private def heckePosEquiv :
    (Σ n : ℕ, { j : ℤ // j ∈ heckePosIdx n }) ≃ ℕ × ℕ where
  toFun p := (p.1 - 2 * p.2.1.toNat, p.2.1.toNat)
  invFun rs :=
    ⟨rs.1 + 2 * rs.2, ⟨(rs.2 : ℤ), by
      simp only [heckePosIdx, Finset.mem_Icc]
      omega⟩⟩
  left_inv p := by
    rcases p with ⟨n, ⟨j, hj⟩⟩
    have hj' := Finset.mem_Icc.mp hj
    have hj_nat : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj'.1
    have aux : ∀ (m : ℕ) (_ : m = n) (k : ℤ) (hk : k ∈ heckePosIdx m) (_ : k = j),
        (⟨m, ⟨k, hk⟩⟩ : Σ n : ℕ, { j : ℤ // j ∈ heckePosIdx n }) = ⟨n, ⟨j, hj⟩⟩ := by
      rintro _ rfl _ _ rfl; rfl
    exact aux _ (by dsimp only; omega) _ _ hj_nat
  right_inv rs := by
    rcases rs with ⟨r, s⟩
    ext <;> simp

private def heckeNegEquiv :
    (Σ n : ℕ, { j : ℤ // j ∈ heckeNegIdx n }) ≃ ℕ × ℕ where
  toFun p := (p.1 - 2 * (-p.2.1 - 1).toNat - 2, (-p.2.1 - 1).toNat)
  invFun ab :=
    ⟨ab.1 + 2 * ab.2 + 2, ⟨-((ab.2 : ℤ) + 1), by
      simp only [heckeNegIdx, Finset.mem_Icc]
      omega⟩⟩
  left_inv p := by
    rcases p with ⟨n, ⟨j, hj⟩⟩
    have hj' := Finset.mem_Icc.mp hj
    have hb_nat : ((-j - 1).toNat : ℤ) = -j - 1 := Int.toNat_of_nonneg (by omega)
    have aux : ∀ (m : ℕ) (_ : m = n) (k : ℤ) (hk : k ∈ heckeNegIdx m) (_ : k = j),
        (⟨m, ⟨k, hk⟩⟩ : Σ n : ℕ, { j : ℤ // j ∈ heckeNegIdx n }) = ⟨n, ⟨j, hj⟩⟩ := by
      rintro _ rfl _ _ rfl; rfl
    exact aux _ (by dsimp only; omega) _ _ (by dsimp only; omega)
  right_inv ab := by
    rcases ab with ⟨a, b⟩
    ext
    · dsimp only
      have h1 : (-(-((b : ℤ) + 1)) - 1).toNat = b := by omega
      rw [h1]
      omega
    · dsimp only
      omega

private def sameSignEquiv :
    (ℕ × ℕ) ⊕ (ℕ × ℕ) ≃ { p : ℤ × ℤ // sgInt p.1 = sgInt p.2 } where
  toFun s := match s with
    | Sum.inl (r, s) => ⟨((r : ℤ), (s : ℤ)), by simp [sgInt_of_nonneg]⟩
    | Sum.inr (a, b) => ⟨(-(a : ℤ) - 1, -(b : ℤ) - 1), by
        rw [sgInt_of_neg (by omega), sgInt_of_neg (by omega)]⟩
  invFun p :=
    if 0 ≤ p.1.1 then
      Sum.inl (p.1.1.toNat, p.1.2.toNat)
    else
      Sum.inr ((-p.1.1 - 1).toNat, (-p.1.2 - 1).toNat)
  left_inv s := by
    cases s with
    | inl rs =>
      rcases rs with ⟨r, s⟩
      simp
    | inr ab =>
      rcases ab with ⟨a, b⟩
      have hneg : ¬ (0 : ℤ) ≤ -(a : ℤ) - 1 := by omega
      simp only [hneg, ↓reduceIte]
      congr 1
      ext <;> dsimp only <;> omega
  right_inv p := by
    rcases p with ⟨⟨r, s⟩, hsg⟩
    by_cases hr : 0 ≤ r
    · have hs : 0 ≤ s := by
        by_contra hns
        rw [sgInt_of_nonneg hr, sgInt_of_neg (not_le.mp hns)] at hsg
        omega
      simp only [hr, ↓reduceIte]
      apply Subtype.ext
      ext <;> dsimp only <;> omega
    · have hs : s < 0 := by
        by_contra hns
        rw [sgInt_of_neg (not_le.mp hr), sgInt_of_nonneg (not_lt.mp hns)] at hsg
        omega
      simp only [hr, ↓reduceIte]
      apply Subtype.ext
      ext <;> dsimp only <;> omega

private lemma two_mul_tri_int (n : ℤ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have : (k + k) * (k + k - 1) = 2 * (k * (2 * k - 1)) := by ring
    omega
  · have : (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) := by ring
    omega

private lemma neg_one_zpow_eq_of_even_sub {a b : ℤ} (h : Even (a - b)) :
    (-1 : ℂ) ^ a = (-1 : ℂ) ^ b := by
  obtain ⟨k, hk⟩ := h
  have ha : a = b + 2 * k := by omega
  rw [ha, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]
  norm_num

private lemma heckeF_121_pos_term {w q : ℂ} (hq0 : q ≠ 0) (r s : ℕ) :
    (sgInt (r : ℤ) : ℂ) * (-1 : ℂ) ^ ((r : ℤ) + (s : ℤ)) * (w * q) ^ (r : ℤ) *
        (w ^ 2 * q) ^ (s : ℤ) *
        q ^ ((1 : ℤ) * ((r : ℤ) * ((r : ℤ) - 1) / 2) + (2 : ℤ) * (r : ℤ) * (s : ℤ) +
          (1 : ℤ) * ((s : ℤ) * ((s : ℤ) - 1) / 2)) =
      (-1 : ℂ) ^ (((r + 2 * s : ℕ) : ℤ) + (s : ℤ)) * w ^ ((r + 2 * s : ℕ) : ℤ) *
        q ^ heckeV (r + 2 * s) (s : ℤ) := by
  have hj : (s : ℤ) ∈ heckeIdx (r + 2 * s) := by
    simp only [heckeIdx, Finset.mem_Icc]; omega
  rw [sgInt_of_nonneg (Int.natCast_nonneg r), Int.cast_one, one_mul]
  have hsign : (-1 : ℂ) ^ ((r : ℤ) + (s : ℤ)) =
      (-1 : ℂ) ^ (((r + 2 * s : ℕ) : ℤ) + (s : ℤ)) :=
    neg_one_zpow_eq_of_even_sub ⟨-(s : ℤ), by push_cast; ring⟩
  have hr2 := two_mul_tri_int (r : ℤ)
  have hs2 := two_mul_tri_int (s : ℤ)
  set E : ℤ := (1 : ℤ) * ((r : ℤ) * ((r : ℤ) - 1) / 2) + (2 : ℤ) * (r : ℤ) * (s : ℤ) +
    (1 : ℤ) * ((s : ℤ) * ((s : ℤ) - 1) / 2)
  have hqexp : (r : ℤ) + (s : ℤ) + E = (heckeV (r + 2 * s) (s : ℤ) : ℤ) := by
    rw [heckeV_cast hj]
    have htwo := two_mul_heckeVInt ((r + 2 * s : ℕ) : ℤ) (s : ℤ)
    push_cast at htwo ⊢
    linarith
  have hqpow : q ^ (r : ℤ) * q ^ (s : ℤ) * q ^ E = q ^ heckeV (r + 2 * s) (s : ℤ) := by
    rw [← zpow_add₀ hq0, ← zpow_add₀ hq0, hqexp, zpow_natCast]
  have hwpow : w ^ (r : ℤ) * (w ^ 2) ^ (s : ℤ) = w ^ ((r + 2 * s : ℕ) : ℤ) := by
    rw [zpow_natCast, zpow_natCast, zpow_natCast, ← pow_mul, ← pow_add]
  rw [hsign, mul_zpow, mul_zpow]
  calc (-1 : ℂ) ^ (((r + 2 * s : ℕ) : ℤ) + (s : ℤ)) * (w ^ (r : ℤ) * q ^ (r : ℤ)) *
          ((w ^ 2) ^ (s : ℤ) * q ^ (s : ℤ)) * q ^ E
      = (-1 : ℂ) ^ (((r + 2 * s : ℕ) : ℤ) + (s : ℤ)) * (w ^ (r : ℤ) * (w ^ 2) ^ (s : ℤ)) *
          (q ^ (r : ℤ) * q ^ (s : ℤ) * q ^ E) := by ring
    _ = (-1 : ℂ) ^ (((r + 2 * s : ℕ) : ℤ) + (s : ℤ)) * w ^ ((r + 2 * s : ℕ) : ℤ) *
          q ^ heckeV (r + 2 * s) (s : ℤ) := by rw [hwpow, hqpow]

private lemma heckeF_121_neg_term {w q : ℂ} (hq0 : q ≠ 0) (hw0 : w ≠ 0) (a b : ℕ) :
    (sgInt (-(a : ℤ) - 1) : ℂ) * (-1 : ℂ) ^ ((-(a : ℤ) - 1) + (-(b : ℤ) - 1)) *
        (w * q) ^ (-(a : ℤ) - 1) * (w ^ 2 * q) ^ (-(b : ℤ) - 1) *
        q ^ ((1 : ℤ) * ((-(a : ℤ) - 1) * (-(a : ℤ) - 1 - 1) / 2) +
          (2 : ℤ) * (-(a : ℤ) - 1) * (-(b : ℤ) - 1) +
          (1 : ℤ) * ((-(b : ℤ) - 1) * (-(b : ℤ) - 1 - 1) / 2)) =
      (-1 : ℂ) ^ (((a + 2 * b + 2 : ℕ) : ℤ) + -((b : ℤ) + 1)) *
        w ^ (-(((a + 2 * b + 2 : ℕ) : ℤ) + 1)) *
        q ^ heckeV (a + 2 * b + 2) (-((b : ℤ) + 1)) := by
  have hj : -((b : ℤ) + 1) ∈ heckeIdx (a + 2 * b + 2) := by
    simp only [heckeIdx, Finset.mem_Icc]; omega
  rw [sgInt_of_neg (by omega), Int.cast_neg, Int.cast_one]
  set r : ℤ := -(a : ℤ) - 1
  set s : ℤ := -(b : ℤ) - 1
  have hsign : (-1 : ℂ) * (-1 : ℂ) ^ (r + s) =
      (-1 : ℂ) ^ (((a + 2 * b + 2 : ℕ) : ℤ) + -((b : ℤ) + 1)) := by
    have h1 : (-1 : ℂ) ^ (1 + (r + s)) = (-1 : ℂ) * (-1 : ℂ) ^ (r + s) := by
      rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one]
    rw [← h1]
    exact neg_one_zpow_eq_of_even_sub ⟨-(a : ℤ) - (b : ℤ) - 1, by
      simp only [r, s]; push_cast; ring⟩
  have hr2 := two_mul_tri_int r
  have hs2 := two_mul_tri_int s
  set E : ℤ := (1 : ℤ) * (r * (r - 1) / 2) + (2 : ℤ) * r * s + (1 : ℤ) * (s * (s - 1) / 2)
  have hqexp : r + s + E = (heckeV (a + 2 * b + 2) (-((b : ℤ) + 1)) : ℤ) := by
    rw [heckeV_cast hj]
    have htwo := two_mul_heckeVInt ((a + 2 * b + 2 : ℕ) : ℤ) (-((b : ℤ) + 1))
    simp only [r, s] at hr2 hs2 ⊢
    push_cast at htwo ⊢
    linarith
  have hqpow : q ^ r * q ^ s * q ^ E = q ^ heckeV (a + 2 * b + 2) (-((b : ℤ) + 1)) := by
    rw [← zpow_add₀ hq0, ← zpow_add₀ hq0, hqexp, zpow_natCast]
  have hwpow : w ^ r * (w ^ 2) ^ s = w ^ (-(((a + 2 * b + 2 : ℕ) : ℤ) + 1)) := by
    have hw2 : (w ^ 2) ^ s = w ^ (2 * s) := by rw [← zpow_natCast w 2, ← zpow_mul]; rfl
    have hwexp : r + 2 * s = -(((a + 2 * b + 2 : ℕ) : ℤ) + 1) := by
      simp only [r, s]; push_cast; ring
    rw [hw2, ← zpow_add₀ hw0, hwexp]
  rw [mul_zpow, mul_zpow]
  calc (-1 : ℂ) * (-1 : ℂ) ^ (r + s) * (w ^ r * q ^ r) * ((w ^ 2) ^ s * q ^ s) * q ^ E
      = ((-1 : ℂ) * (-1 : ℂ) ^ (r + s)) * (w ^ r * (w ^ 2) ^ s) *
          (q ^ r * q ^ s * q ^ E) := by ring
    _ = (-1 : ℂ) ^ (((a + 2 * b + 2 : ℕ) : ℤ) + -((b : ℤ) + 1)) *
          w ^ (-(((a + 2 * b + 2 : ℕ) : ℤ) + 1)) *
          q ^ heckeV (a + 2 * b + 2) (-((b : ℤ) + 1)) := by rw [hsign, hwpow, hqpow]

private lemma summable_hecke_pos_sigma {w q : ℂ} (hq1 : ‖q‖ < 1) :
    Summable fun p : Σ n : ℕ, { j : ℤ // j ∈ heckePosIdx n } =>
      (-1 : ℂ) ^ ((p.1 : ℤ) + p.2.1) * w ^ (p.1 : ℤ) * q ^ heckeV p.1 p.2.1 := by
  let ι : (Σ n : ℕ, { j : ℤ // j ∈ heckePosIdx n }) →
      (Σ n : ℕ, { j : ℤ // j ∈ heckeIdx n }) :=
    fun p => ⟨p.1, ⟨p.2.1, heckePosIdx_subset p.1 p.2.2⟩⟩
  have hι : Function.Injective ι := by
    rintro ⟨n₁, ⟨j₁, hj₁⟩⟩ ⟨n₂, ⟨j₂, hj₂⟩⟩ h
    cases h
    rfl
  refine ((summable_norm_hecke_sigma hq1 ‖w‖ (norm_nonneg w)).comp_injective hι).of_norm_bounded
    fun p => ?_
  dsimp only [Function.comp_apply, ι]
  rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
    norm_zpow, zpow_natCast, norm_pow]

private lemma summable_hecke_neg_sigma {w q : ℂ} (hq1 : ‖q‖ < 1) :
    Summable fun p : Σ n : ℕ, { j : ℤ // j ∈ heckeNegIdx n } =>
      (-1 : ℂ) ^ ((p.1 : ℤ) + p.2.1) * w ^ (-((p.1 : ℤ) + 1)) * q ^ heckeV p.1 p.2.1 := by
  let ι : (Σ n : ℕ, { j : ℤ // j ∈ heckeNegIdx n }) →
      (Σ n : ℕ, { j : ℤ // j ∈ heckeIdx n }) :=
    fun p => ⟨p.1, ⟨p.2.1, heckeNegIdx_subset p.1 p.2.2⟩⟩
  have hι : Function.Injective ι := by
    rintro ⟨n₁, ⟨j₁, hj₁⟩⟩ ⟨n₂, ⟨j₂, hj₂⟩⟩ h
    cases h
    rfl
  refine (((summable_norm_hecke_sigma hq1 ‖w‖⁻¹ (inv_nonneg.mpr (norm_nonneg w))).mul_left
    ‖w‖⁻¹).comp_injective hι).of_norm_bounded fun p => ?_
  dsimp only [Function.comp_apply, ι]
  rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
    norm_zpow, zpow_neg, ← inv_zpow, norm_pow,
    show ((p.1 : ℤ) + 1) = ((p.1 + 1 : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast, pow_succ']
  linarith [le_refl (‖w‖⁻¹ * (‖w‖⁻¹ ^ p.1 * ‖q‖ ^ heckeV p.1 p.2.1))]

private lemma tsum_subtype_ite {α : Type*} (P : α → Prop) [DecidablePred P] (f : α → ℂ) :
    (∑' x : { x // P x }, f x.1) = ∑' x : α, if P x then f x else 0 := by
  let e : { x // P x } ≃ ↑({ x | P x } : Set α) := Equiv.subtypeEquivRight fun _ => by simp
  have he : (∑' x : { x // P x }, f x.1) = ∑' x : ↑({ x | P x } : Set α), f x.1 := by
    simpa [e] using e.tsum_eq fun x => f x.1
  rw [he, tsum_subtype { x | P x } f]
  refine tsum_congr fun x => by simp [Set.indicator]

private noncomputable def heckeF121Term (w q : ℂ) (p : ℤ × ℤ) : ℂ :=
  (sgInt p.1 : ℂ) * (-1 : ℂ) ^ (p.1 + p.2) * (w * q) ^ p.1 * (w ^ 2 * q) ^ p.2 *
    q ^ ((1 : ℤ) * (p.1 * (p.1 - 1) / 2) + (2 : ℤ) * p.1 * p.2 +
      (1 : ℤ) * (p.2 * (p.2 - 1) / 2))

private lemma heckeF_121_split {w q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hw0 : w ≠ 0) :
    heckeF 1 2 1 (w * q) (w ^ 2 * q) q =
      (∑' n : ℕ, ∑ j ∈ heckePosIdx n,
        (-1 : ℂ) ^ ((n : ℤ) + j) * w ^ (n : ℤ) * q ^ heckeV n j) +
      (∑' n : ℕ, ∑ j ∈ heckeNegIdx n,
        (-1 : ℂ) ^ ((n : ℤ) + j) * w ^ (-((n : ℤ) + 1)) * q ^ heckeV n j) := by
  rw [heckeF_def]
  have hsub : (∑' p : ℤ × ℤ, if sgInt p.1 = sgInt p.2 then heckeF121Term w q p else 0) =
      ∑' p : { p : ℤ × ℤ // sgInt p.1 = sgInt p.2 }, heckeF121Term w q p.1 :=
    (tsum_subtype_ite (fun p : ℤ × ℤ => sgInt p.1 = sgInt p.2) (heckeF121Term w q)).symm
  have hcast : (∑' p : ℤ × ℤ,
      if sgInt p.1 = sgInt p.2 then
        (sgInt p.1 : ℂ) * (-1 : ℂ) ^ (p.1 + p.2) * (w * q) ^ p.1 * (w ^ 2 * q) ^ p.2 *
          q ^ (((1 : ℕ) : ℤ) * (p.1 * (p.1 - 1) / 2) + ((2 : ℕ) : ℤ) * p.1 * p.2 +
            ((1 : ℕ) : ℤ) * (p.2 * (p.2 - 1) / 2))
      else 0) =
      ∑' p : ℤ × ℤ, if sgInt p.1 = sgInt p.2 then heckeF121Term w q p else 0 := by
    refine tsum_congr fun p => ?_
    simp only [heckeF121Term, Nat.cast_one, Nat.cast_ofNat]
  rw [hcast, hsub, ← sameSignEquiv.tsum_eq fun p => heckeF121Term w q p.1]
  have hpos_eq : ∀ rs : ℕ × ℕ,
      heckeF121Term w q (sameSignEquiv (Sum.inl rs)).1 =
        (-1 : ℂ) ^ (((heckePosEquiv.symm rs).1 : ℤ) + (heckePosEquiv.symm rs).2.1) *
          w ^ ((heckePosEquiv.symm rs).1 : ℤ) *
          q ^ heckeV (heckePosEquiv.symm rs).1 (heckePosEquiv.symm rs).2.1 := by
    rintro ⟨r, s⟩
    exact heckeF_121_pos_term hq0 r s
  have hneg_eq : ∀ ab : ℕ × ℕ,
      heckeF121Term w q (sameSignEquiv (Sum.inr ab)).1 =
        (-1 : ℂ) ^ (((heckeNegEquiv.symm ab).1 : ℤ) + (heckeNegEquiv.symm ab).2.1) *
          w ^ (-(((heckeNegEquiv.symm ab).1 : ℤ) + 1)) *
          q ^ heckeV (heckeNegEquiv.symm ab).1 (heckeNegEquiv.symm ab).2.1 := by
    rintro ⟨a, b⟩
    exact heckeF_121_neg_term hq0 hw0 a b
  have hsum_pos_sig := summable_hecke_pos_sigma (w := w) hq1
  have hsum_neg_sig := summable_hecke_neg_sigma (w := w) hq1
  have hsum_pos : Summable fun rs : ℕ × ℕ => heckeF121Term w q (sameSignEquiv (Sum.inl rs)).1 :=
    (hsum_pos_sig.comp_injective heckePosEquiv.symm.injective).congr fun rs => (hpos_eq rs).symm
  have hsum_neg : Summable fun ab : ℕ × ℕ => heckeF121Term w q (sameSignEquiv (Sum.inr ab)).1 :=
    (hsum_neg_sig.comp_injective heckeNegEquiv.symm.injective).congr fun ab => (hneg_eq ab).symm
  rw [Summable.tsum_sum (f := fun x => heckeF121Term w q (sameSignEquiv x).1) hsum_pos hsum_neg]
  congr 1
  · calc (∑' rs : ℕ × ℕ, heckeF121Term w q (sameSignEquiv (Sum.inl rs)).1)
        = ∑' rs : ℕ × ℕ,
            (-1 : ℂ) ^ (((heckePosEquiv.symm rs).1 : ℤ) + (heckePosEquiv.symm rs).2.1) *
              w ^ ((heckePosEquiv.symm rs).1 : ℤ) *
              q ^ heckeV (heckePosEquiv.symm rs).1 (heckePosEquiv.symm rs).2.1 :=
          tsum_congr hpos_eq
      _ = ∑' p : Σ n : ℕ, { j : ℤ // j ∈ heckePosIdx n },
            (-1 : ℂ) ^ ((p.1 : ℤ) + p.2.1) * w ^ (p.1 : ℤ) * q ^ heckeV p.1 p.2.1 :=
          heckePosEquiv.symm.tsum_eq fun p =>
            (-1 : ℂ) ^ ((p.1 : ℤ) + p.2.1) * w ^ (p.1 : ℤ) * q ^ heckeV p.1 p.2.1
      _ = ∑' n : ℕ, ∑' j : { j : ℤ // j ∈ heckePosIdx n },
            (-1 : ℂ) ^ ((n : ℤ) + j.1) * w ^ (n : ℤ) * q ^ heckeV n j.1 :=
          hsum_pos_sig.tsum_sigma' fun _ => (hasSum_fintype _).summable
      _ = ∑' n : ℕ, ∑ j ∈ heckePosIdx n,
            (-1 : ℂ) ^ ((n : ℤ) + j) * w ^ (n : ℤ) * q ^ heckeV n j := by
          refine tsum_congr fun n => ?_
          rw [tsum_fintype]
          exact Finset.sum_coe_sort (heckePosIdx n) fun j =>
            (-1 : ℂ) ^ ((n : ℤ) + j) * w ^ (n : ℤ) * q ^ heckeV n j
  · calc (∑' ab : ℕ × ℕ, heckeF121Term w q (sameSignEquiv (Sum.inr ab)).1)
        = ∑' ab : ℕ × ℕ,
            (-1 : ℂ) ^ (((heckeNegEquiv.symm ab).1 : ℤ) + (heckeNegEquiv.symm ab).2.1) *
              w ^ (-(((heckeNegEquiv.symm ab).1 : ℤ) + 1)) *
              q ^ heckeV (heckeNegEquiv.symm ab).1 (heckeNegEquiv.symm ab).2.1 :=
          tsum_congr hneg_eq
      _ = ∑' p : Σ n : ℕ, { j : ℤ // j ∈ heckeNegIdx n },
            (-1 : ℂ) ^ ((p.1 : ℤ) + p.2.1) * w ^ (-((p.1 : ℤ) + 1)) * q ^ heckeV p.1 p.2.1 :=
          heckeNegEquiv.symm.tsum_eq fun p =>
            (-1 : ℂ) ^ ((p.1 : ℤ) + p.2.1) * w ^ (-((p.1 : ℤ) + 1)) * q ^ heckeV p.1 p.2.1
      _ = ∑' n : ℕ, ∑' j : { j : ℤ // j ∈ heckeNegIdx n },
            (-1 : ℂ) ^ ((n : ℤ) + j.1) * w ^ (-((n : ℤ) + 1)) * q ^ heckeV n j.1 :=
          hsum_neg_sig.tsum_sigma' fun _ => (hasSum_fintype _).summable
      _ = ∑' n : ℕ, ∑ j ∈ heckeNegIdx n,
            (-1 : ℂ) ^ ((n : ℤ) + j) * w ^ (-((n : ℤ) + 1)) * q ^ heckeV n j := by
          refine tsum_congr fun n => ?_
          rw [tsum_fintype]
          exact Finset.sum_coe_sort (heckeNegIdx n) fun j =>
            (-1 : ℂ) ^ ((n : ℤ) + j) * w ^ (-((n : ℤ) + 1)) * q ^ heckeV n j

private lemma summable_hecke_pos_nat {w q : ℂ} (hq1 : ‖q‖ < 1) :
    Summable fun n : ℕ => ∑ j ∈ heckePosIdx n,
      (-1 : ℂ) ^ ((n : ℤ) + j) * w ^ (n : ℤ) * q ^ heckeV n j := by
  have h := (summable_hecke_pos_sigma (w := w) hq1).sigma
  refine h.congr fun n => ?_
  rw [tsum_fintype]
  exact Finset.sum_coe_sort (heckePosIdx n) fun j =>
    (-1 : ℂ) ^ ((n : ℤ) + j) * w ^ (n : ℤ) * q ^ heckeV n j

private lemma summable_hecke_neg_nat {w q : ℂ} (hq1 : ‖q‖ < 1) :
    Summable fun n : ℕ => ∑ j ∈ heckeNegIdx n,
      (-1 : ℂ) ^ ((n : ℤ) + j) * w ^ (-((n : ℤ) + 1)) * q ^ heckeV n j := by
  have h := (summable_hecke_neg_sigma (w := w) hq1).sigma
  refine h.congr fun n => ?_
  rw [tsum_fintype]
  exact Finset.sum_coe_sort (heckeNegIdx n) fun j =>
    (-1 : ℂ) ^ ((n : ℤ) + j) * w ^ (-((n : ℤ) + 1)) * q ^ heckeV n j

/-- Reindexing of $f_{1,2,1}(z^{-1} q, z^{-2} q, q) + z f_{1,2,1}(z q, z^2 q, q)$ as a
Hecke–Rogers double sum (Eq. `(eq:fHRid)`). -/
theorem eq_fHRid {z q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hz0 : z ≠ 0) :
    heckeF 1 2 1 (z⁻¹ * q) (z⁻¹ ^ 2 * q) q + z * heckeF 1 2 1 (z * q) (z ^ 2 * q) q =
      ∑' n : ℕ, ∑ j ∈ Finset.Icc (-((n / 2 : ℕ) : ℤ)) ((n / 2 : ℕ) : ℤ),
        (-1 : ℂ) ^ ((n : ℤ) + j) * (z ^ ((n : ℤ) + 1) + z ^ (-(n : ℤ))) * q ^ heckeV n j := by
  rw [heckeF_121_split hq0 hq1 (inv_ne_zero hz0), heckeF_121_split hq0 hq1 hz0, mul_add,
    ← tsum_mul_left, ← tsum_mul_left]
  have h1 := summable_hecke_pos_nat (w := z⁻¹) hq1
  have h2 := summable_hecke_neg_nat (w := z⁻¹) hq1
  have h3 := (summable_hecke_pos_nat (w := z) hq1).mul_left z
  have h4 := (summable_hecke_neg_nat (w := z) hq1).mul_left z
  rw [← h1.tsum_add h2, ← h3.tsum_add h4, ← (h1.add h2).tsum_add (h3.add h4)]
  refine tsum_congr fun n => ?_
  rw [show Finset.Icc (-((n / 2 : ℕ) : ℤ)) ((n / 2 : ℕ) : ℤ) = heckeIdx n from rfl,
    heckeIdx_eq_union n, Finset.sum_union (heckeIdx_disjoint n), Finset.mul_sum, Finset.mul_sum]
  have hpos :
      (∑ j ∈ heckePosIdx n, (-1 : ℂ) ^ ((n : ℤ) + j) * (z⁻¹) ^ (n : ℤ) * q ^ heckeV n j) +
      (∑ j ∈ heckePosIdx n, z * ((-1 : ℂ) ^ ((n : ℤ) + j) * z ^ (n : ℤ) * q ^ heckeV n j)) =
      ∑ j ∈ heckePosIdx n,
        (-1 : ℂ) ^ ((n : ℤ) + j) * (z ^ ((n : ℤ) + 1) + z ^ (-(n : ℤ))) * q ^ heckeV n j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inv_zpow, ← zpow_neg, zpow_add_one₀ hz0]
    ring
  have hneg :
      (∑ j ∈ heckeNegIdx n,
          (-1 : ℂ) ^ ((n : ℤ) + j) * (z⁻¹) ^ (-((n : ℤ) + 1)) * q ^ heckeV n j) +
      (∑ j ∈ heckeNegIdx n,
          z * ((-1 : ℂ) ^ ((n : ℤ) + j) * z ^ (-((n : ℤ) + 1)) * q ^ heckeV n j)) =
      ∑ j ∈ heckeNegIdx n,
        (-1 : ℂ) ^ ((n : ℤ) + j) * (z ^ ((n : ℤ) + 1) + z ^ (-(n : ℤ))) * q ^ heckeV n j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hz1 : (z⁻¹) ^ (-((n : ℤ) + 1)) = z ^ ((n : ℤ) + 1) := by
      rw [inv_zpow, zpow_neg, inv_inv]
    have hz2 : z * z ^ (-((n : ℤ) + 1)) = z ^ (-(n : ℤ)) := by
      rw [show -((n : ℤ) + 1) = -(n : ℤ) + (-1 : ℤ) by ring, zpow_add₀ hz0, zpow_neg_one]
      field_simp [hz0]
    rw [hz1]
    calc (-1 : ℂ) ^ ((n : ℤ) + j) * z ^ ((n : ℤ) + 1) * q ^ heckeV n j +
            z * ((-1 : ℂ) ^ ((n : ℤ) + j) * z ^ (-((n : ℤ) + 1)) * q ^ heckeV n j)
        = (-1 : ℂ) ^ ((n : ℤ) + j) * (z ^ ((n : ℤ) + 1) + z * z ^ (-((n : ℤ) + 1))) *
            q ^ heckeV n j := by ring
      _ = (-1 : ℂ) ^ ((n : ℤ) + j) * (z ^ ((n : ℤ) + 1) + z ^ (-(n : ℤ))) *
            q ^ heckeV n j := by rw [hz2]
  linear_combination hpos + hneg

/-! ### Section 3: Appell–Lerch Form (`eq:fgjzmid`) and Analytic `rankid3` -/

private lemma zpow_three_mul_eq (q : ℂ) (k : ℤ) : (q ^ 3) ^ k = q ^ (3 * k) := by
  rw [← zpow_natCast q 3, ← zpow_mul]; rfl

private lemma heckeG_121_eval {x y q z₁ z₀ : ℂ} (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    heckeG 1 2 1 x y q z₁ z₀ =
      jTheta x q * appellM (q ^ 2 * y / x ^ 2) (q ^ 3) z₀ +
        jTheta y q * appellM (q ^ 2 * x / y ^ 2) (q ^ 3) z₁ := by
  rw [heckeG_def]
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, mul_zero, pow_one,
    Nat.cast_one, Nat.cast_ofNat, Nat.cast_zero, zero_mul, sub_zero]
  have he0 : (0 : ℕ) / 2 = 0 := by norm_num
  have he1 : (2 : ℤ) * (2 + 1) / 2 - (1 + 1) / 2 = 2 := by norm_num
  have he2 : (2 : ℤ) ^ 2 - 1 = 3 := by norm_num
  rw [he0, pow_zero, one_mul, he1, he2]
  norm_cast
  have harg1 : -(q ^ 2) * (-y / (-x) ^ 2) = q ^ 2 * y / x ^ 2 := by field_simp [hx0]
  have harg2 : -(q ^ 2) * (-x / (-y) ^ 2) = q ^ 2 * x / y ^ 2 := by field_simp [hy0]
  rw [harg1, harg2, one_mul]

/-- Expression of $f_{1,2,1}(z^{-1} q, z^{-2} q, q) + z f_{1,2,1}(z q, z^2 q, q)$ in terms of
$j(z^2; q)$ and two base-$q^3$ Appell–Lerch sums (Eq. `(eq:fgjzmid)`). -/
theorem eq_fgjzmid {z q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hz0 : z ≠ 0)
    (hz_q : ∀ k : ℤ, z ≠ q ^ k) (hz2_q : ∀ k : ℤ, z ^ 2 ≠ q ^ k) :
    heckeF 1 2 1 (z⁻¹ * q) (z⁻¹ ^ 2 * q) q + z * heckeF 1 2 1 (z * q) (z ^ 2 * q) q =
      jTheta (z ^ 2) q *
        (appellM (z ^ 3 * q) (q ^ 3) (z⁻¹ ^ 2) - z⁻¹ * appellM (z⁻¹ ^ 3 * q) (q ^ 3) (z ^ 2)) := by
  have hx1_ne : z⁻¹ * q ≠ 0 := mul_ne_zero (inv_ne_zero hz0) hq0
  have hy1_ne : z⁻¹ ^ 2 * q ≠ 0 := mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hz0)) hq0
  have hx2_ne : z * q ≠ 0 := mul_ne_zero hz0 hq0
  have hy2_ne : z ^ 2 * q ≠ 0 := mul_ne_zero (pow_ne_zero 2 hz0) hq0
  have hF1 : heckeF 1 2 1 (z⁻¹ * q) (z⁻¹ ^ 2 * q) q =
      heckeG 1 2 1 (z⁻¹ * q) (z⁻¹ ^ 2 * q) q
        ((z⁻¹ ^ 2 * q) ^ 1 / (z⁻¹ * q) ^ 1) ((z⁻¹ * q) ^ 1 / (z⁻¹ ^ 2 * q) ^ 1) := by
    refine hickersonMortenson_thm1_6 (n := 1) one_pos hq0 hq1 hx1_ne hy1_ne ?_ ?_ ?_
    · intro k hk
      apply hz_q (1 - k)
      rw [sub_eq_add_neg, zpow_add₀ hq0, zpow_one, zpow_neg]
      have : z⁻¹ * q = q ^ k := hk
      have hqk : q ^ k ≠ 0 := zpow_ne_zero k hq0
      field_simp [hz0, hqk] at this ⊢
      linear_combination -this
    · intro k hk
      apply hz2_q (1 - k)
      rw [sub_eq_add_neg, zpow_add₀ hq0, zpow_one, zpow_neg]
      have hqk : q ^ k ≠ 0 := zpow_ne_zero k hq0
      field_simp [hz0, hqk] at hk ⊢
      linear_combination -hk
    · intro k hk
      apply hz_q (3 * k)
      rw [← zpow_three_mul_eq]
      have hsimp : (z⁻¹ * q) ^ 1 / (z⁻¹ ^ 2 * q) ^ 1 = z := by field_simp [hz0, hq0]
      rw [hsimp] at hk
      exact hk
  have hF2 : heckeF 1 2 1 (z * q) (z ^ 2 * q) q =
      heckeG 1 2 1 (z * q) (z ^ 2 * q) q
        ((z ^ 2 * q) ^ 1 / (z * q) ^ 1) ((z * q) ^ 1 / (z ^ 2 * q) ^ 1) := by
    refine hickersonMortenson_thm1_6 (n := 1) one_pos hq0 hq1 hx2_ne hy2_ne ?_ ?_ ?_
    · intro k hk
      apply hz_q (k - 1)
      rw [sub_eq_add_neg, zpow_add₀ hq0, zpow_neg_one]
      field_simp [hq0]
      exact hk
    · intro k hk
      apply hz2_q (k - 1)
      rw [sub_eq_add_neg, zpow_add₀ hq0, zpow_neg_one]
      field_simp [hq0]
      exact hk
    · intro k hk
      apply hz_q (-(3 * k))
      rw [zpow_neg, ← zpow_three_mul_eq]
      have hsimp : (z * q) ^ 1 / (z ^ 2 * q) ^ 1 = z⁻¹ := by field_simp [hz0, hq0]
      rw [hsimp] at hk
      exact inv_injective (by simpa using hk)
  rw [hF1, hF2, heckeG_121_eval hx1_ne hy1_ne, heckeG_121_eval hx2_ne hy2_ne]
  have ha1 : q ^ 2 * (z⁻¹ ^ 2 * q) / (z⁻¹ * q) ^ 2 = q := by field_simp [hz0, hq0]
  have ha2 : q ^ 2 * (z⁻¹ * q) / (z⁻¹ ^ 2 * q) ^ 2 = z ^ 3 * q := by field_simp [hz0, hq0]
  have ha3 : (z⁻¹ * q) ^ 1 / (z⁻¹ ^ 2 * q) ^ 1 = z := by field_simp [hz0, hq0]
  have ha4 : (z⁻¹ ^ 2 * q) ^ 1 / (z⁻¹ * q) ^ 1 = z⁻¹ := by field_simp [hz0, hq0]
  have hb1 : q ^ 2 * (z ^ 2 * q) / (z * q) ^ 2 = q := by field_simp [hz0, hq0]
  have hb2 : q ^ 2 * (z * q) / (z ^ 2 * q) ^ 2 = z⁻¹ ^ 3 * q := by field_simp [hz0, hq0]
  have hb3 : (z * q) ^ 1 / (z ^ 2 * q) ^ 1 = z⁻¹ := by field_simp [hz0, hq0]
  have hb4 : (z ^ 2 * q) ^ 1 / (z * q) ^ 1 = z := by field_simp [hz0, hq0]
  rw [ha1, ha2, ha3, ha4, hb1, hb2, hb3, hb4]
  have hjz : jTheta z q ≠ 0 := jTheta_ne_zero hq1 hz_q
  have hjz2 : jTheta (z ^ 2) q ≠ 0 := jTheta_ne_zero hq1 hz2_q
  have hjzqm := lemma_jzqm hq0 hq1 hz0 hjz hjz2
  apply mul_left_cancel₀ hz0
  calc z * (jTheta (z⁻¹ * q) q * appellM q (q ^ 3) z +
          jTheta (z⁻¹ ^ 2 * q) q * appellM (z ^ 3 * q) (q ^ 3) z⁻¹ +
          z * (jTheta (z * q) q * appellM q (q ^ 3) z⁻¹ +
            jTheta (z ^ 2 * q) q * appellM (z⁻¹ ^ 3 * q) (q ^ 3) z))
      = z * jTheta (z⁻¹ * q) q * appellM q (q ^ 3) z +
          z * jTheta (z⁻¹ ^ 2 * q) q * appellM (z ^ 3 * q) (q ^ 3) z⁻¹ +
          z ^ 2 * jTheta (z * q) q * appellM q (q ^ 3) z⁻¹ +
          z ^ 2 * jTheta (z ^ 2 * q) q * appellM (z⁻¹ ^ 3 * q) (q ^ 3) z := by ring
    _ = -(jTheta (z ^ 2) q) * appellM (z⁻¹ ^ 3 * q) (q ^ 3) (z ^ 2) +
          z * jTheta (z ^ 2) q * appellM (z ^ 3 * q) (q ^ 3) (z⁻¹ ^ 2) := hjzqm
    _ = z * (jTheta (z ^ 2) q *
          (appellM (z ^ 3 * q) (q ^ 3) (z⁻¹ ^ 2) -
            z⁻¹ * appellM (z⁻¹ ^ 3 * q) (q ^ 3) (z ^ 2))) := by
        field_simp [hz0]; ring

/-- Analytic form of Garvan's third Hecke–Rogers Dyson rank identity
(`thm:rankids`, Eq. `(eq:rankid3)`):
$$(1+z)(z^2 q; q)_\infty (z^{-2} q; q)_\infty (q; q)_\infty R(z; q)
  = \sum_{n=0}^\infty \sum_{j = -\lfloor n/2 \rfloor}^{\lfloor n/2 \rfloor}
      (-1)^{n+j} (z^{n+1} + z^{-n}) q^{\frac{1}{2}(n^2 - 3 j^2 + n - j)}.$$ -/
theorem rankid3_analytic {z q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hz0 : z ≠ 0)
    (hz_q : ∀ k : ℤ, z ≠ q ^ k) (hz2_q : ∀ k : ℤ, z ^ 2 ≠ q ^ k)
    (hz3_q3 : ∀ k : ℤ, z ^ 3 ≠ (q ^ 3) ^ k) :
    (1 + z) * TauCeti.qPochhammerInf (z ^ 2 * q) q * TauCeti.qPochhammerInf (z⁻¹ ^ 2 * q) q *
        TauCeti.qPochhammerInf q q * rankGen z q =
      ∑' n : ℕ, ∑ j ∈ Finset.Icc (-((n / 2 : ℕ) : ℤ)) ((n / 2 : ℕ) : ℤ),
        (-1 : ℂ) ^ ((n : ℤ) + j) * (z ^ ((n : ℤ) + 1) + z ^ (-(n : ℤ))) * q ^ heckeV n j := by
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 three_ne_zero
  have hq3_ne : q ^ 3 ≠ 0 := pow_ne_zero 3 hq0
  have hz1 : z ≠ 1 := by simpa using hz_q 0
  have hz2_ne : z ^ 2 ≠ 0 := pow_ne_zero 2 hz0
  have hjz2_3 : jTheta (z ^ 2) (q ^ 3) ≠ 0 :=
    jTheta_ne_zero hq3 fun k hk => hz2_q (3 * k) (by rw [← zpow_three_mul_eq]; exact hk)
  have hjz3_3 : jTheta (z ^ 3) (q ^ 3) ≠ 0 := jTheta_ne_zero hq3 hz3_q3
  have hjxz : jTheta ((z ^ 3 * q)⁻¹ * z ^ 2) (q ^ 3) ≠ 0 := by
    refine jTheta_ne_zero hq3 fun k hk => hz_q (-(3 * k + 1)) ?_
    rw [zpow_neg, zpow_add₀ hq0, zpow_one, ← zpow_three_mul_eq]
    have hsimp : (z ^ 3 * q)⁻¹ * z ^ 2 = (z * q)⁻¹ := by field_simp [hz0, hq0]
    rw [hsimp] at hk
    have hzq : z * q = ((q ^ 3) ^ k)⁻¹ := by
      have := congrArg Inv.inv hk
      simpa using this
    have hq3k : (q ^ 3) ^ k ≠ 0 := zpow_ne_zero k hq3_ne
    field_simp [hq0, hq3k] at hzq ⊢
    linear_combination hzq
  have hshift :
      appellM (z⁻¹ ^ 3 * q ^ 2) (q ^ 3) (z ^ 2) =
        1 - appellM (z ^ 3 * q) (q ^ 3) (z⁻¹ ^ 2) := by
    have h1 := appellM_inv (x := z ^ 3 * q) (q := q ^ 3) (z := z⁻¹ ^ 2)
      hq3_ne (mul_ne_zero (pow_ne_zero 3 hz0) hq0) (pow_ne_zero 2 (inv_ne_zero hz0))
    have h2 := appellM_q_mul (x := (z ^ 3 * q)⁻¹) (q := q ^ 3) (z := z ^ 2)
      hq3 hq3_ne hz2_ne hjz2_3 hjxz
    have harg1 : q ^ 3 * (z ^ 3 * q)⁻¹ = z⁻¹ ^ 3 * q ^ 2 := by field_simp [hz0, hq0]
    have harg2 : (z⁻¹ ^ 2)⁻¹ = z ^ 2 := by rw [inv_pow, inv_inv]
    rw [harg1] at h2
    rw [harg2] at h1
    rw [h2, ← h1]
  have hpoch :
      (1 + z) * TauCeti.qPochhammerInf (z ^ 2 * q) q * TauCeti.qPochhammerInf (z⁻¹ ^ 2 * q) q *
          TauCeti.qPochhammerInf q q * (1 - z) = jTheta (z ^ 2) q := by
    rw [jTheta_eq_prod hq1, TauCeti.qPochhammerInf_eq_mul_shift hq1 (z ^ 2)]
    have hqinv : q * (z ^ 2)⁻¹ = z⁻¹ ^ 2 * q := by rw [inv_pow, mul_comm]
    rw [hqinv]
    ring
  calc (1 + z) * TauCeti.qPochhammerInf (z ^ 2 * q) q * TauCeti.qPochhammerInf (z⁻¹ ^ 2 * q) q *
          TauCeti.qPochhammerInf q q * rankGen z q
      = ((1 + z) * TauCeti.qPochhammerInf (z ^ 2 * q) q * TauCeti.qPochhammerInf (z⁻¹ ^ 2 * q) q *
          TauCeti.qPochhammerInf q q * (1 - z)) * (1 + z * hmG z q) := by
        rw [rankGen_eq_hmG hz0 hz1]; ring
    _ = jTheta (z ^ 2) q * (1 + z * hmG z q) := by rw [hpoch]
    _ = jTheta (z ^ 2) q *
          (appellM (z ^ 3 * q) (q ^ 3) (z⁻¹ ^ 2) -
            z⁻¹ * appellM (z⁻¹ ^ 3 * q) (q ^ 3) (z ^ 2)) := by
        rw [hmG_eq_appellM_combo hq0 hq1 hz0 hjz2_3 hjz3_3, hshift]
        congr 1
        field_simp [hz0]
        ring
    _ = heckeF 1 2 1 (z⁻¹ * q) (z⁻¹ ^ 2 * q) q + z * heckeF 1 2 1 (z * q) (z ^ 2 * q) q :=
        (eq_fgjzmid hq0 hq1 hz0 hz_q hz2_q).symm
    _ = ∑' n : ℕ, ∑ j ∈ Finset.Icc (-((n / 2 : ℕ) : ℤ)) ((n / 2 : ℕ) : ℤ),
          (-1 : ℂ) ^ ((n : ℤ) + j) * (z ^ ((n : ℤ) + 1) + z ^ (-(n : ℤ))) * q ^ heckeV n j :=
        eq_fHRid hq0 hq1 hz0

/-! ### Section 4: Formal Power Series Form (`rankid3_ps`) and Rogers's Identity (`eq_HRE12`) -/

private noncomputable def rankid3TermPS (z : ℂ) (n : ℕ) : ℂ⟦X⟧ :=
  ∑ j ∈ heckeIdx n,
    C ((-1 : ℂ) ^ ((n : ℤ) + j) * (z ^ ((n : ℤ) + 1) + z ^ (-(n : ℤ)))) * X ^ heckeV n j

private noncomputable def rankid3RHSPS (z : ℂ) : ℂ⟦X⟧ :=
  ∑' n : ℕ, rankid3TermPS z n

private noncomputable def rankid3LHSPS (z : ℂ) : ℂ⟦X⟧ :=
  C (1 + z) * qPochInfPS (C (z ^ 2) * X) X * qPochInfPS (C (z⁻¹ ^ 2) * X) X * JbPS 1 *
    rankGenSeries z

private lemma coeff_rankid3TermPS (z : ℂ) (n m : ℕ) :
    coeff m (rankid3TermPS z n) =
      ∑ j ∈ heckeIdx n,
        if heckeV n j = m then
          (-1 : ℂ) ^ ((n : ℤ) + j) * (z ^ ((n : ℤ) + 1) + z ^ (-(n : ℤ)))
        else 0 := by
  rw [rankid3TermPS, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_C_mul, coeff_X_pow]
  by_cases h : heckeV n j = m
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma coeff_rankid3TermPS_eq_zero_of_gt (z : ℂ) {n m : ℕ} (h : 4 * m < n) :
    coeff m (rankid3TermPS z n) = 0 := by
  rw [coeff_rankid3TermPS]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hlb := heckeV_lower_bound hj
  have hne : heckeV n j ≠ m := by nlinarith
  simp [hne]

private lemma hasSum_rankid3RHSPS (z : ℂ) :
    HasSum (rankid3TermPS z) (PowerSeries.mk fun m =>
      ∑ n ∈ Finset.range (4 * m + 1), coeff m (rankid3TermPS z n)) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro m
  rw [coeff_mk]
  refine hasSum_sum_of_ne_finset_zero (s := Finset.range (4 * m + 1)) fun n hn => ?_
  rw [Finset.mem_range] at hn
  exact coeff_rankid3TermPS_eq_zero_of_gt z (by omega)

private lemma coeff_rankid3RHSPS (z : ℂ) (m : ℕ) :
    coeff m (rankid3RHSPS z) =
      ∑ n ∈ Finset.range (4 * m + 1),
        ∑ j ∈ heckeIdx n,
          if heckeV n j = m then
            (-1 : ℂ) ^ ((n : ℤ) + j) * (z ^ ((n : ℤ) + 1) + z ^ (-(n : ℤ)))
          else 0 := by
  rw [rankid3RHSPS, (hasSum_rankid3RHSPS z).tsum_eq, coeff_mk]
  refine Finset.sum_congr rfl fun n _ => coeff_rankid3TermPS z n m

private lemma summable_norm_hecke_full_sigma {z q : ℂ} (hq1 : ‖q‖ < 1) :
    Summable fun p : Σ n : ℕ, { j : ℤ // j ∈ heckeIdx n } =>
      (-1 : ℂ) ^ ((p.1 : ℤ) + p.2.1) * (z ^ ((p.1 : ℤ) + 1) + z ^ (-(p.1 : ℤ))) *
        q ^ heckeV p.1 p.2.1 := by
  let B : ℝ := max ‖z‖ ‖z‖⁻¹
  have hB : 0 ≤ B := le_trans (norm_nonneg z) (le_max_left _ _)
  refine ((summable_norm_hecke_sigma hq1 B hB).mul_left (‖z‖ + 1)).of_norm_bounded fun p => ?_
  rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_pow]
  have h1 : ‖z ^ ((p.1 : ℤ) + 1) + z ^ (-(p.1 : ℤ))‖ ≤ (‖z‖ + 1) * B ^ p.1 := by
    calc ‖z ^ ((p.1 : ℤ) + 1) + z ^ (-(p.1 : ℤ))‖
        ≤ ‖z ^ ((p.1 : ℤ) + 1)‖ + ‖z ^ (-(p.1 : ℤ))‖ := norm_add_le _ _
      _ = ‖z‖ ^ (p.1 + 1) + ‖z‖⁻¹ ^ p.1 := by
          rw [norm_zpow, norm_zpow,
            show ((p.1 : ℤ) + 1) = ((p.1 + 1 : ℕ) : ℤ) by push_cast; ring,
            zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow]
      _ = ‖z‖ * ‖z‖ ^ p.1 + 1 * ‖z‖⁻¹ ^ p.1 := by rw [pow_succ', one_mul]
      _ ≤ ‖z‖ * B ^ p.1 + 1 * B ^ p.1 :=
          add_le_add
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) (le_max_left _ _) _)
              (norm_nonneg z))
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg z)) (le_max_right _ _) _)
              zero_le_one)
      _ = (‖z‖ + 1) * B ^ p.1 := by ring
  calc ‖z ^ ((p.1 : ℤ) + 1) + z ^ (-(p.1 : ℤ))‖ * ‖q‖ ^ heckeV p.1 p.2.1
      ≤ ((‖z‖ + 1) * B ^ p.1) * ‖q‖ ^ heckeV p.1 p.2.1 :=
        mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg q) _)
    _ = (‖z‖ + 1) * (B ^ p.1 * ‖q‖ ^ heckeV p.1 p.2.1) := by ring

private lemma summable_and_tsum_rankid3RHSPS {z q : ℂ} (hq1 : ‖q‖ < 1) :
    (Summable fun m : ℕ => coeff m (rankid3RHSPS z) * q ^ m) ∧
    (∑' m : ℕ, coeff m (rankid3RHSPS z) * q ^ m) =
      ∑' n : ℕ, ∑ j ∈ heckeIdx n,
        (-1 : ℂ) ^ ((n : ℤ) + j) * (z ^ ((n : ℤ) + 1) + z ^ (-(n : ℤ))) * q ^ heckeV n j := by
  let f : (Σ n : ℕ, { j : ℤ // j ∈ heckeIdx n }) → ℂ := fun p =>
    (-1 : ℂ) ^ ((p.1 : ℤ) + p.2.1) * (z ^ ((p.1 : ℤ) + 1) + z ^ (-(p.1 : ℤ))) *
      q ^ heckeV p.1 p.2.1
  let g : (Σ n : ℕ, { j : ℤ // j ∈ heckeIdx n }) → ℕ := fun p => heckeV p.1 p.2.1
  have hsum : Summable f := summable_norm_hecke_full_sigma hq1
  have hsum_fib : Summable fun x : Σ m : ℕ, { p // g p = m } => f x.2.1 :=
    hsum.comp_injective (Equiv.sigmaFiberEquiv g).injective
  have hfiber : ∀ m : ℕ, (∑' p : { p // g p = m }, f p.1) = coeff m (rankid3RHSPS z) * q ^ m := by
    intro m
    let S : Finset (Σ n : ℕ, { j : ℤ // j ∈ heckeIdx n }) :=
      (Finset.range (4 * m + 1)).sigma fun n => (heckeIdx n).attach
    have hsupp : ∀ p : { p // g p = m }, p.1 ∈ S := by
      rintro ⟨⟨n, ⟨j, hj⟩⟩, hgm⟩
      simp only [S, Finset.mem_sigma, Finset.mem_range, Finset.mem_attach, and_true]
      have hlb := heckeV_lower_bound hj
      have hgm' : heckeV n j = m := hgm
      nlinarith
    have htsum_sub : (∑' p : { p // g p = m }, f p.1) =
        ∑' p : Σ n : ℕ, { j : ℤ // j ∈ heckeIdx n }, if g p = m then f p else 0 :=
      tsum_subtype_ite (fun p => g p = m) f
    rw [htsum_sub, tsum_eq_sum (s := S) fun p hp => by
      split_ifs with hgm
      · exact absurd (hsupp ⟨p, hgm⟩) hp
      · rfl]
    rw [Finset.sum_sigma, coeff_rankid3RHSPS, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_attach (heckeIdx n)]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [f, g]
    split_ifs with hgm
    · rw [hgm]
    · rw [zero_mul]
  have hsum_m : Summable fun m : ℕ => ∑' p : { p // g p = m }, f p.1 := hsum_fib.sigma
  constructor
  · exact hsum_m.congr hfiber
  · calc (∑' m : ℕ, coeff m (rankid3RHSPS z) * q ^ m)
        = ∑' m : ℕ, ∑' p : { p // g p = m }, f p.1 := tsum_congr fun m => (hfiber m).symm
      _ = ∑' x : Σ m : ℕ, { p // g p = m }, f x.2.1 :=
          (hsum_fib.tsum_sigma' fun m => hsum_fib.sigma_factor m).symm
      _ = ∑' p, f p := (Equiv.sigmaFiberEquiv g).tsum_eq f
      _ = ∑' n : ℕ, ∑' j : { j : ℤ // j ∈ heckeIdx n }, f ⟨n, j⟩ :=
          hsum.tsum_sigma' fun n => (hasSum_fintype _).summable
      _ = ∑' n : ℕ, ∑ j ∈ heckeIdx n,
            (-1 : ℂ) ^ ((n : ℤ) + j) * (z ^ ((n : ℤ) + 1) + z ^ (-(n : ℤ))) * q ^ heckeV n j := by
          refine tsum_congr fun n => ?_
          rw [tsum_fintype]
          exact Finset.sum_coe_sort (heckeIdx n) fun j =>
            (-1 : ℂ) ^ ((n : ℤ) + j) * (z ^ ((n : ℤ) + 1) + z ^ (-(n : ℤ))) * q ^ heckeV n j

private lemma summable_norm_coeff_rankGenSeries_unit {w q : ℂ} (hw : ‖w‖ = 1) (hq : ‖q‖ < 1) :
    Summable fun n : ℕ => ‖coeff n (rankGenSeries w) * q ^ n‖ := by
  have hq0 : 0 ≤ ‖q‖ := norm_nonneg q
  have hsum1 : Summable fun n : ℕ => coeff n (rankGenSeries 1) * (‖q‖ : ℂ) ^ n := by
    have hnorm : ‖(‖q‖ : ℂ)‖ < 1 := by simpa [abs_of_nonneg hq0] using hq
    exact summable_rankGenSeries_eval one_ne_zero (by simpa using hnorm)
      (by simpa using hnorm) hnorm
  have hsumR : Summable fun n : ℕ => (Fintype.card (Nat.Partition n) : ℝ) * ‖q‖ ^ n := by
    have hre := Complex.reCLM.summable hsum1
    refine hre.congr fun n => ?_
    dsimp only [Function.comp_apply, Complex.reCLM_apply]
    rw [coeff_rankGenSeries]
    simp only [one_zpow, mul_one, ← Nat.cast_sum, sum_rankCount_eq_card_partition]
    norm_cast
  refine hsumR.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  rw [norm_mul, norm_pow, coeff_rankGenSeries]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq0 n)
  calc ‖∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (rankCount m n : ℂ) * w ^ m‖
      ≤ ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), ‖(rankCount m n : ℂ) * w ^ m‖ :=
        norm_sum_le _ _
    _ = ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (rankCount m n : ℝ) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [norm_mul, norm_zpow, hw, one_zpow, mul_one, Complex.norm_natCast]
    _ = (Fintype.card (Nat.Partition n) : ℝ) := by
        rw [← Nat.cast_sum, sum_rankCount_eq_card_partition]

private lemma rankid3_ps_unit {w : ℂ} (hw : ‖w‖ = 1) (hw6 : w ^ 6 ≠ 1) :
    rankid3LHSPS w = rankid3RHSPS w := by
  have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw; norm_num at hw
  have hC_sum : ∀ q : ℂ, Summable fun n : ℕ => ‖coeff n (C (1 + w)) * q ^ n‖ := fun q => by
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    simp only [Finset.mem_singleton] at hn
    simp [coeff_C, hn]
  have hC_eval : ∀ q : ℂ, (∑' n : ℕ, coeff n (C (1 + w)) * q ^ n) = 1 + w := fun q => by
    rw [tsum_eq_single 0]
    · simp
    · intro n hn; simp [coeff_C, hn]
  have hLHS_info : ∀ q : ℂ, ‖q‖ < 1 →
      (Summable fun n : ℕ => coeff n (rankid3LHSPS w) * q ^ n) ∧
      (∑' n : ℕ, coeff n (rankid3LHSPS w) * q ^ n) =
        (1 + w) * TauCeti.qPochhammerInf (w ^ 2 * q) q *
          TauCeti.qPochhammerInf (w⁻¹ ^ 2 * q) q * TauCeti.qPochhammerInf q q * rankGen w q := by
    intro q hq
    have h1 := hC_sum q
    have h2 : Summable fun n : ℕ => ‖coeff n (qPochInfPS (C (w ^ 2) * X) X) * q ^ n‖ := by
      have h := summable_norm_coeff_qPochInfPS (c := w ^ 2) (a := 1) (b := 1) one_pos hq
      rwa [pow_one] at h
    have h3 : Summable fun n : ℕ => ‖coeff n (qPochInfPS (C (w⁻¹ ^ 2) * X) X) * q ^ n‖ := by
      have h := summable_norm_coeff_qPochInfPS (c := w⁻¹ ^ 2) (a := 1) (b := 1) one_pos hq
      rwa [pow_one] at h
    have h4 := summable_norm_coeff_JbPS (b := 1) one_pos hq
    have h5 := summable_norm_coeff_rankGenSeries_unit hw hq
    have h12 := summable_norm_coeff_mul h1 h2
    have h123 := summable_norm_coeff_mul h12 h3
    have h1234 := summable_norm_coeff_mul h123 h4
    have h12345 := summable_norm_coeff_mul h1234 h5
    refine ⟨h12345.of_norm, ?_⟩
    rw [rankid3LHSPS, tsum_coeff_mul h1234 h5, tsum_coeff_mul h123 h4, tsum_coeff_mul h12 h3,
      tsum_coeff_mul h1 h2, hC_eval q]
    have he2 : (∑' n : ℕ, coeff n (qPochInfPS (C (w ^ 2) * X) X) * q ^ n) =
        TauCeti.qPochhammerInf (w ^ 2 * q) q := by
      have h := tsum_coeff_qPochInfPS_eq_qPochhammerInf (c := w ^ 2) (a := 1) (b := 1) one_pos hq
      rwa [pow_one, pow_one] at h
    have he3 : (∑' n : ℕ, coeff n (qPochInfPS (C (w⁻¹ ^ 2) * X) X) * q ^ n) =
        TauCeti.qPochhammerInf (w⁻¹ ^ 2 * q) q := by
      have h := tsum_coeff_qPochInfPS_eq_qPochhammerInf (c := w⁻¹ ^ 2) (a := 1) (b := 1) one_pos hq
      rwa [pow_one, pow_one] at h
    have he4 : (∑' n : ℕ, coeff n (JbPS 1) * q ^ n) = TauCeti.qPochhammerInf q q := by
      have h := tsum_coeff_JbPS_eq_Jb (b := 1) one_pos hq
      rwa [Jb_def, pow_one] at h
    have hq1 : ‖w * q‖ < 1 := by rw [norm_mul, hw, one_mul]; exact hq
    have hq2 : ‖w⁻¹ * q‖ < 1 := by rw [norm_mul, norm_inv, hw, inv_one, one_mul]; exact hq
    have he5 := tsum_coeff_rankGenSeries_eq_rankGen hw0 hq1 hq2 hq
    rw [he2, he3, he4, he5]
  refine powerSeries_eq_of_tsum_eq_on_ball zero_lt_one
    (fun q hq => (hLHS_info q hq).1)
    (fun q hq => (summable_and_tsum_rankid3RHSPS hq).1)
    (fun q hq => ?_)
  by_cases hq0 : q = 0
  · subst hq0
    rw [tsum_eq_single 0 (fun n hn => by simp [zero_pow hn]),
      tsum_eq_single 0 (fun n hn => by simp [zero_pow hn])]
    simp only [pow_zero, mul_one]
    have hL0 : coeff 0 (rankid3LHSPS w) = 1 + w := by
      rw [rankid3LHSPS, coeff_zero_eq_constantCoeff, map_mul, map_mul, map_mul, map_mul,
        constantCoeff_C,
        constantCoeff_qPochInfPS (by simp) (by simp),
        constantCoeff_qPochInfPS (by simp) (by simp),
        constantCoeff_JbPS, constantCoeff_rankGenSeries]
      ring
    have hR0 : coeff 0 (rankid3RHSPS w) = 1 + w := by
      rw [coeff_rankid3RHSPS]
      simp [heckeIdx, heckeV_zero_zero, add_comm]
    rw [hL0, hR0]
  · rw [(hLHS_info q hq).2, (summable_and_tsum_rankid3RHSPS hq).2]
    have hnorm_ne : ∀ {r : ℂ} (hr0 : r ≠ 0) (hr1 : ‖r‖ < 1) {k : ℤ}, k ≠ 0 → ‖r ^ k‖ ≠ 1 := by
      intro r hr0 hr1 k hk
      rw [norm_zpow]
      have hrpos : 0 < ‖r‖ := norm_pos_iff.mpr hr0
      rcases lt_or_gt_of_ne hk with hlt | hgt
      · have h1 : (1 : ℝ) < ‖r‖ ^ k := by
          rw [show k = -((-k).toNat : ℤ) by omega, zpow_neg, zpow_natCast]
          exact one_lt_inv_iff₀.mpr ⟨pow_pos hrpos _, pow_lt_one₀ hrpos.le hr1 (by omega)⟩
        exact ne_of_gt h1
      · have h1 : ‖r‖ ^ k < 1 := by
          rw [show k = (k.toNat : ℤ) by omega, zpow_natCast]
          exact pow_lt_one₀ hrpos.le hr1 (by omega)
        exact ne_of_lt h1
    have hw_q : ∀ k : ℤ, w ≠ q ^ k := by
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0; rw [zpow_zero] at hk; exact hw6 (by rw [hk, one_pow])
      · exact hnorm_ne hq0 hq hk0 (by rw [← hk, hw])
    have hw2_q : ∀ k : ℤ, w ^ 2 ≠ q ^ k := by
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0; rw [zpow_zero] at hk
        exact hw6 (by calc w ^ 6 = (w ^ 2) ^ 3 := by ring
          _ = 1 := by rw [hk, one_pow])
      · exact hnorm_ne hq0 hq hk0 (by rw [← hk, norm_pow, hw, one_pow])
    have hw3_q3 : ∀ k : ℤ, w ^ 3 ≠ (q ^ 3) ^ k := by
      intro k hk
      have hq3_ne : q ^ 3 ≠ 0 := pow_ne_zero 3 hq0
      have hq3 : ‖q ^ 3‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq three_ne_zero
      by_cases hk0 : k = 0
      · subst hk0; rw [zpow_zero] at hk
        exact hw6 (by calc w ^ 6 = (w ^ 3) ^ 2 := by ring
          _ = 1 := by rw [hk, one_pow])
      · exact hnorm_ne hq3_ne hq3 hk0 (by rw [← hk, norm_pow, hw, one_pow])
    exact rankid3_analytic hq0 hq hw0 hw_q hw2_q hw3_q3

/-! ### Laurent-polynomial extension from `{‖w‖ = 1, w ^ 6 ≠ 1}` to all `z ≠ 0` -/

private def IsLaurentPoly (f : ℂ → ℂ) : Prop :=
  ∃ (N : ℕ) (P : Polynomial ℂ), ∀ z : ℂ, z ≠ 0 → z ^ N * f z = P.eval z

private lemma isLaurentPoly_const (c : ℂ) : IsLaurentPoly (fun _ => c) :=
  ⟨0, Polynomial.C c, fun _ _ => by simp⟩

private lemma isLaurentPoly_zpow (k : ℤ) : IsLaurentPoly (fun z => z ^ k) := by
  by_cases hk : 0 ≤ k
  · refine ⟨0, Polynomial.X ^ k.toNat, fun z _ => ?_⟩
    simp [← zpow_natCast, Int.toNat_of_nonneg hk]
  · refine ⟨(-k).toNat, 1, fun z hz => ?_⟩
    rw [Polynomial.eval_one, ← zpow_natCast, ← zpow_add₀ hz,
      Int.toNat_of_nonneg (by omega), neg_add_cancel, zpow_zero]

private lemma isLaurentPoly_add {f g : ℂ → ℂ} (hf : IsLaurentPoly f) (hg : IsLaurentPoly g) :
    IsLaurentPoly (fun z => f z + g z) := by
  obtain ⟨N₁, P₁, hP₁⟩ := hf
  obtain ⟨N₂, P₂, hP₂⟩ := hg
  refine ⟨N₁ + N₂, Polynomial.X ^ N₂ * P₁ + Polynomial.X ^ N₁ * P₂, fun z hz => ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    ← hP₁ z hz, ← hP₂ z hz, pow_add]
  ring

private lemma isLaurentPoly_sub {f g : ℂ → ℂ} (hf : IsLaurentPoly f) (hg : IsLaurentPoly g) :
    IsLaurentPoly (fun z => f z - g z) := by
  obtain ⟨N₁, P₁, hP₁⟩ := hf
  obtain ⟨N₂, P₂, hP₂⟩ := hg
  refine ⟨N₁ + N₂, Polynomial.X ^ N₂ * P₁ - Polynomial.X ^ N₁ * P₂, fun z hz => ?_⟩
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    ← hP₁ z hz, ← hP₂ z hz, pow_add]
  ring

private lemma isLaurentPoly_mul {f g : ℂ → ℂ} (hf : IsLaurentPoly f) (hg : IsLaurentPoly g) :
    IsLaurentPoly (fun z => f z * g z) := by
  obtain ⟨N₁, P₁, hP₁⟩ := hf
  obtain ⟨N₂, P₂, hP₂⟩ := hg
  refine ⟨N₁ + N₂, P₁ * P₂, fun z hz => ?_⟩
  simp only [Polynomial.eval_mul, ← hP₁ z hz, ← hP₂ z hz, pow_add]
  ring

private lemma isLaurentPoly_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    (hf : ∀ i ∈ s, IsLaurentPoly (f i)) :
    IsLaurentPoly (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLaurentPoly_const 0
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using isLaurentPoly_add h1 h2

private lemma isLaurentPoly_coeff_mul {F G : ℂ → ℂ⟦X⟧}
    (hF : ∀ k : ℕ, IsLaurentPoly (fun z => coeff k (F z)))
    (hG : ∀ k : ℕ, IsLaurentPoly (fun z => coeff k (G z))) (m : ℕ) :
    IsLaurentPoly (fun z => coeff m (F z * G z)) := by
  have heq : (fun z => coeff m (F z * G z)) =
      fun z => ∑ p ∈ Finset.antidiagonal m, coeff p.1 (F z) * coeff p.2 (G z) := by
    ext z; rw [coeff_mul]
  rw [heq]
  exact isLaurentPoly_sum _ fun p _ => isLaurentPoly_mul (hF p.1) (hG p.2)

private lemma isLaurentPoly_coeff_qPochInfPS {c : ℂ → ℂ} (hc : IsLaurentPoly c) (m : ℕ) :
    IsLaurentPoly (fun z => coeff m (qPochInfPS (C (c z) * X) X)) := by
  have heq : (fun z => coeff m (qPochInfPS (C (c z) * X) X)) =
      fun z => coeff m (∏ i ∈ Finset.range (m + 1), (1 - C (c z) * X * X ^ i)) := by
    ext z
    have hp := PowerSeries.hasProd_one_sub_mul_pow (C (c z) * X)
      (by simp : constantCoeff (X : ℂ⟦X⟧) = 0)
    rw [qPochInfPS_def, hp.tprod_eq, coeff_mk]
  rw [heq]
  suffices h : ∀ N k : ℕ,
      IsLaurentPoly (fun z => coeff k (∏ i ∈ Finset.range N, (1 - C (c z) * X * X ^ i))) from
    h (m + 1) m
  intro N
  induction N with
  | zero =>
    intro k
    simpa using isLaurentPoly_const (coeff k (1 : ℂ⟦X⟧))
  | succ N ih =>
    intro k
    have hstep : ∀ z : ℂ,
        ∏ i ∈ Finset.range (N + 1), (1 - C (c z) * X * X ^ i) =
          (∏ i ∈ Finset.range N, (1 - C (c z) * X * X ^ i)) * (1 - C (c z) * X * X ^ N) :=
      fun z => Finset.prod_range_succ _ N
    simp_rw [hstep]
    refine isLaurentPoly_coeff_mul ih (fun j => ?_) k
    have h1 : ∀ z : ℂ, coeff j (1 - C (c z) * X * X ^ N) =
        coeff j (1 : ℂ⟦X⟧) - c z * coeff j (X ^ (N + 1) : ℂ⟦X⟧) := by
      intro z
      rw [map_sub, mul_assoc, ← pow_succ', coeff_C_mul]
    simp_rw [h1]
    exact isLaurentPoly_sub (isLaurentPoly_const _)
      (isLaurentPoly_mul hc (isLaurentPoly_const _))

private lemma isLaurentPoly_eq_zero_of_unit_circle {f : ℂ → ℂ} (hf : IsLaurentPoly f)
    (hunit : ∀ w : ℂ, ‖w‖ = 1 → w ^ 6 ≠ 1 → f w = 0) {z : ℂ} (hz : z ≠ 0) :
    f z = 0 := by
  obtain ⟨N, P, hP⟩ := hf
  let Q : Polynomial ℂ := P * (Polynomial.X ^ 6 - 1)
  let u : ℕ → ℂ := fun k => ((k : ℂ) + 2 + I) / ((k : ℂ) + 2 - I)
  have hden : ∀ k : ℕ, (k : ℂ) + 2 - I ≠ 0 := fun k hk => by
    have him := congrArg Complex.im hk
    simp at him
  have hu_norm : ∀ k : ℕ, ‖u k‖ = 1 := fun k => by
    dsimp only [u]
    rw [norm_div]
    have hconj : starRingEnd ℂ ((k : ℂ) + 2 + I) = (k : ℂ) + 2 - I := by
      simp [sub_eq_add_neg, map_ofNat]
    rw [← hconj, Complex.norm_conj]
    exact div_self (norm_ne_zero_iff.mpr fun h => hden k (by rw [← hconj, h, map_zero]))
  have hu_inj : Function.Injective u := by
    intro k₁ k₂ h
    have h1 : ((k₁ : ℂ) + 2 + I) * ((k₂ : ℂ) + 2 - I) =
        ((k₂ : ℂ) + 2 + I) * ((k₁ : ℂ) + 2 - I) := by
      have := (div_eq_div_iff (hden k₁) (hden k₂)).mp h
      exact this
    have h2 : (2 * I) * ((k₂ : ℂ) - (k₁ : ℂ)) = 0 := by linear_combination h1
    have h3 : (k₂ : ℂ) - (k₁ : ℂ) = 0 :=
      (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    have h4 : (k₁ : ℂ) = (k₂ : ℂ) := by linear_combination -h3
    exact_mod_cast h4
  have hQ_zero : ∀ k : ℕ, Q.eval (u k) = 0 := by
    intro k
    dsimp only [Q]
    rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one]
    by_cases h6 : (u k) ^ 6 = 1
    · rw [h6, sub_self, mul_zero]
    · have hu0 : u k ≠ 0 := by
        intro h; have := hu_norm k; rw [h, norm_zero] at this; norm_num at this
      rw [← hP (u k) hu0, hunit (u k) (hu_norm k) h6, mul_zero, zero_mul]
  have hQ : Q = 0 := by
    by_contra hQne
    have hinf : (Set.range u).Infinite := Set.infinite_range_of_injective hu_inj
    have hsub : Set.range u ⊆ (Q.roots.toFinset : Set ℂ) := by
      rintro w ⟨k, rfl⟩
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQne,
        Polynomial.IsRoot.def]
      exact hQ_zero k
    exact hinf ((Q.roots.toFinset.finite_toSet).subset hsub)
  have hX6 : (Polynomial.X ^ 6 - 1 : Polynomial ℂ) ≠ 0 := by
    intro h
    have h0 := congrArg (Polynomial.eval 0) h
    simp at h0
  have hP0 : P = 0 := (mul_eq_zero.mp hQ).resolve_right hX6
  have hzN : z ^ N * f z = 0 := by rw [hP z hz, hP0, Polynomial.eval_zero]
  exact (mul_eq_zero.mp hzN).resolve_left (pow_ne_zero N hz)

/-- Formal power series form of Garvan's third Hecke–Rogers Dyson rank identity
(`thm:rankids`, Eq. `(eq:rankid3)`) for all nonzero $z \in \mathbb{C}^\times$:
$$(1+z)(z^2 X; X)_\infty (z^{-2} X; X)_\infty (X; X)_\infty R(z; X)
  = \sum_{n=0}^\infty \sum_{j = -\lfloor n/2 \rfloor}^{\lfloor n/2 \rfloor}
      (-1)^{n+j} (z^{n+1} + z^{-n}) X^{\frac{1}{2}(n^2 - 3 j^2 + n - j)}.$$ -/
theorem rankid3_ps {z : ℂ} (hz : z ≠ 0) :
    C (1 + z) * qPochInfPS (C (z ^ 2) * X) X * qPochInfPS (C (z⁻¹ ^ 2) * X) X * JbPS 1 *
        rankGenSeries z =
      ∑' n : ℕ, ∑ j ∈ Finset.Icc (-((n / 2 : ℕ) : ℤ)) ((n / 2 : ℕ) : ℤ),
        C ((-1 : ℂ) ^ ((n : ℤ) + j) * (z ^ ((n : ℤ) + 1) + z ^ (-(n : ℤ)))) * X ^ heckeV n j := by
  change rankid3LHSPS z = rankid3RHSPS z
  ext m
  suffices h : coeff m (rankid3LHSPS z) - coeff m (rankid3RHSPS z) = 0 from sub_eq_zero.mp h
  refine isLaurentPoly_eq_zero_of_unit_circle
    (f := fun w => coeff m (rankid3LHSPS w) - coeff m (rankid3RHSPS w)) ?_ ?_ hz
  · refine isLaurentPoly_sub ?_ ?_
    · have hC : ∀ k : ℕ, IsLaurentPoly (fun w => coeff k (C (1 + w))) := fun k => by
        by_cases hk : k = 0
        · subst hk; simpa using isLaurentPoly_add (isLaurentPoly_const 1)
            (by simpa using isLaurentPoly_zpow 1)
        · simpa [coeff_C, hk] using isLaurentPoly_const 0
      have hP1 : ∀ k : ℕ, IsLaurentPoly (fun w => coeff k (qPochInfPS (C (w ^ 2) * X) X)) :=
        fun k => isLaurentPoly_coeff_qPochInfPS (by simpa using isLaurentPoly_zpow 2) k
      have hP2 : ∀ k : ℕ, IsLaurentPoly (fun w => coeff k (qPochInfPS (C (w⁻¹ ^ 2) * X) X)) :=
        fun k => isLaurentPoly_coeff_qPochInfPS
          (by simpa [zpow_neg, inv_pow] using isLaurentPoly_zpow (-2)) k
      have hJ : ∀ k : ℕ, IsLaurentPoly (fun _ => coeff k (JbPS 1)) :=
        fun k => isLaurentPoly_const _
      have hR : ∀ k : ℕ, IsLaurentPoly (fun w => coeff k (rankGenSeries w)) := fun k => by
        simp_rw [coeff_rankGenSeries]
        exact isLaurentPoly_sum _ fun j _ =>
          isLaurentPoly_mul (isLaurentPoly_const _) (isLaurentPoly_zpow j)
      exact isLaurentPoly_coeff_mul
        (isLaurentPoly_coeff_mul
          (isLaurentPoly_coeff_mul (isLaurentPoly_coeff_mul hC hP1) hP2) hJ) hR m
    · simp_rw [coeff_rankid3RHSPS]
      refine isLaurentPoly_sum _ fun n _ => isLaurentPoly_sum _ fun j _ => ?_
      by_cases hvm : heckeV n j = m
      · simp only [hvm, ↓reduceIte]
        exact isLaurentPoly_mul (isLaurentPoly_const _)
          (isLaurentPoly_add (isLaurentPoly_zpow ((n : ℤ) + 1)) (isLaurentPoly_zpow (-(n : ℤ))))
      · simp only [hvm, ↓reduceIte]
        exact isLaurentPoly_const 0
  · intro w hw hw6
    rw [rankid3_ps_unit hw hw6, sub_self]

/-- L. J. Rogers's Hecke–Rogers identity for $(X; X)_\infty^2$ (Eqs. `(eq:HReta2)` and
`(eq:HRE12)`):
$$(X; X)_\infty^2 = \sum_{n=0}^\infty \sum_{j = -\lfloor n/2 \rfloor}^{\lfloor n/2 \rfloor}
    (-1)^{n+j} X^{\frac{1}{2}(n^2 - 3 j^2 + n - j)}.$$ -/
theorem eq_HRE12 :
    JbPS 1 ^ 2 =
      ∑' n : ℕ, ∑ j ∈ Finset.Icc (-((n / 2 : ℕ) : ℤ)) ((n / 2 : ℕ) : ℤ),
        C ((-1 : ℂ) ^ ((n : ℤ) + j)) * X ^ heckeV n j := by
  have h1 := rankid3_ps (z := 1) one_ne_zero
  have hLHS :
      C (1 + (1 : ℂ)) * qPochInfPS (C ((1 : ℂ) ^ 2) * X) X *
          qPochInfPS (C ((1 : ℂ)⁻¹ ^ 2) * X) X * JbPS 1 * rankGenSeries 1 =
        C (2 : ℂ) * JbPS 1 ^ 2 := by
    have hq1 : qPochInfPS (C ((1 : ℂ) ^ 2) * X) X = JbPS 1 := by
      simpa [pow_one] using (JbPS_eq_qPochInfPS one_ne_zero).symm
    have hq2 : qPochInfPS (C ((1 : ℂ)⁻¹ ^ 2) * X) X = JbPS 1 := by
      simpa [pow_one] using (JbPS_eq_qPochInfPS one_ne_zero).symm
    have hJ1 : JbPS 1 = PowerSeries.pentagonalSeries ℂ := by
      rw [JbPS_eq_expand_pentagonal one_ne_zero, PowerSeries.expand_one, AlgHom.id_apply]
    have hcancel : JbPS 1 * rankGenSeries 1 = 1 := by
      rw [hJ1, mul_comm, rankGenSeries_one_mul_pentagonal]
    rw [hq1, hq2, show (1 + 1 : ℂ) = 2 by norm_num]
    calc C (2 : ℂ) * JbPS 1 * JbPS 1 * JbPS 1 * rankGenSeries 1
        = C (2 : ℂ) * JbPS 1 ^ 2 * (JbPS 1 * rankGenSeries 1) := by ring
      _ = C (2 : ℂ) * JbPS 1 ^ 2 := by rw [hcancel, mul_one]
  rw [hLHS] at h1
  let T : ℕ → ℂ⟦X⟧ := fun n =>
    ∑ j ∈ heckeIdx n, C ((-1 : ℂ) ^ ((n : ℤ) + j)) * X ^ heckeV n j
  have hT_coeff : ∀ n m : ℕ, coeff m (T n) =
      ∑ j ∈ heckeIdx n, if heckeV n j = m then (-1 : ℂ) ^ ((n : ℤ) + j) else 0 := by
    intro n m
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_C_mul, coeff_X_pow]
    by_cases h : heckeV n j = m
    · subst h; simp
    · simp [h, Ne.symm h]
  have hT_hasSum : HasSum T (PowerSeries.mk fun m =>
      ∑ n ∈ Finset.range (4 * m + 1), coeff m (T n)) := by
    rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
    intro m
    rw [coeff_mk]
    refine hasSum_sum_of_ne_finset_zero (s := Finset.range (4 * m + 1)) fun n hn => ?_
    rw [Finset.mem_range] at hn
    rw [hT_coeff]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hlb := heckeV_lower_bound hj
    have hne : heckeV n j ≠ m := by nlinarith
    simp [hne]
  ext m
  have hm := congrArg (coeff m) h1
  change coeff m (C (2 : ℂ) * JbPS 1 ^ 2) = coeff m (rankid3RHSPS 1) at hm
  rw [coeff_C_mul, coeff_rankid3RHSPS] at hm
  have hRHS_m : coeff m (∑' n : ℕ, T n) =
      ∑ n ∈ Finset.range (4 * m + 1),
        ∑ j ∈ heckeIdx n, if heckeV n j = m then (-1 : ℂ) ^ ((n : ℤ) + j) else 0 := by
    rw [hT_hasSum.tsum_eq, coeff_mk]
    refine Finset.sum_congr rfl fun n _ => hT_coeff n m
  change coeff m (JbPS 1 ^ 2) = coeff m (∑' n : ℕ, T n)
  rw [hRHS_m]
  apply mul_left_cancel₀ (two_ne_zero (α := ℂ))
  rw [hm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hvm
  · simp only [one_zpow]
    ring
  · rw [mul_zero]

end

end Papers.arxiv_2012_06676
