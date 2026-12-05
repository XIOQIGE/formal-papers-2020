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
import PaperLib.NumberTheory.QSeries.ThetaDissection
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Formal Power Series API and Analytic Bridge for $J_b$ and $J_{b,a}$

This module establishes the basic formal power series API for $J_b$ and $J_{b,a}$ (symmetry,
expansion, Jacobi triple product series form, and base-doubling product reductions), together
with the analytic evaluation bridge from $\mathbb{C}\llbracket X \rrbracket$ to $\mathbb{C}$ on
the open unit disk $\{|q| < 1\}$. All proofs use only standard Lean axioms.

## Main results

* `JbPS_eq_expand_pentagonal`, `JbPS_eq_qPochInfPS`, `JbaPS_symm`, `expand_JbPS`,
  `expand_JbaPS`, `JbaPS_eq_tsum`: structural power series identities for $J_b$ and $J_{b,a}$.
* `tsum_coeff_mul`, `summable_norm_coeff_mul`, `summable_norm_coeff_qPochInfPS`,
  `tsum_coeff_qPochInfPS_eq_qPochhammerInf`, `summable_norm_coeff_JbPS`,
  `tsum_coeff_JbPS_eq_Jb`, `summable_norm_coeff_JbaPS`, `tsum_coeff_JbaPS_eq_Jba`:
  analytic evaluation bridge from `ℂ⟦X⟧` to `ℂ` on `{‖q‖ < 1}`.
* `JbaPS_two_mul_mul`, `JbaPS_ten_one_mul_four`, `JbaPS_ten_two_mul_three`:
  base-doubling product reductions relating $J_{2b,a}$ and $J_{b,a}$ (Eq. `(eq:Jsimp)`).
-/

namespace Papers.arxiv_2012_06676

open scoped BigOperators PowerSeries.WithPiTopology
open PowerSeries

public section

/-! ### Section 1: Basic `JbPS` and `JbaPS` Power Series API -/

/-- `JbPS b` equals the `b`-expansion of Euler's pentagonal series for `b ≠ 0`. -/
theorem JbPS_eq_expand_pentagonal {b : ℕ} (hb : b ≠ 0) :
    JbPS b = PowerSeries.expand b hb (PowerSeries.pentagonalSeries ℂ) :=
  JbPS_eq_expand hb

/-- `JbPS b` equals the infinite $q$-Pochhammer product $(X^b; X^b)_\infty$ for `b ≠ 0`. -/
theorem JbPS_eq_qPochInfPS {b : ℕ} (hb : b ≠ 0) :
    JbPS b = qPochInfPS (X ^ b) (X ^ b) := by
  rw [JbPS_eq_expand hb, PowerSeries.expand_pentagonalSeries_eq_tprod hb, qPochInfPS_def]
  congr 1; ext n
  rw [← pow_mul, ← pow_add]
  congr 2; ring

/-- Reflection symmetry $J_{b, b - a} = J_{b, a}$ for `a ≤ b`. -/
theorem JbaPS_symm {b a : ℕ} (hab : a ≤ b) : JbaPS b (b - a) = JbaPS b a := by
  rw [JbaPS_def, JbaPS_def, Nat.sub_sub_self hab]
  ring

private lemma expand_expand_ps {k b : ℕ} (hk : k ≠ 0) (hb : b ≠ 0) (f : ℂ⟦X⟧) :
    PowerSeries.expand k hk (PowerSeries.expand b hb f) =
      PowerSeries.expand (k * b) (mul_ne_zero hk hb) f := by
  ext n
  rw [coeff_expand, coeff_expand, coeff_expand]
  by_cases h1 : k ∣ n
  · simp only [h1, ↓reduceIte]
    obtain ⟨m, hm⟩ := h1
    have hdiv : n / k = m := by rw [hm, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hk)]
    by_cases h2 : b ∣ n / k
    · have h3 : k * b ∣ n := by
        obtain ⟨j, hj⟩ := h2
        rw [hdiv] at hj
        exact ⟨j, by rw [hm, hj, mul_assoc]⟩
      simp only [h2, h3, ↓reduceIte]
      rw [Nat.div_div_eq_div_mul]
    · have h3 : ¬ k * b ∣ n := by
        intro ⟨j, hj⟩
        apply h2
        rw [hdiv]
        exact ⟨j, mul_left_cancel₀ hk (by rw [← hm, hj, mul_assoc])⟩
      simp only [h2, h3, ↓reduceIte]
  · have h3 : ¬ k * b ∣ n := by
      intro ⟨j, hj⟩
      exact h1 ⟨b * j, by rw [hj, mul_assoc]⟩
    simp only [h1, h3, ↓reduceIte]

/-- Expanding $J_b(X)$ by $X \mapsto X^k$ gives $J_{kb}(X)$. -/
theorem expand_JbPS {k b : ℕ} (hk : k ≠ 0) (hb : b ≠ 0) :
    PowerSeries.expand k hk (JbPS b) = JbPS (k * b) := by
  rw [JbPS_eq_expand hb, JbPS_eq_expand (mul_ne_zero hk hb), expand_expand_ps]

/-- Expanding $J_{b,a}(X)$ by $X \mapsto X^k$ gives $J_{kb, ka}(X)$. -/
theorem expand_JbaPS {k b a : ℕ} (hk : k ≠ 0) (hb : b ≠ 0) :
    PowerSeries.expand k hk (JbaPS b a) = JbaPS (k * b) (k * a) := by
  have hXb : constantCoeff ((X : ℂ⟦X⟧) ^ b) = 0 := by simp [hb]
  have expand_qPoch : ∀ m : ℕ,
      PowerSeries.expand k hk (qPochInfPS (X ^ m) (X ^ b)) =
        qPochInfPS (X ^ (k * m)) (X ^ (k * b)) := by
    intro m
    rw [qPochInfPS_def, qPochInfPS_def,
      PowerSeries.expand_tprod (PowerSeries.multipliable_one_sub_mul_pow _ hXb) k hk]
    refine congrArg tprod (funext fun n => ?_)
    simp only [map_sub, map_one, map_mul, map_pow, expand_X, ← pow_mul, mul_assoc]
  rw [JbaPS_def, JbaPS_def, map_mul, map_mul, expand_qPoch a, expand_qPoch (b - a),
    expand_JbPS hk hb, Nat.mul_sub]

/-- Nonnegativity of the exponent $b \binom{k}{2} + a k$ in the Jacobi triple product
expansion of $J_{b,a}$ for $a \le b$. -/
theorem jba_exp_nonneg {b a : ℕ} (hab : a ≤ b) (k : ℤ) :
    0 ≤ (b : ℤ) * (k * (k - 1) / 2) + (a : ℤ) * k := by
  cases k with
  | ofNat n =>
    change 0 ≤ (b : ℤ) * ((n : ℤ) * ((n : ℤ) - 1) / 2) + (a : ℤ) * (n : ℤ)
    have h1 : (0 : ℤ) ≤ (n : ℤ) * ((n : ℤ) - 1) / 2 := by
      cases n with
      | zero => simp
      | succ m =>
        have : (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) - 1) := by
          push_cast; nlinarith
        exact Int.ediv_nonneg this (by decide)
    nlinarith
  | negSucc n =>
    have hrew : Int.negSucc n * (Int.negSucc n - 1) / 2 =
        ((n + 1 : ℕ) : ℤ) * ((n + 2 : ℕ) : ℤ) / 2 := by
      refine congrArg (· / 2) ?_
      change -((n + 1 : ℕ) : ℤ) * (-((n + 1 : ℕ) : ℤ) - 1) =
        ((n + 1 : ℕ) : ℤ) * ((n + 2 : ℕ) : ℤ)
      push_cast; ring
    rw [hrew]
    have h2 : ((n + 1 : ℕ) : ℤ) ≤ ((n + 1 : ℕ) : ℤ) * ((n + 2 : ℕ) : ℤ) / 2 := by
      have hev : 2 ∣ ((n + 1 : ℕ) : ℤ) * ((n + 2 : ℕ) : ℤ) := by
        rcases Int.even_or_odd (n : ℤ) with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact ⟨(2 * t + 1) * (t + 1), by push_cast; nlinarith⟩
        · exact ⟨(t + 1) * (2 * t + 3), by push_cast; nlinarith⟩
      obtain ⟨q, hq⟩ := hev
      rw [hq, Int.mul_ediv_cancel_left _ (by decide)]
      push_cast at hq ⊢
      nlinarith
    have hneg : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := rfl
    rw [hneg]
    have hab' : (a : ℤ) ≤ (b : ℤ) := Int.ofNat_le.mpr hab
    nlinarith

private lemma jacobiTerm_neg_X_pow {b a : ℕ} (hab : a ≤ b) (k : ℤ) :
    QAnalogue.jacobiTerm (-(X : ℂ⟦X⟧) ^ a) (-(X : ℂ⟦X⟧) ^ (b - a)) k =
      C ((-1 : ℂ) ^ k) * X ^ (((b : ℤ) * (k * (k - 1) / 2) + (a : ℤ) * k).toNat) := by
  rw [QAnalogue.jacobiTerm_neg_neg]
  have hsign : ((-1 : ℂ⟦X⟧) ^ k.natAbs) = C ((-1 : ℂ) ^ k) := by
    rw [show (-1 : ℂ⟦X⟧) = C (-1) by simp, ← map_pow]
    congr 1
    cases k with
    | ofNat n => simp
    | negSucc n =>
      rw [Int.natAbs_negSucc, zpow_negSucc, ← inv_pow, inv_neg, inv_one]
  rw [hsign]
  congr 1
  cases k with
  | ofNat n =>
    rw [QAnalogue.jacobiTerm_ofNat, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    have htri : n * (n + 1) / 2 = n * (n - 1) / 2 + n := by
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel]
        have h1 : (m + 1) * (m + 1 + 1) = (m + 1) * m + 2 * (m + 1) := by ring
        rw [h1, Nat.add_mul_div_left _ _ (by decide)]
    have hdiv : ((n : ℤ) * ((n : ℤ) - 1) / 2) = ((n * (n - 1) / 2 : ℕ) : ℤ) := by
      cases n with
      | zero => simp
      | succ m =>
        have h1 : ((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) - 1) =
            (((m + 1) * m : ℕ) : ℤ) := by push_cast; ring
        rw [h1]
        norm_cast
    rw [Int.ofNat_eq_natCast, hdiv]
    have hnat : ((b : ℤ) * ((n * (n - 1) / 2 : ℕ) : ℤ) + (a : ℤ) * (n : ℤ)).toNat =
        b * (n * (n - 1) / 2) + a * n := by
      exact_mod_cast Int.toNat_natCast (b * (n * (n - 1) / 2) + a * n)
    rw [hnat, htri, mul_add, add_right_comm, ← add_mul, Nat.add_sub_of_le hab]
  | negSucc n =>
    rw [QAnalogue.jacobiTerm_negSucc, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    have htri : (n + 1) * (n + 2) / 2 = n * (n + 1) / 2 + (n + 1) := by
      have h1 : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by ring
      rw [h1, Nat.add_mul_div_left _ _ (by decide)]
    have hdiv : (Int.negSucc n * (Int.negSucc n - 1) / 2) =
        (((n + 1) * (n + 2) / 2 : ℕ) : ℤ) := by
      have h1 : Int.negSucc n * (Int.negSucc n - 1) = (((n + 1) * (n + 2) : ℕ) : ℤ) := by
        have hns : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := rfl
        rw [hns]; push_cast; ring
      rw [h1]
      norm_cast
    rw [hdiv]
    have hns : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := rfl
    rw [hns]
    have hle : a * (n + 1) ≤ b * ((n + 1) * (n + 2) / 2) := by
      have h1 : n + 1 ≤ (n + 1) * (n + 2) / 2 := by
        rw [htri]; omega
      exact le_trans (Nat.mul_le_mul_right _ hab) (Nat.mul_le_mul_left _ h1)
    have hEq : (b : ℤ) * (((n + 1) * (n + 2) / 2 : ℕ) : ℤ) + (a : ℤ) * -((n + 1 : ℕ) : ℤ) =
        ((b * ((n + 1) * (n + 2) / 2) - a * (n + 1) : ℕ) : ℤ) := by
      rw [Nat.cast_sub hle]; push_cast; ring
    rw [hEq, Int.toNat_natCast]
    have hsub : (b - a) * ((n + 1) * (n + 2) / 2) + a * ((n + 1) * (n + 2) / 2) =
        b * ((n + 1) * (n + 2) / 2) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hab]
    have ha_split : a * ((n + 1) * (n + 2) / 2) = a * (n * (n + 1) / 2) + a * (n + 1) := by
      rw [htri, Nat.mul_add]
    omega

/-- Jacobi triple product series expansion of $J_{b,a}$ in `ℂ⟦X⟧` for `0 < a < b`. -/
theorem JbaPS_eq_tsum {b a : ℕ} (ha : 0 < a) (hab : a < b) :
    JbaPS b a =
      ∑' k : ℤ, C ((-1 : ℂ) ^ k) * X ^ (((b : ℤ) * (k * (k - 1) / 2) + (a : ℤ) * k).toNat) := by
  have hb : b ≠ 0 := (lt_trans ha hab).ne'
  have hba : 0 < b - a := Nat.sub_pos_of_lt hab
  have ha0 : constantCoeff (-(X : ℂ⟦X⟧) ^ a) = 0 := by simp [ha.ne']
  have hb0 : constantCoeff (-(X : ℂ⟦X⟧) ^ (b - a)) = 0 := by simp [hba.ne']
  have hmul : (-(X : ℂ⟦X⟧) ^ a) * (-(X : ℂ⟦X⟧) ^ (b - a)) = X ^ b := by
    rw [neg_mul_neg, ← pow_add, Nat.add_sub_of_le hab.le]
  have hjtp := PowerSeries.jacobi_triple_product (R := ℂ) ha0 hb0
  rw [hmul] at hjtp
  have h1 : (∏' n : ℕ, (1 - ((X : ℂ⟦X⟧) ^ b) ^ (n + 1))) = JbPS b := by
    rw [JbPS_eq_qPochInfPS hb, qPochInfPS_def]
    refine congrArg tprod (funext fun n => ?_)
    rw [pow_succ']
  have h2 : (∏' n : ℕ, (1 + (-(X : ℂ⟦X⟧) ^ a) * ((X : ℂ⟦X⟧) ^ b) ^ n)) =
      qPochInfPS (X ^ a) (X ^ b) := by
    rw [qPochInfPS_def]; refine congrArg tprod (funext fun n => by ring)
  have h3 : (∏' n : ℕ, (1 + (-(X : ℂ⟦X⟧) ^ (b - a)) * ((X : ℂ⟦X⟧) ^ b) ^ n)) =
      qPochInfPS (X ^ (b - a)) (X ^ b) := by
    rw [qPochInfPS_def]; refine congrArg tprod (funext fun n => by ring)
  rw [h1, h2, h3] at hjtp
  rw [JbaPS_def, show qPochInfPS (X ^ a) (X ^ b) * qPochInfPS (X ^ (b - a)) (X ^ b) * JbPS b =
    JbPS b * qPochInfPS (X ^ a) (X ^ b) * qPochInfPS (X ^ (b - a)) (X ^ b) by ring, hjtp]
  exact congrArg tsum (funext fun k => jacobiTerm_neg_X_pow hab.le k)

/-! ### Section 2: Analytic Evaluation Bridge (`ℂ⟦X⟧` to `ℂ` on `{‖q‖ < 1}`) -/

private lemma summable_norm_coeff_mul_aux {F G : ℂ⟦X⟧} {q : ℂ}
    (hF : Summable fun n : ℕ => ‖coeff n F * q ^ n‖)
    (hG : Summable fun n : ℕ => ‖coeff n G * q ^ n‖) :
    Summable fun n : ℕ => ‖coeff n (F * G) * q ^ n‖ := by
  have hanti : Summable fun n : ℕ =>
      ∑ ij ∈ Finset.antidiagonal n, ‖coeff ij.1 F * q ^ ij.1‖ * ‖coeff ij.2 G * q ^ ij.2‖ := by
    apply summable_of_sum_range_le
      (fun n => Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (c := (∑' i : ℕ, ‖coeff i F * q ^ i‖) * (∑' j : ℕ, ‖coeff j G * q ^ j‖))
    intro M
    calc ∑ n ∈ Finset.range M,
            ∑ ij ∈ Finset.antidiagonal n, ‖coeff ij.1 F * q ^ ij.1‖ * ‖coeff ij.2 G * q ^ ij.2‖
        = ∑ p ∈ (Finset.range M).biUnion Finset.antidiagonal,
            ‖coeff p.1 F * q ^ p.1‖ * ‖coeff p.2 G * q ^ p.2‖ := by
          rw [Finset.sum_biUnion]
          intro m _ n _ hmn
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hpm hpn
          exact hmn ((Finset.mem_antidiagonal.mp hpm).symm.trans (Finset.mem_antidiagonal.mp hpn))
      _ ≤ ∑ p ∈ Finset.range M ×ˢ Finset.range M,
            ‖coeff p.1 F * q ^ p.1‖ * ‖coeff p.2 G * q ^ p.2‖ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun _ _ _ => by positivity)
          rw [Finset.mem_biUnion] at hp
          obtain ⟨n, hn, hpn⟩ := hp
          have h1 := Finset.mem_range.mp hn
          have h2 := Finset.mem_antidiagonal.mp hpn
          exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
            Finset.mem_range.mpr (by omega)⟩
      _ = (∑ i ∈ Finset.range M, ‖coeff i F * q ^ i‖) *
            (∑ j ∈ Finset.range M, ‖coeff j G * q ^ j‖) := by
          simp only [Finset.sum_product, ← Finset.sum_mul_sum]
      _ ≤ (∑' i : ℕ, ‖coeff i F * q ^ i‖) * (∑' j : ℕ, ‖coeff j G * q ^ j‖) :=
          mul_le_mul (hF.sum_le_tsum _ fun _ _ => norm_nonneg _)
            (hG.sum_le_tsum _ fun _ _ => norm_nonneg _)
            (Finset.sum_nonneg fun _ _ => norm_nonneg _)
            (tsum_nonneg fun _ => norm_nonneg _)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hanti
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  calc ‖∑ ij ∈ Finset.antidiagonal n, coeff ij.1 F * coeff ij.2 G * q ^ n‖
      ≤ ∑ ij ∈ Finset.antidiagonal n, ‖coeff ij.1 F * coeff ij.2 G * q ^ n‖ := norm_sum_le _ _
    _ = ∑ ij ∈ Finset.antidiagonal n,
          ‖coeff ij.1 F * q ^ ij.1‖ * ‖coeff ij.2 G * q ^ ij.2‖ := by
        refine Finset.sum_congr rfl fun ij hij => ?_
        have hsum : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
        rw [← hsum, pow_add]
        rw [show coeff ij.1 F * coeff ij.2 G * (q ^ ij.1 * q ^ ij.2) =
          (coeff ij.1 F * q ^ ij.1) * (coeff ij.2 G * q ^ ij.2) by ring, norm_mul]

/-- Cauchy product for power series that converge absolutely at `q`. -/
theorem tsum_coeff_mul {F G : ℂ⟦X⟧} {q : ℂ}
    (hF : Summable fun n : ℕ => ‖coeff n F * q ^ n‖)
    (hG : Summable fun n : ℕ => ‖coeff n G * q ^ n‖) :
    (∑' n : ℕ, coeff n (F * G) * q ^ n) =
      (∑' n : ℕ, coeff n F * q ^ n) * (∑' n : ℕ, coeff n G * q ^ n) := by
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hF hG]
  congr 1; ext n
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have hsum : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
  rw [← hsum, pow_add]; ring

/-- Absolute summability is preserved by multiplication in `ℂ⟦X⟧`. -/
theorem summable_norm_coeff_mul {F G : ℂ⟦X⟧} {q : ℂ}
    (hF : Summable fun n : ℕ => ‖coeff n F * q ^ n‖)
    (hG : Summable fun n : ℕ => ‖coeff n G * q ^ n‖) :
    Summable fun n : ℕ => ‖coeff n (F * G) * q ^ n‖ :=
  summable_norm_coeff_mul_aux hF hG

private lemma hasSum_coeff_mul_one_sub_C_X_pow {F : ℂ⟦X⟧} {q c v : ℂ} {m : ℕ}
    (hF : HasSum (fun n : ℕ => coeff n F * q ^ n) v) :
    HasSum (fun n : ℕ => coeff n (F * (1 - C c * X ^ m)) * q ^ n)
      (v * (1 - c * q ^ m)) := by
  have hshift : HasSum (fun n : ℕ => coeff n (X ^ m * F) * q ^ n) (v * q ^ m) := by
    rw [← hasSum_nat_add_iff' m]
    have hzero : ∑ i ∈ Finset.range m, coeff i (X ^ m * F) * q ^ i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hnot : ¬ m ≤ i := not_le.mpr (Finset.mem_range.mp hi)
      simp [coeff_X_pow_mul', hnot]
    rw [hzero, sub_zero]
    have hfun : (fun n : ℕ => coeff (n + m) (X ^ m * F) * q ^ (n + m)) =
        fun n : ℕ => (coeff n F * q ^ n) * q ^ m := by
      ext n
      simp [coeff_X_pow_mul', pow_add, mul_assoc]
    rw [hfun]
    exact hF.mul_right (q ^ m)
  have hrew : (fun n : ℕ => coeff n (F * (1 - C c * X ^ m)) * q ^ n) =
      fun n : ℕ => coeff n F * q ^ n - c * (coeff n (X ^ m * F) * q ^ n) := by
    ext n
    have h1 : F * (1 - C c * X ^ m) = F - C c * (X ^ m * F) := by ring
    rw [h1, map_sub, coeff_C_mul]
    ring
  rw [hrew, show v * (1 - c * q ^ m) = v - c * (v * q ^ m) by ring]
  exact hF.sub (hshift.mul_left c)

private lemma hasSum_coeff_mul_one_add_C_X_pow_real {P : ℝ⟦X⟧} {r c v : ℝ} {m : ℕ}
    (hP : HasSum (fun n : ℕ => coeff n P * r ^ n) v) :
    HasSum (fun n : ℕ => coeff n (P * (1 + C c * X ^ m)) * r ^ n)
      (v * (1 + c * r ^ m)) := by
  have hshift : HasSum (fun n : ℕ => coeff n (X ^ m * P) * r ^ n) (v * r ^ m) := by
    rw [← hasSum_nat_add_iff' m]
    have hzero : ∑ i ∈ Finset.range m, coeff i (X ^ m * P) * r ^ i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hnot : ¬ m ≤ i := not_le.mpr (Finset.mem_range.mp hi)
      simp [coeff_X_pow_mul', hnot]
    rw [hzero, sub_zero]
    have hfun : (fun n : ℕ => coeff (n + m) (X ^ m * P) * r ^ (n + m)) =
        fun n : ℕ => (coeff n P * r ^ n) * r ^ m := by
      ext n
      simp [coeff_X_pow_mul', pow_add, mul_assoc]
    rw [hfun]
    exact hP.mul_right (r ^ m)
  have hrew : (fun n : ℕ => coeff n (P * (1 + C c * X ^ m)) * r ^ n) =
      fun n : ℕ => coeff n P * r ^ n + c * (coeff n (X ^ m * P) * r ^ n) := by
    ext n
    have h1 : P * (1 + C c * X ^ m) = P + C c * (X ^ m * P) := by ring
    rw [h1, map_add, coeff_C_mul]
    ring
  rw [hrew, show v * (1 + c * r ^ m) = v + c * (v * r ^ m) by ring]
  exact hP.add (hshift.mul_left c)

private lemma hasSum_qPochPS (c q : ℂ) (a b N : ℕ) :
    HasSum (fun n : ℕ => coeff n (qPochPS (C c * X ^ a) (X ^ b) N) * q ^ n)
      (TauCeti.qPochhammer (c * q ^ a) (q ^ b) N) := by
  induction N with
  | zero =>
    simp only [qPochPS_zero, TauCeti.qPochhammer_zero]
    have h0 : HasSum (fun n : ℕ => if n = 0 then (1 : ℂ) else 0) 1 := hasSum_ite_eq 0 1
    refine h0.congr_fun fun n => ?_
    cases n <;> simp
  | succ N ih =>
    rw [qPochPS_succ, TauCeti.qPochhammer_succ]
    have h1 : (C c * (X : ℂ⟦X⟧) ^ a) * ((X : ℂ⟦X⟧) ^ b) ^ N = C c * X ^ (a + b * N) := by
      rw [← pow_mul, mul_assoc, ← pow_add]
    have h2 : c * q ^ a * (q ^ b) ^ N = c * q ^ (a + b * N) := by
      rw [← pow_mul, mul_assoc, ← pow_add]
    rw [h1, h2]
    exact hasSum_coeff_mul_one_sub_C_X_pow ih

private lemma hasSum_posPochPS (c r : ℝ) (a b N : ℕ) :
    HasSum (fun n : ℕ => coeff n (∏ k ∈ Finset.range N,
        (1 + C c * (X : ℝ⟦X⟧) ^ a * ((X : ℝ⟦X⟧) ^ b) ^ k)) * r ^ n)
      (∏ k ∈ Finset.range N, (1 + c * r ^ (a + b * k))) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty]
    have h0 : HasSum (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) 1 := hasSum_ite_eq 0 1
    refine h0.congr_fun fun n => ?_
    cases n <;> simp
  | succ N ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have h1 : C c * (X : ℝ⟦X⟧) ^ a * ((X : ℝ⟦X⟧) ^ b) ^ N = C c * X ^ (a + b * N) := by
      rw [← pow_mul, mul_assoc, ← pow_add]
    rw [h1]
    exact hasSum_coeff_mul_one_add_C_X_pow_real ih

private lemma coeff_qPochPS_bound (c : ℂ) (a b N : ℕ) :
    (∀ n : ℕ, 0 ≤ coeff n (∏ k ∈ Finset.range N,
      (1 + C ‖c‖ * (X : ℝ⟦X⟧) ^ a * ((X : ℝ⟦X⟧) ^ b) ^ k))) ∧
    (∀ n : ℕ, ‖coeff n (qPochPS (C c * X ^ a) (X ^ b) N)‖ ≤
      coeff n (∏ k ∈ Finset.range N,
        (1 + C ‖c‖ * (X : ℝ⟦X⟧) ^ a * ((X : ℝ⟦X⟧) ^ b) ^ k))) := by
  induction N with
  | zero =>
    constructor <;> intro n <;> cases n <;> simp
  | succ N ih =>
    obtain ⟨hnn, hle⟩ := ih
    set F := qPochPS (C c * X ^ a) (X ^ b) N
    set P := ∏ k ∈ Finset.range N, (1 + C ‖c‖ * (X : ℝ⟦X⟧) ^ a * ((X : ℝ⟦X⟧) ^ b) ^ k)
    set m := a + b * N
    have hF : qPochPS (C c * X ^ a) (X ^ b) (N + 1) = F - C c * (X ^ m * F) := by
      rw [qPochPS_succ, ← pow_mul]
      have : C c * (X : ℂ⟦X⟧) ^ a * X ^ (b * N) = C c * X ^ m := by rw [mul_assoc, ← pow_add]
      rw [this]; ring
    have hP : (∏ k ∈ Finset.range (N + 1),
        (1 + C ‖c‖ * (X : ℝ⟦X⟧) ^ a * ((X : ℝ⟦X⟧) ^ b) ^ k)) =
        P + C ‖c‖ * (X ^ m * P) := by
      rw [Finset.prod_range_succ, ← pow_mul]
      have : C ‖c‖ * (X : ℝ⟦X⟧) ^ a * X ^ (b * N) = C ‖c‖ * X ^ m := by
        rw [mul_assoc, ← pow_add]
      rw [this]; ring
    rw [hF, hP]
    constructor
    · intro n
      rw [map_add, coeff_C_mul, coeff_X_pow_mul']
      split_ifs with hmn
      · exact add_nonneg (hnn n) (mul_nonneg (norm_nonneg c) (hnn (n - m)))
      · simp [hnn n]
    · intro n
      rw [map_sub, coeff_C_mul, coeff_X_pow_mul', map_add, coeff_C_mul, coeff_X_pow_mul']
      split_ifs with hmn
      · calc ‖coeff n F - c * coeff (n - m) F‖
            ≤ ‖coeff n F‖ + ‖c * coeff (n - m) F‖ := norm_sub_le _ _
          _ = ‖coeff n F‖ + ‖c‖ * ‖coeff (n - m) F‖ := by rw [norm_mul]
          _ ≤ coeff n P + ‖c‖ * coeff (n - m) P :=
              add_le_add (hle n) (mul_le_mul_of_nonneg_left (hle (n - m)) (norm_nonneg c))
      · simp [hle n]

private lemma coeff_posPochPS_mono (c : ℝ) (hc : 0 ≤ c) (a b : ℕ) :
    ∀ N M : ℕ, N ≤ M → ∀ n : ℕ,
      coeff n (∏ k ∈ Finset.range N, (1 + C c * (X : ℝ⟦X⟧) ^ a * ((X : ℝ⟦X⟧) ^ b) ^ k)) ≤
        coeff n (∏ k ∈ Finset.range M, (1 + C c * (X : ℝ⟦X⟧) ^ a * ((X : ℝ⟦X⟧) ^ b) ^ k)) := by
  intro N M hNM
  induction hNM with
  | refl => intro _; exact le_rfl
  | @step M hNM ih =>
    intro n
    refine le_trans (ih n) ?_
    set P := ∏ k ∈ Finset.range M, (1 + C c * (X : ℝ⟦X⟧) ^ a * ((X : ℝ⟦X⟧) ^ b) ^ k)
    have hP : (∏ k ∈ Finset.range (M + 1),
        (1 + C c * (X : ℝ⟦X⟧) ^ a * ((X : ℝ⟦X⟧) ^ b) ^ k)) =
        P + C c * (X ^ (a + b * M) * P) := by
      rw [Finset.prod_range_succ, ← pow_mul]
      have : C c * (X : ℝ⟦X⟧) ^ a * X ^ (b * M) = C c * X ^ (a + b * M) := by
        rw [mul_assoc, ← pow_add]
      rw [this]; ring
    rw [hP, map_add, coeff_C_mul, coeff_X_pow_mul']
    split_ifs with hmn
    · have hnn : 0 ≤ coeff (n - (a + b * M)) P := by
        have h1 := (coeff_qPochPS_bound (c : ℂ) a b M).1 (n - (a + b * M))
        simpa [Complex.norm_real, abs_of_nonneg hc] using h1
      linarith [mul_nonneg hc hnn]
    · simp

private lemma coeff_qPochInfPS_eq_qPochPS {c : ℂ} {a b : ℕ} (hb : 0 < b) {n N : ℕ} (hN : n < N) :
    coeff n (qPochInfPS (C c * X ^ a) (X ^ b)) =
      coeff n (qPochPS (C c * X ^ a) (X ^ b) N) := by
  have hXb : constantCoeff ((X : ℂ⟦X⟧) ^ b) = 0 := by simp [hb.ne']
  have hp := PowerSeries.hasProd_one_sub_mul_pow (C c * X ^ a) hXb
  rw [qPochInfPS_def, hp.tprod_eq, coeff_mk]
  have hstep : ∀ M : ℕ, n + 1 ≤ M →
      coeff n (∏ i ∈ Finset.range (n + 1),
          (1 - C c * (X : ℂ⟦X⟧) ^ a * ((X : ℂ⟦X⟧) ^ b) ^ i)) =
        coeff n (∏ i ∈ Finset.range M,
          (1 - C c * (X : ℂ⟦X⟧) ^ a * ((X : ℂ⟦X⟧) ^ b) ^ i)) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => rfl
    | succ M hM ih =>
      rw [ih, Finset.prod_range_succ]
      set F := ∏ i ∈ Finset.range M, (1 - C c * (X : ℂ⟦X⟧) ^ a * ((X : ℂ⟦X⟧) ^ b) ^ i)
      have h1 : F * (1 - C c * (X : ℂ⟦X⟧) ^ a * ((X : ℂ⟦X⟧) ^ b) ^ M) =
          F - C c * (X ^ (a + b * M) * F) := by
        rw [← pow_mul, mul_assoc (C c), ← pow_add]; ring
      rw [h1, map_sub, coeff_C_mul, coeff_X_pow_mul']
      have hlt : n < a + b * M := by nlinarith
      have hnot : ¬ a + b * M ≤ n := not_le.mpr hlt
      simp [hnot]
  rw [qPochPS_def]
  exact hstep N hN

private lemma coeff_posPochInfPS_eq_posPochPS {c : ℝ} {a b : ℕ} (hb : 0 < b) {n N : ℕ}
    (hN : n < N) :
    coeff n (∏' k : ℕ, (1 + C c * (X : ℝ⟦X⟧) ^ a * ((X : ℝ⟦X⟧) ^ b) ^ k)) =
      coeff n (∏ k ∈ Finset.range N, (1 + C c * (X : ℝ⟦X⟧) ^ a * ((X : ℝ⟦X⟧) ^ b) ^ k)) := by
  have hXb : constantCoeff ((X : ℝ⟦X⟧) ^ b) = 0 := by simp [hb.ne']
  have hp := PowerSeries.hasProd_one_add_mul_pow (C c * X ^ a) hXb
  rw [hp.tprod_eq, coeff_mk]
  have hstep : ∀ M : ℕ, n + 1 ≤ M →
      coeff n (∏ i ∈ Finset.range (n + 1),
          (1 + C c * (X : ℝ⟦X⟧) ^ a * ((X : ℝ⟦X⟧) ^ b) ^ i)) =
        coeff n (∏ i ∈ Finset.range M,
          (1 + C c * (X : ℝ⟦X⟧) ^ a * ((X : ℝ⟦X⟧) ^ b) ^ i)) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => rfl
    | succ M hM ih =>
      rw [ih, Finset.prod_range_succ]
      set P := ∏ i ∈ Finset.range M, (1 + C c * (X : ℝ⟦X⟧) ^ a * ((X : ℝ⟦X⟧) ^ b) ^ i)
      have h1 : P * (1 + C c * (X : ℝ⟦X⟧) ^ a * ((X : ℝ⟦X⟧) ^ b) ^ M) =
          P + C c * (X ^ (a + b * M) * P) := by
        rw [← pow_mul, mul_assoc (C c), ← pow_add]; ring
      rw [h1, map_add, coeff_C_mul, coeff_X_pow_mul']
      have hlt : n < a + b * M := by nlinarith
      have hnot : ¬ a + b * M ≤ n := not_le.mpr hlt
      simp [hnot]
  exact hstep N hN

private lemma summable_posPochInfPS {c : ℝ} (hc : 0 ≤ c) {a b : ℕ} (hb : 0 < b) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ =>
      coeff n (∏' k : ℕ, (1 + C c * (X : ℝ⟦X⟧) ^ a * ((X : ℝ⟦X⟧) ^ b) ^ k)) * r ^ n := by
  set P : ℝ⟦X⟧ := ∏' k : ℕ, (1 + C c * (X : ℝ⟦X⟧) ^ a * ((X : ℝ⟦X⟧) ^ b) ^ k)
  have hrb : r ^ b < 1 := pow_lt_one₀ hr0 hr1 hb.ne'
  have hnn : ∀ n : ℕ, 0 ≤ coeff n P * r ^ n := by
    intro n
    rw [coeff_posPochInfPS_eq_posPochPS hb (Nat.lt_succ_self n)]
    have h1 := (coeff_qPochPS_bound (c : ℂ) a b (n + 1)).1 n
    have h2 : 0 ≤ coeff n (∏ k ∈ Finset.range (n + 1),
        (1 + C c * (X : ℝ⟦X⟧) ^ a * ((X : ℝ⟦X⟧) ^ b) ^ k)) := by
      simpa [Complex.norm_real, abs_of_nonneg hc] using h1
    exact mul_nonneg h2 (pow_nonneg hr0 n)
  apply summable_of_sum_range_le hnn (c := Real.exp (c * r ^ a / (1 - r ^ b)))
  intro M
  set P_M : ℝ⟦X⟧ := ∏ k ∈ Finset.range M, (1 + C c * (X : ℝ⟦X⟧) ^ a * ((X : ℝ⟦X⟧) ^ b) ^ k)
  have heq : ∑ n ∈ Finset.range M, coeff n P * r ^ n =
      ∑ n ∈ Finset.range M, coeff n P_M * r ^ n :=
    Finset.sum_congr rfl fun n hn => by
      rw [coeff_posPochInfPS_eq_posPochPS hb (Finset.mem_range.mp hn)]
  rw [heq]
  have hhas := hasSum_posPochPS c r a b M
  have hnnM : ∀ n : ℕ, 0 ≤ coeff n P_M * r ^ n := by
    intro n
    have h1 := (coeff_qPochPS_bound (c : ℂ) a b M).1 n
    have h2 : 0 ≤ coeff n P_M := by simpa [Complex.norm_real, abs_of_nonneg hc] using h1
    exact mul_nonneg h2 (pow_nonneg hr0 n)
  have hle1 : ∑ n ∈ Finset.range M, coeff n P_M * r ^ n ≤
      ∏ k ∈ Finset.range M, (1 + c * r ^ (a + b * k)) := by
    rw [← hhas.tsum_eq]
    exact hhas.summable.sum_le_tsum (Finset.range M) (fun n _ => hnnM n)
  refine le_trans hle1 ?_
  have hle2 : ∏ k ∈ Finset.range M, (1 + c * r ^ (a + b * k)) ≤
      ∏ k ∈ Finset.range M, Real.exp (c * r ^ (a + b * k)) :=
    Finset.prod_le_prod₀ (fun k _ => by positivity) fun k _ => by
      linarith [Real.add_one_le_exp (c * r ^ (a + b * k))]
  refine le_trans hle2 ?_
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  have hgeom : ∑ k ∈ Finset.range M, c * r ^ (a + b * k) =
      c * r ^ a * ∑ k ∈ Finset.range M, (r ^ b) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [pow_add, pow_mul, mul_assoc]
  rw [hgeom, geom_sum_eq hrb.ne]
  have h2 : ((r ^ b) ^ M - 1) / (r ^ b - 1) ≤ 1 / (1 - r ^ b) := by
    rw [show ((r ^ b) ^ M - 1) / (r ^ b - 1) = (1 - (r ^ b) ^ M) / (1 - r ^ b) by
      rw [← neg_div_neg_eq, neg_sub, neg_sub]]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (pow_nonneg hr0 b) M]) (by linarith)
  calc c * r ^ a * (((r ^ b) ^ M - 1) / (r ^ b - 1))
      ≤ c * r ^ a * (1 / (1 - r ^ b)) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = c * r ^ a / (1 - r ^ b) := by ring

/-- Absolute summability of the power series `qPochInfPS (C c * X ^ a) (X ^ b)` on `{‖q‖ < 1}`. -/
theorem summable_norm_coeff_qPochInfPS {c : ℂ} {a b : ℕ} (hb : 0 < b) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ => ‖coeff n (qPochInfPS (C c * X ^ a) (X ^ b)) * q ^ n‖ := by
  have hP := summable_posPochInfPS (norm_nonneg c) (a := a) hb (norm_nonneg q) hq
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hP
  rw [norm_mul, norm_pow, coeff_qPochInfPS_eq_qPochPS hb (Nat.lt_succ_self n),
    coeff_posPochInfPS_eq_posPochPS hb (Nat.lt_succ_self n)]
  exact mul_le_mul_of_nonneg_right ((coeff_qPochPS_bound c a b (n + 1)).2 n)
    (pow_nonneg (norm_nonneg q) n)

/-- Analytic evaluation of `qPochInfPS (C c * X ^ a) (X ^ b)` on `{‖q‖ < 1}` equals
`TauCeti.qPochhammerInf (c * q ^ a) (q ^ b)`. -/
theorem tsum_coeff_qPochInfPS_eq_qPochhammerInf {c : ℂ} {a b : ℕ} (hb : 0 < b) {q : ℂ}
    (hq : ‖q‖ < 1) :
    (∑' n : ℕ, coeff n (qPochInfPS (C c * X ^ a) (X ^ b)) * q ^ n) =
      TauCeti.qPochhammerInf (c * q ^ a) (q ^ b) := by
  set F : ℂ⟦X⟧ := qPochInfPS (C c * X ^ a) (X ^ b)
  set P : ℝ⟦X⟧ := ∏' k : ℕ, (1 + C ‖c‖ * (X : ℝ⟦X⟧) ^ a * ((X : ℝ⟦X⟧) ^ b) ^ k)
  have hF_norm : Summable fun n : ℕ => ‖coeff n F * q ^ n‖ :=
    summable_norm_coeff_qPochInfPS hb hq
  have hF_sum : Summable fun n : ℕ => coeff n F * q ^ n := hF_norm.of_norm
  have hP_sum : Summable fun n : ℕ => coeff n P * ‖q‖ ^ n :=
    summable_posPochInfPS (norm_nonneg c) (a := a) hb (norm_nonneg q) hq
  have hqb : ‖q ^ b‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hb.ne'
  have htend1 : Filter.Tendsto (fun N : ℕ => TauCeti.qPochhammer (c * q ^ a) (q ^ b) N)
      Filter.atTop (nhds (TauCeti.qPochhammerInf (c * q ^ a) (q ^ b))) :=
    TauCeti.tendsto_qPochhammer hqb (c * q ^ a)
  have htend2 : Filter.Tendsto (fun N : ℕ => TauCeti.qPochhammer (c * q ^ a) (q ^ b) N)
      Filter.atTop (nhds (∑' n : ℕ, coeff n F * q ^ n)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htail : Filter.Tendsto (fun N : ℕ => ∑' n : ℕ, coeff (n + N) P * ‖q‖ ^ (n + N))
        Filter.atTop (nhds 0) := by
      have h1 := hP_sum.hasSum.tendsto_sum_nat
      have h2 : ∀ N : ℕ, (∑' n : ℕ, coeff (n + N) P * ‖q‖ ^ (n + N)) =
          (∑' n : ℕ, coeff n P * ‖q‖ ^ n) - ∑ n ∈ Finset.range N, coeff n P * ‖q‖ ^ n := by
        intro N
        have := hP_sum.sum_add_tsum_nat_add N
        linarith
      simp_rw [h2]
      simpa [sub_self] using
        (tendsto_const_nhds (x := ∑' n : ℕ, coeff n P * ‖q‖ ^ n)).sub h1
    rw [Metric.tendsto_atTop] at htail
    obtain ⟨N₀, hN₀⟩ := htail (ε / 2) (half_pos hε)
    refine ⟨N₀, fun N hN => ?_⟩
    set F_N := qPochPS (C c * X ^ a) (X ^ b) N
    have hFN_has := hasSum_qPochPS c q a b N
    have hdiff : (∑' n : ℕ, coeff n F * q ^ n) - TauCeti.qPochhammer (c * q ^ a) (q ^ b) N =
        ∑' n : ℕ, (coeff n F - coeff n F_N) * q ^ n := by
      rw [← hFN_has.tsum_eq, ← hF_sum.tsum_sub hFN_has.summable]
      congr 1; ext n; ring
    have hdiff_sum : Summable fun n : ℕ => (coeff n F - coeff n F_N) * q ^ n := by
      simpa [sub_mul] using hF_sum.sub hFN_has.summable
    have hsplit := hdiff_sum.sum_add_tsum_nat_add N
    have hinit : ∑ n ∈ Finset.range N, (coeff n F - coeff n F_N) * q ^ n = 0 :=
      Finset.sum_eq_zero fun n hn => by
        rw [coeff_qPochInfPS_eq_qPochPS hb (Finset.mem_range.mp hn), sub_self, zero_mul]
    rw [hinit, zero_add] at hsplit
    rw [dist_comm, Complex.dist_eq, hdiff, ← hsplit]
    have hmaj_sum : Summable fun n : ℕ => 2 * (coeff (n + N) P * ‖q‖ ^ (n + N)) :=
      (hP_sum.comp_injective (add_left_injective N)).mul_left 2
    have hterm : ∀ n : ℕ, ‖(coeff (n + N) F - coeff (n + N) F_N) * q ^ (n + N)‖ ≤
        2 * (coeff (n + N) P * ‖q‖ ^ (n + N)) := by
      intro n
      rw [norm_mul, norm_pow]
      have h1 : ‖coeff (n + N) F‖ ≤ coeff (n + N) P := by
        rw [coeff_qPochInfPS_eq_qPochPS hb (Nat.lt_succ_self _),
          coeff_posPochInfPS_eq_posPochPS hb (Nat.lt_succ_self _)]
        exact (coeff_qPochPS_bound c a b (n + N + 1)).2 (n + N)
      have h2 : ‖coeff (n + N) F_N‖ ≤ coeff (n + N) P := by
        refine le_trans ((coeff_qPochPS_bound c a b N).2 (n + N)) ?_
        rw [coeff_posPochInfPS_eq_posPochPS hb (Nat.lt_succ_self (n + N))]
        exact coeff_posPochPS_mono ‖c‖ (norm_nonneg c) a b N (n + N + 1) (by omega) (n + N)
      have h3 : ‖coeff (n + N) F - coeff (n + N) F_N‖ ≤ 2 * coeff (n + N) P := by
        calc ‖coeff (n + N) F - coeff (n + N) F_N‖
            ≤ ‖coeff (n + N) F‖ + ‖coeff (n + N) F_N‖ := norm_sub_le _ _
          _ ≤ coeff (n + N) P + coeff (n + N) P := add_le_add h1 h2
          _ = 2 * coeff (n + N) P := by ring
      calc ‖coeff (n + N) F - coeff (n + N) F_N‖ * ‖q‖ ^ (n + N)
          ≤ (2 * coeff (n + N) P) * ‖q‖ ^ (n + N) :=
            mul_le_mul_of_nonneg_right h3 (pow_nonneg (norm_nonneg q) _)
        _ = 2 * (coeff (n + N) P * ‖q‖ ^ (n + N)) := by ring
    have hnorm_le : ‖∑' n : ℕ, (coeff (n + N) F - coeff (n + N) F_N) * q ^ (n + N)‖ ≤
        2 * ∑' n : ℕ, coeff (n + N) P * ‖q‖ ^ (n + N) := by
      rw [← tsum_mul_left]
      exact le_trans (norm_tsum_le_tsum_norm (hmaj_sum.of_norm_bounded fun n => by
        simpa using hterm n))
        (Summable.tsum_le_tsum hterm (hmaj_sum.of_norm_bounded fun n => by simpa using hterm n)
          hmaj_sum)
    have hsmall := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun n => by
      rw [coeff_posPochInfPS_eq_posPochPS hb (Nat.lt_succ_self _)]
      exact mul_nonneg ((coeff_qPochPS_bound c a b _).1 _) (pow_nonneg (norm_nonneg q) _))]
      at hsmall
    linarith
  exact tendsto_nhds_unique htend2 htend1

/-- Absolute summability of `JbPS b` on `{‖q‖ < 1}`. -/
theorem summable_norm_coeff_JbPS {b : ℕ} (hb : 0 < b) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ => ‖coeff n (JbPS b) * q ^ n‖ := by
  rw [JbPS_eq_qPochInfPS hb.ne']
  simpa using summable_norm_coeff_qPochInfPS (c := 1) (a := b) hb hq

/-- Analytic evaluation of `JbPS b` on `{‖q‖ < 1}` equals `Jb b q`. -/
theorem tsum_coeff_JbPS_eq_Jb {b : ℕ} (hb : 0 < b) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, coeff n (JbPS b) * q ^ n) = Jb b q := by
  rw [JbPS_eq_qPochInfPS hb.ne', Jb_def]
  simpa using tsum_coeff_qPochInfPS_eq_qPochhammerInf (c := 1) (a := b) hb hq

/-- Absolute summability of `JbaPS b a` on `{‖q‖ < 1}` for `0 < a < b`. -/
theorem summable_norm_coeff_JbaPS {b a : ℕ} (ha : 0 < a) (hab : a < b) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ => ‖coeff n (JbaPS b a) * q ^ n‖ := by
  have hb : 0 < b := lt_trans ha hab
  rw [JbaPS_def]
  have h1 : Summable fun n : ℕ => ‖coeff n (qPochInfPS (X ^ a) (X ^ b)) * q ^ n‖ := by
    simpa using summable_norm_coeff_qPochInfPS (c := 1) (a := a) hb hq
  have h2 : Summable fun n : ℕ => ‖coeff n (qPochInfPS (X ^ (b - a)) (X ^ b)) * q ^ n‖ := by
    simpa using summable_norm_coeff_qPochInfPS (c := 1) (a := b - a) hb hq
  exact summable_norm_coeff_mul (summable_norm_coeff_mul h1 h2) (summable_norm_coeff_JbPS hb hq)

/-- Analytic evaluation of `JbaPS b a` on `{‖q‖ < 1}` equals `Jba b a q` for `0 < a < b`. -/
theorem tsum_coeff_JbaPS_eq_Jba {b a : ℕ} (ha : 0 < a) (hab : a < b) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, coeff n (JbaPS b a) * q ^ n) = Jba b (a : ℤ) q := by
  have hb : 0 < b := lt_trans ha hab
  have hba : 0 < b - a := Nat.sub_pos_of_lt hab
  rw [JbaPS_def]
  have h1 : Summable fun n : ℕ => ‖coeff n (qPochInfPS (X ^ a) (X ^ b)) * q ^ n‖ := by
    simpa using summable_norm_coeff_qPochInfPS (c := 1) (a := a) hb hq
  have h2 : Summable fun n : ℕ => ‖coeff n (qPochInfPS (X ^ (b - a)) (X ^ b)) * q ^ n‖ := by
    simpa using summable_norm_coeff_qPochInfPS (c := 1) (a := b - a) hb hq
  have h3 := summable_norm_coeff_JbPS hb hq
  rw [tsum_coeff_mul (summable_norm_coeff_mul h1 h2) h3, tsum_coeff_mul h1 h2]
  have he1 : (∑' n : ℕ, coeff n (qPochInfPS (X ^ a) (X ^ b)) * q ^ n) =
      TauCeti.qPochhammerInf (q ^ a) (q ^ b) := by
    simpa using tsum_coeff_qPochInfPS_eq_qPochhammerInf (c := 1) (a := a) hb hq
  have he2 : (∑' n : ℕ, coeff n (qPochInfPS (X ^ (b - a)) (X ^ b)) * q ^ n) =
      TauCeti.qPochhammerInf (q ^ (b - a)) (q ^ b) := by
    simpa using tsum_coeff_qPochInfPS_eq_qPochhammerInf (c := 1) (a := b - a) hb hq
  rw [he1, he2, tsum_coeff_JbPS_eq_Jb hb hq, Jb_def, Jba_def]
  by_cases hq0 : q = 0
  · subst hq0
    simp [zero_pow ha.ne', zero_pow hba.ne', zero_pow hb.ne', jTheta_def,
      TauCeti.qTheta_zero_left]
  · have hqb : ‖q ^ b‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hb.ne'
    rw [jTheta_eq_prod hqb, zpow_natCast]
    have hpow : q ^ b * (q ^ a)⁻¹ = q ^ (b - a) := by
      calc q ^ b * (q ^ a)⁻¹
          = q ^ (a + (b - a)) * (q ^ a)⁻¹ := by rw [Nat.add_sub_of_le hab.le]
        _ = q ^ (b - a) * (q ^ a * (q ^ a)⁻¹) := by rw [pow_add]; ring
        _ = q ^ (b - a) := by rw [mul_inv_cancel₀ (pow_ne_zero a hq0), mul_one]
    rw [hpow]

/-! ### Section 3: Eq. `(eq:Jsimp)` Product Reductions -/

private lemma qPochInfPS_split_two {a b : ℕ} (hb : 0 < b) :
    qPochInfPS (X ^ a) (X ^ b) =
      qPochInfPS (X ^ a) (X ^ (2 * b)) * qPochInfPS (X ^ (a + b)) (X ^ (2 * b)) := by
  rw [qPochInfPS_def, qPochInfPS_def, qPochInfPS_def]
  have hg : ∀ d : ℕ, ∃ B : ℕ, ∀ i : ℕ, B ≤ i →
      (X : ℂ⟦X⟧) ^ (d + 1) ∣ (1 - (X : ℂ⟦X⟧) ^ a * ((X : ℂ⟦X⟧) ^ b) ^ i) - 1 := by
    intro d
    refine ⟨d + 1, fun i hi => ?_⟩
    rw [sub_sub_cancel_left, ← pow_mul, ← pow_add]
    have hle : d + 1 ≤ a + b * i := by nlinarith
    exact dvd_neg.mpr (pow_dvd_pow X hle)
  rw [PowerSeries.tprod_eq_prod_range_tprod_mul_add (m := 2) (by decide) hg,
    Finset.prod_range_succ, Finset.prod_range_one]
  congr 1
  · congr 1; ext n
    simp only [add_zero, ← pow_mul]
    congr 3; ring
  · congr 1; ext n
    simp only [← pow_mul, ← pow_add]
    congr 2; ring

/-- General base-doubling identity:
$J_{2b, a} J_{2b, b - a} J_b = J_{b, a} J_{2b}^2$ for `0 < a < b`. -/
theorem JbaPS_two_mul_mul {b a : ℕ} (ha : 0 < a) (hab : a < b) :
    JbaPS (2 * b) a * JbaPS (2 * b) (b - a) * JbPS b = JbaPS b a * JbPS (2 * b) ^ 2 := by
  have hb : 0 < b := lt_trans ha hab
  rw [JbaPS_def, JbaPS_def, JbaPS_def, qPochInfPS_split_two (a := a) hb,
    qPochInfPS_split_two (a := b - a) hb]
  have h1 : 2 * b - a = b - a + b := by omega
  have h2 : 2 * b - (b - a) = a + b := by omega
  rw [h1, h2]
  ring

/-- First identity of Eq. `(eq:Jsimp)`: $J_{10,1} J_{10,4} J_5 = J_{5,1} J_{10}^2$. -/
theorem JbaPS_ten_one_mul_four :
    JbaPS 10 1 * JbaPS 10 4 * JbPS 5 = JbaPS 5 1 * JbPS 10 ^ 2 :=
  JbaPS_two_mul_mul (b := 5) (a := 1) (by decide) (by decide)

/-- Second identity of Eq. `(eq:Jsimp)`: $J_{10,2} J_{10,3} J_5 = J_{5,2} J_{10}^2$. -/
theorem JbaPS_ten_two_mul_three :
    JbaPS 10 2 * JbaPS 10 3 * JbPS 5 = JbaPS 5 2 * JbPS 10 ^ 2 :=
  JbaPS_two_mul_mul (b := 5) (a := 2) (by decide) (by decide)

end

end Papers.arxiv_2012_06676
