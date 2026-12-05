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
public import Papers.arxiv_2012_06676.RankId3

import PaperLib.NumberTheory.QSeries.ThetaDissection
import Papers.arxiv_2012_06676.JbaPowerSeries
import Papers.arxiv_2012_06676.RankGenFuncBasic
import Papers.arxiv_2012_06676.ThetaDissections5

/-!
# Section 4 Auxiliary Dissections for Ramanujan's Mod $5$ Rank Identity (`lem:U503ids`)

This module defines the auxiliary formal power series $\widetilde{R}(z, q)$, Ramanujan's fifth-order
rank-difference series $\phi(q)$ and $\psi(q)$, and the specializations $\widetilde{R}(q, q^5)$ and
$\widetilde{R}(q^2, q^5)$ from Section 4 of Frank Garvan's paper *"A new approach to the Dyson rank
conjectures"* (`arXiv:2012.06676`). It proves the product-shift identities (`eq:Rtwidq15` and its
$q^2$-analog), the Hecke–Rogers double-sum expansions (`eq:Rtwidq15id` and its $q^2$-analog), and
Lemma `lem:U503ids` (`eq:U50` and `eq:U54`). All proofs use standard Lean axioms only.

## Main definitions and results

* `RtwidPS`: formal power series $\widetilde{R}(z, X) = (1+z)(z^2 X; X)_\infty (z^{-2} X; X)_\infty
  (X; X)_\infty R(z; X)$ (Eq. `(eq:Rtwiddef)`).
* `ramanujanPhi5PS`, `ramanujanPsi5PS`, `ramanujanPsi5DivXPS`: Ramanujan's mod $5$ mock-theta
  type series $\phi(X)$, $\psi(X)$, and $\psi(X) / X$.
* `RtwidQ15PS`, `RtwidQ25PS`: formal power series specializations $\widetilde{R}(X, X^5)$ and
  $\widetilde{R}(X^2, X^5)$.
* `eq_Rtwidq15`, `eq_Rtwidq25`: $\widetilde{R}(X, X^5) = J_{5,2}(1 + \phi(X))$ and
  $\widetilde{R}(X^2, X^5) = J_{5,1}(1 + \psi(X))$.
* `eq_Rtwidq15id`, `eq_Rtwidq25id`: Hecke–Rogers double-sum formulas for $\widetilde{R}(X, X^5)$
  and $\widetilde{R}(X^2, X^5)$.
* `eq_U50`, `eq_U54_mul_X`, `eq_U54`: Lemma `lem:U503ids` evaluating
  $U_{5,0}(\widetilde{R}(\zeta_5, X))$ and $U_{5,4}(\widetilde{R}(\zeta_5, X))$.
-/

namespace Papers.arxiv_2012_06676

open scoped BigOperators PowerSeries.WithPiTopology
open Complex Filter PowerSeries Topology

public section

/-! ### Section 1: Core Formal Power Series Definitions -/

/-- Auxiliary rank product series $\widetilde{R}(z, X) = (1 + z)(z^2 X; X)_\infty
(z^{-2} X; X)_\infty (X; X)_\infty R(z; X)$ (Eq. `(eq:Rtwiddef)`). -/
noncomputable def RtwidPS (z : ℂ) : ℂ⟦X⟧ :=
  C (1 + z) * qPochInfPS (C (z ^ 2) * X) X * qPochInfPS (C (z⁻¹ ^ 2) * X) X * JbPS 1 *
    rankGenSeries z

theorem RtwidPS_def (z : ℂ) :
    RtwidPS z =
      C (1 + z) * qPochInfPS (C (z ^ 2) * X) X * qPochInfPS (C (z⁻¹ ^ 2) * X) X * JbPS 1 *
        rankGenSeries z := by rfl

/-- Ramanujan's mod $5$ series $\phi(X) = -1 + \sum_{n=0}^\infty \frac{X^{5n^2}}
{(X; X^5)_{n+1} (X^4; X^5)_n}$ from Ramanujan's Lost Notebook. -/
noncomputable def ramanujanPhi5PS : ℂ⟦X⟧ :=
  -1 + ∑' n : ℕ, X ^ (5 * n ^ 2) *
    invOfUnit (qPochPS X (X ^ 5) (n + 1) * qPochPS (X ^ 4) (X ^ 5) n) 1

theorem ramanujanPhi5PS_def :
    ramanujanPhi5PS =
      -1 + ∑' n : ℕ, X ^ (5 * n ^ 2) *
        invOfUnit (qPochPS X (X ^ 5) (n + 1) * qPochPS (X ^ 4) (X ^ 5) n) 1 := by rfl

/-- Ramanujan's mod $5$ series $\psi(X) = -1 + \sum_{n=0}^\infty \frac{X^{5n^2}}
{(X^2; X^5)_{n+1} (X^3; X^5)_n}$ from Ramanujan's Lost Notebook. -/
noncomputable def ramanujanPsi5PS : ℂ⟦X⟧ :=
  -1 + ∑' n : ℕ, X ^ (5 * n ^ 2) *
    invOfUnit (qPochPS (X ^ 2) (X ^ 5) (n + 1) * qPochPS (X ^ 3) (X ^ 5) n) 1

theorem ramanujanPsi5PS_def :
    ramanujanPsi5PS =
      -1 + ∑' n : ℕ, X ^ (5 * n ^ 2) *
        invOfUnit (qPochPS (X ^ 2) (X ^ 5) (n + 1) * qPochPS (X ^ 3) (X ^ 5) n) 1 := by rfl

/-- Shifted series $\psi(X) / X \in \mathbb{C}\llbracket X \rrbracket$. -/
noncomputable def ramanujanPsi5DivXPS : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => coeff (n + 1) ramanujanPsi5PS

theorem ramanujanPsi5DivXPS_def :
    ramanujanPsi5DivXPS = PowerSeries.mk fun n => coeff (n + 1) ramanujanPsi5PS := by rfl

/-- Formal power series specialization $\widetilde{R}(X, X^5)$ obtained by setting $z = X$ and
$q = X^5$ in Eq. `(eq:Rtwiddef)`. -/
noncomputable def RtwidQ15PS : ℂ⟦X⟧ :=
  (1 + X) * qPochInfPS (X ^ 7) (X ^ 5) * qPochInfPS (X ^ 3) (X ^ 5) * JbPS 5 *
    ∑' n : ℕ, X ^ (5 * n ^ 2) *
      invOfUnit (qPochPS (X ^ 6) (X ^ 5) n * qPochPS (X ^ 4) (X ^ 5) n) 1

theorem RtwidQ15PS_def :
    RtwidQ15PS =
      (1 + X) * qPochInfPS (X ^ 7) (X ^ 5) * qPochInfPS (X ^ 3) (X ^ 5) * JbPS 5 *
        ∑' n : ℕ, X ^ (5 * n ^ 2) *
          invOfUnit (qPochPS (X ^ 6) (X ^ 5) n * qPochPS (X ^ 4) (X ^ 5) n) 1 := by rfl

/-- Formal power series specialization $\widetilde{R}(X^2, X^5)$ obtained by setting $z = X^2$ and
$q = X^5$ in Eq. `(eq:Rtwiddef)`. -/
noncomputable def RtwidQ25PS : ℂ⟦X⟧ :=
  (1 + X ^ 2) * qPochInfPS (X ^ 9) (X ^ 5) * qPochInfPS X (X ^ 5) * JbPS 5 *
    ∑' n : ℕ, X ^ (5 * n ^ 2) *
      invOfUnit (qPochPS (X ^ 7) (X ^ 5) n * qPochPS (X ^ 3) (X ^ 5) n) 1

theorem RtwidQ25PS_def :
    RtwidQ25PS =
      (1 + X ^ 2) * qPochInfPS (X ^ 9) (X ^ 5) * qPochInfPS X (X ^ 5) * JbPS 5 *
        ∑' n : ℕ, X ^ (5 * n ^ 2) *
          invOfUnit (qPochPS (X ^ 7) (X ^ 5) n * qPochPS (X ^ 3) (X ^ 5) n) 1 := by rfl

private lemma coeff_X_pow_mul_eq_zero_of_lt {k m : ℕ} (h : m < k) (f : ℂ⟦X⟧) :
    coeff m (X ^ k * f) = 0 := by rw [coeff_X_pow_mul']; simp [Nat.not_le.mpr h]

private lemma hasSum_X_pow_five_sq_mul (g : ℕ → ℂ⟦X⟧) :
    HasSum (fun n : ℕ => X ^ (5 * n ^ 2) * g n)
      (PowerSeries.mk fun m => ∑ n ∈ Finset.range (m + 1), coeff m (X ^ (5 * n ^ 2) * g n)) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro m; rw [coeff_mk]
  refine hasSum_sum_of_ne_finset_zero (s := Finset.range (m + 1)) fun n hn =>
    coeff_X_pow_mul_eq_zero_of_lt (by rw [Finset.mem_range] at hn; nlinarith) (g n)

private lemma coeff_tsum_X_pow_five_sq_mul (g : ℕ → ℂ⟦X⟧) (m : ℕ) :
    coeff m (∑' n : ℕ, X ^ (5 * n ^ 2) * g n) =
      ∑ n ∈ Finset.range (m + 1), coeff m (X ^ (5 * n ^ 2) * g n) := by
  rw [(hasSum_X_pow_five_sq_mul g).tsum_eq, coeff_mk]

private lemma mul_tsum_X_pow_five_sq (c : ℂ⟦X⟧) (g : ℕ → ℂ⟦X⟧) :
    c * (∑' n : ℕ, X ^ (5 * n ^ 2) * g n) = ∑' n : ℕ, X ^ (5 * n ^ 2) * (c * g n) := by
  ext m
  rw [coeff_mul, coeff_tsum_X_pow_five_sq_mul]
  have h1 : ∑ p ∈ Finset.antidiagonal m,
      coeff p.1 c * coeff p.2 (∑' n : ℕ, X ^ (5 * n ^ 2) * g n) =
      ∑ p ∈ Finset.antidiagonal m,
        coeff p.1 c * ∑ n ∈ Finset.range (m + 1), coeff p.2 (X ^ (5 * n ^ 2) * g n) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [coeff_tsum_X_pow_five_sq_mul]; congr 1
    have hp2 : p.2 ≤ m := (Finset.mem_antidiagonal.mp hp) ▸ Nat.le_add_left p.2 p.1
    exact Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hp2)) fun n _ hn =>
      coeff_X_pow_mul_eq_zero_of_lt (by rw [Finset.mem_range] at hn; nlinarith) (g n)
  rw [h1]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [show X ^ (5 * n ^ 2) * (c * g n) = c * (X ^ (5 * n ^ 2) * g n) by ring, coeff_mul]

private lemma constantCoeff_X_pow {k : ℕ} (hk : 0 < k) :
    constantCoeff ((X : ℂ⟦X⟧) ^ k) = 0 := by rw [map_pow, constantCoeff_X, zero_pow hk.ne']

theorem constantCoeff_ramanujanPhi5PS : constantCoeff ramanujanPhi5PS = 0 := by
  rw [ramanujanPhi5PS_def, map_add, map_neg, map_one, ← coeff_zero_eq_constantCoeff,
    coeff_tsum_X_pow_five_sq_mul, Finset.sum_range_one]
  simp [coeff_zero_eq_constantCoeff]

theorem constantCoeff_ramanujanPsi5PS : constantCoeff ramanujanPsi5PS = 0 := by
  rw [ramanujanPsi5PS_def, map_add, map_neg, map_one, ← coeff_zero_eq_constantCoeff,
    coeff_tsum_X_pow_five_sq_mul, Finset.sum_range_one]
  simp [coeff_zero_eq_constantCoeff]

theorem coeff_one_ramanujanPsi5PS : coeff 1 ramanujanPsi5PS = 0 := by
  rw [ramanujanPsi5PS_def, map_add, map_neg, coeff_one,
    ite_eq_right_iff.mpr (fun h => absurd h (by decide)), neg_zero, zero_add,
    coeff_tsum_X_pow_five_sq_mul, Finset.sum_range_succ, Finset.sum_range_one,
    coeff_X_pow_mul_eq_zero_of_lt (by decide : 1 < 5 * 1 ^ 2), add_zero]
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, pow_zero, one_mul, qPochPS_zero, mul_one,
    qPochPS_succ]
  have hmul := congrArg (coeff 1) (PowerSeries.mul_invOfUnit (1 - (X : ℂ⟦X⟧) ^ 2) 1 (by simp))
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul_eq_zero_of_lt (by decide), sub_zero,
    coeff_one, ite_eq_right_iff.mpr (fun h => absurd h (by decide))] at hmul
  exact hmul

theorem X_mul_ramanujanPsi5DivXPS : X * ramanujanPsi5DivXPS = ramanujanPsi5PS := by
  ext m
  cases m with
  | zero =>
    rw [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul,
      constantCoeff_ramanujanPsi5PS]
  | succ m => rw [coeff_succ_X_mul, ramanujanPsi5DivXPS_def, coeff_mk]

/-! ### Section 2: Product-Shift Identities (`eq:Rtwidq15` and its $q^2$-Analog) -/

private lemma qPochPS_shift (a q : ℂ⟦X⟧) (n : ℕ) :
    qPochPS a q (n + 1) = (1 - a) * qPochPS (a * q) q n := by
  rw [qPochPS_def, qPochPS_def, Finset.prod_range_succ', pow_zero, mul_one, mul_comm]
  congr 1; exact Finset.prod_congr rfl fun k _ => by rw [pow_succ', mul_assoc]

private lemma coeff_qPochInfPS_eq_prod {a q : ℂ⟦X⟧} (hq : constantCoeff q = 0) {m N : ℕ}
    (hN : m + 1 ≤ N) :
    coeff m (qPochInfPS a q) = coeff m (∏ i ∈ Finset.range N, (1 - a * q ^ i)) := by
  rw [qPochInfPS_def, (PowerSeries.hasProd_one_sub_mul_pow a hq).tprod_eq, coeff_mk]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
  have hord : ∀ t s : ℕ, s < t → coeff s (q ^ t) = 0 := by
    intro t; induction t with
    | zero => intro s hs; omega
    | succ t iht =>
      intro s hs; rw [pow_succ', coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have := Finset.mem_antidiagonal.mp hp
      by_cases hp1 : p.1 = 0
      · rw [hp1, coeff_zero_eq_constantCoeff, hq, zero_mul]
      · rw [iht p.2 (by omega), mul_zero]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [ih (by omega), ← Nat.add_assoc, Finset.prod_range_succ, mul_sub, mul_one, map_sub,
      ← mul_assoc, coeff_mul, Finset.sum_eq_zero fun p hp => by
        have := Finset.mem_antidiagonal.mp hp
        rw [hord (m + 1 + d) p.2 (by omega), mul_zero], sub_zero]

private lemma qPochInfPS_shift {a q : ℂ⟦X⟧} (hq : constantCoeff q = 0) :
    qPochInfPS a q = (1 - a) * qPochInfPS (a * q) q := by
  ext m
  rw [coeff_qPochInfPS_eq_prod hq (N := m + 2) (by omega), Finset.prod_range_succ',
    pow_zero, mul_one, mul_comm, coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp2 : p.2 ≤ m := (Finset.mem_antidiagonal.mp hp) ▸ Nat.le_add_left p.2 p.1
  congr 1; rw [coeff_qPochInfPS_eq_prod hq (N := m + 1) (by omega)]; congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [pow_succ', mul_assoc]

private lemma eq_RtwidQa5_prod {a : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2) :
    (1 + X ^ a) * qPochInfPS (X ^ (5 + 2 * a)) (X ^ 5) *
        qPochInfPS (X ^ (5 - 2 * a)) (X ^ 5) * JbPS 5 *
        (∑' n : ℕ, X ^ (5 * n ^ 2) *
          invOfUnit (qPochPS (X ^ (5 + a)) (X ^ 5) n * qPochPS (X ^ (5 - a)) (X ^ 5) n) 1) =
      JbaPS 5 (2 * a) *
        (∑' n : ℕ, X ^ (5 * n ^ 2) *
          invOfUnit (qPochPS (X ^ a) (X ^ 5) (n + 1) * qPochPS (X ^ (5 - a)) (X ^ 5) n) 1) := by
  have h1ma : constantCoeff (1 - (X : ℂ⟦X⟧) ^ a) = 1 := by
    simp [constantCoeff_X_pow (by omega : 0 < a)]
  have hJba : JbaPS 5 (2 * a) = (1 - X ^ a) * (1 + X ^ a) * qPochInfPS (X ^ (5 + 2 * a)) (X ^ 5) *
      qPochInfPS (X ^ (5 - 2 * a)) (X ^ 5) * JbPS 5 := by
    rw [JbaPS_def, qPochInfPS_shift (a := X ^ (2 * a)) (constantCoeff_X_pow (by decide)),
      ← pow_add, show 2 * a + 5 = 5 + 2 * a by omega,
      show 1 - (X : ℂ⟦X⟧) ^ (2 * a) = (1 - X ^ a) * (1 + X ^ a) by
        rw [show 2 * a = a + a by omega, pow_add]; ring]
  have hinv_term : ∀ n : ℕ,
      invOfUnit (qPochPS (X ^ a) (X ^ 5) (n + 1) * qPochPS (X ^ (5 - a)) (X ^ 5) n) 1 =
        invOfUnit (1 - X ^ a) 1 *
          invOfUnit (qPochPS (X ^ (5 + a)) (X ^ 5) n * qPochPS (X ^ (5 - a)) (X ^ 5) n) 1 := by
    intro n
    rw [qPochPS_shift, ← pow_add, show a + 5 = 5 + a by omega, mul_assoc,
      PowerSeries.invOfUnit_mul_invOfUnit h1ma (by
        rw [map_mul, constantCoeff_qPochPS (constantCoeff_X_pow (by omega)),
          constantCoeff_qPochPS (constantCoeff_X_pow (by omega)), mul_one])]
  simp_rw [hinv_term]; rw [← mul_tsum_X_pow_five_sq (invOfUnit (1 - X ^ a) 1), hJba]
  have hcancel : (1 - (X : ℂ⟦X⟧) ^ a) * invOfUnit (1 - X ^ a) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 h1ma
  set P := qPochInfPS (X ^ (5 + 2 * a)) (X ^ 5) * qPochInfPS (X ^ (5 - 2 * a)) (X ^ 5) * JbPS 5
  set S := ∑' n : ℕ, X ^ (5 * n ^ 2) *
    invOfUnit (qPochPS (X ^ (5 + a)) (X ^ 5) n * qPochPS (X ^ (5 - a)) (X ^ 5) n) 1
  calc (1 + X ^ a) * qPochInfPS (X ^ (5 + 2 * a)) (X ^ 5) *
          qPochInfPS (X ^ (5 - 2 * a)) (X ^ 5) * JbPS 5 * S
      = ((1 - X ^ a) * invOfUnit (1 - X ^ a) 1) * ((1 + X ^ a) * P * S) := by
          rw [hcancel, one_mul]; simp only [P]; ring
    _ = _ := by simp only [P]; ring

/-- Garvan's Eq. `(eq:Rtwidq15)`: $\widetilde{R}(X, X^5) = J_{5,2}(1 + \phi(X))$. -/
theorem eq_Rtwidq15 : RtwidQ15PS = JbaPS 5 2 * (1 + ramanujanPhi5PS) := by
  have h := eq_RtwidQa5_prod (a := 1) le_rfl (by decide)
  rw [RtwidQ15PS_def, ramanujanPhi5PS_def, add_neg_cancel_left]
  simpa only [pow_one, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] using h

/-- The $q^2$-analog of Eq. `(eq:Rtwidq15)`: $\widetilde{R}(X^2, X^5) = J_{5,1}(1 + \psi(X))$. -/
theorem eq_Rtwidq25 : RtwidQ25PS = JbaPS 5 1 * (1 + ramanujanPsi5PS) := by
  have h := eq_RtwidQa5_prod (a := 2) (by decide) le_rfl
  rw [RtwidQ25PS_def, ramanujanPsi5PS_def, add_neg_cancel_left]
  have hsym : JbaPS 5 4 = JbaPS 5 1 := by simpa using JbaPS_symm (b := 5) (a := 1) (by decide)
  simpa only [pow_one, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, hsym] using h

/-! ### Section 3: Analytic Evaluation and Hecke–Rogers Forms (`eq:Rtwidq15id` and $q^2$-Analog) -/

private abbrev heckeIdx (n : ℕ) : Finset ℤ := Finset.Icc (-((n / 2 : ℕ) : ℤ)) ((n / 2 : ℕ) : ℤ)

private lemma two_mul_n_le_five_mul_heckeV {n : ℕ} {j : ℤ} (hj : j ∈ heckeIdx n) :
    2 * n ≤ 5 * heckeV n j := by
  have hlb := heckeV_lower_bound hj
  match n with
  | 0 => omega
  | 1 => have := heckeV_pos one_pos hj; omega
  | n + 2 => nlinarith

private lemma two_mul_n_lt_five_mul_heckeV {n : ℕ} (hn : 0 < n) {j : ℤ} (hj : j ∈ heckeIdx n) :
    2 * n < 5 * heckeV n j := by
  have hlb := heckeV_lower_bound hj
  match n with
  | 1 => have := heckeV_pos one_pos hj; omega
  | 2 => have := heckeV_pos (by decide : 0 < 2) hj; omega
  | n + 3 => nlinarith

private lemma invOfUnit_one_sub_X_pow_eq {d : ℕ} (hd : 0 < d) :
    invOfUnit (1 - (X : ℂ⟦X⟧) ^ d) 1 = PowerSeries.mk fun m => if d ∣ m then 1 else 0 := by
  have hcc : constantCoeff (1 - (X : ℂ⟦X⟧) ^ d) = 1 := by simp [constantCoeff_X_pow hd]
  have hmul : (1 - (X : ℂ⟦X⟧) ^ d) * (PowerSeries.mk fun m => if d ∣ m then 1 else 0) = 1 := by
    ext m; rw [sub_mul, one_mul, map_sub, coeff_mk, coeff_X_pow_mul', coeff_one]
    by_cases hm0 : m = 0
    · subst hm0; simp [Nat.not_le.mpr hd]
    · simp only [hm0, ↓reduceIte]
      by_cases hdm : d ≤ m
      · simp only [hdm, ↓reduceIte, coeff_mk]
        have hiff : d ∣ m ↔ d ∣ (m - d) :=
          ⟨fun h => Nat.dvd_sub h dvd_rfl, fun ⟨k, hk⟩ => ⟨k + 1, by rw [Nat.mul_succ]; omega⟩⟩
        by_cases hdiv : d ∣ m
        · simp [hdiv, hiff.mp hdiv]
        · simp [hdiv, mt hiff.mpr hdiv]
      · simp [hdm, show ¬ d ∣ m from fun h => hdm (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h)]
  calc invOfUnit (1 - (X : ℂ⟦X⟧) ^ d) 1
      = invOfUnit (1 - (X : ℂ⟦X⟧) ^ d) 1 *
          ((1 - (X : ℂ⟦X⟧) ^ d) * PowerSeries.mk fun m => if d ∣ m then 1 else 0) := by
        rw [hmul, mul_one]
    _ = ((1 - (X : ℂ⟦X⟧) ^ d) * invOfUnit (1 - (X : ℂ⟦X⟧) ^ d) 1) *
          PowerSeries.mk fun m => if d ∣ m then 1 else 0 := by ring
    _ = PowerSeries.mk fun m => if d ∣ m then 1 else 0 := by
        rw [PowerSeries.mul_invOfUnit _ 1 hcc, one_mul]

private lemma summable_and_tsum_invOfUnit_one_sub_X_pow {d : ℕ} (hd : 0 < d) {q : ℂ}
    (hq : ‖q‖ < 1) :
    (Summable fun m : ℕ => ‖coeff m (invOfUnit (1 - (X : ℂ⟦X⟧) ^ d) 1) * q ^ m‖) ∧
    (∑' m : ℕ, ‖coeff m (invOfUnit (1 - (X : ℂ⟦X⟧) ^ d) 1) * q ^ m‖) = (1 - ‖q‖ ^ d)⁻¹ ∧
    (∑' m : ℕ, coeff m (invOfUnit (1 - (X : ℂ⟦X⟧) ^ d) 1) * q ^ m) = (1 - q ^ d)⁻¹ := by
  have hqd_lt : ‖q ^ d‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hd.ne'
  have hcoeff : ∀ m, coeff m (invOfUnit (1 - (X : ℂ⟦X⟧) ^ d) 1) = if d ∣ m then 1 else 0 :=
    fun m => by rw [invOfUnit_one_sub_X_pow_eq hd, coeff_mk]
  have hinj : Function.Injective (fun k : ℕ => d * k) := mul_right_injective₀ hd.ne'
  have hnorm_sum : HasSum (fun m : ℕ => ‖coeff m (invOfUnit (1 - (X : ℂ⟦X⟧) ^ d) 1) * q ^ m‖)
      (1 - ‖q‖ ^ d)⁻¹ :=
    (hinj.hasSum_iff fun m hm => by
      have : ¬ d ∣ m := fun ⟨k, hk⟩ => hm ⟨k, hk.symm⟩; simp [hcoeff, this]).mp
      ((hasSum_geometric_of_lt_one (pow_nonneg (norm_nonneg q) d)
        (by simpa [norm_pow] using hqd_lt)).congr_fun fun k => by
        dsimp only [Function.comp_apply]
        rw [hcoeff, ite_eq_left_iff.mpr (fun h => absurd (dvd_mul_right d k) h), one_mul,
          norm_pow, pow_mul])
  have hval_sum : HasSum (fun m : ℕ => coeff m (invOfUnit (1 - (X : ℂ⟦X⟧) ^ d) 1) * q ^ m)
      (1 - q ^ d)⁻¹ :=
    (hinj.hasSum_iff fun m hm => by
      have : ¬ d ∣ m := fun ⟨k, hk⟩ => hm ⟨k, hk.symm⟩; simp [hcoeff, this]).mp
      ((hasSum_geometric_of_norm_lt_one hqd_lt).congr_fun fun k => by
        dsimp only [Function.comp_apply]
        rw [hcoeff, ite_eq_left_iff.mpr (fun h => absurd (dvd_mul_right d k) h), one_mul, pow_mul])
  exact ⟨hnorm_sum.summable, hnorm_sum.tsum_eq, hval_sum.tsum_eq⟩

private lemma summable_norm_coeff_mul_bound {F G : ℂ⟦X⟧} {q : ℂ}
    (hF : Summable fun n : ℕ => ‖coeff n F * q ^ n‖)
    (hG : Summable fun n : ℕ => ‖coeff n G * q ^ n‖) :
    (∑' n : ℕ, ‖coeff n (F * G) * q ^ n‖) ≤
      (∑' n : ℕ, ‖coeff n F * q ^ n‖) * (∑' n : ℕ, ‖coeff n G * q ^ n‖) := by
  refine le_of_tendsto (summable_norm_coeff_mul hF hG).hasSum.tendsto_sum_nat
    (Filter.Eventually.of_forall fun M => ?_)
  calc ∑ n ∈ Finset.range M, ‖coeff n (F * G) * q ^ n‖
      ≤ ∑ n ∈ Finset.range M,
          ∑ p ∈ Finset.antidiagonal n, ‖coeff p.1 F * q ^ p.1‖ * ‖coeff p.2 G * q ^ p.2‖ := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [coeff_mul, Finset.sum_mul]
        refine le_trans (norm_sum_le _ _) (le_of_eq (Finset.sum_congr rfl fun p hp => ?_))
        rw [← Finset.mem_antidiagonal.mp hp, pow_add,
          show coeff p.1 F * coeff p.2 G * (q ^ p.1 * q ^ p.2) =
            (coeff p.1 F * q ^ p.1) * (coeff p.2 G * q ^ p.2) by ring, norm_mul]
    _ = ∑ p ∈ (Finset.range M).biUnion Finset.antidiagonal,
          ‖coeff p.1 F * q ^ p.1‖ * ‖coeff p.2 G * q ^ p.2‖ :=
        (Finset.sum_biUnion fun m _ n _ hmn => by
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          exact fun p hpm hpn => hmn ((Finset.mem_antidiagonal.mp hpm).symm.trans
            (Finset.mem_antidiagonal.mp hpn))).symm
    _ ≤ ∑ p ∈ Finset.range M ×ˢ Finset.range M,
          ‖coeff p.1 F * q ^ p.1‖ * ‖coeff p.2 G * q ^ p.2‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => by
          rcases Finset.mem_biUnion.mp hp with ⟨n, hn, hpn⟩
          have := Finset.mem_range.mp hn; have := Finset.mem_antidiagonal.mp hpn
          exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
            Finset.mem_range.mpr (by omega)⟩) (fun _ _ _ => by positivity)
    _ = (∑ i ∈ Finset.range M, ‖coeff i F * q ^ i‖) *
          (∑ j ∈ Finset.range M, ‖coeff j G * q ^ j‖) := by
        simp only [Finset.sum_product, ← Finset.sum_mul_sum]
    _ ≤ (∑' i : ℕ, ‖coeff i F * q ^ i‖) * (∑' j : ℕ, ‖coeff j G * q ^ j‖) :=
        mul_le_mul (hF.sum_le_tsum _ fun _ _ => norm_nonneg _)
          (hG.sum_le_tsum _ fun _ _ => norm_nonneg _)
          (Finset.sum_nonneg fun _ _ => norm_nonneg _) (tsum_nonneg fun _ => norm_nonneg _)

private lemma summable_and_tsum_invOfUnit_qPochPS {u b : ℕ} (hu : 0 < u) (k : ℕ) {q : ℂ}
    (hq : ‖q‖ < 1) :
    (Summable fun m : ℕ => ‖coeff m (invOfUnit (qPochPS (X ^ u) (X ^ b) k) 1) * q ^ m‖) ∧
    (∑' m : ℕ, ‖coeff m (invOfUnit (qPochPS (X ^ u) (X ^ b) k) 1) * q ^ m‖) ≤
      ∏ j ∈ Finset.range k, (1 - ‖q‖ ^ (u + b * j))⁻¹ ∧
    (∑' m : ℕ, coeff m (invOfUnit (qPochPS (X ^ u) (X ^ b) k) 1) * q ^ m) =
      (TauCeti.qPochhammer (q ^ u) (q ^ b) k)⁻¹ := by
  induction k with
  | zero =>
    have h1 : invOfUnit (qPochPS ((X : ℂ⟦X⟧) ^ u) (X ^ b) 0) 1 = 1 := by
      rw [qPochPS_zero]; simpa using PowerSeries.mul_invOfUnit (1 : ℂ⟦X⟧) 1 (by simp)
    rw [h1]
    exact ⟨summable_of_ne_finset_zero (s := {0}) fun m hm => by
        simp only [Finset.mem_singleton] at hm; simp [coeff_one, hm],
      by rw [tsum_eq_single 0 (fun m hm => by simp [coeff_one, hm])]; simp,
      by rw [tsum_eq_single 0 (fun m hm => by simp [coeff_one, hm])]
         simp [TauCeti.qPochhammer_zero]⟩
  | succ k ih =>
    rcases ih with ⟨hsum_k, hbd_k, heval_k⟩
    have hd_pos : 0 < u + b * k := Nat.add_pos_left hu _
    have hsplit : invOfUnit (qPochPS ((X : ℂ⟦X⟧) ^ u) (X ^ b) (k + 1)) 1 =
        invOfUnit (qPochPS (X ^ u) (X ^ b) k) 1 * invOfUnit (1 - X ^ (u + b * k)) 1 := by
      rw [qPochPS_succ, ← pow_mul, ← pow_add,
        PowerSeries.invOfUnit_mul_invOfUnit (constantCoeff_qPochPS (constantCoeff_X_pow hu) k)
          (by simp [constantCoeff_X_pow hd_pos])]
    rcases summable_and_tsum_invOfUnit_one_sub_X_pow hd_pos hq with ⟨hsum_f, hbd_f, heval_f⟩
    rw [hsplit]
    refine ⟨summable_norm_coeff_mul hsum_k hsum_f, ?_, ?_⟩
    · rw [Finset.prod_range_succ, ← hbd_f]
      exact le_trans (summable_norm_coeff_mul_bound hsum_k hsum_f)
        (mul_le_mul_of_nonneg_right hbd_k (tsum_nonneg fun _ => norm_nonneg _))
    · rw [tsum_coeff_mul hsum_k hsum_f, heval_k, heval_f, TauCeti.qPochhammer_succ,
        mul_inv, ← pow_mul, ← pow_add]

private noncomputable def rankGenQa5Term (a k : ℕ) : ℂ⟦X⟧ :=
  X ^ (5 * k ^ 2) *
    invOfUnit (qPochPS (X ^ (5 + a)) (X ^ 5) k * qPochPS (X ^ (5 - a)) (X ^ 5) k) 1

private noncomputable def rankGenQa5Series (a : ℕ) : ℂ⟦X⟧ :=
  ∑' k : ℕ, rankGenQa5Term a k

private lemma summable_and_tsum_rankGenQa5Term {a : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2) {q : ℂ}
    (hq0 : q ≠ 0) (hq : ‖q‖ < 1 / 2) (k : ℕ) :
    (Summable fun m : ℕ => ‖coeff m (rankGenQa5Term a k) * q ^ m‖) ∧
    (∑' m : ℕ, ‖coeff m (rankGenQa5Term a k) * q ^ m‖) ≤ (1 / 2 : ℝ) ^ (5 * k ^ 2) * 4 ^ k ∧
    (∑' m : ℕ, coeff m (rankGenQa5Term a k) * q ^ m) =
      (q ^ 5) ^ (k ^ 2) /
        (TauCeti.qPochhammer (q ^ a * q ^ 5) (q ^ 5) k *
          TauCeti.qPochhammer ((q ^ a)⁻¹ * q ^ 5) (q ^ 5) k) := by
  have hq1 : ‖q‖ < 1 := lt_trans hq (by norm_num)
  have hu1 : 0 < 5 + a := by omega
  have hu2 : 0 < 5 - a := by omega
  rcases summable_and_tsum_invOfUnit_qPochPS hu1 (b := 5) k hq1 with ⟨hs1, hb1, he1⟩
  rcases summable_and_tsum_invOfUnit_qPochPS hu2 (b := 5) k hq1 with ⟨hs2, hb2, he2⟩
  have hsplit : rankGenQa5Term a k = X ^ (5 * k ^ 2) *
      (invOfUnit (qPochPS (X ^ (5 + a)) (X ^ 5) k) 1 *
        invOfUnit (qPochPS (X ^ (5 - a)) (X ^ 5) k) 1) := by
    rw [rankGenQa5Term, PowerSeries.invOfUnit_mul_invOfUnit
      (constantCoeff_qPochPS (constantCoeff_X_pow hu1) k)
      (constantCoeff_qPochPS (constantCoeff_X_pow hu2) k)]
  have hsumX : Summable fun m : ℕ => ‖coeff m ((X : ℂ⟦X⟧) ^ (5 * k ^ 2)) * q ^ m‖ :=
    summable_of_ne_finset_zero (s := {5 * k ^ 2}) fun m hm => by
      simp only [Finset.mem_singleton] at hm; simp [coeff_X_pow, hm]
  have hbdX : (∑' m : ℕ, ‖coeff m ((X : ℂ⟦X⟧) ^ (5 * k ^ 2)) * q ^ m‖) = ‖q‖ ^ (5 * k ^ 2) := by
    rw [tsum_eq_single (5 * k ^ 2) (fun m hm => by simp [coeff_X_pow, hm])]
    simp [coeff_X_pow, norm_pow]
  have heX : (∑' m : ℕ, coeff m ((X : ℂ⟦X⟧) ^ (5 * k ^ 2)) * q ^ m) = q ^ (5 * k ^ 2) := by
    rw [tsum_eq_single (5 * k ^ 2) (fun m hm => by simp [coeff_X_pow, hm])]; simp [coeff_X_pow]
  have hs12 := summable_norm_coeff_mul hs1 hs2
  rw [hsplit]; refine ⟨summable_norm_coeff_mul hsumX hs12, ?_, ?_⟩
  · have hfac : ∀ d : ℕ, 1 ≤ d → 0 ≤ (1 - ‖q‖ ^ d)⁻¹ ∧ (1 - ‖q‖ ^ d)⁻¹ ≤ (2 : ℝ) := fun d hd => by
      have hqd : ‖q‖ ^ d ≤ 1 / 2 :=
        le_trans (pow_le_of_le_one (norm_nonneg q) hq1.le (by omega)) hq.le
      exact ⟨inv_nonneg.mpr (by linarith), (inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)⟩
    have hprod_le : ∀ (u m : ℕ), 1 ≤ u →
        ∏ j ∈ Finset.range m, (1 - ‖q‖ ^ (u + 5 * j))⁻¹ ≤ (2 : ℝ) ^ m := by
      intro u m hu; induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, pow_succ]
        exact mul_le_mul ih (hfac _ (by omega)).2 (hfac _ (by omega)).1 (by positivity)
    have h12_bd :
        (∑' m : ℕ, ‖coeff m (invOfUnit (qPochPS (X ^ (5 + a)) (X ^ 5) k) 1 *
            invOfUnit (qPochPS (X ^ (5 - a)) (X ^ 5) k) 1) * q ^ m‖) ≤ (4 : ℝ) ^ k :=
      calc _ ≤ _ := summable_norm_coeff_mul_bound hs1 hs2
        _ ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ k :=
            mul_le_mul (le_trans hb1 (hprod_le (5 + a) k (by omega)))
              (le_trans hb2 (hprod_le (5 - a) k (by omega)))
              (tsum_nonneg fun _ => norm_nonneg _) (by positivity)
        _ = (4 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    calc _ ≤ _ := summable_norm_coeff_mul_bound hsumX hs12
      _ = ‖q‖ ^ (5 * k ^ 2) * _ := by rw [hbdX]
      _ ≤ (1 / 2 : ℝ) ^ (5 * k ^ 2) * (4 : ℝ) ^ k :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg q) hq.le _) h12_bd
            (tsum_nonneg fun _ => norm_nonneg _) (by positivity)
  · rw [tsum_coeff_mul hsumX hs12, tsum_coeff_mul hs1 hs2, heX, he1, he2, ← mul_inv,
      ← div_eq_mul_inv, pow_mul, show q ^ (5 + a) = q ^ a * q ^ 5 by rw [pow_add, mul_comm],
      show q ^ (5 - a) = (q ^ a)⁻¹ * q ^ 5 by
        rw [show q ^ 5 = q ^ a * q ^ (5 - a) by rw [← pow_add, Nat.add_sub_of_le (by omega)],
          ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero a hq0), one_mul]]

private lemma coeff_rankGenQa5Series (a m : ℕ) :
    coeff m (rankGenQa5Series a) = ∑' k : ℕ, coeff m (rankGenQa5Term a k) := by
  rw [rankGenQa5Series]
  have h1 : (∑' k : ℕ, rankGenQa5Term a k) = ∑' k : ℕ, X ^ (5 * k ^ 2) *
      invOfUnit (qPochPS (X ^ (5 + a)) (X ^ 5) k * qPochPS (X ^ (5 - a)) (X ^ 5) k) 1 :=
    tsum_congr fun _ => rfl
  rw [h1, coeff_tsum_X_pow_five_sq_mul]
  have h2 : (∑ k ∈ Finset.range (m + 1), coeff m (X ^ (5 * k ^ 2) *
      invOfUnit (qPochPS (X ^ (5 + a)) (X ^ 5) k * qPochPS (X ^ (5 - a)) (X ^ 5) k) 1)) =
      ∑ k ∈ Finset.range (m + 1), coeff m (rankGenQa5Term a k) :=
    Finset.sum_congr rfl fun _ _ => rfl
  rw [h2]; symm
  refine tsum_eq_sum (s := Finset.range (m + 1)) fun k hk => ?_
  rw [Finset.mem_range] at hk; rw [rankGenQa5Term]
  exact coeff_X_pow_mul_eq_zero_of_lt (by nlinarith) _

private lemma summable_half_five_sq_mul_four :
    Summable fun k : ℕ => (1 / 2 : ℝ) ^ (5 * k ^ 2) * 4 ^ k := by
  refine (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).of_nonneg_of_le (fun _ => by positivity) fun k => ?_
  rw [show (4 : ℝ) ^ k = ((1 / 2 : ℝ) ^ (2 * k))⁻¹ by rw [pow_mul, ← inv_pow]; norm_num,
    ← div_eq_mul_inv]
  by_cases hk : k = 0
  · subst hk; norm_num
  · rw [div_le_iff₀ (by positivity), ← pow_add]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)

private lemma summable_and_tsum_comm_nat (F : ℕ → ℕ → ℂ) (B : ℕ → ℝ) (hB : Summable B)
    (h1 : ∀ k, Summable fun m => ‖F k m‖) (h2 : ∀ k, (∑' m, ‖F k m‖) ≤ B k) :
    (Summable fun m => ‖∑' k, F k m‖) ∧ (∑' m, ∑' k, F k m) = ∑' k, ∑' m, F k m := by
  have hprod_norm : Summable fun p : ℕ × ℕ => ‖F p.1 p.2‖ := by
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    exact ⟨h1, hB.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) h2⟩
  refine ⟨hprod_norm.prod_symm.prod.of_nonneg_of_le (fun _ => norm_nonneg _) fun m =>
    norm_tsum_le_tsum_norm (hprod_norm.prod_symm.prod_factor m), hprod_norm.of_norm.tsum_comm⟩

private lemma summable_and_tsum_rankGenQa5 {a : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2) {q : ℂ}
    (hq0 : q ≠ 0) (hq : ‖q‖ < 1 / 2) :
    (Summable fun m : ℕ => ‖coeff m (rankGenQa5Series a) * q ^ m‖) ∧
    (∑' m : ℕ, coeff m (rankGenQa5Series a) * q ^ m) = rankGen (q ^ a) (q ^ 5) := by
  have hT := summable_and_tsum_rankGenQa5Term ha1 ha2 hq0 hq
  rcases summable_and_tsum_comm_nat (fun k m => coeff m (rankGenQa5Term a k) * q ^ m)
      (fun k => (1 / 2 : ℝ) ^ (5 * k ^ 2) * 4 ^ k) summable_half_five_sq_mul_four
      (fun k => (hT k).1) (fun k => (hT k).2.1) with ⟨hsum, hcomm⟩
  have hrew : ∀ m, coeff m (rankGenQa5Series a) * q ^ m =
      ∑' k, coeff m (rankGenQa5Term a k) * q ^ m := fun m => by
    rw [coeff_rankGenQa5Series a m, ← tsum_mul_right]
  refine ⟨hsum.congr fun m => by rw [hrew m], ?_⟩
  rw [rankGen_def, tsum_congr hrew, hcomm]; exact tsum_congr fun k => (hT k).2.2

private lemma summable_norm_heckeQa5_sigma {a : ℕ} (ha2 : a ≤ 2) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun p : Σ n : ℕ, { j : ℤ // j ∈ heckeIdx n } =>
      ‖q‖ ^ (5 * heckeV p.1 p.2.1 - a * p.1) := by
  have hq0 : 0 ≤ ‖q‖ := norm_nonneg q
  have htend : Tendsto (fun k : ℕ => ‖q‖ ^ k * 2) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).mul_const (2 : ℝ)
  obtain ⟨K, hK⟩ :=
    (Metric.tendsto_atTop.mp htend (1 / 2) (by norm_num)).imp fun K hK => hK K le_rfl
  have hKb : ‖q‖ ^ K * 2 ≤ 1 / 2 := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hK; exact hK.le
  rw [summable_sigma_of_nonneg fun _ => pow_nonneg hq0 _]
  refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
  rw [← summable_nat_add_iff (2 * K + 3)]
  refine ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).comp_injective (add_left_injective (2 * K + 3))).of_nonneg_of_le
      (fun _ => tsum_nonneg fun _ => pow_nonneg hq0 _) fun n => ?_
  dsimp only [Function.comp_apply]; set m : ℕ := n + (2 * K + 3)
  have hm : 2 * K + 2 ≤ m := by omega
  have hm_card : ((heckeIdx m).card : ℝ) ≤ (2 : ℝ) ^ m := by
    have : (heckeIdx m).card ≤ m + 1 := by rw [heckeIdx, Int.card_Icc]; omega
    exact_mod_cast le_trans this Nat.lt_two_pow_self
  rw [tsum_fintype]
  calc ∑ j : { j : ℤ // j ∈ heckeIdx m }, ‖q‖ ^ (5 * heckeV m j.1 - a * m)
      ≤ ∑ _j : { j : ℤ // j ∈ heckeIdx m }, ‖q‖ ^ (K * m) := Finset.sum_le_sum fun j _ => by
        have hlb := heckeV_lower_bound j.2; have h2m := two_mul_n_le_five_mul_heckeV j.2
        have ham : a * m ≤ 2 * m := Nat.mul_le_mul_right m ha2
        have hsub := Nat.sub_add_cancel (le_trans ham h2m)
        exact pow_le_pow_of_le_one hq0 hq.le (by nlinarith)
    _ = ((heckeIdx m).card : ℝ) * ‖q‖ ^ (K * m) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ m * ‖q‖ ^ (K * m) := mul_le_mul_of_nonneg_right hm_card (pow_nonneg hq0 _)
    _ = (‖q‖ ^ K * 2) ^ m := by rw [pow_mul, mul_pow]; ring
    _ ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) hKb m

private lemma hasSum_heckeQa5PS {a : ℕ} (ha2 : a ≤ 2) :
    HasSum
      (fun n : ℕ => ∑ j ∈ heckeIdx n, C ((-1 : ℂ) ^ ((n : ℤ) + j)) *
        (X ^ (5 * heckeV n j + a * n + a) + X ^ (5 * heckeV n j - a * n)))
      (PowerSeries.mk fun m =>
        ∑ n ∈ Finset.range (4 * m + 3),
          ∑ j ∈ heckeIdx n,
            ((if 5 * heckeV n j + a * n + a = m then (-1 : ℂ) ^ ((n : ℤ) + j) else 0) +
              if 5 * heckeV n j - a * n = m then (-1 : ℂ) ^ ((n : ℤ) + j) else 0)) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro m; rw [coeff_mk]
  have hterm : ∀ n : ℕ,
      coeff m (∑ j ∈ heckeIdx n, C ((-1 : ℂ) ^ ((n : ℤ) + j)) *
          (X ^ (5 * heckeV n j + a * n + a) + X ^ (5 * heckeV n j - a * n))) =
        ∑ j ∈ heckeIdx n,
          ((if 5 * heckeV n j + a * n + a = m then (-1 : ℂ) ^ ((n : ℤ) + j) else 0) +
            if 5 * heckeV n j - a * n = m then (-1 : ℂ) ^ ((n : ℤ) + j) else 0) := fun n => by
    rw [map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    have hmul : ∀ e : ℕ, (-1 : ℂ) ^ ((n : ℤ) + j) * (if m = e then 1 else 0) =
        if e = m then (-1 : ℂ) ^ ((n : ℤ) + j) else 0 := fun e => by
      by_cases h : e = m
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [coeff_C_mul, map_add, coeff_X_pow, coeff_X_pow, mul_add, hmul, hmul]
  simp_rw [hterm]
  refine hasSum_sum_of_ne_finset_zero (s := Finset.range (4 * m + 3)) fun n hn => by
    rw [Finset.mem_range] at hn; refine Finset.sum_eq_zero fun j hj => ?_
    have hlb := heckeV_lower_bound hj; have h2n := two_mul_n_le_five_mul_heckeV hj
    have ham : a * n ≤ 2 * n := Nat.mul_le_mul_right n ha2
    have hsub := Nat.sub_add_cancel (le_trans ham h2n)
    simp [show 5 * heckeV n j + a * n + a ≠ m by nlinarith,
      show 5 * heckeV n j - a * n ≠ m by nlinarith]

private lemma hecke_fiber_summable_and_tsum (f : ℕ → ℤ → ℂ) (g : ℕ → ℤ → ℕ)
    (hf : Summable fun p : Σ n : ℕ, { j : ℤ // j ∈ heckeIdx n } => f p.1 p.2.1)
    (hbd : ∀ n (j : ℤ), j ∈ heckeIdx n → ∀ m, g n j = m → n < 4 * m + 3) :
    (Summable fun m : ℕ =>
      ∑ n ∈ Finset.range (4 * m + 3), ∑ j ∈ heckeIdx n, if g n j = m then f n j else 0) ∧
    (∑' m : ℕ, ∑ n ∈ Finset.range (4 * m + 3), ∑ j ∈ heckeIdx n, if g n j = m then f n j else 0) =
      ∑' p : Σ n : ℕ, { j : ℤ // j ∈ heckeIdx n }, f p.1 p.2.1 := by
  let F : (Σ n : ℕ, { j : ℤ // j ∈ heckeIdx n }) → ℂ := fun p => f p.1 p.2.1
  let G : (Σ n : ℕ, { j : ℤ // j ∈ heckeIdx n }) → ℕ := fun p => g p.1 p.2.1
  have hsf : Summable fun x : Σ m : ℕ, { p // G p = m } => F x.2.1 :=
    hf.comp_injective (Equiv.sigmaFiberEquiv G).injective
  have hfm : ∀ m : ℕ, (∑' p : { p // G p = m }, F p.1) =
      ∑ n ∈ Finset.range (4 * m + 3), ∑ j ∈ heckeIdx n, if g n j = m then f n j else 0 := by
    intro m
    let e : { p // G p = m } ≃ ↑({ p | G p = m } : Set _) :=
      Equiv.subtypeEquivRight fun _ => by simp
    have h1 : (∑' p : { p // G p = m }, F p.1) =
        ∑' p : Σ n : ℕ, { j : ℤ // j ∈ heckeIdx n }, if G p = m then F p else 0 := by
      rw [show (∑' p : { p // G p = m }, F p.1) = ∑' p : ↑({ p | G p = m } : Set _), F p.1 by
        simpa [e] using e.tsum_eq fun x => F x.1, tsum_subtype { p | G p = m } F]
      exact tsum_congr fun p => by simp [Set.indicator]
    rw [h1, tsum_eq_sum (s := (Finset.range (4 * m + 3)).sigma fun n => (heckeIdx n).attach)
      fun ⟨n, ⟨j, hj⟩⟩ hp => by
        split_ifs with hgm
        · exact absurd (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (hbd n j hj m hgm),
            Finset.mem_attach _ _⟩) hp
        · rfl, Finset.sum_sigma]
    exact Finset.sum_congr rfl fun n _ => Finset.sum_attach (heckeIdx n) fun j =>
      if g n j = m then f n j else 0
  refine ⟨hsf.sigma.congr hfm, ?_⟩
  calc _ = ∑' m : ℕ, ∑' p : { p // G p = m }, F p.1 := tsum_congr fun m => (hfm m).symm
    _ = ∑' x : Σ m : ℕ, { p // G p = m }, F x.2.1 :=
        (hsf.tsum_sigma' fun m => hsf.sigma_factor m).symm
    _ = ∑' p, F p := (Equiv.sigmaFiberEquiv G).tsum_eq F

private lemma eq_RtwidQa5id {a : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2) :
    (1 + X ^ a) * qPochInfPS (X ^ (5 + 2 * a)) (X ^ 5) *
        qPochInfPS (X ^ (5 - 2 * a)) (X ^ 5) * JbPS 5 * rankGenQa5Series a =
      ∑' n : ℕ, ∑ j ∈ heckeIdx n, C ((-1 : ℂ) ^ ((n : ℤ) + j)) *
        (X ^ (5 * heckeV n j + a * n + a) + X ^ (5 * heckeV n j - a * n)) := by
  set LHS : ℂ⟦X⟧ := (1 + X ^ a) * qPochInfPS (X ^ (5 + 2 * a)) (X ^ 5) *
    qPochInfPS (X ^ (5 - 2 * a)) (X ^ 5) * JbPS 5 * rankGenQa5Series a
  set RHS : ℂ⟦X⟧ := ∑' n : ℕ, ∑ j ∈ heckeIdx n, C ((-1 : ℂ) ^ ((n : ℤ) + j)) *
    (X ^ (5 * heckeV n j + a * n + a) + X ^ (5 * heckeV n j - a * n))
  have hRHS_coeff : ∀ m : ℕ, coeff m RHS = ∑ n ∈ Finset.range (4 * m + 3), ∑ j ∈ heckeIdx n,
      ((if 5 * heckeV n j + a * n + a = m then (-1 : ℂ) ^ ((n : ℤ) + j) else 0) +
        if 5 * heckeV n j - a * n = m then (-1 : ℂ) ^ ((n : ℤ) + j) else 0) :=
    fun m => by rw [show RHS = _ from (hasSum_heckeQa5PS ha2).tsum_eq, coeff_mk]
  have hRHS_info : ∀ q : ℂ, ‖q‖ < 1 →
      (Summable fun m : ℕ => coeff m RHS * q ^ m) ∧ (∑' m : ℕ, coeff m RHS * q ^ m) =
        ∑' n : ℕ, ∑ j ∈ heckeIdx n, (-1 : ℂ) ^ ((n : ℤ) + j) *
          (q ^ (5 * heckeV n j + a * n + a) + q ^ (5 * heckeV n j - a * n)) := fun q hq => by
    have hsig_base := summable_norm_heckeQa5_sigma ha2 hq
    let f1 : ℕ → ℤ → ℂ := fun n j => (-1 : ℂ) ^ ((n : ℤ) + j) * q ^ (5 * heckeV n j + a * n + a)
    let f2 : ℕ → ℤ → ℂ := fun n j => (-1 : ℂ) ^ ((n : ℤ) + j) * q ^ (5 * heckeV n j - a * n)
    have hsum1 : Summable fun p : Σ n : ℕ, { j : ℤ // j ∈ heckeIdx n } => f1 p.1 p.2.1 :=
      hsig_base.of_norm_bounded fun p => by
        dsimp only [f1]; rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_pow]
        exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
    have hsum2 : Summable fun p : Σ n : ℕ, { j : ℤ // j ∈ heckeIdx n } => f2 p.1 p.2.1 :=
      hsig_base.of_norm_bounded fun p => by
        dsimp only [f2]; rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_pow]
    have h1 := hecke_fiber_summable_and_tsum f1 (fun n j => 5 * heckeV n j + a * n + a) hsum1
      fun n j hj m hgm => by have := heckeV_lower_bound hj; nlinarith
    have h2 := hecke_fiber_summable_and_tsum f2 (fun n j => 5 * heckeV n j - a * n) hsum2
      fun n j hj m hgm => by
        have hlb := heckeV_lower_bound hj; have h2n := two_mul_n_le_five_mul_heckeV hj
        have han : a * n ≤ 2 * n := Nat.mul_le_mul_right n ha2
        have hsub := Nat.sub_add_cancel (le_trans han h2n); nlinarith
    have hrew : ∀ m : ℕ, coeff m RHS * q ^ m =
        (∑ n ∈ Finset.range (4 * m + 3), ∑ j ∈ heckeIdx n,
          if 5 * heckeV n j + a * n + a = m then f1 n j else 0) +
        (∑ n ∈ Finset.range (4 * m + 3), ∑ j ∈ heckeIdx n,
          if 5 * heckeV n j - a * n = m then f2 n j else 0) := fun m => by
      rw [hRHS_coeff m, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [add_mul]; congr 1 <;> (dsimp only [f1, f2]; split_ifs with h <;> simp [h])
    refine ⟨(h1.1.add h2.1).congr fun m => (hrew m).symm, ?_⟩
    rw [tsum_congr hrew, h1.1.tsum_add h2.1, h1.2, h2.2, ← hsum1.tsum_add hsum2,
      (hsum1.add hsum2).tsum_sigma' fun _ => (hasSum_fintype _).summable]
    refine tsum_congr fun n => ?_
    rw [tsum_fintype]
    exact (Finset.sum_coe_sort (heckeIdx n) fun j => (-1 : ℂ) ^ ((n : ℤ) + j) *
      (q ^ (5 * heckeV n j + a * n + a) + q ^ (5 * heckeV n j - a * n))).symm ▸
      Finset.sum_congr rfl fun j _ => by dsimp only [f1, f2]; ring
  have hLHS_info : ∀ q : ℂ, ‖q‖ < 1 / 2 → q ≠ 0 →
      (Summable fun m : ℕ => coeff m LHS * q ^ m) ∧ (∑' m : ℕ, coeff m LHS * q ^ m) =
        (1 + q ^ a) * TauCeti.qPochhammerInf ((q ^ a) ^ 2 * q ^ 5) (q ^ 5) *
          TauCeti.qPochhammerInf ((q ^ a)⁻¹ ^ 2 * q ^ 5) (q ^ 5) *
          TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) * rankGen (q ^ a) (q ^ 5) := fun q hq hq0 => by
    have hq1 : ‖q‖ < 1 := lt_trans hq (by norm_num)
    have hs1 : Summable fun m : ℕ => ‖coeff m (1 + (X : ℂ⟦X⟧) ^ a) * q ^ m‖ :=
      summable_of_ne_finset_zero (s := {0, a}) fun m hm => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        simp [coeff_one, coeff_X_pow, hm.1, hm.2]
    have he1 : (∑' m : ℕ, coeff m (1 + (X : ℂ⟦X⟧) ^ a) * q ^ m) = 1 + q ^ a := by
      rw [tsum_eq_sum (s := {0, a}) fun m hm => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        simp [coeff_one, coeff_X_pow, hm.1, hm.2], Finset.sum_pair (by omega : (0 : ℕ) ≠ a)]
      simp [coeff_one, coeff_X_pow, show (a : ℕ) ≠ 0 by omega]
    have hs2 : Summable fun m : ℕ =>
        ‖coeff m (qPochInfPS ((X : ℂ⟦X⟧) ^ (5 + 2 * a)) (X ^ 5)) * q ^ m‖ := by
      simpa using summable_norm_coeff_qPochInfPS (c := 1) (a := 5 + 2 * a) (b := 5) (by decide) hq1
    have he2 : (∑' m : ℕ, coeff m (qPochInfPS ((X : ℂ⟦X⟧) ^ (5 + 2 * a)) (X ^ 5)) * q ^ m) =
        TauCeti.qPochhammerInf ((q ^ a) ^ 2 * q ^ 5) (q ^ 5) := by
      have h := tsum_coeff_qPochInfPS_eq_qPochhammerInf (c := 1) (a := 5 + 2 * a) (b := 5)
        (by decide) hq1
      rw [one_mul, map_one, one_mul] at h
      rw [h, show q ^ (5 + 2 * a) = (q ^ a) ^ 2 * q ^ 5 by
        rw [pow_add, mul_comm, ← pow_mul, mul_comm a 2]]
    have hs3 : Summable fun m : ℕ =>
        ‖coeff m (qPochInfPS ((X : ℂ⟦X⟧) ^ (5 - 2 * a)) (X ^ 5)) * q ^ m‖ := by
      simpa using summable_norm_coeff_qPochInfPS (c := 1) (a := 5 - 2 * a) (b := 5) (by decide) hq1
    have he3 : (∑' m : ℕ, coeff m (qPochInfPS ((X : ℂ⟦X⟧) ^ (5 - 2 * a)) (X ^ 5)) * q ^ m) =
        TauCeti.qPochhammerInf ((q ^ a)⁻¹ ^ 2 * q ^ 5) (q ^ 5) := by
      have h := tsum_coeff_qPochInfPS_eq_qPochhammerInf (c := 1) (a := 5 - 2 * a) (b := 5)
        (by decide) hq1
      rw [one_mul, map_one, one_mul] at h
      rw [h, show q ^ (5 - 2 * a) = (q ^ a)⁻¹ ^ 2 * q ^ 5 by
        rw [inv_pow, ← pow_mul, mul_comm a 2,
          show q ^ 5 = q ^ (2 * a) * q ^ (5 - 2 * a) by
            rw [← pow_add, Nat.add_sub_of_le (by omega)],
          ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hq0), one_mul]]
    have hs4 := summable_norm_coeff_JbPS (b := 5) (by decide) hq1
    have he4 : (∑' m : ℕ, coeff m (JbPS 5) * q ^ m) = TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) := by
      rw [tsum_coeff_JbPS_eq_Jb (b := 5) (by decide) hq1, Jb_def]
    rcases summable_and_tsum_rankGenQa5 ha1 ha2 hq0 hq with ⟨hs5, he5⟩
    have hs12 := summable_norm_coeff_mul hs1 hs2
    have hs123 := summable_norm_coeff_mul hs12 hs3
    have hs1234 := summable_norm_coeff_mul hs123 hs4
    refine ⟨(summable_norm_coeff_mul hs1234 hs5).of_norm, ?_⟩
    rw [show LHS = _ from rfl, tsum_coeff_mul hs1234 hs5, tsum_coeff_mul hs123 hs4,
      tsum_coeff_mul hs12 hs3, tsum_coeff_mul hs1 hs2, he1, he2, he3, he4, he5]
  refine powerSeries_eq_of_tsum_eq_on_ball (r := 1 / 2) (by norm_num) (fun q hq => by
      by_cases hq0 : q = 0
      · subst hq0; exact summable_of_ne_finset_zero (s := {0}) fun m hm => by
          simp only [Finset.mem_singleton] at hm; simp [zero_pow hm]
      · exact (hLHS_info q hq hq0).1)
    (fun q hq => (hRHS_info q (lt_trans hq (by norm_num))).1) fun q hq => ?_
  by_cases hq0 : q = 0
  · subst hq0
    rw [tsum_eq_single 0 (fun m hm => by simp [zero_pow hm]),
      tsum_eq_single 0 (fun m hm => by simp [zero_pow hm]), pow_zero, mul_one, mul_one]
    have hL0 : coeff 0 LHS = 1 := by
      rw [coeff_zero_eq_constantCoeff]
      simp only [LHS, map_mul, map_add, map_one, constantCoeff_X_pow (by omega : 0 < a), add_zero,
        one_mul, constantCoeff_qPochInfPS (constantCoeff_X_pow (by omega : 0 < 5 + 2 * a))
          (constantCoeff_X_pow (by decide : 0 < 5)),
        constantCoeff_qPochInfPS (constantCoeff_X_pow (by omega : 0 < 5 - 2 * a))
          (constantCoeff_X_pow (by decide : 0 < 5)),
        constantCoeff_JbPS, ← coeff_zero_eq_constantCoeff, rankGenQa5Series]
      rw [show (fun k : ℕ => rankGenQa5Term a k) = fun k => X ^ (5 * k ^ 2) *
          invOfUnit (qPochPS (X ^ (5 + a)) (X ^ 5) k * qPochPS (X ^ (5 - a)) (X ^ 5) k) 1 from rfl,
        coeff_tsum_X_pow_five_sq_mul, Finset.sum_range_one]
      simp [coeff_zero_eq_constantCoeff]
    have hR0 : coeff 0 RHS = 1 := by
      rw [hRHS_coeff 0, Finset.sum_eq_single 0]
      · simp [heckeIdx, heckeV_zero_zero, show (a : ℕ) ≠ 0 by omega]
      · intro n _ hn0; refine Finset.sum_eq_zero fun j hj => ?_
        have hlt := two_mul_n_lt_five_mul_heckeV (Nat.pos_of_ne_zero hn0) hj
        have han : a * n ≤ 2 * n := Nat.mul_le_mul_right n ha2
        simp [show 5 * heckeV n j - a * n ≠ 0 by omega, show a ≠ 0 by omega]
      · intro h; simp at h
    rw [hL0, hR0]
  · have hq1 : ‖q‖ < 1 := lt_trans hq (by norm_num)
    rw [(hLHS_info q hq hq0).2, (hRHS_info q hq1).2]
    have hq5_lt : ‖q ^ 5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by decide)
    have hnorm_pow_ne : ∀ (c d : ℕ), 0 < d → ¬ (d ∣ c) → ∀ k : ℤ, q ^ c ≠ (q ^ d) ^ k :=
      fun c d _ hndiv k hk => by
        have hnorm := congrArg norm hk
        rw [norm_pow, norm_zpow, norm_pow, ← zpow_natCast ‖q‖ c, ← zpow_natCast ‖q‖ d,
          ← zpow_mul] at hnorm
        exact hndiv (Int.ofNat_dvd.mp ⟨k,
          (zpow_right_strictAnti₀ (norm_pos_iff.mpr hq0) hq1).injective hnorm⟩)
    rw [rankid3_analytic (pow_ne_zero 5 hq0) hq5_lt (pow_ne_zero a hq0)
      (hnorm_pow_ne a 5 (by decide) (by interval_cases a <;> decide))
      (by rw [← pow_mul]; exact hnorm_pow_ne (a * 2) 5 (by decide) (by interval_cases a <;> decide))
      (by rw [← pow_mul, ← pow_mul]
          exact hnorm_pow_ne (a * 3) 15 (by decide) (by interval_cases a <;> decide))]
    refine tsum_congr fun n => Finset.sum_congr rfl fun j hj => ?_
    have han : a * n ≤ 5 * heckeV n j :=
      le_trans (Nat.mul_le_mul_right n ha2) (two_mul_n_le_five_mul_heckeV hj)
    have hz1 : (q ^ a) ^ ((n : ℤ) + 1) * (q ^ 5) ^ heckeV n j =
        q ^ (5 * heckeV n j + a * n + a) := by
      rw [show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
        ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
    have hz2 : (q ^ a) ^ (-(n : ℤ)) * (q ^ 5) ^ heckeV n j = q ^ (5 * heckeV n j - a * n) := by
      rw [zpow_neg, zpow_natCast, ← pow_mul, ← pow_mul,
        show q ^ (5 * heckeV n j) = q ^ (a * n) * q ^ (5 * heckeV n j - a * n) by
          rw [← pow_add, Nat.add_sub_of_le han],
        ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hq0), one_mul]
    rw [← hz1, ← hz2]; ring

/-- Hecke–Rogers double-sum expansion of $\widetilde{R}(X, X^5)$ (Eq. `(eq:Rtwidq15id)`). -/
theorem eq_Rtwidq15id :
    RtwidQ15PS =
      ∑' n : ℕ, ∑ j ∈ Finset.Icc (-((n / 2 : ℕ) : ℤ)) ((n / 2 : ℕ) : ℤ),
        C ((-1 : ℂ) ^ ((n : ℤ) + j)) *
          (X ^ (5 * heckeV n j + n + 1) + X ^ (5 * heckeV n j - n)) := by
  have h := eq_RtwidQa5id (a := 1) le_rfl (by decide)
  rw [RtwidQ15PS_def]
  simpa only [rankGenQa5Series, rankGenQa5Term, pow_one, one_mul,
    Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] using h

/-- Hecke–Rogers double-sum expansion of $\widetilde{R}(X^2, X^5)$ ($q^2$-analog of
Eq. `(eq:Rtwidq15id)`). -/
theorem eq_Rtwidq25id :
    RtwidQ25PS =
      ∑' n : ℕ, ∑ j ∈ Finset.Icc (-((n / 2 : ℕ) : ℤ)) ((n / 2 : ℕ) : ℤ),
        C ((-1 : ℂ) ^ ((n : ℤ) + j)) *
          (X ^ (5 * heckeV n j + 2 * n + 2) + X ^ (5 * heckeV n j - 2 * n)) := by
  have h := eq_RtwidQa5id (a := 2) (by decide) le_rfl
  rw [RtwidQ25PS_def]
  simpa only [rankGenQa5Series, rankGenQa5Term, pow_one,
    Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] using h

/-! ### Section 4: Dissections of $(X; X)_\infty^2$, Modular Arithmetic, and Bijections -/

private lemma dissect_JbPS_sq_aux :
    PowerSeries.dissect 5 0 (JbPS 1 ^ 2) =
        JbPS 5 ^ 2 * JbaPS 5 2 ^ 2 * invOfUnit (JbaPS 5 1) 1 ^ 2 ∧
    PowerSeries.dissect 5 4 (JbPS 1 ^ 2) =
        JbPS 5 ^ 2 * JbaPS 5 1 ^ 2 * invOfUnit (JbaPS 5 2) 1 ^ 2 := by
  set A := JbPS 5 * JbaPS 5 2 * invOfUnit (JbaPS 5 1) 1
  set B := JbPS 5
  set C0 := JbPS 5 * JbaPS 5 1 * invOfUnit (JbaPS 5 2) 1
  have h5 : (5 : ℕ) ≠ 0 := NeZero.ne 5
  have hJ1 : JbPS 1 = PowerSeries.expand 5 h5 A - X * PowerSeries.expand 5 h5 B -
      X ^ 2 * PowerSeries.expand 5 h5 C0 := by
    have hc1 : constantCoeff (JbaPS 5 1) = 1 := constantCoeff_JbaPS (by decide) (by decide)
    have hc2 : constantCoeff (JbaPS 5 2) = 1 := constantCoeff_JbaPS (by decide) (by decide)
    rw [eq_5diss2]; dsimp only [A, B, C0]
    simp only [map_mul, expand_JbPS h5 h5, expand_JbaPS h5 h5,
      PowerSeries.expand_invOfUnit h5 hc1,
      PowerSeries.expand_invOfUnit h5 hc2]; ring
  have hsq : JbPS 1 ^ 2 = X ^ 0 * PowerSeries.expand 5 h5 (A ^ 2) -
      C 2 * (X ^ 1 * PowerSeries.expand 5 h5 (A * B)) +
      X ^ 2 * PowerSeries.expand 5 h5 (B ^ 2 - C 2 * A * C0) +
      C 2 * (X ^ 3 * PowerSeries.expand 5 h5 (B * C0)) +
      X ^ 4 * PowerSeries.expand 5 h5 (C0 ^ 2) := by
    rw [hJ1]
    simp only [pow_zero, one_mul, pow_one, map_pow, map_sub, map_mul,
      show (C (2 : ℂ) : ℂ⟦X⟧) = 2 by rw [map_ofNat], map_ofNat]; ring
  constructor <;> (
    rw [hsq, dissect_add, dissect_add, dissect_add, dissect_sub, dissect_C_mul, dissect_C_mul,
      dissect_X_pow_mul_expand h5 (by decide) (by decide),
      dissect_X_pow_mul_expand h5 (by decide) (by decide),
      dissect_X_pow_mul_expand h5 (by decide) (by decide),
      dissect_X_pow_mul_expand h5 (by decide) (by decide),
      dissect_X_pow_mul_expand h5 (by decide) (by decide)]
    simp only [↓reduceIte, show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 2 by decide,
      show (0 : ℕ) ≠ 3 by decide, show (0 : ℕ) ≠ 4 by decide, show (4 : ℕ) ≠ 0 by decide,
      show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide,
      mul_zero, sub_zero, add_zero, zero_add]
    first | (dsimp only [A]; ring) | (dsimp only [C0]; ring))

private lemma two_mul_tri_int (r : ℤ) : 2 * (r * (r - 1) / 2) = r * (r - 1) := by
  rcases Int.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have : (t + t) * (t + t - 1) = 2 * (t * (2 * t - 1)) := by ring
    omega
  · have : (2 * t + 1) * (2 * t + 1 - 1) = 2 * ((2 * t + 1) * t) := by ring
    omega

private lemma neg_one_zpow_eq_of_even_sub {a b : ℤ} (h : Even (a - b)) :
    (-1 : ℂ) ^ a = (-1 : ℂ) ^ b := by
  obtain ⟨k, hk⟩ := h
  rw [show a = b + 2 * k by omega, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]; norm_num

private lemma zeta5_zpow_mod (k : ℤ) : zeta5 ^ k = zeta5 ^ (k % 5).toNat := by
  conv_lhs => rw [(Int.mul_ediv_add_emod k 5).symm]
  rw [zpow_add₀ zeta5_ne_zero, zpow_mul,
    show zeta5 ^ (5 : ℤ) = 1 by exact_mod_cast zeta5_pow_five, one_zpow, one_mul,
    ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k (by decide))]

private lemma zeta5_combo_mod (n : ℕ) :
    zeta5 ^ ((n : ℤ) + 1) + zeta5 ^ (-(n : ℤ)) =
      if n % 5 = 0 ∨ n % 5 = 4 then 1 + zeta5
      else if n % 5 = 1 ∨ n % 5 = 3 then zeta5 ^ 2 + zeta5 ^ 4
      else 2 * zeta5 ^ 3 := by
  rw [zeta5_zpow_mod, zeta5_zpow_mod]
  have hlt : n % 5 < 5 := Nat.mod_lt n (by decide)
  interval_cases hr : n % 5
  · rw [show (((n : ℤ) + 1) % 5).toNat = 1 by omega,
      show ((-(n : ℤ)) % 5).toNat = 0 by omega]; simp [add_comm]
  · rw [show (((n : ℤ) + 1) % 5).toNat = 2 by omega,
      show ((-(n : ℤ)) % 5).toNat = 4 by omega]; simp
  · rw [show (((n : ℤ) + 1) % 5).toNat = 3 by omega,
      show ((-(n : ℤ)) % 5).toNat = 3 by omega]; simp; ring
  · rw [show (((n : ℤ) + 1) % 5).toNat = 4 by omega,
      show ((-(n : ℤ)) % 5).toNat = 2 by omega]; simp [add_comm]
  · rw [show (((n : ℤ) + 1) % 5).toNat = 0 by omega,
      show ((-(n : ℤ)) % 5).toNat = 1 by omega]; simp

private lemma zeta5_diff :
    (zeta5 ^ 2 + zeta5 ^ 4) = (1 + zeta5) - (2 + 2 * zeta5 + zeta5 ^ 3) := by
  linear_combination zeta5_cyclotomic

private lemma heckeV_mod5_poly {n : ℕ} {j : ℤ} (hj : j ∈ heckeIdx n) :
    (2 * (heckeV n j : ℤ)) % 5 =
      (((n : ℤ) % 5) ^ 2 - 3 * (j % 5) ^ 2 + (n : ℤ) % 5 - j % 5) % 5 := by
  have htwo := two_mul_heckeVInt (n : ℤ) j; rw [← heckeV_cast hj] at htwo; rw [htwo]
  have h1 : (n : ℤ) = 5 * ((n : ℤ) / 5) + (n : ℤ) % 5 := (Int.mul_ediv_add_emod _ 5).symm
  have h2 : j = 5 * (j / 5) + j % 5 := (Int.mul_ediv_add_emod _ 5).symm
  have : ((n : ℤ) ^ 2 - 3 * j ^ 2 + (n : ℤ) - j) -
      (((n : ℤ) % 5) ^ 2 - 3 * (j % 5) ^ 2 + (n : ℤ) % 5 - j % 5) =
      5 * (5 * ((n : ℤ) / 5) ^ 2 + 2 * ((n : ℤ) % 5) * ((n : ℤ) / 5) - 15 * (j / 5) ^ 2 -
        6 * (j % 5) * (j / 5) + (n : ℤ) / 5 - j / 5) := by
    linear_combination ((n : ℤ) + (n : ℤ) % 5 + 1 + 5 * ((n : ℤ) / 5)) * h1 -
      (3 * j + 3 * (j % 5) + 1 + 15 * (j / 5)) * h2
  omega

private lemma heckeV_mod5_iff {n : ℕ} {j : ℤ} (hj : j ∈ heckeIdx n) :
    (heckeV n j % 5 = 0 ↔
      ((n % 5 = 0 ∨ n % 5 = 4) ∧ (j % 5 = 0 ∨ j % 5 = 3)) ∨
      ((n % 5 = 1 ∨ n % 5 = 3) ∧ j % 5 = 4)) ∧
    (heckeV n j % 5 = 4 ↔
      ((n % 5 = 1 ∨ n % 5 = 3) ∧ (j % 5 = 1 ∨ j % 5 = 2)) ∨
      ((n % 5 = 0 ∨ n % 5 = 4) ∧ j % 5 = 4)) := by
  have hmod := heckeV_mod5_poly hj
  set a : ℤ := (n : ℤ) % 5; set b : ℤ := j % 5
  have ha0 : 0 ≤ a := Int.emod_nonneg _ (by decide)
  have ha5 : a < 5 := Int.emod_lt_of_pos _ (by decide)
  have hb0 : 0 ≤ b := Int.emod_nonneg _ (by decide)
  have hb5 : b < 5 := Int.emod_lt_of_pos _ (by decide)
  have han : (n % 5 : ℕ) = a.toNat := by omega
  constructor
  · rw [show heckeV n j % 5 = 0 ↔ (a ^ 2 - 3 * b ^ 2 + a - b) % 5 = 0 by omega]
    interval_cases a <;> interval_cases b <;> omega
  · rw [show heckeV n j % 5 = 4 ↔ (a ^ 2 - 3 * b ^ 2 + a - b) % 5 = 3 by omega]
    interval_cases a <;> interval_cases b <;> omega

private lemma coeff_hecke_tsum_eq (c : ℕ → ℤ → ℂ) (M N : ℕ) (hN : 4 * M + 1 ≤ N) :
    coeff M (∑' n : ℕ, ∑ j ∈ heckeIdx n, C (c n j) * X ^ heckeV n j) =
      ∑ n ∈ Finset.range N, ∑ j ∈ heckeIdx n, if heckeV n j = M then c n j else 0 := by
  have hhas : HasSum (fun n : ℕ => ∑ j ∈ heckeIdx n, C (c n j) * X ^ heckeV n j)
      (PowerSeries.mk fun m =>
        ∑ n ∈ Finset.range (4 * m + 1), ∑ j ∈ heckeIdx n, if heckeV n j = m then c n j else 0) := by
    rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro m; rw [coeff_mk]
    have hterm : ∀ n, coeff m (∑ j ∈ heckeIdx n, C (c n j) * X ^ heckeV n j) =
        ∑ j ∈ heckeIdx n, if heckeV n j = m then c n j else 0 := fun n => by
      rw [map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [coeff_C_mul, coeff_X_pow]
      by_cases h : heckeV n j = m
      · simp [h]
      · simp [h, Ne.symm h]
    simp_rw [hterm]
    refine hasSum_sum_of_ne_finset_zero (s := Finset.range (4 * m + 1)) fun n hn => by
      rw [Finset.mem_range] at hn; refine Finset.sum_eq_zero fun j hj => ?_
      have := heckeV_lower_bound hj; simp [show heckeV n j ≠ m by nlinarith]
  rw [hhas.tsum_eq, coeff_mk]
  refine Finset.sum_subset (Finset.range_mono hN) fun n _ hn => by
    rw [Finset.mem_range] at hn; refine Finset.sum_eq_zero fun j hj => ?_
    have := heckeV_lower_bound hj; simp [show heckeV n j ≠ M by nlinarith]

private lemma coeff_RtwidQa5_eq {a : ℕ} (ha2 : a ≤ 2) (m N : ℕ) (hN : 4 * m + 3 ≤ N) :
    coeff m (∑' n : ℕ, ∑ j ∈ heckeIdx n, C ((-1 : ℂ) ^ ((n : ℤ) + j)) *
        (X ^ (5 * heckeV n j + a * n + a) + X ^ (5 * heckeV n j - a * n))) =
      (∑ n ∈ Finset.range N, ∑ j ∈ heckeIdx n,
        if 5 * heckeV n j - a * n = m then (-1 : ℂ) ^ ((n : ℤ) + j) else 0) +
      (∑ n ∈ Finset.range N, ∑ j ∈ heckeIdx n,
        if 5 * heckeV n j + a * n + a = m then (-1 : ℂ) ^ ((n : ℤ) + j) else 0) := by
  rw [(hasSum_heckeQa5PS ha2).tsum_eq, coeff_mk]
  rw [Finset.sum_subset (Finset.range_mono hN) fun n _ hn => by
    rw [Finset.mem_range] at hn; refine Finset.sum_eq_zero fun j hj => ?_
    have hlb := heckeV_lower_bound hj; have h2n := two_mul_n_le_five_mul_heckeV hj
    have han : a * n ≤ 2 * n := Nat.mul_le_mul_right n ha2
    have hsub := Nat.sub_add_cancel (le_trans han h2n)
    simp [show 5 * heckeV n j + a * n + a ≠ m by nlinarith,
      show 5 * heckeV n j - a * n ≠ m by nlinarith]]
  simp_rw [Finset.sum_add_distrib]; ring

private lemma coeff_JbaPS_five_Icc {a : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2) (m : ℕ) {L U : ℤ}
    (hL : L ≤ -(m + 1 : ℤ)) (hU : (m + 1 : ℤ) ≤ U) :
    coeff m (JbaPS 5 a) =
      ∑ r ∈ Finset.Icc L U,
        if (5 * (r * (r - 1) / 2) + (a : ℤ) * r).toNat = m then (-1 : ℂ) ^ r else 0 := by
  have hgt : ∀ (n : ℕ) (r : ℤ), r ∉ Finset.Icc (-(n + 1 : ℤ)) (n + 1 : ℤ) →
      (5 * (r * (r - 1) / 2) + (a : ℤ) * r).toNat ≠ n := fun n r hr => by
    rw [Finset.mem_Icc] at hr
    have ht := two_mul_tri_int r; have hnn := jba_exp_nonneg (b := 5) (a := a) (by omega) r
    have : (n : ℤ) < 5 * (r * (r - 1) / 2) + (a : ℤ) * r := by
      rcases not_and_or.mp hr with h1 | h2
      · have : r ≤ -(n : ℤ) - 2 := by omega
        nlinarith
      · have : (n : ℤ) + 2 ≤ r := by omega
        nlinarith
    omega
  have hhas : HasSum
      (fun r : ℤ => C ((-1 : ℂ) ^ r) * X ^ (5 * (r * (r - 1) / 2) + (a : ℤ) * r).toNat)
      (PowerSeries.mk fun n =>
        ∑ r ∈ Finset.Icc (-(n + 1 : ℤ)) (n + 1 : ℤ),
          if (5 * (r * (r - 1) / 2) + (a : ℤ) * r).toNat = n then (-1 : ℂ) ^ r else 0) := by
    rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro n; rw [coeff_mk]
    have hterm : ∀ r : ℤ,
        coeff n (C ((-1 : ℂ) ^ r) * X ^ (5 * (r * (r - 1) / 2) + (a : ℤ) * r).toNat) =
          if (5 * (r * (r - 1) / 2) + (a : ℤ) * r).toNat = n then (-1 : ℂ) ^ r else 0 := fun r => by
      rw [coeff_C_mul, coeff_X_pow]
      by_cases h : (5 * (r * (r - 1) / 2) + (a : ℤ) * r).toNat = n
      · simp [h]
      · simp [h, Ne.symm h]
    simp_rw [hterm]
    exact hasSum_sum_of_ne_finset_zero (s := Finset.Icc (-(n + 1 : ℤ)) (n + 1 : ℤ)) fun r hr => by
      simp [hgt n r hr]
  have hts : JbaPS 5 a = ∑' r : ℤ,
      C ((-1 : ℂ) ^ r) * X ^ (5 * (r * (r - 1) / 2) + (a : ℤ) * r).toNat := by
    simpa only [Nat.cast_ofNat] using JbaPS_eq_tsum (b := 5) (a := a) (by omega) (by omega)
  rw [hts, hhas.tsum_eq, coeff_mk]
  exact Finset.sum_subset (fun r hr => by rw [Finset.mem_Icc] at hr ⊢; omega) fun r _ hr => by
    simp [hgt m r hr]

private lemma sum_range_five_pair {r₁ r₂ : ℕ} (hr₁ : r₁ < 5) (hr₂ : r₂ < 5) (hne : r₁ ≠ r₂)
    (N : ℕ) (P : ℕ → ℤ → Prop) [∀ n j, Decidable (P n j)] (f : ℕ → ℤ → ℂ) :
    (∑ n ∈ Finset.range (5 * N), ∑ j ∈ heckeIdx n,
      if P n j ∧ (n % 5 = r₁ ∨ n % 5 = r₂) ∧ j % 5 = 4 then f n j else 0) =
    (∑ n ∈ Finset.range N, ∑ J ∈ heckeIdx (5 * n + r₁),
      if J % 5 = 4 then if P (5 * n + r₁) J then f (5 * n + r₁) J else 0 else 0) +
    (∑ n ∈ Finset.range N, ∑ J ∈ heckeIdx (5 * n + r₂),
      if J % 5 = 4 then if P (5 * n + r₂) J then f (5 * n + r₂) J else 0 else 0) := by
  have h5 : ∀ g : ℕ → ℂ, ∑ n ∈ Finset.range (5 * N), g n =
      (∑ n ∈ Finset.range N, g (5 * n)) + (∑ n ∈ Finset.range N, g (5 * n + 1)) +
      (∑ n ∈ Finset.range N, g (5 * n + 2)) + (∑ n ∈ Finset.range N, g (5 * n + 3)) +
      (∑ n ∈ Finset.range N, g (5 * n + 4)) := fun g => by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 5 * (N + 1) = 5 * N + 1 + 1 + 1 + 1 + 1 by ring,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, ih]
      simp only [Finset.sum_range_succ]; ring
  have hres : ∀ r : ℕ, r < 5 →
      (∑ n ∈ Finset.range N, ∑ J ∈ heckeIdx (5 * n + r),
        if P (5 * n + r) J ∧ ((5 * n + r) % 5 = r₁ ∨ (5 * n + r) % 5 = r₂) ∧ J % 5 = 4
        then f (5 * n + r) J else 0) =
      if r = r₁ ∨ r = r₂ then
        ∑ n ∈ Finset.range N, ∑ J ∈ heckeIdx (5 * n + r),
          if J % 5 = 4 then if P (5 * n + r) J then f (5 * n + r) J else 0 else 0
      else 0 := fun r hr => by
    by_cases hrr : r = r₁ ∨ r = r₂
    · simp only [hrr, ↓reduceIte]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun J _ => ?_
      have hm : (5 * n + r) % 5 = r := by omega
      by_cases hJ : J % 5 = 4 <;> simp [hm, hrr, hJ]
    · simp only [hrr, ↓reduceIte]
      refine Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun J _ => ?_
      have hm : (5 * n + r) % 5 = r := by omega
      exact ite_eq_right_iff.mpr fun h => by omega
  have hres0 := hres 0 (by decide)
  simp only [Nat.add_zero] at hres0
  rw [h5, hres0, hres 1 (by decide), hres 2 (by decide), hres 3 (by decide), hres 4 (by decide)]
  set S : ℕ → ℂ := fun r => ∑ n ∈ Finset.range N, ∑ J ∈ heckeIdx (5 * n + r),
    if J % 5 = 4 then if P (5 * n + r) J then f (5 * n + r) J else 0 else 0
  have hsplit : ∀ r : ℕ, (if r = r₁ ∨ r = r₂ then S r else 0) =
      (if r = r₁ then S r else 0) + (if r = r₂ then S r else 0) := fun r => by
    by_cases h1 : r = r₁ <;> by_cases h2 : r = r₂ <;> simp [h1, h2] <;> omega
  change (if 0 = r₁ ∨ 0 = r₂ then S 0 else 0) + (if 1 = r₁ ∨ 1 = r₂ then S 1 else 0) +
      (if 2 = r₁ ∨ 2 = r₂ then S 2 else 0) + (if 3 = r₁ ∨ 3 = r₂ then S 3 else 0) +
      (if 4 = r₁ ∨ 4 = r₂ then S 4 else 0) = S r₁ + S r₂
  rw [hsplit 0, hsplit 1, hsplit 2, hsplit 3, hsplit 4]
  have hsum_single : ∀ x : ℕ, x < 5 →
      (if 0 = x then S 0 else 0) + (if 1 = x then S 1 else 0) +
      (if 2 = x then S 2 else 0) + (if 3 = x then S 3 else 0) +
      (if 4 = x then S 4 else 0) = S x := fun x hx => by
    interval_cases x <;> simp
  calc ((if 0 = r₁ then S 0 else 0) + (if 0 = r₂ then S 0 else 0)) +
      ((if 1 = r₁ then S 1 else 0) + (if 1 = r₂ then S 1 else 0)) +
      ((if 2 = r₁ then S 2 else 0) + (if 2 = r₂ then S 2 else 0)) +
      ((if 3 = r₁ then S 3 else 0) + (if 3 = r₂ then S 3 else 0)) +
      ((if 4 = r₁ then S 4 else 0) + (if 4 = r₂ then S 4 else 0))
    _ = ((if 0 = r₁ then S 0 else 0) + (if 1 = r₁ then S 1 else 0) +
        (if 2 = r₁ then S 2 else 0) + (if 3 = r₁ then S 3 else 0) +
        (if 4 = r₁ then S 4 else 0)) +
        ((if 0 = r₂ then S 0 else 0) + (if 1 = r₂ then S 1 else 0) +
        (if 2 = r₂ then S 2 else 0) + (if 3 = r₂ then S 3 else 0) +
        (if 4 = r₂ then S 4 else 0)) := by ring
    _ = S r₁ + S r₂ := by rw [hsum_single r₁ hr₁, hsum_single r₂ hr₂]

private lemma sum_range_two_mul_parity (K : ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ Finset.range (2 * K), if Even n then f n else 0) =
      ∑ k ∈ Finset.range K, f (2 * k) ∧
    (∑ n ∈ Finset.range (2 * K), if Odd n then f n else 0) =
      ∑ k ∈ Finset.range K, f (2 * k + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    constructor <;> (
      rw [show 2 * (K + 1) = 2 * K + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ]
      have h1 : Even (2 * K) := ⟨K, by ring⟩
      have h2 : ¬ Even (2 * K + 1) := by rintro ⟨t, ht⟩; omega
      have h3 : ¬ Odd (2 * K) := by rintro ⟨t, ht⟩; omega
      have h4 : Odd (2 * K + 1) := ⟨K, rfl⟩
      simp [ih.1, ih.2, h1, h2, h3, h4])

private lemma filter_heckeIdx_mod5_four_bij (M : ℕ) (S : Finset ℤ)
    (hiff : ∀ j : ℤ, (-5 * j - 1) ∈ heckeIdx M ↔ j ∈ S) (g : ℤ → ℂ) :
    (∑ J ∈ heckeIdx M, if J % 5 = 4 then g J else 0) = ∑ j ∈ S, g (-5 * j - 1) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun J _ => -(J + 1) / 5)
    (fun J hJ => by
      rw [Finset.mem_filter] at hJ
      exact (hiff _).mp ((show -5 * (-(J + 1) / 5) - 1 = J by omega).symm ▸ hJ.1))
    (fun _ h1 _ h2 h => by rw [Finset.mem_filter] at h1 h2; omega)
    (fun j hj => ⟨-5 * j - 1, Finset.mem_filter.mpr ⟨(hiff j).mpr hj, by omega⟩, by omega⟩)
    (fun J hJ => by rw [Finset.mem_filter] at hJ; congr 1; omega)

private lemma sum_heckeIdx_five_erase {r : ℕ} (hr : r ≤ 1) (K : ℕ) (g : ℕ → ℤ → ℂ) :
    (∑ n ∈ Finset.range (2 * K), ∑ J ∈ heckeIdx (5 * n + r), if J % 5 = 4 then g n J else 0) =
      (∑ n ∈ Finset.range (2 * K), ∑ j ∈ heckeIdx n, g n (-5 * j - 1)) -
        ∑ k ∈ Finset.range K, g (2 * k) (-5 * (k : ℤ) - 1) := by
  have hinner : ∀ n : ℕ,
      (∑ J ∈ heckeIdx (5 * n + r), if J % 5 = 4 then g n J else 0) =
        (∑ j ∈ heckeIdx n, g n (-5 * j - 1)) -
          if Even n then g n (-5 * ((n / 2 : ℕ) : ℤ) - 1) else 0 := fun n => by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [filter_heckeIdx_mod5_four_bij (5 * (k + k) + r) ((heckeIdx (k + k)).erase (k : ℤ))
          (fun j => by simp only [heckeIdx, Finset.mem_erase, Finset.mem_Icc]; omega),
        Finset.sum_erase_eq_sub (by simp only [heckeIdx, Finset.mem_Icc]; omega)]
      simp only [show Even (k + k) from ⟨k, rfl⟩, ↓reduceIte, show (k + k) / 2 = k by omega]
    · rw [filter_heckeIdx_mod5_four_bij (5 * (2 * k + 1) + r) (heckeIdx (2 * k + 1))
          (fun j => by simp only [heckeIdx, Finset.mem_Icc]; omega)]
      have hnev : ¬ Even (2 * k + 1) := by rintro ⟨t, ht⟩; omega
      simp only [hnev, ↓reduceIte, sub_zero]
  simp_rw [hinner]
  rw [Finset.sum_sub_distrib, (sum_range_two_mul_parity K _).1]
  congr 1; exact Finset.sum_congr rfl fun k _ => by rw [show 2 * k / 2 = k by omega]

private lemma sum_heckeIdx_five_insert {r : ℕ} (hr3 : 3 ≤ r) (hr4 : r ≤ 4) (K : ℕ)
    (g : ℕ → ℤ → ℂ) :
    (∑ n ∈ Finset.range (2 * K), ∑ J ∈ heckeIdx (5 * n + r), if J % 5 = 4 then g n J else 0) =
      (∑ n ∈ Finset.range (2 * K), ∑ j ∈ heckeIdx n, g n (-5 * j - 1)) +
        ∑ k ∈ Finset.range K, g (2 * k + 1) (-5 * (-(k : ℤ) - 1) - 1) := by
  have hinner : ∀ n : ℕ,
      (∑ J ∈ heckeIdx (5 * n + r), if J % 5 = 4 then g n J else 0) =
        (∑ j ∈ heckeIdx n, g n (-5 * j - 1)) +
          if Odd n then g n (-5 * (-((n / 2 : ℕ) : ℤ) - 1) - 1) else 0 := fun n => by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [filter_heckeIdx_mod5_four_bij (5 * (k + k) + r) (heckeIdx (k + k))
          (fun j => by simp only [heckeIdx, Finset.mem_Icc]; omega)]
      have hnodd : ¬ Odd (k + k) := by rintro ⟨t, ht⟩; omega
      simp only [hnodd, ↓reduceIte, add_zero]
    · rw [filter_heckeIdx_mod5_four_bij (5 * (2 * k + 1) + r)
          (insert (-(k : ℤ) - 1) (heckeIdx (2 * k + 1)))
          (fun j => by simp only [heckeIdx, Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [heckeIdx, Finset.mem_Icc]; omega), add_comm]
      simp only [show Odd (2 * k + 1) from ⟨k, rfl⟩, ↓reduceIte, show (2 * k + 1) / 2 = k by omega]
  simp_rw [hinner]
  rw [Finset.sum_add_distrib, (sum_range_two_mul_parity K _).2]
  congr 1; exact Finset.sum_congr rfl fun k _ => by rw [show (2 * k + 1) / 2 = k by omega]

private lemma sum_Icc_split_range (K : ℕ) (f : ℤ → ℂ) :
    (∑ r ∈ Finset.Icc (-(K : ℤ) + 1) (K : ℤ), f r) =
      (∑ k ∈ Finset.range K, f (-(k : ℤ))) + (∑ k ∈ Finset.range K, f ((k + 1 : ℕ) : ℤ)) ∧
    (∑ r ∈ Finset.Icc (-(K : ℤ)) ((K : ℤ) - 1), f r) =
      (∑ k ∈ Finset.range K, f (k : ℤ)) + (∑ k ∈ Finset.range K, f (-((k + 1 : ℕ) : ℤ))) := by
  have h1 : ∀ g : ℤ → ℂ, ∑ r ∈ Finset.Icc (-(K : ℤ) + 1) (K : ℤ), g r =
      (∑ k ∈ Finset.range K, g (-(k : ℤ))) + ∑ k ∈ Finset.range K, g ((k + 1 : ℕ) : ℤ) := by
    intro g
    rw [show Finset.Icc (-(K : ℤ) + 1) (K : ℤ) =
        Finset.Icc (-(K : ℤ) + 1) 0 ∪ Finset.Icc 1 (K : ℤ) by
          ext r; simp only [Finset.mem_union, Finset.mem_Icc]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 => by
        simp only [Finset.mem_Icc] at h1 h2; omega)]
    congr 1
    · refine Finset.sum_bij (fun r _ => (-r).toNat)
        (fun _ h => by simp only [Finset.mem_Icc, Finset.mem_range] at h ⊢; omega)
        (fun _ h1 _ h2 _ => by simp only [Finset.mem_Icc] at h1 h2; omega)
        (fun k h => ⟨-(k : ℤ), by simp only [Finset.mem_range, Finset.mem_Icc] at h ⊢; omega,
          by omega⟩)
        (fun _ h => by simp only [Finset.mem_Icc] at h; congr 1; omega)
    · refine Finset.sum_bij (fun r _ => (r - 1).toNat)
        (fun _ h => by simp only [Finset.mem_Icc, Finset.mem_range] at h ⊢; omega)
        (fun _ h1 _ h2 _ => by simp only [Finset.mem_Icc] at h1 h2; omega)
        (fun k h => ⟨((k + 1 : ℕ) : ℤ),
          by simp only [Finset.mem_range, Finset.mem_Icc] at h ⊢; omega, by omega⟩)
        (fun _ h => by simp only [Finset.mem_Icc] at h; congr 1; omega)
  refine ⟨h1 f, ?_⟩
  have hneg : (∑ r ∈ Finset.Icc (-(K : ℤ)) ((K : ℤ) - 1), f r) =
      ∑ r ∈ Finset.Icc (-(K : ℤ) + 1) (K : ℤ), f (-r) :=
    Finset.sum_bij (fun r _ => -r)
      (fun _ h => by simp only [Finset.mem_Icc] at h ⊢; omega)
      (fun _ _ _ _ h => by omega)
      (fun r h => ⟨-r, by simp only [Finset.mem_Icc] at h ⊢; omega, by omega⟩)
      (fun r _ => by simp)
  simpa using hneg.trans (h1 fun r => f (-r))

private lemma heckeV_five_step (n : ℕ) (j : ℤ) :
    heckeVInt ((5 * n + 1 : ℕ) : ℤ) (-5 * j - 1) = 5 * (5 * heckeVInt (n : ℤ) j - (n : ℤ)) ∧
    heckeVInt ((5 * n + 3 : ℕ) : ℤ) (-5 * j - 1) = 5 * (5 * heckeVInt (n : ℤ) j + (n : ℤ) + 1) ∧
    heckeVInt ((5 * n : ℕ) : ℤ) (-5 * j - 1) = 5 * (5 * heckeVInt (n : ℤ) j - 2 * (n : ℤ)) - 1 ∧
    heckeVInt ((5 * n + 4 : ℕ) : ℤ) (-5 * j - 1) =
      5 * (5 * heckeVInt (n : ℤ) j + 2 * (n : ℤ) + 2) - 1 := by
  have h0 := two_mul_heckeVInt ((5 * n : ℕ) : ℤ) (-5 * j - 1)
  have h1 := two_mul_heckeVInt ((5 * n + 1 : ℕ) : ℤ) (-5 * j - 1)
  have h3 := two_mul_heckeVInt ((5 * n + 3 : ℕ) : ℤ) (-5 * j - 1)
  have h4 := two_mul_heckeVInt ((5 * n + 4 : ℕ) : ℤ) (-5 * j - 1)
  have h := two_mul_heckeVInt (n : ℤ) j
  push_cast at h0 h1 h3 h4 ⊢
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma heckeV_boundary_vals (k : ℕ) :
    5 * heckeV (2 * k) (k : ℤ) - 2 * k =
      (5 * ((-(k : ℤ)) * (-(k : ℤ) - 1) / 2) + 2 * (-(k : ℤ))).toNat ∧
    5 * heckeV (2 * k) (k : ℤ) - 2 * (2 * k) =
      (5 * ((k : ℤ) * ((k : ℤ) - 1) / 2) + 1 * (k : ℤ)).toNat ∧
    heckeV (5 * (2 * k + 1) + 3) (-5 * (-(k : ℤ) - 1) - 1) =
      5 * (5 * (((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - 1) / 2) +
        2 * ((k + 1 : ℕ) : ℤ)).toNat ∧
    heckeVInt ((5 * (2 * k + 1) + 4 : ℕ) : ℤ) (-5 * (-(k : ℤ) - 1) - 1) =
      5 * (5 * ((-((k + 1 : ℕ) : ℤ)) * (-((k + 1 : ℕ) : ℤ) - 1) / 2) +
        (1 : ℤ) * (-((k + 1 : ℕ) : ℤ))) - 1 := by
  have hj : (k : ℤ) ∈ heckeIdx (2 * k) := by simp only [heckeIdx, Finset.mem_Icc]; omega
  have hV := two_mul_heckeVInt ((2 * k : ℕ) : ℤ) (k : ℤ); rw [← heckeV_cast hj] at hV
  have h2n := two_mul_n_le_five_mul_heckeV hj
  have ht1 := two_mul_tri_int (-(k : ℤ)); have ht2 := two_mul_tri_int (k : ℤ)
  have ht3 := two_mul_tri_int ((k + 1 : ℕ) : ℤ); have ht4 := two_mul_tri_int (-((k + 1 : ℕ) : ℤ))
  have h3 := two_mul_heckeVInt ((5 * (2 * k + 1) + 3 : ℕ) : ℤ) (-5 * (-(k : ℤ) - 1) - 1)
  have h4 := two_mul_heckeVInt ((5 * (2 * k + 1) + 4 : ℕ) : ℤ) (-5 * (-(k : ℤ) - 1) - 1)
  have heq1 : (5 * (heckeV (2 * k) (k : ℤ) : ℤ) - 2 * (k : ℤ)) =
      5 * ((-(k : ℤ)) * (-(k : ℤ) - 1) / 2) + 2 * (-(k : ℤ)) := by push_cast at hV; nlinarith
  have heq2 : (5 * (heckeV (2 * k) (k : ℤ) : ℤ) - 2 * (2 * (k : ℤ))) =
      5 * ((k : ℤ) * ((k : ℤ) - 1) / 2) + 1 * (k : ℤ) := by push_cast at hV; nlinarith
  have heq3 : heckeVInt ((5 * (2 * k + 1) + 3 : ℕ) : ℤ) (-5 * (-(k : ℤ) - 1) - 1) =
      5 * (5 * (((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - 1) / 2) +
        2 * ((k + 1 : ℕ) : ℤ)) := by push_cast at h3 ht3 ⊢; nlinarith
  have hnn3 : 0 ≤ 5 * (((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - 1) / 2) +
      2 * ((k + 1 : ℕ) : ℤ) := by push_cast at ht3 ⊢; nlinarith
  exact ⟨by omega, by omega, by rw [heckeV_def, heq3]; omega, by push_cast at h4 ht4 ⊢; nlinarith⟩

/-! ### Section 5: Proof of Lemma `lem:U503ids` (`eq:U50` and `eq:U54`) -/

/-- First identity of Lemma `lem:U503ids` (Eq. `(eq:U50)`):
$$U_{5,0}\bigl(\widetilde{R}(\zeta_5, X)\bigr)
  = (1 + \zeta_5)\frac{J_5^2 J_{5,2}^2}{J_{5,1}^2}
    - (2 + 2\zeta_5 + \zeta_5^3)\bigl(\widetilde{R}(X, X^5) - J_{5,2}\bigr).$$ -/
theorem eq_U50 :
    PowerSeries.dissect 5 0 (RtwidPS zeta5) =
      C (1 + zeta5) * JbPS 5 ^ 2 * JbaPS 5 2 ^ 2 * invOfUnit (JbaPS 5 1) 1 ^ 2 -
        C (2 + 2 * zeta5 + zeta5 ^ 3) * (RtwidQ15PS - JbaPS 5 2) := by
  ext m
  set K : ℕ := 2 * m + 3; set N : ℕ := 2 * K
  have h5N : 4 * (5 * m) + 1 ≤ 5 * N := by omega
  rw [PowerSeries.coeff_dissect, add_zero, map_sub,
    show C (1 + zeta5) * JbPS 5 ^ 2 * JbaPS 5 2 ^ 2 * invOfUnit (JbaPS 5 1) 1 ^ 2 =
      C (1 + zeta5) * PowerSeries.dissect 5 0 (JbPS 1 ^ 2) by rw [dissect_JbPS_sq_aux.1]; ring,
    coeff_C_mul, PowerSeries.coeff_dissect, add_zero, coeff_C_mul,
    RtwidPS_def, rankid3_ps zeta5_ne_zero, coeff_hecke_tsum_eq _ (5 * m) (5 * N) h5N,
    eq_HRE12, coeff_hecke_tsum_eq _ (5 * m) (5 * N) h5N, Finset.mul_sum]
  have hsplit_S2 :
      (∑ n ∈ Finset.range (5 * N), ∑ j ∈ heckeIdx n,
        if heckeV n j = 5 * m then
          (-1 : ℂ) ^ ((n : ℤ) + j) * (zeta5 ^ ((n : ℤ) + 1) + zeta5 ^ (-(n : ℤ))) else 0) =
      (∑ n ∈ Finset.range (5 * N), (1 + zeta5) * ∑ j ∈ heckeIdx n,
        if heckeV n j = 5 * m then (-1 : ℂ) ^ ((n : ℤ) + j) else 0) -
      (2 + 2 * zeta5 + zeta5 ^ 3) * (∑ n ∈ Finset.range (5 * N), ∑ j ∈ heckeIdx n,
        if heckeV n j = 5 * m ∧ (n % 5 = 1 ∨ n % 5 = 3) ∧ j % 5 = 4 then
          (-1 : ℂ) ^ ((n : ℤ) + j) else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    by_cases hv : heckeV n j = 5 * m
    · rcases (heckeV_mod5_iff hj).1.mp (by omega) with ⟨hn04, _⟩ | ⟨hn13, hj4⟩
      · have hnot13 : ¬ (n % 5 = 1 ∨ n % 5 = 3) := by omega
        rw [zeta5_combo_mod]
        simp only [hv, true_and, hn04, hnot13, false_and, ↓reduceIte, mul_zero, sub_zero]; ring
      · have hnot04 : ¬ (n % 5 = 0 ∨ n % 5 = 4) := by omega
        rw [zeta5_combo_mod]
        simp only [hv, hnot04, hn13, hj4, and_self, ↓reduceIte, zeta5_diff]; ring
    · simp [hv]
  rw [hsplit_S2]; congr 1; congr 1
  rw [sum_range_five_pair (r₁ := 1) (r₂ := 3) (by decide) (by decide) (by decide) N
      (fun n j => heckeV n j = 5 * m) (fun n j => (-1 : ℂ) ^ ((n : ℤ) + j)),
    show N = 2 * K from rfl, sum_heckeIdx_five_erase le_rfl K,
    sum_heckeIdx_five_insert le_rfl (by decide) K]
  have h1_term : ∀ n : ℕ, ∀ j ∈ heckeIdx n,
      (if heckeV (5 * n + 1) (-5 * j - 1) = 5 * m then
          (-1 : ℂ) ^ (((5 * n + 1 : ℕ) : ℤ) + (-5 * j - 1)) else 0) =
        if 5 * heckeV n j - n = m then (-1 : ℂ) ^ ((n : ℤ) + j) else 0 := fun n j hj => by
    have hV := (heckeV_five_step n j).1; rw [← heckeV_cast hj] at hV
    have h2n := two_mul_n_le_five_mul_heckeV hj
    have hiff : heckeV (5 * n + 1) (-5 * j - 1) = 5 * m ↔ 5 * heckeV n j - n = m := by
      rw [heckeV_def, hV]; omega
    have hsign : (-1 : ℂ) ^ (((5 * n + 1 : ℕ) : ℤ) + (-5 * j - 1)) = (-1 : ℂ) ^ ((n : ℤ) + j) :=
      neg_one_zpow_eq_of_even_sub ⟨2 * (n : ℤ) - 3 * j, by push_cast; ring⟩
    by_cases h : 5 * heckeV n j - n = m
    · simp only [h, hiff.mpr h, hsign, ↓reduceIte]
    · simp only [h, mt hiff.mp h, ↓reduceIte]
  have h3_term : ∀ n : ℕ, ∀ j ∈ heckeIdx n,
      (if heckeV (5 * n + 3) (-5 * j - 1) = 5 * m then
          (-1 : ℂ) ^ (((5 * n + 3 : ℕ) : ℤ) + (-5 * j - 1)) else 0) =
        if 5 * heckeV n j + n + 1 = m then (-1 : ℂ) ^ ((n : ℤ) + j) else 0 := fun n j hj => by
    have hV := (heckeV_five_step n j).2.1; rw [← heckeV_cast hj] at hV
    have hiff : heckeV (5 * n + 3) (-5 * j - 1) = 5 * m ↔ 5 * heckeV n j + n + 1 = m := by
      rw [heckeV_def, hV]; omega
    have hsign : (-1 : ℂ) ^ (((5 * n + 3 : ℕ) : ℤ) + (-5 * j - 1)) = (-1 : ℂ) ^ ((n : ℤ) + j) :=
      neg_one_zpow_eq_of_even_sub ⟨2 * (n : ℤ) - 3 * j + 1, by push_cast; ring⟩
    by_cases h : 5 * heckeV n j + n + 1 = m
    · simp only [h, hiff.mpr h, hsign, ↓reduceIte]
    · simp only [h, mt hiff.mp h, ↓reduceIte]
  rw [Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun j hj => h1_term n j hj,
    Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun j hj => h3_term n j hj,
    map_sub, eq_Rtwidq15id,
    show coeff m (∑' n : ℕ, ∑ j ∈ heckeIdx n, C ((-1 : ℂ) ^ ((n : ℤ) + j)) *
        (X ^ (5 * heckeV n j + n + 1) + X ^ (5 * heckeV n j - n))) =
      (∑ n ∈ Finset.range (2 * K), ∑ j ∈ heckeIdx n,
        if 5 * heckeV n j - n = m then (-1 : ℂ) ^ ((n : ℤ) + j) else 0) +
      (∑ n ∈ Finset.range (2 * K), ∑ j ∈ heckeIdx n,
        if 5 * heckeV n j + n + 1 = m then (-1 : ℂ) ^ ((n : ℤ) + j) else 0) by
      simpa only [one_mul] using coeff_RtwidQa5_eq (a := 1) (by decide) m (2 * K) (by omega),
    coeff_JbaPS_five_Icc (a := 2) (by decide) le_rfl m (L := -(K : ℤ) + 1) (U := (K : ℤ))
      (by omega) (by omega), (sum_Icc_split_range K _).1]
  have hb1 : (∑ k ∈ Finset.range K,
      if heckeV (5 * (2 * k) + 1) (-5 * (k : ℤ) - 1) = 5 * m then
        (-1 : ℂ) ^ (((5 * (2 * k) + 1 : ℕ) : ℤ) + (-5 * (k : ℤ) - 1)) else 0) =
      ∑ k ∈ Finset.range K,
        if (5 * (-(k : ℤ) * (-(k : ℤ) - 1) / 2) + ((2 : ℕ) : ℤ) * -(k : ℤ)).toNat = m then
          (-1 : ℂ) ^ (-(k : ℤ)) else 0 := Finset.sum_congr rfl fun k _ => by
    rw [h1_term (2 * k) (k : ℤ) (by simp only [heckeIdx, Finset.mem_Icc]; omega),
      (heckeV_boundary_vals k).1, Nat.cast_ofNat,
      neg_one_zpow_eq_of_even_sub (a := ((2 * k : ℕ) : ℤ) + (k : ℤ)) (b := -(k : ℤ))
        ⟨2 * (k : ℤ), by push_cast; ring⟩]
  have hb3 : (∑ k ∈ Finset.range K,
      if heckeV (5 * (2 * k + 1) + 3) (-5 * (-(k : ℤ) - 1) - 1) = 5 * m then
        (-1 : ℂ) ^ (((5 * (2 * k + 1) + 3 : ℕ) : ℤ) + (-5 * (-(k : ℤ) - 1) - 1)) else 0) =
      -(∑ k ∈ Finset.range K,
        if (5 * (((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - 1) / 2) +
            ((2 : ℕ) : ℤ) * ((k + 1 : ℕ) : ℤ)).toNat = m then
          (-1 : ℂ) ^ ((k + 1 : ℕ) : ℤ) else 0) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
    have hsign : (-1 : ℂ) ^ (((5 * (2 * k + 1) + 3 : ℕ) : ℤ) + (-5 * (-(k : ℤ) - 1) - 1)) =
        -((-1 : ℂ) ^ ((k + 1 : ℕ) : ℤ)) := by
      rw [neg_one_zpow_eq_of_even_sub
          (a := ((5 * (2 * k + 1) + 3 : ℕ) : ℤ) + (-5 * (-(k : ℤ) - 1) - 1)) (b := (k : ℤ))
          ⟨7 * (k : ℤ) + 6, by push_cast; ring⟩,
        show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring,
        zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]; ring
    rw [(heckeV_boundary_vals k).2.2.1, hsign, Nat.cast_ofNat]
    set E := (5 * (((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - 1) / 2) +
      2 * ((k + 1 : ℕ) : ℤ)).toNat
    by_cases hE : E = m
    · simp only [hE, ↓reduceIte]
    · simp only [hE, show 5 * E ≠ 5 * m by omega, ↓reduceIte, neg_zero]
  rw [hb1, hb3]; ring

/-- Cleared-denominator form of the second identity of Lemma `lem:U503ids` (Eq. `(eq:U54)`):
$$X \cdot U_{5,4}\bigl(\widetilde{R}(\zeta_5, X)\bigr)
  = X \cdot (\zeta_5^2 + \zeta_5^4)\frac{J_5^2 J_{5,1}^2}{J_{5,2}^2}
    - (2 + 2\zeta_5 + \zeta_5^3)\bigl(\widetilde{R}(X^2, X^5) - J_{5,1}\bigr).$$ -/
theorem eq_U54_mul_X :
    X * PowerSeries.dissect 5 4 (RtwidPS zeta5) =
      X * (C (zeta5 ^ 2 + zeta5 ^ 4) * JbPS 5 ^ 2 * JbaPS 5 1 ^ 2 *
        invOfUnit (JbaPS 5 2) 1 ^ 2) -
        C (2 + 2 * zeta5 + zeta5 ^ 3) * (RtwidQ25PS - JbaPS 5 1) := by
  ext M
  cases M with
  | zero => rw [coeff_zero_eq_constantCoeff, eq_Rtwidq25]; simp [constantCoeff_ramanujanPsi5PS]
  | succ m =>
    set K : ℕ := 2 * m + 4; set N : ℕ := 2 * K
    have h5N : 4 * (5 * m + 4) + 1 ≤ 5 * N := by omega
    rw [coeff_succ_X_mul, PowerSeries.coeff_dissect, map_sub, coeff_succ_X_mul,
      show C (zeta5 ^ 2 + zeta5 ^ 4) * JbPS 5 ^ 2 * JbaPS 5 1 ^ 2 * invOfUnit (JbaPS 5 2) 1 ^ 2 =
        C (zeta5 ^ 2 + zeta5 ^ 4) * PowerSeries.dissect 5 4 (JbPS 1 ^ 2) by
          rw [dissect_JbPS_sq_aux.2]; ring,
      coeff_C_mul, PowerSeries.coeff_dissect, coeff_C_mul,
      RtwidPS_def, rankid3_ps zeta5_ne_zero, coeff_hecke_tsum_eq _ (5 * m + 4) (5 * N) h5N,
      eq_HRE12, coeff_hecke_tsum_eq _ (5 * m + 4) (5 * N) h5N, Finset.mul_sum]
    have hsplit_S2 :
        (∑ n ∈ Finset.range (5 * N), ∑ j ∈ heckeIdx n,
          if heckeV n j = 5 * m + 4 then
            (-1 : ℂ) ^ ((n : ℤ) + j) * (zeta5 ^ ((n : ℤ) + 1) + zeta5 ^ (-(n : ℤ))) else 0) =
        (∑ n ∈ Finset.range (5 * N), (zeta5 ^ 2 + zeta5 ^ 4) * ∑ j ∈ heckeIdx n,
          if heckeV n j = 5 * m + 4 then (-1 : ℂ) ^ ((n : ℤ) + j) else 0) +
        (2 + 2 * zeta5 + zeta5 ^ 3) * (∑ n ∈ Finset.range (5 * N), ∑ j ∈ heckeIdx n,
          if heckeV n j = 5 * m + 4 ∧ (n % 5 = 0 ∨ n % 5 = 4) ∧ j % 5 = 4 then
            (-1 : ℂ) ^ ((n : ℤ) + j) else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      by_cases hv : heckeV n j = 5 * m + 4
      · rcases (heckeV_mod5_iff hj).2.mp (by omega) with ⟨hn13, _⟩ | ⟨hn04, hj4⟩
        · have hnot04 : ¬ (n % 5 = 0 ∨ n % 5 = 4) := by omega
          rw [zeta5_combo_mod]
          simp only [hv, true_and, hnot04, hn13, false_and, ↓reduceIte, mul_zero, add_zero]; ring
        · rw [zeta5_combo_mod]; simp only [hv, hn04, hj4, and_self, ↓reduceIte, zeta5_diff]; ring
      · simp [hv]
    rw [hsplit_S2, sub_eq_add_neg, ← mul_neg]; congr 1; congr 1
    rw [sum_range_five_pair (r₁ := 0) (r₂ := 4) (by decide) (by decide) (by decide) N
        (fun n j => heckeV n j = 5 * m + 4) (fun n j => (-1 : ℂ) ^ ((n : ℤ) + j)),
      show N = 2 * K from rfl, sum_heckeIdx_five_erase (by decide : 0 ≤ 1) K,
      sum_heckeIdx_five_insert (by decide : 3 ≤ 4) le_rfl K]
    have h0_term : ∀ n : ℕ, ∀ j ∈ heckeIdx n,
        (if heckeV (5 * n + 0) (-5 * j - 1) = 5 * m + 4 then
            (-1 : ℂ) ^ (((5 * n + 0 : ℕ) : ℤ) + (-5 * j - 1)) else 0) =
          -(if 5 * heckeV n j - 2 * n = m + 1 then (-1 : ℂ) ^ ((n : ℤ) + j) else 0) :=
      fun n j hj => by
        have hV := (heckeV_five_step n j).2.2.1; rw [← heckeV_cast hj] at hV
        have h2n := two_mul_n_le_five_mul_heckeV hj
        have hiff : heckeV (5 * n + 0) (-5 * j - 1) = 5 * m + 4 ↔ 5 * heckeV n j - 2 * n = m + 1 :=
          by rw [Nat.add_zero, heckeV_def, hV]; omega
        have hsign : (-1 : ℂ) ^ (((5 * n + 0 : ℕ) : ℤ) + (-5 * j - 1)) =
            -((-1 : ℂ) ^ ((n : ℤ) + j)) := by
          rw [neg_one_zpow_eq_of_even_sub
              (a := ((5 * n + 0 : ℕ) : ℤ) + (-5 * j - 1)) (b := (n : ℤ) + j + 1)
              ⟨2 * (n : ℤ) - 3 * j - 1, by push_cast; ring⟩,
            zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]; ring
        by_cases h : 5 * heckeV n j - 2 * n = m + 1
        · simp only [h, hiff.mpr h, hsign, ↓reduceIte]
        · simp only [h, mt hiff.mp h, ↓reduceIte, neg_zero]
    have h4_term : ∀ n : ℕ, ∀ j ∈ heckeIdx n,
        (if heckeV (5 * n + 4) (-5 * j - 1) = 5 * m + 4 then
            (-1 : ℂ) ^ (((5 * n + 4 : ℕ) : ℤ) + (-5 * j - 1)) else 0) =
          -(if 5 * heckeV n j + 2 * n + 2 = m + 1 then (-1 : ℂ) ^ ((n : ℤ) + j) else 0) :=
      fun n j hj => by
        have hV := (heckeV_five_step n j).2.2.2; rw [← heckeV_cast hj] at hV
        have hiff : heckeV (5 * n + 4) (-5 * j - 1) = 5 * m + 4 ↔
            5 * heckeV n j + 2 * n + 2 = m + 1 := by rw [heckeV_def, hV]; omega
        have hsign : (-1 : ℂ) ^ (((5 * n + 4 : ℕ) : ℤ) + (-5 * j - 1)) =
            -((-1 : ℂ) ^ ((n : ℤ) + j)) := by
          rw [neg_one_zpow_eq_of_even_sub
              (a := ((5 * n + 4 : ℕ) : ℤ) + (-5 * j - 1)) (b := (n : ℤ) + j + 1)
              ⟨2 * (n : ℤ) - 3 * j + 1, by push_cast; ring⟩,
            zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]; ring
        by_cases h : 5 * heckeV n j + 2 * n + 2 = m + 1
        · simp only [h, hiff.mpr h, hsign, ↓reduceIte]
        · simp only [h, mt hiff.mp h, ↓reduceIte, neg_zero]
    rw [Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun j hj => h0_term n j hj,
      Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun j hj => h4_term n j hj,
      map_sub, eq_Rtwidq25id, coeff_RtwidQa5_eq (a := 2) le_rfl (m + 1) (2 * K) (by omega),
      coeff_JbaPS_five_Icc (a := 1) le_rfl (by decide) (m + 1) (L := -(K : ℤ)) (U := (K : ℤ) - 1)
        (by omega) (by omega), (sum_Icc_split_range K _).2]
    simp_rw [Finset.sum_neg_distrib]
    have hb0 : (∑ k ∈ Finset.range K,
        if heckeV (5 * (2 * k) + 0) (-5 * (k : ℤ) - 1) = 5 * m + 4 then
          (-1 : ℂ) ^ (((5 * (2 * k) + 0 : ℕ) : ℤ) + (-5 * (k : ℤ) - 1)) else 0) =
        -(∑ k ∈ Finset.range K,
          if (5 * ((k : ℤ) * ((k : ℤ) - 1) / 2) + ((1 : ℕ) : ℤ) * (k : ℤ)).toNat = m + 1 then
            (-1 : ℂ) ^ (k : ℤ) else 0) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [h0_term (2 * k) (k : ℤ) (by simp only [heckeIdx, Finset.mem_Icc]; omega),
        (heckeV_boundary_vals k).2.1, Nat.cast_one,
        neg_one_zpow_eq_of_even_sub (a := ((2 * k : ℕ) : ℤ) + (k : ℤ)) (b := (k : ℤ))
          ⟨(k : ℤ), by push_cast; ring⟩]
    have hb4 : (∑ k ∈ Finset.range K,
        if heckeV (5 * (2 * k + 1) + 4) (-5 * (-(k : ℤ) - 1) - 1) = 5 * m + 4 then
          (-1 : ℂ) ^ (((5 * (2 * k + 1) + 4 : ℕ) : ℤ) + (-5 * (-(k : ℤ) - 1) - 1)) else 0) =
        ∑ k ∈ Finset.range K,
          if (5 * (-((k + 1 : ℕ) : ℤ) * (-((k + 1 : ℕ) : ℤ) - 1) / 2) +
              ((1 : ℕ) : ℤ) * (-((k + 1 : ℕ) : ℤ))).toNat = m + 1 then
            (-1 : ℂ) ^ (-((k + 1 : ℕ) : ℤ)) else 0 := Finset.sum_congr rfl fun k _ => by
      have ht4 := two_mul_tri_int (-((k + 1 : ℕ) : ℤ))
      have hnn : 0 ≤ 5 * (-((k + 1 : ℕ) : ℤ) * (-((k + 1 : ℕ) : ℤ) - 1) / 2) +
          (1 : ℤ) * (-((k + 1 : ℕ) : ℤ)) := by push_cast at ht4 ⊢; nlinarith
      have hiff : heckeV (5 * (2 * k + 1) + 4) (-5 * (-(k : ℤ) - 1) - 1) = 5 * m + 4 ↔
          (5 * (-((k + 1 : ℕ) : ℤ) * (-((k + 1 : ℕ) : ℤ) - 1) / 2) +
            ((1 : ℕ) : ℤ) * (-((k + 1 : ℕ) : ℤ))).toNat = m + 1 := by
        rw [heckeV_def, (heckeV_boundary_vals k).2.2.2, Nat.cast_one]; omega
      have hsign : (-1 : ℂ) ^ (((5 * (2 * k + 1) + 4 : ℕ) : ℤ) + (-5 * (-(k : ℤ) - 1) - 1)) =
          (-1 : ℂ) ^ (-((k + 1 : ℕ) : ℤ)) :=
        neg_one_zpow_eq_of_even_sub ⟨8 * (k : ℤ) + 7, by push_cast; ring⟩
      by_cases h : (5 * (-((k + 1 : ℕ) : ℤ) * (-((k + 1 : ℕ) : ℤ) - 1) / 2) +
          ((1 : ℕ) : ℤ) * (-((k + 1 : ℕ) : ℤ))).toNat = m + 1
      · simp only [h, hiff.mpr h, hsign, ↓reduceIte]
      · simp only [h, mt hiff.mp h, ↓reduceIte]
    rw [hb0, hb4]; ring

/-- Second identity of Lemma `lem:U503ids` (Eq. `(eq:U54)`), expressed in
$\mathbb{C}\llbracket X \rrbracket$ via `ramanujanPsi5DivXPS` ($\psi(X)/X$):
$$U_{5,4}\bigl(\widetilde{R}(\zeta_5, X)\bigr)
  = (\zeta_5^2 + \zeta_5^4)\frac{J_5^2 J_{5,1}^2}{J_{5,2}^2}
    - (2 + 2\zeta_5 + \zeta_5^3) J_{5,1} \frac{\psi(X)}{X}.$$ -/
theorem eq_U54 :
    PowerSeries.dissect 5 4 (RtwidPS zeta5) =
      C (zeta5 ^ 2 + zeta5 ^ 4) * JbPS 5 ^ 2 * JbaPS 5 1 ^ 2 *
        invOfUnit (JbaPS 5 2) 1 ^ 2 -
        C (2 + 2 * zeta5 + zeta5 ^ 3) * (JbaPS 5 1 * ramanujanPsi5DivXPS) := by
  have hX := eq_U54_mul_X
  have hsub : RtwidQ25PS - JbaPS 5 1 = X * (JbaPS 5 1 * ramanujanPsi5DivXPS) := by
    rw [eq_Rtwidq25, mul_add, mul_one, add_sub_cancel_left, ← X_mul_ramanujanPsi5DivXPS]; ring
  rw [hsub] at hX
  ext m
  have hm := congrArg (coeff (m + 1)) hX
  rw [coeff_succ_X_mul, map_sub, coeff_succ_X_mul,
    show C (2 + 2 * zeta5 + zeta5 ^ 3) * (X * (JbaPS 5 1 * ramanujanPsi5DivXPS)) =
      X * (C (2 + 2 * zeta5 + zeta5 ^ 3) * (JbaPS 5 1 * ramanujanPsi5DivXPS)) by ring,
    coeff_succ_X_mul, ← map_sub] at hm
  exact hm

end

end Papers.arxiv_2012_06676
