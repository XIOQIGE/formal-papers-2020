module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Wright, "The H and J functionals in
   the theory of complete exponential sums", arXiv:2012.08211v1, https://arxiv.org/abs/2012.08211v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_08211.SublevelStructure
public import PaperLib.NumberTheory.LocalField.TateIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.Set.Card

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.RatFuncSum
import Mathlib.Basic.Real.Basic
import TauCeti.NumberTheory.LocalField.Padic

/-!
# Measure Estimates for p-adic Polynomial Sublevel Sets and Prime-Modulus Weil Bounds

Derives ball coverings and unconditional $p$-adic Haar measure bounds for polynomial sublevel
sets from `SublevelStructure`, proves integer-scale and real-threshold versions, and packages
the unconditional prime-modulus polynomial Weil bound from `RatFuncSum` under standard Lean
axioms.

## Main declarations

* `derivZeroSet`, `finite_derivZeroSet`, `ncard_derivZeroSet_le`: zero locus of iterated
  derivatives $Q^{(j)}$ ($0 \le j \le \deg Q$) in $\mathbb{Z}_p$ and bound $\le d(d+1)/2$.
* `sublevel_subset_biUnion_balls_of_lt_prime`, `sublevel_subset_biUnion_balls_general`: ball
  coverings centered at `derivZeroSet Q`.
* `sublevelConst`, `measure_sublevel_le`, `measure_sublevel_scale_invariant`,
  `measure_sublevel_real_thresholds`: unconditional $p$-adic Haar measure bounds for all $p$.
* `norm_sum_stdAddChar_poly_le`, `norm_sum_exp_intPoly_mod_prime_le`: prime-modulus Weil bounds.

## Source correspondence

* `arXiv:2012.08211v1`, Section 8: Corollary 8.2 (eqs. (22), (23)),
  Remark (eq. (24)), and the Weil step in Theorem 1.2.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_08211

open MeasureTheory Polynomial Set
open scoped NNReal ENNReal

section SublevelBalls

variable {p : ℕ} [Fact p.Prime]

/-- Points in $\mathbb{Z}_p$ where some $Q^{(j)}$ ($0 \le j \le \deg Q$) vanishes. -/
def derivZeroSet (Q : ℚ_[p][X]) : Set ℚ_[p] :=
  {z : ℚ_[p] | ‖z‖ ≤ 1 ∧ ∃ j ≤ Q.natDegree, (Polynomial.derivative^[j] Q).eval z = 0}

/-- Defining formula for `derivZeroSet`. -/
theorem derivZeroSet_def (Q : ℚ_[p][X]) :
    derivZeroSet Q =
      {z : ℚ_[p] | ‖z‖ ≤ 1 ∧ ∃ j ≤ Q.natDegree, (derivative^[j] Q).eval z = 0} := by rfl

/-- Membership characterization of `derivZeroSet`. -/
@[simp, grind =]
theorem mem_derivZeroSet_iff {Q : ℚ_[p][X]} {z : ℚ_[p]} :
    z ∈ derivZeroSet Q ↔
      ‖z‖ ≤ 1 ∧ ∃ j ≤ Q.natDegree, (derivative^[j] Q).eval z = 0 := by rfl

private lemma iter_deriv_ne_zero_and_deg {Q : ℚ_[p][X]} (hQ : Q ≠ 0) :
    ∀ j ≤ Q.natDegree,
      derivative^[j] Q ≠ 0 ∧ (derivative^[j] Q).natDegree = Q.natDegree - j := by
  intro j; induction j with
  | zero => exact fun _ ↦ ⟨hQ, by simp⟩
  | succ j ih =>
    intro hj
    obtain ⟨hPne, hPdeg⟩ := ih (Nat.le_of_succ_le hj)
    rw [Function.iterate_succ_apply']
    set P : ℚ_[p][X] := derivative^[j] Q
    have hPpos : 0 < P.natDegree := by omega
    have hcoeff : (derivative P).coeff (P.natDegree - 1) ≠ 0 := by
      rw [coeff_derivative, Nat.sub_add_cancel hPpos, coeff_natDegree, ← Nat.cast_add_one,
        Nat.sub_add_cancel hPpos]
      exact mul_ne_zero (leadingCoeff_ne_zero.mpr hPne) (Nat.cast_ne_zero.mpr hPpos.ne')
    have hdeg' := le_antisymm (natDegree_derivative_le P) (le_natDegree_of_ne_zero hcoeff)
    exact ⟨fun h0 ↦ hcoeff (by simp [h0]), by omega⟩

private lemma derivZeroSet_sub_biUnion [DecidableEq ℚ_[p]] {Q : ℚ_[p][X]} (hQ : Q ≠ 0) :
    derivZeroSet Q ⊆
      (((Finset.range (Q.natDegree + 1)).biUnion
        (fun j ↦ (derivative^[j] Q).roots.toFinset) : Finset ℚ_[p]) : Set ℚ_[p]) := by
  intro z hz
  obtain ⟨-, j, hj, hroot⟩ := mem_derivZeroSet_iff.mp hz
  have hne := (iter_deriv_ne_zero_and_deg hQ j hj).1
  exact Finset.mem_coe.mpr <| Finset.mem_biUnion.mpr
    ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj),
      Multiset.mem_toFinset.mpr ((mem_roots hne).mpr hroot)⟩

private lemma sum_range_succ_sub (d : ℕ) :
    ∑ j ∈ Finset.range (d + 1), (d - j) = d * (d + 1) / 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, ih]
    rw [show (d + 1) * (d + 2) = d * (d + 1) + 2 * (d + 1) by ring,
      Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

/-- For every nonzero polynomial $Q \in \mathbb{Q}_p[X]$, `derivZeroSet Q` is finite. -/
theorem finite_derivZeroSet {Q : ℚ_[p][X]} (hQ : Q ≠ 0) : (derivZeroSet Q).Finite := by
  classical
  exact (Finset.finite_toSet _).subset (derivZeroSet_sub_biUnion hQ)

/-- For nonzero $Q \in \mathbb{Q}_p[X]$, `derivZeroSet Q` has cardinality at most
$(\deg Q)(\deg Q + 1) / 2$. -/
theorem ncard_derivZeroSet_le {Q : ℚ_[p][X]} (hQ : Q ≠ 0) :
    (derivZeroSet Q).ncard ≤ Q.natDegree * (Q.natDegree + 1) / 2 := by
  classical
  let S : Finset ℚ_[p] := (Finset.range (Q.natDegree + 1)).biUnion
    (fun j ↦ (derivative^[j] Q).roots.toFinset)
  calc
    (derivZeroSet Q).ncard ≤ (S : Set ℚ_[p]).ncard :=
      ncard_le_ncard (derivZeroSet_sub_biUnion hQ) S.finite_toSet
    _ = S.card := ncard_coe_finset S
    _ ≤ ∑ j ∈ Finset.range (Q.natDegree + 1), (derivative^[j] Q).roots.toFinset.card :=
      Finset.card_biUnion_le
    _ ≤ ∑ j ∈ Finset.range (Q.natDegree + 1), (Q.natDegree - j) :=
      Finset.sum_le_sum fun j hj ↦
        ((Multiset.toFinset_card_le _).trans (card_roots' _)).trans_eq
          (iter_deriv_ne_zero_and_deg hQ j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).2
    _ = Q.natDegree * (Q.natDegree + 1) / 2 := sum_range_succ_sub Q.natDegree

/-- General-prime ball covering of the $p$-adic polynomial sublevel set by closed balls of scaled
radius $|(\deg Q)!|_p^{-2^{\deg Q}} p^{-L/k}$ centered at `derivZeroSet Q`. -/
theorem sublevel_subset_biUnion_balls_general (Q : ℚ_[p][X]) {k L : ℕ}
    (hk : 1 ≤ k) (hL : 1 ≤ L)
    (hradius :
      ‖(Q.natDegree.factorial : ℚ_[p])‖⁻¹ ^ (2 ^ Q.natDegree) *
        (p : ℝ) ^ (-(L : ℝ) / (k : ℝ)) < 1) :
    {z : ℚ_[p] | ‖z‖ ≤ 1 ∧ ‖Q.eval z‖ ≤ (p : ℝ) ^ (-(L : ℤ)) ∧
      1 ≤ ‖(Q.hasseDeriv k).eval z‖} ⊆
    ⋃ w ∈ derivZeroSet Q,
      {z : ℚ_[p] | ‖z - w‖ ≤
        ‖(Q.natDegree.factorial : ℚ_[p])‖⁻¹ ^ (2 ^ Q.natDegree) *
          (p : ℝ) ^ (-(L : ℝ) / (k : ℝ))} := by
  intro z ⟨hz1, hQ0, hQk⟩
  let z₀ : ℤ_[p] := Padic.lift z hz1
  have hz₀ : (z₀ : ℚ_[p]) = z := PadicInt.coe_lift hz1
  obtain ⟨z', j, hjd, -, hroot, hdist⟩ :=
    exists_deriv_root_of_sublevel_general Q z₀ hk hL (hz₀.symm ▸ hQk) (hz₀.symm ▸ hQ0) hradius
  exact mem_iUnion₂.mpr ⟨(z' : ℚ_[p]),
    mem_derivZeroSet_iff.mpr ⟨PadicInt.norm_le_one z', j, hjd.le, hroot⟩,
    by simpa [hz₀] using hdist⟩

/-- Large-prime ($\deg Q < p$) ball covering of the $p$-adic polynomial sublevel set by closed
balls of radius $p^{-L/k}$ centered at `derivZeroSet Q`. -/
theorem sublevel_subset_biUnion_balls_of_lt_prime (Q : ℚ_[p][X]) {k L : ℕ}
    (hk : 1 ≤ k) (hL : 1 ≤ L) (hd : Q.natDegree < p) :
    {z : ℚ_[p] | ‖z‖ ≤ 1 ∧ ‖Q.eval z‖ ≤ (p : ℝ) ^ (-(L : ℤ)) ∧
      1 ≤ ‖(Q.hasseDeriv k).eval z‖} ⊆
    ⋃ w ∈ derivZeroSet Q, {z : ℚ_[p] | ‖z - w‖ ≤ (p : ℝ) ^ (-(L : ℝ) / (k : ℝ))} := by
  have hB1 := inv_norm_factorial_padic_eq_one_of_lt_prime (p := p) hd
  have hp_gt : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hρ_lt : (p : ℝ) ^ (-(L : ℝ) / (k : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp_gt
    (div_neg_of_neg_of_pos (neg_neg_of_pos (by exact_mod_cast hL)) (by exact_mod_cast hk))
  simpa [hB1] using sublevel_subset_biUnion_balls_general Q hk hL (by simpa [hB1] using hρ_lt)

/-- Degree-dependent constant $C_d = (d(d+1)/2 + 1)(d!)^{2^d}$ for unconditional $p$-adic
sublevel measure estimates across all primes $p$. -/
def sublevelConst (d : ℕ) : ℝ :=
  ((d * (d + 1) / 2 + 1 : ℕ) : ℝ) * ((d.factorial : ℝ) ^ (2 ^ d))

/-- Defining formula for `sublevelConst`. -/
theorem sublevelConst_def (d : ℕ) :
    sublevelConst d = ((d * (d + 1) / 2 + 1 : ℕ) : ℝ) * ((d.factorial : ℝ) ^ (2 ^ d)) := by rfl

/-- `sublevelConst d` is at least $1$ for every $d \in \mathbb{N}$. -/
theorem one_le_sublevelConst (d : ℕ) : 1 ≤ sublevelConst d := by
  rw [sublevelConst_def]
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.succ_pos _)
    (one_le_pow₀ (by exact_mod_cast Nat.factorial_pos d))

/-- `sublevelConst d` is strictly positive for every $d \in \mathbb{N}$. -/
theorem sublevelConst_pos (d : ℕ) : 0 < sublevelConst d :=
  zero_lt_one.trans_le (one_le_sublevelConst d)

end SublevelBalls

section SublevelMeasure

variable {p : ℕ} [Fact p.Prime]

private lemma exists_zpow_le_and_lt {r : ℝ} (hr : 0 < r) :
    ∃ m : ℤ, (p : ℝ) ^ m ≤ r ∧ r < (p : ℝ) ^ (m + 1) := by
  have hp_gt : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp_pos : (0 : ℝ) < p := zero_lt_one.trans hp_gt
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt
  let x : ℝ := Real.log r / Real.log (p : ℝ)
  refine ⟨Int.floor x, ?_, ?_⟩
  · have h := Real.exp_le_exp.mpr ((le_div_iff₀ hlogp).mp (Int.floor_le x))
    rwa [Real.exp_log hr, mul_comm, ← Real.rpow_def_of_pos hp_pos, Real.rpow_intCast] at h
  · have h := Real.exp_lt_exp.mpr ((div_lt_iff₀ hlogp).mp (Int.lt_floor_add_one x))
    rwa [Real.exp_log hr, mul_comm, ← Real.rpow_def_of_pos hp_pos, ← Int.cast_one, ← Int.cast_add,
      Real.rpow_intCast] at h

private lemma exists_zpow_lt_and_le {r : ℝ} (hr : 0 < r) :
    ∃ n : ℤ, (p : ℝ) ^ (n - 1) < r ∧ r ≤ (p : ℝ) ^ n := by
  obtain ⟨k, hk1, hk2⟩ := exists_zpow_le_and_lt (p := p) (inv_pos.mpr hr)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  refine ⟨-k, ?_, ?_⟩
  · have h := inv_strictAnti₀ (inv_pos.mpr hr) hk2
    rw [inv_inv, ← zpow_neg] at h; simpa [neg_add_rev, sub_eq_add_neg, add_comm] using h
  · have h := inv_anti₀ (zpow_pos hp_pos k) hk1; rwa [inv_inv, ← zpow_neg] at h

private lemma padic_norm_le_iff_le_zpow {r : ℝ} {m : ℤ}
    (hm1 : (p : ℝ) ^ m ≤ r) (hm2 : r < (p : ℝ) ^ (m + 1)) (x : ℚ_[p]) :
    ‖x‖ ≤ r ↔ ‖x‖ ≤ (p : ℝ) ^ m := by
  have hp_gt : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx.trans hm1⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [norm_zero]; exact (zpow_pos (zero_lt_one.trans hp_gt) m).le
  · rw [Padic.norm_eq_zpow_neg_valuation hx0] at hx ⊢
    have := (zpow_lt_zpow_iff_right₀ hp_gt).mp (hx.trans_lt hm2)
    exact zpow_le_zpow_right₀ hp_gt.le (by omega)

private lemma padic_le_norm_iff_zpow_le {r : ℝ} {n : ℤ}
    (hn1 : (p : ℝ) ^ (n - 1) < r) (hn2 : r ≤ (p : ℝ) ^ n) (x : ℚ_[p]) :
    r ≤ ‖x‖ ↔ (p : ℝ) ^ n ≤ ‖x‖ := by
  have hp_gt : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  refine ⟨fun hx ↦ ?_, fun hx ↦ hn2.trans hx⟩
  have hx0 : x ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hx; linarith [zpow_pos (zero_lt_one.trans hp_gt) (n - 1)]
  rw [Padic.norm_eq_zpow_neg_valuation hx0] at hx ⊢
  have := (zpow_lt_zpow_iff_right₀ hp_gt).mp (hn1.trans_le hx)
  exact zpow_le_zpow_right₀ hp_gt.le (by omega)

private lemma mem_valuationBall_padic_iff (n : ℤ) (x : ℚ_[p]) :
    x ∈ TauCeti.valuationBall ℚ_[p] n ↔ ‖x‖ ≤ (p : ℝ) ^ (-n) := by
  rw [TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le, Padic.natCard_residueField,
    ← NNRat.cast_le (K := ℝ≥0), Padic.normalizedAbsoluteValue_eq_nnnorm p x,
    ← NNReal.coe_le_coe]; simp

private lemma localAddHaar_closedBall_le [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    (w : ℚ_[p]) {r : ℝ} (hr : 0 < r) :
    TauCeti.localAddHaar ℚ_[p] {z : ℚ_[p] | ‖z - w‖ ≤ r} ≤ ENNReal.ofReal r := by
  obtain ⟨m, hm1, hm2⟩ := exists_zpow_le_and_lt (p := p) hr
  have hset : {z : ℚ_[p] | ‖z - w‖ ≤ r} =
      (fun z : ℚ_[p] ↦ z + (-w)) ⁻¹' TauCeti.valuationBall ℚ_[p] (-m) := by
    ext z; simp only [mem_ofPred_eq, mem_preimage, mem_valuationBall_padic_iff, neg_neg,
      ← sub_eq_add_neg]; exact padic_norm_le_iff_le_zpow hm1 hm2 (z - w)
  rw [hset, measure_preimage_add_right, TauCeti.localAddHaar_valuationBall,
    Padic.natCard_residueField, neg_neg]
  have hpow : (p : ℝ≥0∞) ^ m = ENNReal.ofReal ((p : ℝ) ^ m) := by
    rw [show (p : ℝ) ^ m = (((p : ℝ≥0) ^ m : ℝ≥0) : ℝ) by simp, ENNReal.ofReal_coe_nnreal,
      ENNReal.coe_zpow (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero), ENNReal.coe_natCast]
  exact hpow ▸ ENNReal.ofReal_le_ofReal hm1

private lemma localAddHaar_real_closedBall_le [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    (w : ℚ_[p]) {r : ℝ} (hr : 0 < r) :
    (TauCeti.localAddHaar ℚ_[p]).real {z : ℚ_[p] | ‖z - w‖ ≤ r} ≤ r :=
  ENNReal.toReal_le_of_le_ofReal hr.le (localAddHaar_closedBall_le w hr)

private lemma localAddHaar_real_le_one_of_sub_unit [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    {S : Set ℚ_[p]} (hS : S ⊆ {z : ℚ_[p] | ‖z‖ ≤ 1}) :
    (TauCeti.localAddHaar ℚ_[p]).real S ≤ 1 := by
  have hball : {z : ℚ_[p] | ‖z‖ ≤ 1} = TauCeti.valuationBall ℚ_[p] 0 := by
    ext z; simpa using (mem_valuationBall_padic_iff (p := p) 0 z).symm
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one <| (measure_mono (hball ▸ hS)).trans_eq ?_
  rw [TauCeti.localAddHaar_valuationBall, neg_zero, zpow_zero]; simp

/-- Unconditional $p$-adic Haar measure estimate for polynomial sublevel sets across all primes
$p$: for $\deg Q \le d$, $k \ge 1$, and $L \ge 1$,
$\mu_{\mathbb{Q}_p}(\{z \in \mathbb{Z}_p : |Q(z)|_p \le p^{-L},\,
|((\mathrm{hasseDeriv}\ k)\ Q)(z)|_p \ge 1\}) \le C_d p^{-L/k}$. -/
theorem measure_sublevel_le [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    {d k L : ℕ} (hk : 1 ≤ k) (hL : 1 ≤ L) (Q : ℚ_[p][X]) (hdeg : Q.natDegree ≤ d) :
    (TauCeti.localAddHaar ℚ_[p]).real
        {z : ℚ_[p] | ‖z‖ ≤ 1 ∧ ‖Q.eval z‖ ≤ (p : ℝ) ^ (-(L : ℤ)) ∧
          1 ≤ ‖(Q.hasseDeriv k).eval z‖} ≤
      sublevelConst d * (p : ℝ) ^ (-(L : ℝ) / (k : ℝ)) := by
  classical
  set S : Set ℚ_[p] := {z : ℚ_[p] | ‖z‖ ≤ 1 ∧ ‖Q.eval z‖ ≤ (p : ℝ) ^ (-(L : ℤ)) ∧
    1 ≤ ‖(Q.hasseDeriv k).eval z‖}
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let ρ : ℝ := (p : ℝ) ^ (-(L : ℝ) / (k : ℝ))
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hp_pos _
  rcases eq_or_ne Q 0 with rfl | hQ
  · have hS0 : S = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
      have := hz.2.2; simp at this; linarith
    rw [hS0, measureReal_empty]; exact mul_nonneg (sublevelConst_pos d).le hρ_pos.le
  · let B : ℝ := ‖(Q.natDegree.factorial : ℚ_[p])‖⁻¹
    let r : ℝ := B ^ (2 ^ Q.natDegree) * ρ
    have hB_ge : 1 ≤ B := one_le_inv_norm_factorial_padic Q.natDegree
    have hpow_le : B ^ (2 ^ Q.natDegree) ≤ (d.factorial : ℝ) ^ (2 ^ d) :=
      (pow_le_pow_left₀ (zero_le_one.trans hB_ge) ((inv_norm_factorial_padic_le_factorial
          Q.natDegree).trans (by exact_mod_cast Nat.factorial_le hdeg)) _).trans
        (pow_le_pow_right₀ (by exact_mod_cast Nat.factorial_pos d)
          (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hdeg))
    have hr_pos : 0 < r := mul_pos (pow_pos (zero_lt_one.trans_le hB_ge) _) hρ_pos
    have hr_le : r ≤ (d.factorial : ℝ) ^ (2 ^ d) * ρ :=
      mul_le_mul_of_nonneg_right hpow_le hρ_pos.le
    by_cases hr1 : r < 1
    · have hfin := finite_derivZeroSet hQ
      let F : Finset ℚ_[p] := hfin.toFinset
      have hS_sub : S ⊆ ⋃ w ∈ F, {z : ℚ_[p] | ‖z - w‖ ≤ r} := fun z hz ↦ by
        obtain ⟨w, hw, hzw⟩ :=
          mem_iUnion₂.mp (sublevel_subset_biUnion_balls_general Q hk hL hr1 hz)
        exact mem_iUnion₂.mpr ⟨w, hfin.mem_toFinset.mpr hw, hzw⟩
      have hμ_le : TauCeti.localAddHaar ℚ_[p] S ≤ ENNReal.ofReal ((F.card : ℝ) * r) := by
        refine (measure_mono hS_sub).trans <| (measure_biUnion_finset_le F _).trans ?_
        refine (Finset.sum_le_sum fun w _ ↦ localAddHaar_closedBall_le w hr_pos).trans_eq ?_
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
      have hFcard : F.card ≤ d * (d + 1) / 2 + 1 := by
        have h1 : F.card = (derivZeroSet Q).ncard := (ncard_eq_toFinset_card _ hfin).symm
        have h2 := ncard_derivZeroSet_le hQ
        have h3 := Nat.div_le_div_right (c := 2)
          (Nat.mul_le_mul hdeg (Nat.add_le_add_right hdeg 1))
        omega
      calc (TauCeti.localAddHaar ℚ_[p]).real S ≤ (F.card : ℝ) * r :=
            ENNReal.toReal_le_of_le_ofReal (mul_nonneg (Nat.cast_nonneg _) hr_pos.le) hμ_le
        _ ≤ ((d * (d + 1) / 2 + 1 : ℕ) : ℝ) * ((d.factorial : ℝ) ^ (2 ^ d) * ρ) :=
            mul_le_mul (by exact_mod_cast hFcard) hr_le hr_pos.le (Nat.cast_nonneg _)
        _ = sublevelConst d * ρ := by rw [sublevelConst_def, mul_assoc]
    · rw [sublevelConst_def, mul_assoc]
      exact (localAddHaar_real_le_one_of_sub_unit (S := S) fun _ hz ↦ hz.1).trans <|
        (le_of_not_gt hr1).trans <| hr_le.trans <|
          le_mul_of_one_le_left (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hρ_pos.le)
            (by exact_mod_cast Nat.succ_pos _)

/-- Scale-invariant $p$-adic polynomial sublevel measure estimate for arbitrary integer
thresholds $m, n \in \mathbb{Z}$. -/
theorem measure_sublevel_scale_invariant [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    {d k : ℕ} (hk : 1 ≤ k) (P : ℚ_[p][X]) (hdeg : P.natDegree ≤ d) (m n : ℤ) :
    (TauCeti.localAddHaar ℚ_[p]).real
        {z : ℚ_[p] | ‖z‖ ≤ 1 ∧ ‖P.eval z‖ ≤ (p : ℝ) ^ m ∧
          (p : ℝ) ^ n ≤ ‖(P.hasseDeriv k).eval z‖} ≤
      sublevelConst d * (p : ℝ) ^ (((m - n : ℤ) : ℝ) / (k : ℝ)) := by
  have hp_gt : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp_pos : (0 : ℝ) < p := zero_lt_one.trans hp_gt
  by_cases hnm : n ≤ m
  · refine (localAddHaar_real_le_one_of_sub_unit ?_).trans <|
      one_le_mul_of_one_le_of_one_le (one_le_sublevelConst d) <| Real.one_le_rpow hp_gt.le
        (div_nonneg (by exact_mod_cast sub_nonneg.mpr hnm) (Nat.cast_nonneg k))
    exact fun _ hz ↦ hz.1
  · let L : ℕ := (n - m).toNat
    have hL1 : 1 ≤ L := by omega
    have hL_int : -(L : ℤ) = m - n := by omega
    let c : ℚ_[p] := (p : ℚ_[p]) ^ n
    have hc_norm : ‖c‖ = (p : ℝ) ^ (-n) := by
      dsimp [c]; rw [norm_zpow, Padic.norm_p, inv_zpow, ← zpow_neg]
    let Q : ℚ_[p][X] := c • P
    have hset : {z : ℚ_[p] | ‖z‖ ≤ 1 ∧ ‖P.eval z‖ ≤ (p : ℝ) ^ m ∧
          (p : ℝ) ^ n ≤ ‖(P.hasseDeriv k).eval z‖} =
        {z : ℚ_[p] | ‖z‖ ≤ 1 ∧ ‖Q.eval z‖ ≤ (p : ℝ) ^ (-(L : ℤ)) ∧
          1 ≤ ‖(Q.hasseDeriv k).eval z‖} := by
      ext z
      have hpn : 0 < (p : ℝ) ^ (-n) := zpow_pos hp_pos (-n)
      have hsub : (p : ℝ) ^ (m - n) = (p : ℝ) ^ (-n) * (p : ℝ) ^ m := by
        rw [← zpow_add₀ hp_pos.ne', neg_add_eq_sub]
      have hone : (1 : ℝ) = (p : ℝ) ^ (-n) * (p : ℝ) ^ n := by
        rw [← zpow_add₀ hp_pos.ne', neg_add_cancel, zpow_zero]
      simp only [mem_ofPred_eq, Q, map_smul, eval_smul, smul_eq_mul, norm_mul, hc_norm, hL_int,
        hsub, mul_le_mul_iff_right₀ hpn]; rw [hone, mul_le_mul_iff_right₀ hpn]
    rw [hset]
    have hL_real : -(L : ℝ) = ((m - n : ℤ) : ℝ) := by exact_mod_cast hL_int
    simpa [hL_real] using measure_sublevel_le hk hL1 Q ((natDegree_smul_le c P).trans hdeg)

/-- Arbitrary real-threshold $p$-adic polynomial sublevel measure estimate with zero loss in the
base $p$: for $A, B > 0$, $\deg P \le d$, and $k \ge 1$,
$\mu_{\mathbb{Q}_p}(\{z \in \mathbb{Z}_p : |P(z)|_p \le B,\,
|((\mathrm{hasseDeriv}\ k)\ P)(z)|_p \ge A\}) \le C_d (B / A)^{1/k}$. -/
theorem measure_sublevel_real_thresholds [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    {d k : ℕ} (hk : 1 ≤ k) (P : ℚ_[p][X]) (hdeg : P.natDegree ≤ d)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    (TauCeti.localAddHaar ℚ_[p]).real
        {z : ℚ_[p] | ‖z‖ ≤ 1 ∧ ‖P.eval z‖ ≤ B ∧ A ≤ ‖(P.hasseDeriv k).eval z‖} ≤
      sublevelConst d * (B / A) ^ ((k : ℝ)⁻¹) := by
  obtain ⟨m, hm1, hm2⟩ := exists_zpow_le_and_lt (p := p) hB
  obtain ⟨n, hn1, hn2⟩ := exists_zpow_lt_and_le (p := p) hA
  rw [show {z : ℚ_[p] | ‖z‖ ≤ 1 ∧ ‖P.eval z‖ ≤ B ∧ A ≤ ‖(P.hasseDeriv k).eval z‖} =
      {z : ℚ_[p] | ‖z‖ ≤ 1 ∧ ‖P.eval z‖ ≤ (p : ℝ) ^ m ∧
        (p : ℝ) ^ n ≤ ‖(P.hasseDeriv k).eval z‖} by
    ext z; simp only [mem_ofPred_eq, padic_norm_le_iff_le_zpow hm1 hm2,
      padic_le_norm_iff_zpow_le hn1 hn2]]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  refine (measure_sublevel_scale_invariant hk P hdeg m n).trans <|
    mul_le_mul_of_nonneg_left ?_ (sublevelConst_pos d).le
  rw [div_eq_mul_inv, Real.rpow_mul hp_pos.le, Real.rpow_intCast]
  exact Real.rpow_le_rpow (zpow_pos hp_pos (m - n)).le
    (by rw [zpow_sub₀ hp_pos.ne']; exact div_le_div₀ hB.le hm1 hA hn2)
    (inv_nonneg.mpr (Nat.cast_nonneg k))

end SublevelMeasure

section PrimeWeilBound

/-- Unconditional Weil bound for a nonconstant polynomial exponential sum over
$\mathbb{Z}/p\mathbb{Z}$ with the standard additive character `ZMod.stdAddChar`. -/
theorem norm_sum_stdAddChar_poly_le {p : ℕ} [Fact p.Prime] {Q : (ZMod p)[X]}
    (hQ : 1 ≤ Q.natDegree) :
    ‖∑ t : ZMod p, (ZMod.stdAddChar (Q.eval t) : ℂ)‖ ≤
      2 * (Q.natDegree : ℝ) ^ 2 * Real.sqrt p := by
  have hlin : LinearIndependent (ZMod p) ![Q, (1 : (ZMod p)[X])] := by
    rw [linearIndependent_two_iff_not_exists_C_mul_map (L := ZMod p) one_ne_zero]
    intro c hc; have hdeg := congr_arg natDegree hc; simp at hdeg; omega
  have hQ' : (1 : ℝ) ≤ (Q.natDegree : ℝ) := by exact_mod_cast hQ
  simpa [natDegree_one, max_eq_left hQ'] using
    ZMod.norm_sum_stdAddChar_polyDiv_le (p := p) (A := Q) (B := 1) one_ne_zero hlin

/-- Unconditional Weil bound for $\sum_{t=0}^{p-1} e^{2\pi i Q(t)/p}$ when $Q \in \mathbb{Z}[X]$
has nonconstant reduction modulo $p$. -/
theorem norm_sum_exp_intPoly_mod_prime_le {p : ℕ} [Fact p.Prime] {d : ℕ} {Q : ℤ[X]}
    (hdeg : Q.natDegree ≤ d) (hnonconst : ∃ j, 1 ≤ j ∧ ¬ (p : ℤ) ∣ Q.coeff j) :
    ‖∑ t ∈ Finset.range p,
        Complex.exp (2 * Real.pi * Complex.I * ((Q.eval (t : ℤ) : ℤ) : ℂ) / (p : ℂ))‖ ≤
      2 * (d : ℝ) ^ 2 * Real.sqrt p := by
  let Qp : (ZMod p)[X] := Q.map (Int.castRingHom (ZMod p))
  have hQp_ge : 1 ≤ Qp.natDegree := by
    obtain ⟨j, hj1, hndvd⟩ := hnonconst
    refine hj1.trans (le_natDegree_of_ne_zero fun h ↦ hndvd ?_)
    rwa [coeff_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  have hsum : (∑ t ∈ Finset.range p,
        Complex.exp (2 * Real.pi * Complex.I * ((Q.eval (t : ℤ) : ℤ) : ℂ) / (p : ℂ))) =
      ∑ t : ZMod p, (ZMod.stdAddChar (Qp.eval t) : ℂ) := by
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    refine Finset.sum_bij (fun (t : ℕ) _ ↦ (t : ZMod p)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro a ha b hb hab
      rw [← ZMod.val_natCast_of_lt (Finset.mem_range.mp ha),
        ← ZMod.val_natCast_of_lt (Finset.mem_range.mp hb), hab]
    · intro x _; exact ⟨x.val, Finset.mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩
    · intro t _
      rw [show Qp.eval (t : ZMod p) = ((Q.eval (t : ℤ) : ℤ) : ZMod p) by simp [Qp],
        ZMod.stdAddChar_coe]
  rw [hsum]
  exact (norm_sum_stdAddChar_poly_le hQp_ge).trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (by exact_mod_cast natDegree_map_le.trans hdeg) 2) (by norm_num)) (Real.sqrt_nonneg p)

end PrimeWeilBound

end Papers.arxiv_2012_08211

end
