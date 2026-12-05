module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heiko Knospe, "A note on regularized
   Bernoulli distributions and p-adic Dirichlet expansions", arXiv:2012.15271
   (arXiv:2012.15271v1), https://arxiv.org/abs/2012.15271v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Padics.BernoulliDistribution
public import PaperLib.NumberTheory.Padics.KubotaLeopoldt
public import TauCeti.NumberTheory.Padics.Basic
public import TauCeti.NumberTheory.Padics.Measure.ExtendCoefficients.Algebra
public import TauCeti.NumberTheory.Padics.Measure.ExtendCoefficients.Basic
public import TauCeti.NumberTheory.Padics.Measure.InverseWeight
public import TauCeti.NumberTheory.Padics.Measure.Units.Basic
public import TauCeti.NumberTheory.Padics.UnitLocus

import TauCeti.NumberTheory.Padics.Measure.FiniteProjection
import TauCeti.NumberTheory.Padics.Measure.Multiples
import TauCeti.NumberTheory.Padics.Measure.Weight
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.Topology.ContinuousMap.Clopen
import TauCeti.Topology.ContinuousMap.FiberIndicator

/-!
# The Alternating Measure and Identification with $E_{1,2}$

For an odd prime $p \neq 2$, this file constructs the alternating measure $\mu \in D(\mathbb{Z}_p,
\mathbb{Z}_p)$ taking value $(-1)^{\{a\}_{p^n}}$ on each clopen ball $a + p^n \mathbb{Z}_p$,
proves that it fails the compatibility condition at $p = 2$, proves $\frac{1}{2}\mu = E_{1,2}$
(splitting into even and odd residues modulo $p^n$), and establishes the Riemann-sum bridge for
integrals against `AbstractMeasure.kubotaLeopoldtNumerator` at $c = 2$.

## Main declarations

* `Papers.arxiv_2012_15271.alternatingBallMass`,
  `Papers.arxiv_2012_15271.alternatingBallMass_step`,
  `Papers.arxiv_2012_15271.not_step_alternatingBallMass_two`: clopen-ball mass
  $(-1)^{\{a\}_{p^n}}$ and its step compatibility for odd $p$ (failing at $p = 2$).
* `Papers.arxiv_2012_15271.alternatingMeasure`,
  `Papers.arxiv_2012_15271.alternatingMeasure_one`,
  `Papers.arxiv_2012_15271.alternatingMeasureQ`: normalized alternating measures in
  $D(\mathbb{Z}_p, \mathbb{Z}_p)$ and $D(\mathbb{Z}_p, \mathbb{Q}_p)$.
* `Papers.arxiv_2012_15271.bernoulliRegDist_two_eq`,
  `Papers.arxiv_2012_15271.two_smul_bernoulliRegMeasure_two`,
  `Papers.arxiv_2012_15271.half_smul_alternatingMeasure_eq`,
  `Papers.arxiv_2012_15271.half_smul_alternatingMeasureQ_eq`: identification $\frac{1}{2}\mu =
  E_{1,2}$ on balls and measures.
* `Papers.arxiv_2012_15271.extendCoefficients_restrictUnits_inverseWeight`,
  `Papers.arxiv_2012_15271.tendsto_dirichlet_sum_kubotaLeopoldtNumerator_two`: coefficient
  extension and Riemann-sum limit over $a \in \{1, \dots, p^n\}$ with $p \nmid a$.

## Source correspondence

- `Bernoulli-p-adic-Dirichlet.tex` (`arXiv:2012.15271v1`, Section 2):
  - Definition 2.1: `alternatingBallMass`, `alternatingMeasure`, `alternatingMeasure_one`,
    `alternatingMeasureQ`, `not_step_alternatingBallMass_two`.
  - Theorem 2.2: `bernoulliRegDist_two_eq`, `two_mul_bernoulliRegDist_two`,
    `two_smul_bernoulliRegMeasure_two`, `half_smul_alternatingMeasure_eq`,
    `half_smul_alternatingMeasureQ_eq`.

## Formalization Notes

None in Section 2 (`p > 2` is explicitly assumed; $c = 2$ is valid for all odd primes).
-/

public noncomputable section

open ContinuousMap Filter Topology
open scoped AbstractMeasure BigOperators

namespace Papers.arxiv_2012_15271

/-! ### 1. Definition 2.1: The alternating measure $\mu$ on $\mathbb{Z}_p$ -/

section AlternatingMeasure

/-- Ball mass of the alternating measure on $a + p^n \mathbb{Z}_p$, defined as
$(-1)^{\{a\}_{p^n}}$ in $\mathbb{Z}_p$. -/
@[expose] def alternatingBallMass (p : ℕ) [Fact p.Prime] (n : ℕ) (a : ZMod (p ^ n)) : ℤ_[p] :=
  (-1 : ℤ_[p]) ^ a.val

/-- Definitional unfolding of `alternatingBallMass`. -/
theorem alternatingBallMass_def (p : ℕ) [Fact p.Prime] (n : ℕ) (a : ZMod (p ^ n)) :
    alternatingBallMass p n a = (-1 : ℤ_[p]) ^ a.val := rfl

@[simp, grind =]
theorem alternatingBallMass_zero_level (p : ℕ) [Fact p.Prime] (a : ZMod (p ^ 0)) :
    alternatingBallMass p 0 a = 1 := by
  have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.mpr (pow_zero p)
  rw [alternatingBallMass_def, Subsingleton.elim a 0, ZMod.val_zero, pow_zero]

private lemma sum_range_neg_one_pow_odd {p : ℕ} (hp : Odd p) :
    ∑ q ∈ Finset.range p, (-1 : ℤ) ^ q = 1 := by
  have hgeom : (∑ q ∈ Finset.range p, (-1 : ℤ) ^ q) * ((-1 : ℤ) - 1) = (-1 : ℤ) ^ p - 1 :=
    geom_sum_mul (-1 : ℤ) p
  rw [hp.neg_one_pow] at hgeom
  exact mul_right_cancel₀ (by norm_num : (-1 : ℤ) - 1 ≠ 0) (by linarith)

/-- Step-by-step finite additivity of `alternatingBallMass` for odd primes $p \neq 2$. -/
theorem alternatingBallMass_step {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (n : ℕ) (a : ZMod (p ^ n)) :
    ∑ b ∈ Finset.univ.filter (fun b : ZMod (p ^ (n + 1)) ↦
        ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) b = a),
      alternatingBallMass p (n + 1) b = alternatingBallMass p n a := by
  have hpn_pos : 0 < p ^ n := pow_pos hp.out.pos n
  have ha_lt : a.val < p ^ n := by
    have : NeZero (p ^ n) := ⟨hpn_pos.ne'⟩
    exact ZMod.val_lt a
  have hlt_q (q : ℕ) (hq : q < p) : a.val + p ^ n * q < p ^ (n + 1) := by
    calc a.val + p ^ n * q < p ^ n + p ^ n * q := by omega
      _ = p ^ n * (q + 1) := by ring
      _ ≤ p ^ n * p := Nat.mul_le_mul_left _ hq
      _ = p ^ (n + 1) := by rw [pow_succ]
  have hbij :
      ∑ b ∈ Finset.univ.filter (fun b : ZMod (p ^ (n + 1)) ↦
          ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) b = a),
        alternatingBallMass p (n + 1) b =
      ∑ q ∈ Finset.range p, alternatingBallMass p (n + 1)
        ((a.val + p ^ n * q : ℕ) : ZMod (p ^ (n + 1))) := by
    symm
    refine Finset.sum_bij (fun q _ ↦ ((a.val + p ^ n * q : ℕ) : ZMod (p ^ (n + 1))))
      (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_self,
          zero_mul, add_zero]⟩)
      (fun q₁ h₁ q₂ h₂ e ↦ Nat.eq_of_mul_eq_mul_left hpn_pos (by
        have hv := congrArg ZMod.val e
        rw [ZMod.val_natCast_of_lt (hlt_q q₁ (Finset.mem_range.mp h₁)),
          ZMod.val_natCast_of_lt (hlt_q q₂ (Finset.mem_range.mp h₂))] at hv
        omega))
      (fun b hb ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        have hb_lt : b.val < p ^ n * p := by
          have : NeZero (p ^ (n + 1)) := ⟨(pow_pos hp.out.pos (n + 1)).ne'⟩
          simpa only [pow_succ] using ZMod.val_lt b
        have hb' : (b.val : ZMod (p ^ n)) = a := by
          conv_lhs =>
            rw [← map_natCast (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))),
              ZMod.natCast_zmod_val]
          exact hb
        refine ⟨b.val / p ^ n, Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hb_lt), ?_⟩
        rw [← congrArg ZMod.val hb', ZMod.val_natCast, Nat.mod_add_div, ZMod.natCast_zmod_val])
      (fun _ _ ↦ rfl)
  have hp_odd : Odd p := hp.out.odd_of_ne_two hp2
  have hpn_odd : Odd (p ^ n) := hp_odd.pow
  rw [hbij]
  have hterms :
      ∑ q ∈ Finset.range p, alternatingBallMass p (n + 1)
        ((a.val + p ^ n * q : ℕ) : ZMod (p ^ (n + 1))) =
      (-1 : ℤ_[p]) ^ a.val * ∑ q ∈ Finset.range p, (-1 : ℤ_[p]) ^ q := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [alternatingBallMass_def, ZMod.val_natCast_of_lt (hlt_q q (Finset.mem_range.mp hq)),
      pow_add, pow_mul, hpn_odd.neg_one_pow]
  rw [hterms, alternatingBallMass_def]
  have hsum_int : (∑ q ∈ Finset.range p, (-1 : ℤ_[p]) ^ q) = 1 := by
    have hcast := congrArg (Int.cast : ℤ → ℤ_[p]) (sum_range_neg_one_pow_odd hp_odd)
    simpa only [Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_one] using hcast
  rw [hsum_int, mul_one]

/-- Refinement compatibility of `alternatingBallMass` for odd primes $p \neq 2$. -/
theorem alternatingBallMass_compatible {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) ⦃m n : ℕ⦄
    (h : m ≤ n) (a : ZMod (p ^ m)) :
    ∑ b ∈ Finset.univ.filter (fun b : ZMod (p ^ n) ↦
        ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) b = a),
      alternatingBallMass p n b = alternatingBallMass p m a :=
  AbstractMeasure.compatible_of_step (alternatingBallMass p) (alternatingBallMass_step hp2) h a

/-- Negative witness at $p = 2$: the alternating ball mass fails finite additivity at level $0$,
since $(-1)^0 + (-1)^1 = 0 \neq 1$. -/
theorem not_step_alternatingBallMass_two :
    ∑ b ∈ Finset.univ.filter (fun b : ZMod (2 ^ 1) ↦
        ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ 0)) (ZMod (2 ^ 0)) b = 0),
      alternatingBallMass 2 1 b ≠ alternatingBallMass 2 0 0 := by
  have : Subsingleton (ZMod (2 ^ 0)) := ZMod.subsingleton_iff.mpr (pow_zero 2)
  have hfilt :
      Finset.univ.filter (fun b : ZMod (2 ^ 1) ↦
        ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ 0)) (ZMod (2 ^ 0)) b = 0) =
      Finset.univ := by
    ext b
    simp [Subsingleton.elim _ (0 : ZMod (2 ^ 0))]
  rw [hfilt, alternatingBallMass_zero_level]
  have hsum : ∑ b : ZMod (2 ^ 1), alternatingBallMass 2 1 b = 0 := by
    have huniv : (Finset.univ : Finset (ZMod (2 ^ 1))) = insert 0 {1} := by decide
    have h1 : (1 : ZMod (2 ^ 1)).val = 1 := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [alternatingBallMass_def, h1]
  rw [hsum]
  exact zero_ne_one

/-- The alternating measure $\mu \in D(\mathbb{Z}_p, \mathbb{Z}_p)$ for an odd prime $p \neq 2$,
taking the value $(-1)^{\{a\}_{p^n}}$ on every clopen ball $a + p^n \mathbb{Z}_p$. -/
@[expose] def alternatingMeasure (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : D(ℤ_[p], ℤ_[p]) :=
  AbstractMeasure.padicMeasureOfCompatible (alternatingBallMass p)
    (alternatingBallMass_compatible hp2)

/-- Definitional unfolding of `alternatingMeasure`. -/
theorem alternatingMeasure_def (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    alternatingMeasure p hp2 =
      AbstractMeasure.padicMeasureOfCompatible (alternatingBallMass p)
        (alternatingBallMass_compatible hp2) := rfl

@[simp, grind =]
theorem alternatingMeasure_fiberIndicator {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (n : ℕ) (a : ZMod (p ^ n)) :
    alternatingMeasure p hp2
        (fiberIndicator ⟨PadicInt.toZModPow n, PadicInt.continuous_toZModPow n⟩ a) =
      (-1 : ℤ_[p]) ^ a.val := by
  rw [alternatingMeasure_def, AbstractMeasure.padicMeasureOfCompatible_fiberIndicator,
    alternatingBallMass_def]

/-- The alternating measure is normalized: $\mu(\mathbb{Z}_p) = 1$. -/
@[simp, grind =]
theorem alternatingMeasure_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    alternatingMeasure p hp2 1 = 1 := by
  have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.mpr (pow_zero p)
  have h1 : (1 : C(ℤ_[p], ℤ_[p])) =
      fiberIndicator ⟨PadicInt.toZModPow 0, PadicInt.continuous_toZModPow 0⟩
        (0 : ZMod (p ^ 0)) := by
    ext x
    rw [ContinuousMap.one_apply, fiberIndicator_apply, coe_mk,
      ite_eq_left (Subsingleton.elim _ _)]
  rw [h1, alternatingMeasure_fiberIndicator, ZMod.val_zero, pow_zero]

/-- The $\mathbb{Q}_p$-valued extension of `alternatingMeasure` in $D(\mathbb{Z}_p, \mathbb{Q}_p)$.
-/
@[expose] def alternatingMeasureQ (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : D(ℤ_[p], ℚ_[p]) :=
  AbstractMeasure.extendCoefficients PadicInt.Coe.ringHom PadicInt.norm_coe_ringHom_le_one
    (alternatingMeasure p hp2)

/-- Definitional unfolding of `alternatingMeasureQ`. -/
theorem alternatingMeasureQ_def (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    alternatingMeasureQ p hp2 =
      AbstractMeasure.extendCoefficients PadicInt.Coe.ringHom PadicInt.norm_coe_ringHom_le_one
        (alternatingMeasure p hp2) := rfl

@[simp, grind =]
theorem alternatingMeasureQ_fiberIndicator {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (n : ℕ) (a : ZMod (p ^ n)) :
    alternatingMeasureQ p hp2
        (fiberIndicator ⟨PadicInt.toZModPow n, PadicInt.continuous_toZModPow n⟩ a) =
      (-1 : ℚ_[p]) ^ a.val := by
  rw [alternatingMeasureQ_def, ← AbstractMeasure.finiteProjection_apply,
    AbstractMeasure.finiteProjection_extendCoefficients, Finsupp.mapRange_apply,
    AbstractMeasure.finiteProjection_apply, alternatingMeasure_fiberIndicator]
  rfl

/-- The $\mathbb{Q}_p$-valued alternating measure is normalized: $\mu(\mathbb{Z}_p) = 1$. -/
@[simp, grind =]
theorem alternatingMeasureQ_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    alternatingMeasureQ p hp2 1 = 1 := by
  rw [alternatingMeasureQ_def, show (1 : C(ℤ_[p], ℚ_[p])) =
    ((⟨PadicInt.Coe.ringHom, PadicInt.isEmbedding_coe_ringHom.continuous⟩ :
      C(ℤ_[p], ℚ_[p])).comp 1) by ext; simp,
    AbstractMeasure.extendCoefficients_apply_comp _ _ _
      PadicInt.isEmbedding_coe_ringHom.continuous,
    alternatingMeasure_one, map_one]

end AlternatingMeasure

/-! ### 2. Theorem 2.2: $\frac{1}{2}\mu = E_{1,2}$ for odd primes $p > 2$ -/

section TheoremTwoTwo

/-- For an odd prime $p \neq 2$, $p$ does not divide $2$ in $\mathbb{Z}$. -/
theorem two_not_dvd {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) : ¬ (p : ℤ) ∣ 2 := by
  have hp3 : 3 ≤ p := by
    have := hp.out.two_le
    omega
  intro hd
  have hle := Int.le_of_dvd (by decide : (0 : ℤ) < 2) hd
  omega

private lemma ringInverse_two_zmod_pow {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (n : ℕ) :
    Ring.inverse ((2 : ℤ) : ZMod (p ^ n)) = (((p ^ n + 1) / 2 : ℕ) : ZMod (p ^ n)) := by
  have hpn_odd : Odd (p ^ n) := (hp.out.odd_of_ne_two hp2).pow
  have hdiv : 2 ∣ p ^ n + 1 := Even.two_dvd (Odd.add_one hpn_odd)
  let u : (ZMod (p ^ n))ˣ :=
    { val := ((2 : ℕ) : ZMod (p ^ n))
      inv := (((p ^ n + 1) / 2 : ℕ) : ZMod (p ^ n))
      val_inv := by
        rw [← Nat.cast_mul, Nat.mul_div_cancel' hdiv, Nat.cast_add, Nat.cast_one,
          ZMod.natCast_self (p ^ n), zero_add]
      inv_val := by
        rw [← Nat.cast_mul, mul_comm, Nat.mul_div_cancel' hdiv, Nat.cast_add,
          Nat.cast_one, ZMod.natCast_self (p ^ n), zero_add] }
  rw [Int.cast_ofNat]
  exact Ring.inverse_unit u

/-- For an odd prime $p \neq 2$, $n \ge 0$, and $a \in \mathbb{Z}/p^n\mathbb{Z}$,
$E_{1,2}(a + p^n \mathbb{Z}_p) = (-1)^{\{a\}_{p^n}} / 2$. -/
theorem bernoulliRegDist_two_eq {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (n : ℕ) (a : ZMod (p ^ n)) :
    PadicInt.bernoulliRegDist p 1 2 n a = (-1 : ℚ) ^ a.val / 2 := by
  cases n with
  | zero =>
    have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.mpr (pow_zero p)
    rw [PadicInt.bernoulliRegDist_zero_level, Subsingleton.elim a 0, ZMod.val_zero]
    norm_num
  | succ n =>
    have hpn_pos : 0 < p ^ (n + 1) := pow_pos hp.out.pos (n + 1)
    have hpn_ne : ((p ^ (n + 1) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpn_pos.ne'
    have hpn_odd : Odd (p ^ (n + 1)) := (hp.out.odd_of_ne_two hp2).pow
    have ha_lt : a.val < p ^ (n + 1) := by
      have : NeZero (p ^ (n + 1)) := ⟨hpn_pos.ne'⟩
      exact ZMod.val_lt a
    rw [PadicInt.bernoulliRegDist_one, ringInverse_two_zmod_pow hp2 (n + 1)]
    simp only [Int.cast_ofNat]
    obtain ⟨b, hb | hb⟩ := Nat.even_or_odd' a.val
    · have ha_eq : a = ((2 : ℕ) : ZMod (p ^ (n + 1))) * (b : ZMod (p ^ (n + 1))) := by
        rw [← ZMod.natCast_zmod_val a, hb, Nat.cast_mul]
      have hinv : (((p ^ (n + 1) + 1) / 2 : ℕ) : ZMod (p ^ (n + 1))) * a =
          (b : ZMod (p ^ (n + 1))) := by
        have hdiv : 2 ∣ p ^ (n + 1) + 1 := Even.two_dvd (Odd.add_one hpn_odd)
        rw [ha_eq, ← mul_assoc, ← Nat.cast_mul, mul_comm _ 2, Nat.mul_div_cancel' hdiv,
          Nat.cast_add, Nat.cast_one, ZMod.natCast_self (p ^ (n + 1)), zero_add, one_mul]
      have hb_lt : b < p ^ (n + 1) := by omega
      rw [hinv, ZMod.val_natCast_of_lt hb_lt, hb, pow_mul]
      push_cast
      norm_num
    · have ha_eq : a = ((2 : ℕ) : ZMod (p ^ (n + 1))) * (b : ZMod (p ^ (n + 1))) + 1 := by
        rw [← ZMod.natCast_zmod_val a, hb, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      have hdiv : 2 ∣ p ^ (n + 1) + 1 := Even.two_dvd (Odd.add_one hpn_odd)
      have hinv : (((p ^ (n + 1) + 1) / 2 : ℕ) : ZMod (p ^ (n + 1))) * a =
          ((b + (p ^ (n + 1) + 1) / 2 : ℕ) : ZMod (p ^ (n + 1))) := by
        rw [ha_eq, mul_add, mul_one, ← mul_assoc, ← Nat.cast_mul, mul_comm _ 2,
          Nat.mul_div_cancel' hdiv, Nat.cast_add, Nat.cast_one, ZMod.natCast_self (p ^ (n + 1)),
          zero_add, one_mul, Nat.cast_add, add_comm]
      have hsum_lt : b + (p ^ (n + 1) + 1) / 2 < p ^ (n + 1) := by
        obtain ⟨k, hk⟩ := hpn_odd
        omega
      rw [hinv, ZMod.val_natCast_of_lt hsum_lt, hb]
      have hnat : 2 * (b + (p ^ (n + 1) + 1) / 2) = 2 * b + p ^ (n + 1) + 1 := by
        rw [mul_add, Nat.mul_div_cancel' hdiv]
        omega
      have hrat : (2 : ℚ) * ((b + (p ^ (n + 1) + 1) / 2 : ℕ) : ℚ) =
          2 * (b : ℚ) + ((p ^ (n + 1) : ℕ) : ℚ) + 1 := by
        exact_mod_cast hnat
      rw [hrat, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, pow_add, pow_one]
      norm_num
      have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      field_simp [hp_ne]
      rw [pow_add, pow_mul, pow_one]
      norm_num

/-- Scaled clopen-ball relation $2 E_{1,2}(a + p^n \mathbb{Z}_p) = (-1)^{\{a\}_{p^n}}$. -/
theorem two_mul_bernoulliRegDist_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (n : ℕ) (a : ZMod (p ^ n)) :
    2 * PadicInt.bernoulliRegDist p 1 2 n a = (-1 : ℚ) ^ a.val := by
  rw [bernoulliRegDist_two_eq hp2 n a]
  ring

/-- For an odd prime $p \neq 2$, $2 E_{1,2} = \mu$ in $D(\mathbb{Z}_p, \mathbb{Z}_p)$. -/
theorem two_smul_bernoulliRegMeasure_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (2 : ℤ_[p]) • PadicInt.bernoulliRegMeasure p hp2 1 2 (two_not_dvd hp2) =
      alternatingMeasure p hp2 := by
  refine AbstractMeasure.padicMeasure_ext_fiberIndicator fun n a ↦ PadicInt.coe_inj.mp ?_
  change (2 : ℚ_[p]) * (PadicInt.bernoulliRegMeasure p hp2 1 2 (two_not_dvd hp2)
      (fiberIndicator ⟨PadicInt.toZModPow n, PadicInt.continuous_toZModPow n⟩ a) : ℚ_[p]) =
    (alternatingMeasure p hp2
      (fiberIndicator ⟨PadicInt.toZModPow n, PadicInt.continuous_toZModPow n⟩ a) : ℚ_[p])
  simp only [PadicInt.coe_bernoulliRegMeasure_fiberIndicator, alternatingMeasure_fiberIndicator]
  have hq := congrArg (Rat.castHom ℚ_[p]) (two_mul_bernoulliRegDist_two hp2 n a)
  push_cast at hq ⊢
  exact hq

/-- For an odd prime $p \neq 2$, $\frac{1}{2} \mu = E_{1,2}$ in $D(\mathbb{Z}_p, \mathbb{Z}_p)$. -/
theorem half_smul_alternatingMeasure_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (((PadicInt.isUnit_two hp2).unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • alternatingMeasure p hp2 =
      PadicInt.bernoulliRegMeasure p hp2 1 2 (two_not_dvd hp2) := by
  rw [← two_smul_bernoulliRegMeasure_two hp2, smul_smul]
  have h2 : (((PadicInt.isUnit_two hp2).unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (2 : ℤ_[p]) = 1 := by
    change (((PadicInt.isUnit_two hp2).unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) *
      (((PadicInt.isUnit_two hp2).unit : ℤ_[p]ˣ) : ℤ_[p]) = 1
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [h2, one_smul]

/-- For an odd prime $p \neq 2$, $\frac{1}{2} \mu = E_{1,2}$ in $D(\mathbb{Z}_p, \mathbb{Q}_p)$. -/
theorem half_smul_alternatingMeasureQ_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (2 : ℚ_[p])⁻¹ • alternatingMeasureQ p hp2 =
      PadicInt.bernoulliRegMeasureQ p hp2 1 2 (two_not_dvd hp2) := by
  refine AbstractMeasure.padicMeasure_ext_fiberIndicator fun n a ↦ ?_
  change (2 : ℚ_[p])⁻¹ * alternatingMeasureQ p hp2
      (fiberIndicator ⟨PadicInt.toZModPow n, PadicInt.continuous_toZModPow n⟩ a) =
    PadicInt.bernoulliRegMeasureQ p hp2 1 2 (two_not_dvd hp2)
      (fiberIndicator ⟨PadicInt.toZModPow n, PadicInt.continuous_toZModPow n⟩ a)
  rw [alternatingMeasureQ_fiberIndicator, PadicInt.bernoulliRegMeasureQ_fiberIndicator]
  have hq : ((PadicInt.bernoulliRegDist p 1 2 n a : ℚ) : ℚ_[p]) =
      (((-1 : ℚ) ^ a.val / 2 : ℚ) : ℚ_[p]) :=
    congrArg (Rat.castHom ℚ_[p]) (bernoulliRegDist_two_eq hp2 n a)
  push_cast at hq
  rw [hq, div_eq_inv_mul]

end TheoremTwoTwo

/-! ### 3. Coefficient-extension and Riemann-sum bridges -/

section RiemannSums

private lemma fiberIndicator_comp_ringHom {X O K : Type*} [TopologicalSpace X]
    [CommRing O] [TopologicalSpace O] [CommRing K] [TopologicalSpace K]
    (j : O →+* K) (hjc : Continuous j) {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (q : C(X, A)) (a : A) :
    (⟨j, hjc⟩ : C(O, K)).comp (fiberIndicator q a) = fiberIndicator q a := by
  classical
  ext x
  by_cases hx : q x = a <;> simp [fiberIndicator_apply, hx]

/-- Extending coefficients commutes with weighting a measure by a continuous function. -/
theorem extendCoefficients_weight {X O K : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    [NormedCommRing O] [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
    (j : O →+* K) (hj : ∀ a, ‖j a‖ ≤ 1) (hjc : Continuous j)
    (w : C(X, O)) (μ : D(X, O)) (φ : C(X, K)) :
    AbstractMeasure.extendCoefficients j hj (AbstractMeasure.weight w μ) φ =
      AbstractMeasure.extendCoefficients j hj μ
        (((⟨j, hjc⟩ : C(O, K)).comp w) * φ) := by
  classical
  let L₁ : C(X, K) → K := fun f ↦
    AbstractMeasure.extendCoefficients j hj (AbstractMeasure.weight w μ) f
  let L₂ : C(X, K) → K := fun f ↦
    AbstractMeasure.extendCoefficients j hj μ (((⟨j, hjc⟩ : C(O, K)).comp w) * f)
  have hL₁ : Continuous L₁ := by
    dsimp only [L₁]
    simp_rw [← AbstractMeasure.coe_toCLMEquiv]
    exact (AbstractMeasure.toCLMEquiv
      (AbstractMeasure.extendCoefficients j hj (AbstractMeasure.weight w μ))).continuous
  have hL₂ : Continuous L₂ := by
    dsimp only [L₂]
    simp_rw [← AbstractMeasure.coe_toCLMEquiv]
    exact (AbstractMeasure.toCLMEquiv (AbstractMeasure.extendCoefficients j hj μ)).continuous.comp
      (continuous_const.mul continuous_id)
  change L₁ φ = L₂ φ
  refine congrFun (LocallyConstant.denseRange_toContinuousMap.equalizer hL₁ hL₂
    (funext fun f ↦ ?_)) φ
  change L₁ (f : C(X, K)) = L₂ (f : C(X, K))
  let q : C(X, f.discreteQuotient) := ⟨_, f.discreteQuotient.proj_continuous⟩
  have : Fintype f.discreteQuotient := Fintype.ofFinite f.discreteQuotient
  have hf_sum : (f : C(X, K)) = ∑ a : f.discreteQuotient, f.lift a • fiberIndicator q a := by
    ext x
    dsimp only [q]
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
      fiberIndicator_apply, ContinuousMap.coe_mk]
    rw [Finset.sum_eq_single (f.discreteQuotient.proj x)]
    · rw [ite_eq_left rfl, mul_one]
      exact (congrFun f.lift_comp_proj x).symm
    · intro b _ hne
      rw [ite_eq_right (fun hq ↦ absurd hq hne.symm), mul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  have h_atom (a : f.discreteQuotient) :
      L₁ (fiberIndicator q a) = L₂ (fiberIndicator q a) := by
    dsimp only [L₁, L₂]
    rw [← fiberIndicator_comp_ringHom j hjc q a,
      AbstractMeasure.extendCoefficients_apply_comp j _ hj hjc,
      AbstractMeasure.weight_apply,
      ← AbstractMeasure.extendCoefficients_apply_comp j μ hj hjc]
    congr 1
    ext x
    simp only [ContinuousMap.comp_apply, coe_mk, ContinuousMap.mul_apply, fiberIndicator_apply]
    split_ifs <;> simp
  have hL₁_sum : L₁ (∑ a : f.discreteQuotient, f.lift a • fiberIndicator q a) =
      ∑ a : f.discreteQuotient, f.lift a * L₁ (fiberIndicator q a) := by
    dsimp only [L₁]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← AbstractMeasure.coe_toCLMEquiv, map_smul, smul_eq_mul, AbstractMeasure.coe_toCLMEquiv]
  have hL₂_sum : L₂ (∑ a : f.discreteQuotient, f.lift a • fiberIndicator q a) =
      ∑ a : f.discreteQuotient, f.lift a * L₂ (fiberIndicator q a) := by
    dsimp only [L₂]
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [show ((⟨j, hjc⟩ : C(O, K)).comp w) * (f.lift a • fiberIndicator q a) =
        f.lift a • (((⟨j, hjc⟩ : C(O, K)).comp w) * fiberIndicator q a) by
      ext x; simp only [ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul]; ring,
      ← AbstractMeasure.coe_toCLMEquiv, map_smul, smul_eq_mul, AbstractMeasure.coe_toCLMEquiv]
  rw [hf_sum, hL₁_sum, hL₂_sum]
  exact Finset.sum_congr rfl fun a _ ↦ congrArg (f.lift a * ·) (h_atom a)

/-- Integrating $u \mapsto j(u)\,g(u)$ against the unit-group measure
`restrictUnits (inverseWeight μ)` equals integrating the zero-extension of $g$ against the
coefficient-extended ambient measure $\mu$. -/
theorem extendCoefficients_restrictUnits_inverseWeight {p : ℕ} [Fact p.Prime] {K : Type*}
    [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
    (j : ℤ_[p] →+* K) (hj : ∀ a, ‖j a‖ ≤ 1) (hjc : Continuous j)
    (μ : D(ℤ_[p], ℤ_[p])) (g : C(ℤ_[p]ˣ, K)) :
    let gExt : C(ℤ_[p], K) :=
      zeroExtendClopen K (PadicInt.unitsClopen p) (g.comp (PadicInt.unitsHomeomorphIsUnit p).symm)
    let hUnit : C(ℤ_[p]ˣ, K) :=
      ⟨fun u ↦ j (u : ℤ_[p]) * g u,
        (hjc.comp Units.continuous_val).mul g.continuous⟩
    AbstractMeasure.extendCoefficients j hj
        (AbstractMeasure.restrictUnits (AbstractMeasure.inverseWeight μ)) hUnit =
      AbstractMeasure.extendCoefficients j hj μ gExt := by
  intro gExt hUnit
  let hExt : C(ℤ_[p], K) :=
    zeroExtendClopen K (PadicInt.unitsClopen p) (hUnit.comp (PadicInt.unitsHomeomorphIsUnit p).symm)
  have hcomp : hUnit = hExt.comp ⟨Units.val, Units.continuous_val⟩ := by
    ext u
    have hu_mem : (u : ℤ_[p]) ∈ PadicInt.unitsClopen p :=
      (PadicInt.mem_unitsClopen p).mpr u.isUnit
    change hUnit u = zeroExtendClopen K (PadicInt.unitsClopen p)
      (hUnit.comp (PadicInt.unitsHomeomorphIsUnit p).symm) (u : ℤ_[p])
    rw [zeroExtendClopen_apply_mem _ _ hu_mem]
    change hUnit u = hUnit ((PadicInt.unitsHomeomorphIsUnit p).symm ⟨u, hu_mem⟩)
    congr 1
    apply Units.ext
    rw [PadicInt.unitsHomeomorphIsUnit_symm_apply]
  have hunit_rest : AbstractMeasure.unitRestriction (AbstractMeasure.inverseWeight μ) =
      AbstractMeasure.inverseWeight μ :=
    (AbstractMeasure.unitRestriction_eq_self_iff_restrictMultiples_eq_zero _).mpr
      (AbstractMeasure.restrictMultiples_inverseWeight μ)
  rw [hcomp, ← AbstractMeasure.map_apply, ← AbstractMeasure.extendCoefficients_map,
    AbstractMeasure.map_unitsVal_restrictUnits, hunit_rest,
    AbstractMeasure.inverseWeight_eq_weight, extendCoefficients_weight j hj hjc]
  congr 1
  ext x
  rw [ContinuousMap.mul_apply, ContinuousMap.comp_apply, coe_mk, AbstractMeasure.ringInverse_apply]
  change j (Ring.inverse x) * hExt x = gExt x
  by_cases hx : IsUnit x
  · lift x to ℤ_[p]ˣ using hx
    have hx_mem : (x : ℤ_[p]) ∈ PadicInt.unitsClopen p :=
      (PadicInt.mem_unitsClopen p).mpr x.isUnit
    rw [Ring.inverse_unit]
    rw [show hExt (x : ℤ_[p]) = hUnit x by
        change zeroExtendClopen K (PadicInt.unitsClopen p)
          (hUnit.comp (PadicInt.unitsHomeomorphIsUnit p).symm) (x : ℤ_[p]) = hUnit x
        rw [zeroExtendClopen_apply_mem _ _ hx_mem]
        change hUnit ((PadicInt.unitsHomeomorphIsUnit p).symm ⟨x, hx_mem⟩) = hUnit x
        congr 1
        apply Units.ext
        rw [PadicInt.unitsHomeomorphIsUnit_symm_apply],
      show gExt (x : ℤ_[p]) = g x by
        change zeroExtendClopen K (PadicInt.unitsClopen p)
          (g.comp (PadicInt.unitsHomeomorphIsUnit p).symm) (x : ℤ_[p]) = g x
        rw [zeroExtendClopen_apply_mem _ _ hx_mem]
        change g ((PadicInt.unitsHomeomorphIsUnit p).symm ⟨x, hx_mem⟩) = g x
        congr 1
        apply Units.ext
        rw [PadicInt.unitsHomeomorphIsUnit_symm_apply]]
    dsimp only [hUnit, coe_mk]
    rw [← mul_assoc, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, one_mul]
  · have hx_nmem : x ∉ PadicInt.unitsClopen p := by
      simpa only [PadicInt.mem_unitsClopen] using hx
    rw [Ring.inverse_non_unit x hx, map_zero, zero_mul]
    change (0 : K) = zeroExtendClopen K (PadicInt.unitsClopen p)
      (g.comp (PadicInt.unitsHomeomorphIsUnit p).symm) x
    rw [zeroExtendClopen_apply_not_mem _ _ hx_nmem]

/-- Promotes a natural number `a` with `¬ p ∣ a` to a `p`-adic unit `ℤ_[p]ˣ`. -/
def natUnit {p : ℕ} [Fact p.Prime] {a : ℕ} (ha : ¬ p ∣ a) : ℤ_[p]ˣ :=
  ((PadicInt.isUnit_natCast_iff (p := p)).mpr ha).unit

/-- The underlying `p`-adic integer of `natUnit ha` is `(a : ℤ_[p])`. -/
@[simp, grind =]
theorem val_natUnit {p : ℕ} [Fact p.Prime] {a : ℕ} (ha : ¬ p ∣ a) :
    ((natUnit ha : ℤ_[p]ˣ) : ℤ_[p]) = a :=
  IsUnit.unit_spec _

private lemma two_ne_zero_of_normedAlgebra_padic {p : ℕ} [Fact p.Prime] {K : Type*}
    [NormedField K] [NormedAlgebra ℚ_[p] K] : (2 : K) ≠ 0 := by
  have hchar : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  exact two_ne_zero

private lemma sum_Icc_one_pow_eq_sum_range {M : Type*} [AddCommMonoid M] {p : ℕ} (hp : 0 < p)
    {n : ℕ} (f : ℕ → M) (hf0 : f 0 = 0) (hfp : f (p ^ n) = 0) :
    ∑ a ∈ Finset.Icc 1 (p ^ n), f a = ∑ a ∈ Finset.range (p ^ n), f a := by
  have hpow : 1 ≤ p ^ n := Nat.one_le_pow n p hp
  have hIco_range : insert 0 (Finset.Ico 1 (p ^ n)) = Finset.range (p ^ n) := by
    ext a
    simp only [Finset.mem_insert, Finset.mem_Ico, Finset.mem_range]
    omega
  have hIco_Icc : insert (p ^ n) (Finset.Ico 1 (p ^ n)) = Finset.Icc 1 (p ^ n) := by
    ext a
    simp only [Finset.mem_insert, Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [← hIco_Icc, Finset.sum_insert (by simp), hfp, zero_add,
    ← hIco_range, Finset.sum_insert (by simp), hf0, zero_add]

/-- Riemann-sum Dirichlet limit for the Kubota--Leopoldt numerator at $c = 2$:
for any continuous character $\kappa : \mathbb{Z}_p^\times \to_t^* K$ into a complete ultrametric
nontrivially normed $\mathbb{Q}_p$-algebra field $K$,
$\sum_{a=1,\, p \nmid a}^{p^n} \frac{(-1)^a}{2} a^{-1} \kappa(a)$ converges to
$\kappa.\mathrm{extendedCharacterRingHom}(\lambda_2)$. -/
theorem tendsto_dirichlet_sum_kubotaLeopoldtNumerator_two {p : ℕ} [hp : Fact p.Prime]
    (hp2 : p ≠ 2) {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] (κ : ℤ_[p]ˣ →ₜ* K) :
    Tendsto (fun n : ℕ ↦ ∑ a ∈ Finset.Icc 1 (p ^ n),
        if h : ¬ p ∣ a then ((-1 : K) ^ a / 2) * (a : K)⁻¹ * κ (natUnit h) else 0)
      atTop
      (𝓝 (κ.extendedCharacterRingHom (TauCeti.padicIntAlgebraMap p K)
        TauCeti.norm_padicIntAlgebraMap_le_one
        (AbstractMeasure.kubotaLeopoldtNumerator (PadicInt.intUnit (two_not_dvd hp2))))) := by
  let μ : D(ℤ_[p], ℤ_[p]) := PadicInt.bernoulliRegMeasure p hp2 1 2 (two_not_dvd hp2)
  let g : C(ℤ_[p]ˣ, K) :=
    ⟨fun u ↦ TauCeti.padicIntAlgebraMap p K ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * κ u,
      (TauCeti.continuous_padicIntAlgebraMap.comp (Units.continuous_val.comp continuous_inv)).mul
        κ.continuous⟩
  let gExt : C(ℤ_[p], K) :=
    zeroExtendClopen K (PadicInt.unitsClopen p) (g.comp (PadicInt.unitsHomeomorphIsUnit p).symm)
  let hUnit : C(ℤ_[p]ˣ, K) :=
    ⟨fun u ↦ TauCeti.padicIntAlgebraMap p K (u : ℤ_[p]) * g u,
      (TauCeti.continuous_padicIntAlgebraMap.comp Units.continuous_val).mul g.continuous⟩
  have hhUnit : hUnit = (κ : C(ℤ_[p]ˣ, K)) := by
    ext u
    dsimp only [hUnit, g, ContinuousMap.coe_mk]
    rw [← mul_assoc, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, one_mul]
  have hκ_eq :
      κ.extendedCharacterRingHom (TauCeti.padicIntAlgebraMap p K)
          TauCeti.norm_padicIntAlgebraMap_le_one
          (AbstractMeasure.kubotaLeopoldtNumerator (PadicInt.intUnit (two_not_dvd hp2))) =
        AbstractMeasure.extendCoefficients (TauCeti.padicIntAlgebraMap p K)
          TauCeti.norm_padicIntAlgebraMap_le_one μ gExt := by
    have hstep := extendCoefficients_restrictUnits_inverseWeight (TauCeti.padicIntAlgebraMap p K)
      TauCeti.norm_padicIntAlgebraMap_le_one TauCeti.continuous_padicIntAlgebraMap
      (PadicInt.bernoulliRegMeasure p hp2 1 2 (two_not_dvd hp2)) g
    dsimp only at hstep
    dsimp only [hUnit] at hhUnit
    rw [hhUnit] at hstep
    dsimp only [μ]
    rw [ContinuousMonoidHom.extendedCharacterRingHom_apply κ,
      AbstractMeasure.kubotaLeopoldtNumerator_def,
      ← PadicInt.bernoulliRegMeasure_one_eq_mazur hp2 2 (two_not_dvd hp2)]
    dsimp only [gExt]
    exact hstep
  rw [hκ_eq]
  have hlim := AbstractMeasure.tendsto_sum_fiberIndicator_of_opNorm_le_one
    (AbstractMeasure.extendCoefficients (TauCeti.padicIntAlgebraMap p K)
      TauCeti.norm_padicIntAlgebraMap_le_one μ)
    (AbstractMeasure.norm_toCLMEquiv_extendCoefficients_le _ _ _) gExt
  refine hlim.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  symm
  have hterm (a : ℕ) (ha : a ∈ Finset.range (p ^ n)) :
      gExt (a : ℤ_[p]) * AbstractMeasure.extendCoefficients (TauCeti.padicIntAlgebraMap p K)
          TauCeti.norm_padicIntAlgebraMap_le_one μ
          (fiberIndicator ⟨PadicInt.toZModPow n, PadicInt.continuous_toZModPow n⟩
            (a : ZMod (p ^ n))) =
        if h : ¬ p ∣ a then ((-1 : K) ^ a / 2) * (a : K)⁻¹ * κ (natUnit h) else 0 := by
    by_cases h : ¬ p ∣ a
    · have ha_mem : (a : ℤ_[p]) ∈ PadicInt.unitsClopen p :=
        (PadicInt.mem_unitsClopen p).mpr ((PadicInt.isUnit_natCast_iff (p := p)).mpr h)
      have hsymm : (PadicInt.unitsHomeomorphIsUnit p).symm ⟨(a : ℤ_[p]), ha_mem⟩ = natUnit h := by
        apply Units.ext
        rw [PadicInt.unitsHomeomorphIsUnit_symm_apply, val_natUnit]
      have hg_val : gExt (a : ℤ_[p]) = (a : K)⁻¹ * κ (natUnit h) := by
        change zeroExtendClopen K (PadicInt.unitsClopen p)
          (g.comp (PadicInt.unitsHomeomorphIsUnit p).symm) (a : ℤ_[p]) = (a : K)⁻¹ * κ (natUnit h)
        rw [zeroExtendClopen_apply_mem _ _ ha_mem, ContinuousMap.comp_apply]
        dsimp only [g, ContinuousMap.coe_mk]
        rw [hsymm]
        congr 1
        refine eq_inv_of_mul_eq_one_right ?_
        have hj_nat : TauCeti.padicIntAlgebraMap p K (natUnit h : ℤ_[p]) = (a : K) := by
          rw [val_natUnit h, map_natCast]
        have hmul : (a : K) * TauCeti.padicIntAlgebraMap p K (((natUnit h)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) =
            1 := by
          rw [← hj_nat, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
        exact hmul
      have hmeas : AbstractMeasure.extendCoefficients (TauCeti.padicIntAlgebraMap p K)
          TauCeti.norm_padicIntAlgebraMap_le_one μ
          (fiberIndicator ⟨PadicInt.toZModPow n, PadicInt.continuous_toZModPow n⟩
            (a : ZMod (p ^ n))) = (-1 : K) ^ a / 2 := by
        rw [← AbstractMeasure.finiteProjection_apply,
          AbstractMeasure.finiteProjection_extendCoefficients, Finsupp.mapRange_apply,
          AbstractMeasure.finiteProjection_apply]
        have h2 : (2 : ℤ_[p]) * μ (fiberIndicator
            ⟨PadicInt.toZModPow n, PadicInt.continuous_toZModPow n⟩ (a : ZMod (p ^ n))) =
            (-1 : ℤ_[p]) ^ a := by
          have hsmul := congrArg (fun ν : D(ℤ_[p], ℤ_[p]) ↦
            ν (fiberIndicator ⟨PadicInt.toZModPow n, PadicInt.continuous_toZModPow n⟩
              (a : ZMod (p ^ n)))) (two_smul_bernoulliRegMeasure_two hp2)
          dsimp only [μ]
          change (2 : ℤ_[p]) * PadicInt.bernoulliRegMeasure p hp2 1 2 (two_not_dvd hp2)
              (fiberIndicator ⟨PadicInt.toZModPow n, PadicInt.continuous_toZModPow n⟩
                (a : ZMod (p ^ n))) = _ at hsmul
          rw [hsmul, alternatingMeasure_fiberIndicator,
            ZMod.val_natCast_of_lt (Finset.mem_range.mp ha)]
        have hj2 := congrArg (TauCeti.padicIntAlgebraMap p K) h2
        rw [map_mul, map_ofNat, map_pow, map_neg, map_one] at hj2
        exact eq_div_of_mul_eq (two_ne_zero_of_normedAlgebra_padic (p := p))
          (by rw [mul_comm]; exact hj2)
      split_ifs
      rw [hg_val, hmeas]
      ring
    · have ha_nmem : (a : ℤ_[p]) ∉ PadicInt.unitsClopen p := by
        rw [PadicInt.mem_unitsClopen, PadicInt.isUnit_natCast_iff]
        exact h
      dsimp only [gExt]
      split_ifs with h'
      · rw [zeroExtendClopen_apply_not_mem _ _ ha_nmem, zero_mul]
      · exact absurd h' h
  rw [Finset.sum_congr rfl hterm]
  refine sum_Icc_one_pow_eq_sum_range hp.out.pos _ ?_ ?_
  · split_ifs with h0
    · rfl
    · exact absurd (dvd_zero p) h0
  · split_ifs with hp0
    · rfl
    · exact absurd (dvd_pow_self p (by omega : n ≠ 0)) hp0

end RiemannSums

end Papers.arxiv_2012_15271
