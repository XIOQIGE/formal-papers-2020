module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Patrick Moss and Tom Ward,
"Fibonacci along even powers is (almost) realizable", arXiv:2011.13068 (v1),
https://arxiv.org/abs/2011.13068 (published in Fibonacci Quarterly 60 (2022),
no. 1, 40-47). Original paper copyright (c) 2020 Patrick Moss and Tom Ward,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import PaperLib.Dynamics.FixedPoints.DoldCongruence
public import PaperLib.Dynamics.HyperbolicMarkovCoding.MarkovShift
public import PaperLib.NumberTheory.LehmerSequence.LucasBridge
public import Mathlib.Data.Nat.Fib.Basic

import Mathlib.Data.Nat.Factorization.Root
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Dynamical Realizability, Monomial Time-Changes, and Fibonacci–Lucas Obstructions

This module formalizes Section 1, the Lucas congruence (`\label{Wall11}`), Puri's growth-rate sign
criterion (`\label{lemmaYashGrowthRateThing}`), and the monomial time-change preservation theorem of
Jaidee, Moss, and Ward in Patrick Moss and Tom Ward, *Fibonacci along even powers is (almost)
realizable* (`arXiv:2011.13068v1`, https://arxiv.org/abs/2011.13068), under standard Lean axioms.

## Main declarations

- **Dynamical realizability and the Dold–Puri–Ward characterization**:
  - `Dynamics.IsRealizable`, `Dynamics.isRealizable_def`, `Dynamics.isRealizable_iff`,
    `Dynamics.isRealizable_iff_isPeriodicPt`.
  - `Dynamics.isRealizable_iff_isDoldCongruent_and_nonneg`, `Dynamics.isRealizable_iff_exists`.
  - `Dynamics.IsRealizable.isDoldCongruent`, `Dynamics.IsRealizable.moebiusDivisorSum_nonneg`,
    `Dynamics.IsRealizable.nonneg`, `Dynamics.isRealizable_zero`, `Dynamics.IsRealizable.add`,
    `Dynamics.IsRealizable.nsmul`, `Dynamics.IsRealizable.mul_nonneg`,
    `Dynamics.moebiusDivisorSum_prime`.
- **Monomial time-change preservation and Puri's growth-rate sign criterion**:
  - `Dynamics.IsRealizable.comp_pow`.
  - `Dynamics.moebius_sum_nonneg_of_growth`, `Dynamics.moebiusDivisorSum_nonneg_of_growth`.
- **Companion Lucas sequence and the golden-mean topological Markov shift**:
  - `Nat.lucas`, `Nat.lucas_def`, `Nat.lucas_zero`, `Nat.lucas_one`, `Nat.lucas_add_two`,
    `Nat.lucas_two`, `Nat.lucas_three`, `Nat.lucas_add_one_eq_fib_add_fib`,
    `Nat.fib_add_eq_fib_mul_lucas_add`.
  - `Dynamics.trace_pow_transitionMatrix_goldenMeanRel`,
    `Dynamics.finite_fixedPoints_goldenMeanShift`, `Dynamics.ncard_fixedPoints_goldenMeanShift`,
    `Dynamics.isRealizable_lucas`, `Nat.lucas_prime_modEq_one`.
- **Fibonacci Legendre congruence, infinitely many prime denominators, and Puri–Ward uniqueness**:
  - `lucasSeqInt_one_neg_one`, `Nat.Prime.dvd_fib_sub_legendreSym_five`,
    `Nat.Prime.fib_modEq_neg_one_of_mod_five`.
  - `Dynamics.den_doldExponent_prime_of_not_dvd`,
    `Dynamics.den_doldExponent_fib_of_prime_mod_five`,
    `Nat.infinite_setOf_prime_odd_mod_five`,
    `Dynamics.infinite_primes_dvd_den_doldExponent_fib`,
    `Dynamics.not_isDoldCongruent_fib`, `Dynamics.not_isRealizable_fib`.
  - `Dynamics.fibRecSeq`, `Dynamics.fibRecSeq_def`, `Dynamics.fibRecSeq_zero`,
    `Dynamics.fibRecSeq_one`, `Dynamics.fibRecSeq_add_two`, `Dynamics.fibRecSeq_two`,
    `Dynamics.two_mul_fibRecSeq`, `Dynamics.fibRecSeq_three_mul`,
    `Dynamics.isDoldCongruent_fibRecSeq_iff`, `Dynamics.isRealizable_fibRecSeq_iff`,
    `Dynamics.not_isRealizable_fibRecSeq_neg_one_neg_three`.

## Source correspondence

- Section 1 (`main.tex`, lines 97–116): `Nat.lucas`, `Nat.lucas_add_one_eq_fib_add_fib`,
  `Dynamics.trace_pow_transitionMatrix_goldenMeanRel`,
  `Dynamics.finite_fixedPoints_goldenMeanShift`, `Dynamics.ncard_fixedPoints_goldenMeanShift`,
  `Dynamics.isRealizable_lucas`.
- Section 1 (`main.tex`, lines 117–144, and Section 4 Remark (1), line 675):
  `Dynamics.IsRealizable`, `Dynamics.isRealizable_iff_isDoldCongruent_and_nonneg`,
  `Dynamics.isRealizable_iff_exists`.
- Section 1 (`main.tex`, lines 120–126, Puri–Ward uniqueness): `Dynamics.fibRecSeq`,
  `Dynamics.two_mul_fibRecSeq`, `Dynamics.isDoldCongruent_fibRecSeq_iff`,
  `Dynamics.isRealizable_fibRecSeq_iff`, `Dynamics.not_isRealizable_fibRecSeq_neg_one_neg_three`.
- Section 1, `\label{lemmaInfinitelyManyPrimeDenominators}` (`main.tex`, lines 157–174):
  `lucasSeqInt_one_neg_one`, `Nat.Prime.dvd_fib_sub_legendreSym_five`,
  `Nat.Prime.fib_modEq_neg_one_of_mod_five`, `Dynamics.den_doldExponent_prime_of_not_dvd`,
  `Dynamics.den_doldExponent_fib_of_prime_mod_five`, `Nat.infinite_setOf_prime_odd_mod_five`,
  `Dynamics.infinite_primes_dvd_den_doldExponent_fib`, `Dynamics.not_isDoldCongruent_fib`,
  `Dynamics.not_isRealizable_fib`.
- Section 1 & Section 3 (`main.tex`, lines 187–196 and 663–666, Jaidee–Moss–Ward monomial
  time-changes): `Dynamics.IsRealizable.comp_pow`.
- Section 3, `\label{Wall11}` and Fibonacci–Lucas shift (`main.tex`, lines 414–419 and 435):
  `Nat.lucas_prime_modEq_one`, `Nat.fib_add_eq_fib_mul_lucas_add`.
- Section 3, `\label{lemmaYashGrowthRateThing}` (`main.tex`, lines 537–564):
  `Dynamics.moebius_sum_nonneg_of_growth`, `Dynamics.moebiusDivisorSum_nonneg_of_growth`.
-/

public section

namespace Papers.«arxiv_2011_13068»

namespace Dynamics

open _root_.Dynamics

section Realizability

/-- An integer sequence $U : \mathbb{N} \to \mathbb{Z}$ is dynamically realizable if there exists a
type $X$ and a self-map $T : X \to X$ such that for every $n \ge 1$, the fixed-point set of
$T^{[n]}$ is finite and has cardinality $U_n$. -/
@[expose] def IsRealizable (U : ℕ → ℤ) : Prop :=
  ∃ (X : Type) (T : X → X), ∀ n : ℕ, 1 ≤ n →
    (Function.fixedPoints (T^[n])).Finite ∧ ((Function.fixedPoints (T^[n])).ncard : ℤ) = U n

/-- Definitional equality for `Dynamics.IsRealizable`. -/
theorem isRealizable_def (U : ℕ → ℤ) :
    IsRealizable U = ∃ (X : Type) (T : X → X), ∀ n : ℕ, 1 ≤ n →
      (Function.fixedPoints (T^[n])).Finite ∧ ((Function.fixedPoints (T^[n])).ncard : ℤ) = U n :=
  rfl

@[simp, grind =]
theorem isRealizable_iff (U : ℕ → ℤ) :
    IsRealizable U ↔ ∃ (X : Type) (T : X → X), ∀ n : ℕ, 1 ≤ n →
      (Function.fixedPoints (T^[n])).Finite ∧ ((Function.fixedPoints (T^[n])).ncard : ℤ) = U n :=
  Iff.rfl

/-- Periodic-point reformulation of `Dynamics.IsRealizable` in terms of `Function.IsPeriodicPt`. -/
theorem isRealizable_iff_isPeriodicPt (U : ℕ → ℤ) :
    IsRealizable U ↔ ∃ (X : Type) (T : X → X), ∀ n : ℕ, 1 ≤ n →
      {x : X | Function.IsPeriodicPt T n x}.Finite ∧
        ({x : X | Function.IsPeriodicPt T n x}.ncard : ℤ) = U n :=
  Iff.rfl

private lemma moebiusDivisorSum_zero_seq (n : ℕ) : moebiusDivisorSum 0 n = 0 := by
  simp [moebiusDivisorSum_apply]

private lemma moebiusDivisorSum_add (U V : ℕ → ℤ) (n : ℕ) :
    moebiusDivisorSum (U + V) n = moebiusDivisorSum U n + moebiusDivisorSum V n := by
  simp only [moebiusDivisorSum_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma moebiusDivisorSum_sub (U V : ℕ → ℤ) (n : ℕ) :
    moebiusDivisorSum (U - V) n = moebiusDivisorSum U n - moebiusDivisorSum V n := by
  simp only [moebiusDivisorSum_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma moebiusDivisorSum_mul_left (c : ℤ) (U : ℕ → ℤ) (n : ℕ) :
    moebiusDivisorSum (fun d ↦ c * U d) n = c * moebiusDivisorSum U n := by
  rw [moebiusDivisorSum_apply, moebiusDivisorSum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- At any prime $p$, `moebiusDivisorSum U p` equals $U_p - U_1$. -/
theorem moebiusDivisorSum_prime (U : ℕ → ℤ) {p : ℕ} (hp : p.Prime) :
    moebiusDivisorSum U p = U p - U 1 := by
  rw [moebiusDivisorSum_eq_sum_divisors, hp.divisors, Finset.sum_pair hp.ne_one.symm,
    Nat.div_self hp.pos, Nat.div_one, ArithmeticFunction.moebius_apply_one,
    ArithmeticFunction.moebius_apply_prime hp]
  ring

private lemma dvd_ncard_minimalPeriod_set.{u} {X : Type u} (T : X → X) {d : ℕ} (hd : 1 ≤ d)
    (hfin : {x : X | Function.minimalPeriod T x = d}.Finite) :
    d ∣ {x : X | Function.minimalPeriod T x = d}.ncard := by
  let P : Set X := {x : X | Function.minimalPeriod T x = d}
  have hmem_per : ∀ x : P, x.1 ∈ Function.periodicPts T := fun x ↦
    Function.minimalPeriod_pos_iff_mem_periodicPts.mp (x.2.symm ▸ hd)
  have hit_mem : ∀ (x : P) (k : ℕ), T^[k] x.1 ∈ P := fun x k ↦
    (Function.minimalPeriod_apply_iterate (hmem_per x) k).trans x.2
  let rel : P → P → Prop := fun x y ↦ ∃ k < d, T^[k] x.1 = y.1
  have hrel : Equivalence rel := by
    refine ⟨fun x ↦ ⟨0, hd, rfl⟩, ?_, ?_⟩
    · rintro x y ⟨k, hk, hxy⟩
      by_cases hk0 : k = 0
      · exact ⟨0, hd, by simpa [hk0] using hxy.symm⟩
      · refine ⟨d - k, by omega, ?_⟩
        rw [← hxy, ← Function.iterate_add_apply, show d - k + k = d by omega, ← x.2,
          Function.iterate_minimalPeriod]
    · rintro x y z ⟨k₁, _, h1⟩ ⟨k₂, _, h2⟩
      refine ⟨(k₁ + k₂) % d, Nat.mod_lt _ hd, ?_⟩
      have hmod : T^[(k₁ + k₂) % Function.minimalPeriod T x.1] x.1 = T^[k₁ + k₂] x.1 :=
        Function.iterate_mod_minimalPeriod_eq
      rw [x.2] at hmod
      rw [hmod, add_comm k₁ k₂, Function.iterate_add_apply, h1, h2]
  let s : Setoid P := ⟨rel, hrel⟩
  let Φ : Quotient s × Fin d → P := fun p ↦ ⟨T^[p.2.1] (Quotient.out p.1).1, hit_mem _ _⟩
  have hmk : ∀ p : Quotient s × Fin d, Quotient.mk s (Φ p) = p.1 := fun ⟨c, k⟩ ↦
    (@Quotient.sound P s (Quotient.out c) (Φ (c, k)) ⟨k.1, k.2, rfl⟩).symm.trans (Quotient.out_eq c)
  have hinj : Function.Injective Φ := by
    rintro ⟨c₁, k₁⟩ ⟨c₂, k₂⟩ h
    have hc : c₁ = c₂ :=
      (hmk (c₁, k₁)).symm.trans ((congrArg (Quotient.mk s) h).trans (hmk (c₂, k₂)))
    subst hc
    have hk_eq : k₁.1 = k₂.1 :=
      (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
        (by rw [(Quotient.out c₁).2]; exact k₁.2)
        (by rw [(Quotient.out c₁).2]; exact k₂.2)).mp (congrArg Subtype.val h)
    exact Prod.ext rfl (Fin.ext hk_eq)
  have hsurj : Function.Surjective Φ := by
    intro y
    let c : Quotient s := Quotient.mk s y
    obtain ⟨k, hk, hky⟩ : rel (Quotient.out c) y := Quotient.exact (Quotient.out_eq c)
    exact ⟨(c, ⟨k, hk⟩), Subtype.ext hky⟩
  have : Finite P := hfin.to_subtype
  have hcard : P.ncard = Nat.card (Quotient s) * d := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofBijective Φ ⟨hinj, hsurj⟩).symm,
      Nat.card_prod, Nat.card_fin]
  exact ⟨Nat.card (Quotient s), by rw [hcard, mul_comm]⟩

private lemma isDoldCongruent_and_nonneg_of_fixedPoints.{u} {U : ℕ → ℤ} {X : Type u} {T : X → X}
    (hT : ∀ n : ℕ, 1 ≤ n →
      (Function.fixedPoints (T^[n])).Finite ∧ ((Function.fixedPoints (T^[n])).ncard : ℤ) = U n) :
    IsDoldCongruent U ∧ ∀ n : ℕ, 1 ≤ n → 0 ≤ moebiusDivisorSum U n := by
  let P : ℕ → Set X := fun d ↦ {x : X | Function.minimalPeriod T x = d}
  have hP_sub : ∀ d : ℕ, P d ⊆ Function.fixedPoints (T^[d]) := fun d x hx ↦ by
    change Function.IsPeriodicPt T d x
    rw [← hx]
    exact Function.isPeriodicPt_minimalPeriod T x
  have hP_fin : ∀ d : ℕ, 1 ≤ d → (P d).Finite := fun d hd ↦ (hT d hd).1.subset (hP_sub d)
  let o : ℕ → ℤ := fun d ↦ if d = 0 then 0 else ((P d).ncard / d : ℕ)
  have ho_mul : ∀ d : ℕ, 1 ≤ d → (d : ℤ) * o d = ((P d).ncard : ℤ) := fun d hd ↦ by
    have hd0 : d ≠ 0 := by omega
    have hdvd : d ∣ (P d).ncard := dvd_ncard_minimalPeriod_set T hd (hP_fin d hd)
    simp only [o, hd0, ↓reduceIte]
    exact_mod_cast Nat.mul_div_cancel' hdvd
  have hsum : ∀ n : ℕ, 0 < n → divisorLinearSum o n = U n := fun n hn ↦ by
    have hbij : Function.fixedPoints (T^[n]) ≃ Σ d : n.divisors, P d.1 :=
      { toFun := fun x ↦ ⟨⟨Function.minimalPeriod T x.1,
            Nat.mem_divisors.mpr ⟨Function.IsPeriodicPt.minimalPeriod_dvd x.2, hn.ne'⟩⟩,
          ⟨x.1, rfl⟩⟩
        invFun := fun s ↦ ⟨s.2.1, Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr
          (s.2.2.symm ▸ (Nat.mem_divisors.mp s.1.2).1)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨d, hd⟩, ⟨x, hx⟩⟩ ↦ by
          have hxd : Function.minimalPeriod T x = d := hx
          dsimp only
          exact Sigma.ext (Subtype.ext hxd) (by subst hxd; rfl) }
    have hcard : (Function.fixedPoints (T^[n])).ncard = ∑ d ∈ n.divisors, (P d).ncard := by
      have : ∀ a : n.divisors, Finite (P a.1) := fun a ↦
        (hP_fin a.1 (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp a.2).1 hn)).to_subtype
      rw [← Nat.card_coe_set_eq, Nat.card_congr hbij, Nat.card_sigma]
      simp_rw [Nat.card_coe_set_eq]
      exact Finset.sum_coe_sort n.divisors fun d ↦ (P d).ncard
    rw [← (hT n hn).2, hcard, divisorLinearSum_apply, Nat.cast_sum]
    exact Finset.sum_congr rfl fun d hd ↦
      ho_mul d (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hn)
  have hDold : IsDoldCongruent U :=
    (isDoldCongruent_iff_existsUnique_doldExponents U).mpr
      ⟨o, ⟨by simp [o], hsum⟩, fun a ⟨ha0, han⟩ ↦
        divisorLinearSum_injective ha0 (by simp [o]) fun n hn ↦ by rw [han n hn, hsum n hn]⟩
  refine ⟨hDold, fun n hn ↦ ?_⟩
  have hmoeb : moebiusDivisorSum U n = moebiusDivisorSum (divisorLinearSum o) n := by
    rw [moebiusDivisorSum_apply, moebiusDivisorSum_apply]
    exact Finset.sum_congr rfl fun x hx ↦ by
      rw [hsum x.2 (Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hx))]
  rw [hmoeb, moebiusDivisorSum_divisorLinearSum o hn]
  have ho_nonneg : 0 ≤ o n := by
    simp only [o, show n ≠ 0 by omega, ↓reduceIte]
    exact Nat.cast_nonneg _
  exact mul_nonneg (Nat.cast_nonneg n) ho_nonneg

private lemma exists_map_of_isDoldCongruent_and_nonneg.{u} {U : ℕ → ℤ} (hDold : IsDoldCongruent U)
    (hNonneg : ∀ n : ℕ, 1 ≤ n → 0 ≤ moebiusDivisorSum U n) :
    ∃ (X : Type u) (T : X → X), ∀ n : ℕ, 1 ≤ n →
      (Function.fixedPoints (T^[n])).Finite ∧ ((Function.fixedPoints (T^[n])).ncard : ℤ) = U n := by
  let a : ℕ → ℕ := fun d ↦ (doldExponentInt U d).toNat
  have ha_cast : ∀ d : ℕ, 1 ≤ d → (a d : ℤ) = doldExponentInt U d := fun d hd ↦ by
    have hd0 : d ≠ 0 := by omega
    have hge : 0 ≤ doldExponentInt U d := by
      rw [doldExponentInt_of_ne_zero U hd0]
      exact Int.ediv_nonneg (hNonneg d hd) (Nat.cast_nonneg d)
    exact Int.toNat_of_nonneg hge
  let X₀ : Type := Σ d : {d : ℕ // 1 ≤ d}, Fin (a d.1) × ZMod d.1
  let T₀ : X₀ → X₀ := fun ⟨d, i, z⟩ ↦ ⟨d, i, z + 1⟩
  have hT₀_iter : ∀ (n : ℕ) (x : X₀), T₀^[n] x = ⟨x.1, x.2.1, x.2.2 + (n : ZMod x.1.1)⟩ := by
    intro n
    induction n with
    | zero => rintro ⟨d, i, z⟩; simp
    | succ n ih =>
      rintro ⟨d, i, z⟩
      rw [Function.iterate_succ_apply', ih]
      simp [T₀, add_assoc]
  let X : Type u := ULift.{u} X₀
  let T : X → X := fun x ↦ ULift.up (T₀ x.down)
  have hT_iter : ∀ (n : ℕ) (x : X), T^[n] x = ULift.up (T₀^[n] x.down) := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
  refine ⟨X, T, fun n hn ↦ ?_⟩
  let e : Function.fixedPoints (T^[n]) ≃ Σ d : n.divisors, Fin (a d.1) × ZMod d.1 :=
    { toFun := fun ⟨⟨⟨d, hd⟩, i, z⟩, hx⟩ ↦
        ⟨⟨d, Nat.mem_divisors.mpr ⟨by
            have hx' : T^[n] (ULift.up ⟨⟨d, hd⟩, i, z⟩) = ULift.up ⟨⟨d, hd⟩, i, z⟩ := hx
            rw [hT_iter] at hx'
            have hx0 : T₀^[n] ⟨⟨d, hd⟩, i, z⟩ = ⟨⟨d, hd⟩, i, z⟩ := congrArg ULift.down hx'
            rw [hT₀_iter] at hx0
            have hz : z + (n : ZMod d) = z := by
              injection hx0 with _ hpair; injection hpair with _ hz
            have hn0 : (n : ZMod d) = 0 := by simpa using hz
            exact (ZMod.natCast_eq_zero_iff n d).mp hn0,
          by omega⟩⟩, i, z⟩
      invFun := fun ⟨⟨d, hd⟩, i, z⟩ ↦
        ⟨ULift.up ⟨⟨d, Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hn⟩, i, z⟩, by
          change T^[n] _ = _
          rw [hT_iter, hT₀_iter]
          simp [(ZMod.natCast_eq_zero_iff n d).mpr (Nat.mem_divisors.mp hd).1]⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl }
  have : ∀ d : n.divisors, NeZero d.1 := fun d ↦
    ⟨(Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp d.2).1 hn).ne'⟩
  have : ∀ d : n.divisors, Finite (ZMod d.1) := fun _ ↦ inferInstance
  have : ∀ d : n.divisors, Finite (Fin (a d.1) × ZMod d.1) := fun _ ↦ inferInstance
  have hfin_fp : (Function.fixedPoints (T^[n])).Finite :=
    Set.finite_coe_iff.mp (Finite.of_equiv _ e.symm)
  refine ⟨hfin_fp, ?_⟩
  have hcard : (Function.fixedPoints (T^[n])).ncard = ∑ d ∈ n.divisors, d * a d := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_sigma]
    have hterm : ∀ d : n.divisors, Nat.card (Fin (a d.1) × ZMod d.1) = d.1 * a d.1 := fun d ↦ by
      rw [Nat.card_prod, Nat.card_fin, Nat.card_zmod, mul_comm]
    simp_rw [hterm]
    exact Finset.sum_coe_sort n.divisors fun d ↦ d * a d
  rw [hcard, Nat.cast_sum, ← divisorLinearSum_doldExponentInt hDold hn, divisorLinearSum_apply]
  exact Finset.sum_congr rfl fun d hd ↦ by
    push_cast
    rw [ha_cast d (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hn)]

/-- **Dold–Puri–Ward Realizability Characterization**: an integer sequence $U : \mathbb{N} \to
\mathbb{Z}$ is dynamically realizable if and only if $U$ satisfies the Dold congruences and
$\sum_{d \mid n} \mu(n / d) U_d \ge 0$ for every $n \ge 1$. -/
theorem isRealizable_iff_isDoldCongruent_and_nonneg (U : ℕ → ℤ) :
    IsRealizable U ↔ IsDoldCongruent U ∧ ∀ n : ℕ, 1 ≤ n → 0 ≤ moebiusDivisorSum U n :=
  ⟨fun ⟨_, _, hT⟩ ↦ isDoldCongruent_and_nonneg_of_fixedPoints hT,
   fun ⟨hD, hN⟩ ↦ exists_map_of_isDoldCongruent_and_nonneg.{0} hD hN⟩

/-- Universe independence of `Dynamics.IsRealizable`: realizability in `Type` is equivalent to
realizability in `Type u` for any universe `u`. -/
theorem isRealizable_iff_exists.{u} (U : ℕ → ℤ) :
    IsRealizable U ↔ ∃ (X : Type u) (T : X → X), ∀ n : ℕ, 1 ≤ n →
      (Function.fixedPoints (T^[n])).Finite ∧ ((Function.fixedPoints (T^[n])).ncard : ℤ) = U n :=
  ⟨fun hU ↦
    let ⟨hD, hN⟩ := (isRealizable_iff_isDoldCongruent_and_nonneg U).mp hU
    exists_map_of_isDoldCongruent_and_nonneg.{u} hD hN,
   fun ⟨_, _, hT⟩ ↦
    (isRealizable_iff_isDoldCongruent_and_nonneg U).mpr
      (isDoldCongruent_and_nonneg_of_fixedPoints hT)⟩

/-- Every realizable sequence satisfies the Dold congruences. -/
theorem IsRealizable.isDoldCongruent {U : ℕ → ℤ} (hU : IsRealizable U) : IsDoldCongruent U :=
  ((isRealizable_iff_isDoldCongruent_and_nonneg U).mp hU).1

/-- Every realizable sequence satisfies $\sum_{d \mid n} \mu(n / d) U_d \ge 0$ for all $n \ge 1$. -/
theorem IsRealizable.moebiusDivisorSum_nonneg {U : ℕ → ℤ} (hU : IsRealizable U) {n : ℕ}
    (hn : 1 ≤ n) : 0 ≤ moebiusDivisorSum U n :=
  ((isRealizable_iff_isDoldCongruent_and_nonneg U).mp hU).2 n hn

/-- Every realizable sequence is non-negative at all positive indices $n \ge 1$. -/
theorem IsRealizable.nonneg {U : ℕ → ℤ} (hU : IsRealizable U) {n : ℕ} (hn : 1 ≤ n) : 0 ≤ U n := by
  obtain ⟨X, T, hT⟩ := hU
  rw [← (hT n hn).2]
  exact Nat.cast_nonneg _

/-- The identically zero sequence is realizable (witnessed by the empty dynamical system). -/
theorem isRealizable_zero : IsRealizable 0 := by
  rw [isRealizable_iff_isDoldCongruent_and_nonneg]
  exact ⟨isDoldCongruent_const 0, fun n _ ↦ by rw [moebiusDivisorSum_zero_seq]⟩

/-- Pointwise addition preserves dynamical realizability. -/
theorem IsRealizable.add {U V : ℕ → ℤ} (hU : IsRealizable U) (hV : IsRealizable V) :
    IsRealizable (U + V) := by
  rw [isRealizable_iff_isDoldCongruent_and_nonneg]
  refine ⟨(isDoldCongruent_iff _).mpr fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · rw [moebiusDivisorSum_add]
    exact dvd_add ((isDoldCongruent_iff U).mp hU.isDoldCongruent n hn)
      ((isDoldCongruent_iff V).mp hV.isDoldCongruent n hn)
  · rw [moebiusDivisorSum_add]
    exact add_nonneg (hU.moebiusDivisorSum_nonneg hn) (hV.moebiusDivisorSum_nonneg hn)

/-- Multiplication by a non-negative integer preserves dynamical realizability. -/
theorem IsRealizable.mul_nonneg {U : ℕ → ℤ} (hU : IsRealizable U) {c : ℤ} (hc : 0 ≤ c) :
    IsRealizable (fun n ↦ c * U n) := by
  rw [isRealizable_iff_isDoldCongruent_and_nonneg]
  refine ⟨(isDoldCongruent_iff _).mpr fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · rw [moebiusDivisorSum_mul_left]
    exact dvd_mul_of_dvd_right ((isDoldCongruent_iff U).mp hU.isDoldCongruent n hn) c
  · rw [moebiusDivisorSum_mul_left]
    exact _root_.mul_nonneg hc (hU.moebiusDivisorSum_nonneg hn)

/-- Natural-number scalar multiplication preserves dynamical realizability. -/
theorem IsRealizable.nsmul {U : ℕ → ℤ} (hU : IsRealizable U) (c : ℕ) : IsRealizable (c • U) := by
  have heq : c • U = fun n ↦ (c : ℤ) * U n := funext fun n ↦ by simp
  rw [heq]
  exact hU.mul_nonneg (Nat.cast_nonneg c)

end Realizability

section TimeChangeAndGrowth

private lemma ceilRoot_dvd_self {k c : ℕ} (hk : 1 ≤ k) : Nat.ceilRoot k c ∣ c := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hk0 : k ≠ 0 := by omega
  rw [← Nat.factorization_le_iff_dvd (Nat.ceilRoot_ne_zero.mpr ⟨hk0, hc⟩) hc,
    Nat.factorization_ceilRoot, Finsupp.le_def]
  intro p
  change c.factorization p ⌈/⌉ k ≤ c.factorization p
  rw [Nat.ceilDiv_eq_add_pred_div]
  set e := c.factorization p
  rcases eq_or_ne e 0 with he | he
  · rw [he, zero_add]
    exact (Nat.div_eq_of_lt (by omega : k - 1 < k)).le
  · have hle : e + k - 1 ≤ e * k := by
      have he1 : 1 ≤ e := by omega
      have hek1 : 1 ≤ e + k := by omega
      have hprod : 0 ≤ (e - 1) * (k - 1) := Nat.zero_le _
      zify [he1, hk, hek1] at hprod ⊢
      nlinarith
    exact (Nat.div_le_div_right hle).trans (by rw [Nat.mul_div_cancel _ hk])

private lemma sum_divisors_filter_dvd_moebius {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) (hrn : r ∣ n) :
    ∑ d ∈ n.divisors with r ∣ d, ArithmeticFunction.moebius (n / d) =
      if r = n then 1 else 0 := by
  let m : ℕ := n / r
  have hrm : r * m = n := Nat.mul_div_cancel' hrn
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn hrn) hr
  have hbij : ∑ d ∈ n.divisors with r ∣ d, ArithmeticFunction.moebius (n / d) =
      ∑ e ∈ m.divisors, ArithmeticFunction.moebius (m / e) := by
    refine Finset.sum_nbij' (fun d ↦ d / r) (fun e ↦ r * e) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdn, e, rfl⟩
      rw [Nat.mul_div_cancel_left e hr, Nat.mem_divisors]
      refine ⟨?_, hm_pos.ne'⟩
      have hd_le := (Nat.mem_divisors.mp hdn).1
      rwa [← hrm, mul_dvd_mul_iff_left (by omega : r ≠ 0)] at hd_le
    · intro e he
      rw [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨hrm ▸ mul_dvd_mul_left r (Nat.mem_divisors.mp he).1, by omega⟩, dvd_mul_right r e⟩
    · intro d hd
      exact Nat.mul_div_cancel' (Finset.mem_filter.mp hd).2
    · intro e _
      exact Nat.mul_div_cancel_left e hr
    · intro d hd
      have hrd : r * (d / r) = d := Nat.mul_div_cancel' (Finset.mem_filter.mp hd).2
      conv_lhs => rw [← hrm, ← hrd]
      rw [Nat.mul_div_mul_left _ _ hr]
  have hswap : ∑ e ∈ m.divisors, ArithmeticFunction.moebius (m / e) =
      ∑ d ∈ m.divisors, ArithmeticFunction.moebius d := by
    rw [← Nat.sum_divisorsAntidiagonal' (f := fun x _ ↦ ArithmeticFunction.moebius x),
      Nat.sum_divisorsAntidiagonal (f := fun x _ ↦ ArithmeticFunction.moebius x)]
  have hzeta : ∑ d ∈ m.divisors, ArithmeticFunction.moebius d = if m = 1 then 1 else 0 := by
    have hmul : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) m =
        (1 : ArithmeticFunction ℤ) m := by
      rw [ArithmeticFunction.moebius_mul_coe_zeta]
    rwa [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hmul
  have hm1_iff : m = 1 ↔ r = n :=
    ⟨fun hm1 ↦ by rw [← hrm, hm1, mul_one], fun hr_eq ↦ by subst hr_eq; exact Nat.div_self hr⟩
  rw [hbij, hswap, hzeta]
  by_cases h : m = 1
  · rw [ite_eq_left h, ite_eq_left (hm1_iff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt hm1_iff.mpr h)]

private lemma moebiusDivisorSum_comp_pow_eq {U : ℕ → ℤ} (hDold : IsDoldCongruent U) {k n : ℕ}
    (hk : 1 ≤ k) (hn : 1 ≤ n) :
    moebiusDivisorSum (fun m ↦ U (m ^ k)) n =
      ∑ c ∈ (n ^ k).divisors with Nat.ceilRoot k c = n, (c : ℤ) * doldExponentInt U c := by
  let a := doldExponentInt U
  have hk0 : k ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hnk_pos : 0 < n ^ k := pow_pos hn k
  have hU_pow : ∀ d ∈ n.divisors, U (d ^ k) =
      ∑ c ∈ (n ^ k).divisors, if Nat.ceilRoot k c ∣ d then (c : ℤ) * a c else 0 := by
    intro d hd
    have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hn
    have hdk_pos : 0 < d ^ k := pow_pos hd_pos k
    rw [← divisorLinearSum_doldExponentInt hDold hdk_pos, divisorLinearSum_apply]
    rw [← Finset.sum_filter (s := (n ^ k).divisors),
      show (n ^ k).divisors.filter (fun c ↦ Nat.ceilRoot k c ∣ d) = (d ^ k).divisors by
        ext c
        rw [Finset.mem_filter, Nat.mem_divisors, Nat.mem_divisors,
          ← Nat.dvd_pow_iff_ceilRoot_dvd hk0]
        exact ⟨fun ⟨_, h⟩ ↦ ⟨h, hdk_pos.ne'⟩,
          fun ⟨h, _⟩ ↦ ⟨⟨h.trans (pow_dvd_pow_of_dvd hd_dvd k), hnk_pos.ne'⟩, h⟩⟩]
  rw [moebiusDivisorSum_eq_sum_divisors,
    Finset.sum_congr rfl fun d hd ↦ by rw [hU_pow d hd, Finset.mul_sum], Finset.sum_comm,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hc_dvd : c ∣ n ^ k := (Nat.mem_divisors.mp hc).1
  have hc_pos : 0 < c := Nat.pos_of_dvd_of_pos hc_dvd hnk_pos
  have hr_dvd : Nat.ceilRoot k c ∣ n := (Nat.dvd_pow_iff_ceilRoot_dvd hk0).mp hc_dvd
  have hr_pos : 1 ≤ Nat.ceilRoot k c :=
    Nat.pos_of_ne_zero (Nat.ceilRoot_ne_zero.mpr ⟨hk0, hc_pos.ne'⟩)
  have hinner : ∑ d ∈ n.divisors,
      ArithmeticFunction.moebius (n / d) * (if Nat.ceilRoot k c ∣ d then (c : ℤ) * a c else 0) =
      ((c : ℤ) * a c) *
        ∑ d ∈ n.divisors with Nat.ceilRoot k c ∣ d, ArithmeticFunction.moebius (n / d) := by
    rw [Finset.mul_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun d _ ↦ by split_ifs <;> ring
  rw [hinner, sum_divisors_filter_dvd_moebius hr_pos hn hr_dvd]
  split_ifs <;> ring

/-- **Jaidee–Moss–Ward Monomial Time-Change Preservation**: if $U : \mathbb{N} \to \mathbb{Z}$ is
dynamically realizable and $k \ge 1$, then $n \mapsto U(n^k)$ is dynamically realizable. -/
theorem IsRealizable.comp_pow {U : ℕ → ℤ} (hU : IsRealizable U) {k : ℕ} (hk : 1 ≤ k) :
    IsRealizable (fun n ↦ U (n ^ k)) := by
  rw [isRealizable_iff_isDoldCongruent_and_nonneg]
  have hDold := hU.isDoldCongruent
  refine ⟨(isDoldCongruent_iff _).mpr fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · rw [moebiusDivisorSum_comp_pow_eq hDold hk hn]
    refine Finset.dvd_sum fun c hc ↦ ?_
    have hn_eq : Nat.ceilRoot k c = n := (Finset.mem_filter.mp hc).2
    have hn_dvd_c : n ∣ c := hn_eq ▸ ceilRoot_dvd_self hk
    exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hn_dvd_c) _
  · rw [moebiusDivisorSum_comp_pow_eq hDold hk hn]
    refine Finset.sum_nonneg fun c hc ↦ ?_
    have hc_pos : 1 ≤ c :=
      Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_filter.mp hc).1).1 (pow_pos hn k)
    have ha_nonneg : 0 ≤ doldExponentInt U c := by
      rw [doldExponentInt_of_ne_zero U (by omega)]
      exact Int.ediv_nonneg (hU.moebiusDivisorSum_nonneg hc_pos) (Nat.cast_nonneg c)
    exact _root_.mul_nonneg (Nat.cast_nonneg c) ha_nonneg

/-- **Puri's Growth-Rate Sign Criterion (`ℝ`)**: if $A : \mathbb{N} \to \mathbb{R}$ is monotone and
non-negative on $[1, \infty)$ and satisfies $n A_n \le A_{2 n}$ for every $n \ge 1$, then
$\sum_{d \mid n} \mu(n / d) A_d \ge 0$ for every $n \ge 1$. -/
theorem moebius_sum_nonneg_of_growth {A : ℕ → ℝ} (hmono : MonotoneOn A (Set.Ici 1))
    (hnonneg : ∀ n : ℕ, 1 ≤ n → 0 ≤ A n)
    (hgrowth : ∀ n : ℕ, 1 ≤ n → (n : ℝ) * A n ≤ A (2 * n)) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ ∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : ℝ) * A d := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp [hnonneg 1 le_rfl]
  · let m : ℕ := n / 2
    have hm1 : 1 ≤ m := by omega
    have h2m_le : 2 * m ≤ n := Nat.mul_div_le n 2
    have hn0 : n ≠ 0 := by omega
    rw [← Finset.add_sum_erase n.divisors _ (Nat.mem_divisors_self n hn0),
      Nat.div_self hn, ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul]
    have hsub : n.divisors.erase n ⊆ Finset.Icc 1 m := fun d hd ↦ by
      obtain ⟨hd_ne, hd_div⟩ := Finset.mem_erase.mp hd
      obtain ⟨q, hq⟩ := (Nat.mem_divisors.mp hd_div).1
      have hd1 : 1 ≤ d := by
        rcases eq_or_ne d 0 with rfl | hd0
        · rw [zero_mul] at hq; omega
        · omega
      have hq2 : 2 ≤ q := by rcases q with _ | _ | q <;> omega
      have h2d : 2 * d ≤ n := by nlinarith
      exact Finset.mem_Icc.mpr ⟨hd1, by omega⟩
    have hlow : ∀ d ∈ n.divisors.erase n,
        -A d ≤ (ArithmeticFunction.moebius (n / d) : ℝ) * A d := fun d hd ↦ by
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (hsub hd)).1
      have hAd : 0 ≤ A d := hnonneg d hd1
      rcases ArithmeticFunction.moebius_eq_or (n / d) with h0 | h1 | hm1 <;>
        [rw [h0]; rw [h1]; rw [hm1]] <;> norm_num <;> linarith
    have hsum_proper : -∑ d ∈ n.divisors.erase n, A d ≤
        ∑ d ∈ n.divisors.erase n, (ArithmeticFunction.moebius (n / d) : ℝ) * A d := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum hlow
    have hsum_icc : ∑ d ∈ n.divisors.erase n, A d ≤ ∑ k ∈ Finset.Icc 1 m, A k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ ↦
        hnonneg k (Finset.mem_Icc.mp hk).1
    have hsum_bound : ∑ k ∈ Finset.Icc 1 m, A k ≤ (m : ℝ) * A m := by
      calc ∑ k ∈ Finset.Icc 1 m, A k
          ≤ ∑ _k ∈ Finset.Icc 1 m, A m := Finset.sum_le_sum fun k hk ↦
            hmono (Finset.mem_Icc.mp hk).1 hm1 (Finset.mem_Icc.mp hk).2
        _ = (m : ℝ) * A m := by simp [Nat.card_Icc, show m + 1 - 1 = m by omega]
    have hA2m : (m : ℝ) * A m ≤ A (2 * m) := hgrowth m hm1
    have hAn : A (2 * m) ≤ A n := hmono (by omega : 1 ≤ 2 * m) hn h2m_le
    linarith

/-- **Puri's Growth-Rate Sign Criterion (`ℤ`)**: if $A : \mathbb{N} \to \mathbb{Z}$ is monotone and
non-negative on $[1, \infty)$ and satisfies $n A_n \le A_{2 n}$ for every $n \ge 1$, then
`moebiusDivisorSum A n ≥ 0` for every $n \ge 1$. -/
theorem moebiusDivisorSum_nonneg_of_growth {A : ℕ → ℤ} (hmono : MonotoneOn A (Set.Ici 1))
    (hnonneg : ∀ n : ℕ, 1 ≤ n → 0 ≤ A n)
    (hgrowth : ∀ n : ℕ, 1 ≤ n → (n : ℤ) * A n ≤ A (2 * n)) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ moebiusDivisorSum A n := by
  have hreal := moebius_sum_nonneg_of_growth (A := fun k ↦ (A k : ℝ))
    (fun a ha b hb hab ↦ Int.cast_le.mpr (hmono ha hb hab))
    (fun k hk ↦ by exact_mod_cast hnonneg k hk)
    (fun k hk ↦ by exact_mod_cast hgrowth k hk) hn
  rw [moebiusDivisorSum_eq_sum_divisors]
  exact_mod_cast hreal

end TimeChangeAndGrowth

end Dynamics

namespace Nat

open _root_.Nat (fib fib_add_two)

/-- The companion Lucas sequence $(L_n)_{n \ge 0}$, defined by $L_0 = 2$, $L_1 = 1$, and
$L_{n + 2} = L_{n + 1} + L_n$. -/
@[expose] def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

/-- Recursive characterization of `Nat.lucas`. -/
theorem lucas_def (n : ℕ) :
    lucas n = match n with | 0 => 2 | 1 => 1 | n + 2 => lucas (n + 1) + lucas n := by
  cases n with | zero => rfl | succ m => cases m <;> rfl

@[simp, grind =] theorem lucas_zero : lucas 0 = 2 := rfl

@[simp, grind =] theorem lucas_one : lucas 1 = 1 := rfl

@[simp, grind =] theorem lucas_add_two (n : ℕ) : lucas (n + 2) = lucas (n + 1) + lucas n := rfl

/-- Evaluation $L_2 = 3$. -/
@[grind =] theorem lucas_two : lucas 2 = 3 := rfl

/-- Evaluation $L_3 = 4$. -/
@[grind =] theorem lucas_three : lucas 3 = 4 := rfl

/-- Relation between the companion Lucas sequence and the Fibonacci sequence:
$L_{n + 1} = F_n + F_{n + 2}$ for all $n \ge 0$. -/
theorem lucas_add_one_eq_fib_add_fib (n : ℕ) : lucas (n + 1) = fib n + fib (n + 2) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih0 ih1 =>
    have hf1 : fib (n + 1 + 2) = fib (n + 1) + fib (n + 2) := fib_add_two
    have hf2 : fib (n + 2 + 2) = fib (n + 2) + fib (n + 1 + 2) := fib_add_two
    have hf0 : fib (n + 2) = fib n + fib (n + 1) := fib_add_two
    rw [show n + 2 + 1 = n + 1 + 2 from rfl, lucas_add_two, ih1, ih0]
    omega

/-- **Fibonacci–Lucas Shift Identity**: for $s \le r$,
$F_{r + s} = F_r L_s + (-1)^{s + 1} F_{r - s}$ in $\mathbb{Z}$. -/
theorem fib_add_eq_fib_mul_lucas_add {r s : ℕ} (hrs : s ≤ r) :
    (Nat.fib (r + s) : ℤ) =
      (Nat.fib r : ℤ) * (Nat.lucas s : ℤ) + (-1 : ℤ) ^ (s + 1) * (Nat.fib (r - s) : ℤ) := by
  induction s using Nat.twoStepInduction generalizing r with
  | zero =>
    rw [add_zero, Nat.sub_zero, lucas_zero, zero_add, pow_one]; push_cast; ring
  | one =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hrs
    rw [show k + 1 + 1 = k + 2 from rfl, show k + 1 - 1 = k by omega, fib_add_two, lucas_one]
    push_cast; ring
  | more s ih0 ih1 =>
    have hs0 : s ≤ r := by omega
    have hs1 : s + 1 ≤ r := by omega
    have hfib_lhs : (fib (r + (s + 2)) : ℤ) = fib (r + s) + fib (r + (s + 1)) := by
      rw [show r + (s + 2) = (r + s) + 2 by omega, show r + (s + 1) = (r + s) + 1 by omega]
      exact_mod_cast fib_add_two (n := r + s)
    have hfib_sub : (fib (r - s) : ℤ) = fib (r - (s + 2)) + fib (r - (s + 1)) := by
      rw [show r - s = (r - (s + 2)) + 2 by omega, show r - (s + 1) = (r - (s + 2)) + 1 by omega]
      exact_mod_cast fib_add_two (n := r - (s + 2))
    rw [hfib_lhs, ih0 hs0, ih1 hs1, lucas_add_two, hfib_sub]; push_cast
    have hpow1 : (-1 : ℤ) ^ (s + 1 + 1) = -((-1 : ℤ) ^ (s + 1)) := by rw [pow_succ]; ring
    have hpow2 : (-1 : ℤ) ^ (s + 2 + 1) = (-1 : ℤ) ^ (s + 1) := by
      rw [show s + 2 + 1 = (s + 1) + 2 by omega, pow_add]; norm_num
    rw [hpow1, hpow2]; ring

end Nat

namespace Dynamics

open _root_.Dynamics

section GoldenMeanAndLucas

private lemma pow_succ_transitionMatrix_goldenMeanRel (n : ℕ) :
    Matrix.transitionMatrix ℕ GoldenMeanRel ^ (n + 1) =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then Nat.fib (n + 2) else Nat.fib (n + 1))
        else (if j = 0 then Nat.fib (n + 1) else Nat.fib n) := by
  classical
  have hM : ∀ i j : Fin 2, Matrix.transitionMatrix ℕ GoldenMeanRel i j =
      if i = 1 ∧ j = 1 then 0 else 1 := fun i j ↦ by
    rw [Matrix.transitionMatrix_apply, goldenMeanRel_iff]
    by_cases h : i = 1 ∧ j = 1 <;> simp [h]
  induction n with
  | zero =>
    rw [pow_one]
    ext i j
    rw [hM i j, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> rfl
  | succ n ih =>
    have hf0 : Nat.fib (n + 1 + 1) = Nat.fib (n + 2) := rfl
    have hf1 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
    have hf2 : Nat.fib (n + 1 + 2) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
    rw [pow_succ, ih]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, hM 0 j, hM 1 j, Matrix.of_apply, Matrix.of_apply,
      Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> dsimp <;> omega

/-- For every $n \ge 0$, the trace of the $n$-th power of the golden-mean `{0, 1}` transition matrix
equals the $n$-th companion Lucas number `Nat.lucas n`. -/
theorem trace_pow_transitionMatrix_goldenMeanRel (n : ℕ) :
    (Matrix.transitionMatrix ℕ GoldenMeanRel ^ n).trace = Nat.lucas n := by
  cases n with
  | zero => rw [pow_zero, Matrix.trace, Fin.sum_univ_two]; rfl
  | succ n =>
    rw [pow_succ_transitionMatrix_goldenMeanRel, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply,
      Matrix.diag_apply, Matrix.of_apply, Matrix.of_apply, Nat.lucas_add_one_eq_fib_add_fib]
    dsimp; omega

/-- For every $n \ge 1$, the set of fixed points of the $n$-th iterate of the golden-mean shift is
finite. -/
theorem finite_fixedPoints_goldenMeanShift {n : ℕ} (hn : 1 ≤ n) :
    (Function.fixedPoints ((⇑(twoSidedMarkovShift GoldenMeanRel))^[n])).Finite :=
  Set.finite_coe_iff.mp (Finite.of_equiv _ (twoSidedMarkovPeriodicEquiv GoldenMeanRel hn).symm)

/-- For every $n \ge 1$, the number of fixed points of the $n$-th iterate of the golden-mean shift
equals `Nat.lucas n`. -/
theorem ncard_fixedPoints_goldenMeanShift {n : ℕ} (hn : 1 ≤ n) :
    (Function.fixedPoints ((⇑(twoSidedMarkovShift GoldenMeanRel))^[n])).ncard = Nat.lucas n := by
  rw [← Nat.card_coe_set_eq]
  exact (card_isPeriodicPt_twoSidedMarkovShift GoldenMeanRel hn).trans
    (trace_pow_transitionMatrix_goldenMeanRel n)

/-- The companion Lucas sequence `n ↦ (Nat.lucas n : ℤ)` is dynamically realizable, witnessed by the
two-sided golden-mean topological Markov shift. -/
theorem isRealizable_lucas : IsRealizable (fun n ↦ (Nat.lucas n : ℤ)) :=
  ⟨TwoSidedMarkovSpace GoldenMeanRel, ⇑(twoSidedMarkovShift GoldenMeanRel), fun n hn ↦
    ⟨finite_fixedPoints_goldenMeanShift hn, by rw [ncard_fixedPoints_goldenMeanShift hn]⟩⟩

end GoldenMeanAndLucas

end Dynamics

/-- Prime congruence for the companion Lucas sequence: $L_p \equiv 1 \pmod{p}$ for every prime $p$,
deduced from the Dold congruence for the golden-mean shift. -/
theorem Nat.lucas_prime_modEq_one {p : ℕ} (hp : p.Prime) : Nat.lucas p ≡ 1 [MOD p] := by
  have hdvd : (p : ℤ) ∣ Dynamics.moebiusDivisorSum (fun d ↦ (Nat.lucas d : ℤ)) p :=
    (Dynamics.isDoldCongruent_iff _).mp Dynamics.isRealizable_lucas.isDoldCongruent p hp.pos
  rw [Dynamics.moebiusDivisorSum_prime _ hp, Nat.lucas_one] at hdvd
  exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (by
    obtain ⟨k, hk⟩ := hdvd; exact ⟨-k, by linarith⟩))

section FibonacciLegendreAndUniqueness

/-- Identification of the integer Lucas sequence `lucasSeqInt 1 (-1)` with `Nat.fib`. -/
theorem lucasSeqInt_one_neg_one (n : ℕ) : lucasSeqInt 1 (-1) n = (Nat.fib n : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 => rw [lucasSeqInt_add_two, ih0, ih1, Nat.fib_add_two]; push_cast; ring

/-- Prime-index Fibonacci congruence: for every prime $p$, $p$ divides
$F_p - \left(\frac{p}{5}\right)$ in $\mathbb{Z}$. -/
theorem Nat.Prime.dvd_fib_sub_legendreSym_five {p : ℕ} (hp : p.Prime) :
    (p : ℤ) ∣ (Nat.fib p : ℤ) - @legendreSym 5 ⟨by decide⟩ p := by
  rcases eq_or_ne p 2 with rfl | hp2
  · decide
  · have : Fact p.Prime := ⟨hp⟩
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hluc := IsLucasPair.dvd_lucasSeqInt_prime_sub_legendreSym
      fibLehmerZeta fibLehmerEta (P := 1) (Q := -1) hp2
    rw [lucasSeqInt_one_neg_one, show (1 : ℤ) ^ 2 - 4 * (-1) = ((5 : ℕ) : ℤ) by norm_num,
      legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := p) (by decide) hp2] at hluc
    exact hluc

/-- For every prime $p$ with $p \equiv 2 \pmod{5}$ or $p \equiv 3 \pmod{5}$,
$F_p \equiv -1 \pmod{p}$ in $\mathbb{Z}$. -/
theorem Nat.Prime.fib_modEq_neg_one_of_mod_five {p : ℕ} (hp : p.Prime)
    (hmod : p % 5 = 2 ∨ p % 5 = 3) : (Nat.fib p : ℤ) ≡ -1 [ZMOD p] := by
  have hleg : @legendreSym 5 ⟨by decide⟩ p = -1 := by
    have hpmod : (p : ℤ) % (5 : ℕ) = ((p % 5 : ℕ) : ℤ) := (Int.natCast_emod p 5).symm
    rw [@legendreSym.mod 5 ⟨by decide⟩ (p : ℤ), hpmod]
    rcases hmod with h2 | h3 <;> [rw [h2]; rw [h3]] <;> decide
  have hdvd := Nat.Prime.dvd_fib_sub_legendreSym_five hp
  rw [hleg] at hdvd
  exact Int.modEq_iff_dvd.mpr (by obtain ⟨k, hk⟩ := hdvd; exact ⟨-k, by linarith⟩)

/-- For any integer sequence $U$, prime $p$, and $p \nmid U_p - U_1$, the reduced denominator of
`Dynamics.doldExponent U p` equals $p$. -/
theorem Dynamics.den_doldExponent_prime_of_not_dvd (U : ℕ → ℤ) {p : ℕ} (hp : p.Prime)
    (hndvd : ¬ (p : ℤ) ∣ U p - U 1) : (Dynamics.doldExponent U p).den = p := by
  rw [Dynamics.doldExponent_eq_moebiusDivisorSum_div U hp.ne_zero,
    Dynamics.moebiusDivisorSum_prime U hp]
  set a : ℤ := U p - U 1
  obtain ⟨c, ha_eq, hp_eq⟩ :=
    Rat.exists_eq_mul_div_num_and_eq_mul_div_den a (Nat.cast_ne_zero.mpr hp.ne_zero : (p : ℤ) ≠ 0)
  rw [Int.cast_natCast] at ha_eq hp_eq
  have hdvd_p : ((a : ℚ) / (p : ℚ)).den ∣ p :=
    Int.natCast_dvd_natCast.mp ⟨c, by rw [hp_eq, mul_comm]⟩
  rcases hp.eq_one_or_self_of_dvd _ hdvd_p with h1 | hp_den
  · exfalso
    rw [h1, Nat.cast_one, mul_one] at hp_eq
    subst hp_eq
    exact hndvd ⟨((a : ℚ) / (p : ℚ)).num, ha_eq⟩
  · exact hp_den

/-- For every odd prime $p$ with $p \equiv 2 \pmod{5}$ or $p \equiv 3 \pmod{5}$, the reduced
denominator of the $p$-th Dold exponent of the Fibonacci sequence is $p$. -/
theorem Dynamics.den_doldExponent_fib_of_prime_mod_five {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hmod : p % 5 = 2 ∨ p % 5 = 3) :
    (Dynamics.doldExponent (fun d ↦ (Nat.fib d : ℤ)) p).den = p := by
  refine Dynamics.den_doldExponent_prime_of_not_dvd _ hp fun hdvd_sub ↦ ?_
  rw [Nat.fib_one, Nat.cast_one] at hdvd_sub
  have hdvd_add : (p : ℤ) ∣ (Nat.fib p : ℤ) + 1 := by
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (Nat.Prime.fib_modEq_neg_one_of_mod_five hp hmod)
    exact ⟨-k, by linarith⟩
  have hdvd_two : (p : ℤ) ∣ 2 := by
    have h := dvd_sub hdvd_add hdvd_sub
    rwa [show (Nat.fib p : ℤ) + 1 - ((Nat.fib p : ℤ) - 1) = 2 by ring] at h
  have hp_dvd_2 : p ∣ 2 := Int.natCast_dvd_natCast.mp hdvd_two
  exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hp_dvd_2 |>.resolve_left hp.ne_one)

private lemma exists_prime_dvd_mod_five (m : ℕ) (hm : m % 5 = 2 ∨ m % 5 = 3) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ (p % 5 = 2 ∨ p % 5 = 3) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hm1 : m ≠ 1 := by omega
    let p : ℕ := m.minFac
    have hp : p.Prime := Nat.minFac_prime hm1
    have hp_dvd : p ∣ m := Nat.minFac_dvd m
    by_cases hp_mod : p % 5 = 2 ∨ p % 5 = 3
    · exact ⟨p, hp, hp_dvd, hp_mod⟩
    · obtain ⟨k, hmk⟩ := hp_dvd
      have hm_pos : 0 < m := by omega
      have hk_lt : k < m := by
        have hp2 : 2 ≤ p := hp.two_le
        have hk_pos : 0 < k := by
          rcases eq_or_ne k 0 with rfl | hk0
          · rw [mul_zero] at hmk; omega
          · omega
        nlinarith
      have hprod_mod : (p % 5 * (k % 5)) % 5 = 2 ∨ (p % 5 * (k % 5)) % 5 = 3 := by
        rwa [← Nat.mul_mod, ← hmk]
      have hp_lt5 : p % 5 < 5 := Nat.mod_lt p (by decide)
      have hk_lt5 : k % 5 < 5 := Nat.mod_lt k (by decide)
      have hk_mod : k % 5 = 2 ∨ k % 5 = 3 := by
        set rp := p % 5
        set rk := k % 5
        interval_cases rp <;> interval_cases rk <;> simp_all
      obtain ⟨q, hq, hq_dvd, hq_mod⟩ := ih k hk_lt hk_mod
      exact ⟨q, hq, hq_dvd.trans ⟨p, by rw [hmk, mul_comm]⟩, hq_mod⟩

/-- There are infinitely many odd primes $p$ congruent to $\pm 2$ modulo $5$. -/
theorem Nat.infinite_setOf_prime_odd_mod_five :
    {p : ℕ | p.Prime ∧ p ≠ 2 ∧ (p % 5 = 2 ∨ p % 5 = 3)}.Infinite := by
  intro hfin
  let S : Finset ℕ := hfin.toFinset
  let S' : Finset ℕ := S.filter fun q ↦ q.Prime ∧ q ≠ 2 ∧ q ≠ 5
  let P : ℕ := ∏ q ∈ S', q
  have h5_ndvd_P : ¬ 5 ∣ P := by
    dsimp [P]
    refine Finset.prod_induction _ (fun m ↦ ¬ 5 ∣ m) ?_ (by decide) fun q hq h5q ↦ ?_
    · intro a b ha hb hab
      exact ((by decide : Nat.Prime 5).dvd_mul.mp hab).elim ha hb
    · rcases (Finset.mem_filter.mp hq).2 with ⟨hq_prime, _, hq5⟩
      exact hq5 ((hq_prime.eq_one_or_self_of_dvd 5 h5q).resolve_left (by decide)).symm
  let N : ℕ := 2 * P ^ 4 + 1
  have hN_mod5 : N % 5 = 3 := by
    have hP5_ne : P % 5 ≠ 0 := fun h0 ↦ h5_ndvd_P (Nat.dvd_of_mod_eq_zero h0)
    have hP5_lt : P % 5 < 5 := Nat.mod_lt P (by decide)
    have hN_eq : N % 5 = (2 * ((P % 5) ^ 4) + 1) % 5 := by
      dsimp [N]; rw [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]; simp [Nat.add_mod, Nat.mul_mod]
    rw [hN_eq]; set r := P % 5; interval_cases r <;> simp_all
  obtain ⟨p, hp, hpN, hp_mod⟩ := exists_prime_dvd_mod_five N (Or.inr hN_mod5)
  have hp2 : p ≠ 2 := by rintro rfl; dsimp [N] at hpN; omega
  have hp5 : p ≠ 5 := by rintro rfl; omega
  have hp_mem : p ∈ S := hfin.mem_toFinset.mpr ⟨hp, hp2, hp_mod⟩
  have hp_dvd_P : p ∣ P := Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hp_mem, hp, hp2, hp5⟩)
  have hp_dvd_2P4 : p ∣ 2 * P ^ 4 :=
    dvd_mul_of_dvd_right (dvd_pow hp_dvd_P (by decide : 4 ≠ 0)) 2
  exact hp.not_dvd_one ((Nat.dvd_add_right hp_dvd_2P4).mp hpN)

/-- **Infinitely Many Prime Denominators for the Fibonacci Sequence**: the set of primes dividing
the reduced denominator of $\frac{1}{n} \sum_{d \mid n} \mu(n / d) F_d$ for some $n \ge 1$ is
infinite. -/
theorem Dynamics.infinite_primes_dvd_den_doldExponent_fib :
    {p : ℕ | p.Prime ∧ ∃ n : ℕ, 1 ≤ n ∧
      p ∣ (Dynamics.doldExponent (fun d ↦ (Nat.fib d : ℤ)) n).den}.Infinite := by
  refine Set.Infinite.mono ?_ Nat.infinite_setOf_prime_odd_mod_five
  rintro p ⟨hp, hp2, hmod⟩
  refine ⟨hp, p, hp.one_lt.le, ?_⟩
  rw [Dynamics.den_doldExponent_fib_of_prime_mod_five hp hp2 hmod]

/-- The Fibonacci sequence fails the Dold congruence condition. -/
theorem Dynamics.not_isDoldCongruent_fib :
    ¬ Dynamics.IsDoldCongruent (fun n ↦ (Nat.fib n : ℤ)) := by
  intro hDold
  obtain ⟨p, hp, n, hn, hdvd⟩ := Dynamics.infinite_primes_dvd_den_doldExponent_fib.nonempty
  obtain ⟨a, ha⟩ :=
    (Dynamics.doldExponent_mem_range_intCast_iff_dvd_moebiusDivisorSum _ hn).mpr
      ((Dynamics.isDoldCongruent_iff _).mp hDold n hn)
  rw [← ha, Rat.den_intCast] at hdvd
  exact hp.not_dvd_one hdvd

/-- The Fibonacci sequence is not dynamically realizable. -/
theorem Dynamics.not_isRealizable_fib :
    ¬ Dynamics.IsRealizable (fun n ↦ (Nat.fib n : ℤ)) :=
  fun h ↦ Dynamics.not_isDoldCongruent_fib h.isDoldCongruent

end FibonacciLegendreAndUniqueness

namespace Dynamics

open _root_.Dynamics

section PuriWardUniqueness

/-- Integer binary Fibonacci-recurrence sequence $(U_n)_{n \ge 0}$ determined by $U_1 = a$,
$U_2 = b$, and $U_{n + 2} = U_{n + 1} + U_n$ (with backward-consistent zeroth term $U_0 = b - a$).
-/
@[expose] def fibRecSeq (a b : ℤ) : ℕ → ℤ
  | 0 => b - a
  | 1 => a
  | n + 2 => fibRecSeq a b (n + 1) + fibRecSeq a b n

/-- Recursive characterization of `Dynamics.fibRecSeq`. -/
theorem fibRecSeq_def (a b : ℤ) (n : ℕ) :
    fibRecSeq a b n = match n with
      | 0 => b - a | 1 => a | n + 2 => fibRecSeq a b (n + 1) + fibRecSeq a b n := by
  cases n with | zero => rfl | succ m => cases m <;> rfl

@[simp, grind =] theorem fibRecSeq_zero (a b : ℤ) : fibRecSeq a b 0 = b - a := rfl

@[simp, grind =] theorem fibRecSeq_one (a b : ℤ) : fibRecSeq a b 1 = a := rfl

@[simp, grind =] theorem fibRecSeq_add_two (a b : ℤ) (n : ℕ) :
    fibRecSeq a b (n + 2) = fibRecSeq a b (n + 1) + fibRecSeq a b n := rfl

/-- Evaluation `fibRecSeq a b 2 = b`. -/
@[grind =] theorem fibRecSeq_two (a b : ℤ) : fibRecSeq a b 2 = b := by simp

/-- Basis expansion of `fibRecSeq a b` in terms of `Nat.fib` and `Nat.lucas`:
$2 U_n = (3 a - b) F_n + (b - a) L_n$ for all $n \ge 0$. -/
theorem two_mul_fibRecSeq (a b : ℤ) (n : ℕ) :
    2 * fibRecSeq a b n = (3 * a - b) * (Nat.fib n : ℤ) + (b - a) * (Nat.lucas n : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => rw [fibRecSeq_zero, Nat.fib_zero, Nat.lucas_zero]; push_cast; ring
  | one => rw [fibRecSeq_one, Nat.fib_one, Nat.lucas_one]; push_cast; ring
  | more n ih0 ih1 =>
    rw [fibRecSeq_add_two, mul_add, ih1, ih0, Nat.fib_add_two, Nat.lucas_add_two]; push_cast; ring

/-- When $b = 3 a$, `fibRecSeq a (3 * a)` is the scalar multiple $a \cdot L_n$ of the companion
Lucas sequence. -/
theorem fibRecSeq_three_mul (a : ℤ) (n : ℕ) :
    fibRecSeq a (3 * a) n = a * (Nat.lucas n : ℤ) := by
  have h := two_mul_fibRecSeq a (3 * a) n
  linarith

/-- **Puri–Ward Dold Congruence Characterization for Fibonacci Recurrences**: `fibRecSeq a b`
satisfies the Dold congruences if and only if $b = 3 a$. -/
theorem isDoldCongruent_fibRecSeq_iff (a b : ℤ) :
    IsDoldCongruent (fibRecSeq a b) ↔ b = 3 * a := by
  refine ⟨fun hDold ↦ ?_, fun hb ↦ ?_⟩
  · by_contra hne
    have hc_ne : 3 * a - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    obtain ⟨p, ⟨hp, hp2, hmod⟩, hp_gt⟩ :=
      Nat.infinite_setOf_prime_odd_mod_five.exists_gt (3 * a - b).natAbs
    have h1 : (p : ℤ) ∣ 2 * moebiusDivisorSum (fibRecSeq a b) p :=
      dvd_mul_of_dvd_right ((isDoldCongruent_iff _).mp hDold p hp.pos) 2
    have h2 : (p : ℤ) ∣ (b - a) * moebiusDivisorSum (fun d ↦ (Nat.lucas d : ℤ)) p :=
      dvd_mul_of_dvd_right
        ((isDoldCongruent_iff _).mp isRealizable_lucas.isDoldCongruent p hp.pos) (b - a)
    have hlin : (3 * a - b) * ((Nat.fib p : ℤ) - 1) =
        2 * moebiusDivisorSum (fibRecSeq a b) p -
          (b - a) * moebiusDivisorSum (fun d ↦ (Nat.lucas d : ℤ)) p := by
      rw [← moebiusDivisorSum_mul_left 2, ← moebiusDivisorSum_mul_left (b - a),
        ← moebiusDivisorSum_sub]
      have hseq : ((fun d ↦ 2 * fibRecSeq a b d) - fun d ↦ (b - a) * (Nat.lucas d : ℤ)) =
          fun d ↦ (3 * a - b) * (Nat.fib d : ℤ) := by
        ext d; simp only [Pi.sub_apply, two_mul_fibRecSeq]; ring
      rw [hseq, moebiusDivisorSum_mul_left, moebiusDivisorSum_prime _ hp, Nat.fib_one, Nat.cast_one]
    have hdvd_prod : (p : ℤ) ∣ (3 * a - b) * ((Nat.fib p : ℤ) - 1) :=
      hlin ▸ dvd_sub h1 h2
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hdvd_prod with hdvd_c | hdvd_fib
    · have hp_le : p ≤ (3 * a - b).natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hc_ne)
          (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdvd_c))
      omega
    · have hden := den_doldExponent_fib_of_prime_mod_five hp hp2 hmod
      have hint : doldExponent (fun d ↦ (Nat.fib d : ℤ)) p ∈ Set.range (Int.cast : ℤ → ℚ) := by
        rw [doldExponent_mem_range_intCast_iff_dvd_moebiusDivisorSum _ hp.one_lt.le,
          moebiusDivisorSum_prime _ hp, Nat.fib_one, Nat.cast_one]
        exact hdvd_fib
      obtain ⟨z, hz⟩ := hint
      rw [← hz, Rat.den_intCast] at hden
      exact hp.ne_one hden.symm
  · subst hb
    have hfn : fibRecSeq a (3 * a) = fun n ↦ a * (Nat.lucas n : ℤ) :=
      funext (fibRecSeq_three_mul a)
    rw [hfn]
    refine (isDoldCongruent_iff _).mpr fun n hn ↦ ?_
    rw [moebiusDivisorSum_mul_left]
    exact dvd_mul_of_dvd_right
      ((isDoldCongruent_iff _).mp isRealizable_lucas.isDoldCongruent n hn) a

/-- **Puri–Ward Realizability Uniqueness for Fibonacci Recurrences**: `fibRecSeq a b` is
dynamically realizable if and only if $b = 3 a$ and $a \ge 0$. -/
theorem isRealizable_fibRecSeq_iff (a b : ℤ) :
    IsRealizable (fibRecSeq a b) ↔ b = 3 * a ∧ 0 ≤ a := by
  refine ⟨fun hR ↦ ⟨(isDoldCongruent_fibRecSeq_iff a b).mp hR.isDoldCongruent, ?_⟩,
    fun ⟨hb, ha⟩ ↦ ?_⟩
  · simpa [fibRecSeq_one] using hR.nonneg (n := 1) le_rfl
  · subst hb
    have hfn : fibRecSeq a (3 * a) = fun n ↦ a * (Nat.lucas n : ℤ) :=
      funext (fibRecSeq_three_mul a)
    rw [hfn]
    exact isRealizable_lucas.mul_nonneg ha

/-- Negative multiple witness: for $(a, b) = (-1, -3)$, the Fibonacci-recurrence sequence
$U_n = -L_n$ satisfies $b = 3 a$ and the Dold congruence, yet is not realizable. -/
theorem not_isRealizable_fibRecSeq_neg_one_neg_three :
    (-3 : ℤ) = 3 * (-1) ∧ IsDoldCongruent (fibRecSeq (-1) (-3)) ∧
      ¬ IsRealizable (fibRecSeq (-1) (-3)) :=
  ⟨by norm_num, (isDoldCongruent_fibRecSeq_iff (-1) (-3)).mpr (by norm_num),
    fun h ↦ absurd ((isRealizable_fibRecSeq_iff (-1) (-3)).mp h).2 (by norm_num)⟩

end PuriWardUniqueness

end Dynamics

end Papers.«arxiv_2011_13068»
