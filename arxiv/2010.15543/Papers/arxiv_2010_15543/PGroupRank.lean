module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Sala, Daniele Taufer, "The
   group structure of elliptic curves over Z/NZ", arXiv:2010.15543,
   https://arxiv.org/abs/2010.15543, DOI: https://doi.org/10.1515/jmc-2023-0025. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Int.ModEq
public import Papers.arxiv_2010_15543.Classification
public import Papers.arxiv_2010_15543.FiniteFieldRank
public import Papers.arxiv_2010_15543.RingSplitting

import Mathlib.Data.Fintype.Option
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum.Prime

/-!
# Rank of $p$-Groups Arising from Elliptic Curves over $\mathbb{Z}/N\mathbb{Z}$

This module formalizes Section 4 of
*The group structure of elliptic curves over $\mathbb{Z}/N\mathbb{Z}$* (`arXiv:2010.15543`,
Massimiliano Sala and Daniele Taufer), under standard Lean axioms.

## Main declarations

* `chiCurve`, `chiCurve_def`, `chiCurve_eq_two_iff`, `chiCurve_eq_zero_iff`, `chiCurve_le_two`,
  `chiCurve_eq_two_iff_ringPoint`, `chiCurve_eleven_eq_zero`,
  `chiCurve_thirteen_eq_two_of_mod_157`, `chiCurve_five_eq_two_of_mod_31`:
  the $\chi_p$ indicator detecting a prime $q$ with $E_{A,B}(\mathbb{F}_q) \simeq \mathbb{F}_p^2$.
* `rank_eq_sum_primeFactors_of_isPGroup`: exact prime-factor rank decomposition for any finite
  abelian $p$-group $E_{A,B}(\mathbb{Z}/N\mathbb{Z})$.
* `rank_le_of_elementary_pGroup`: sharp rank bound
  $\mathrm{rk}(E_{A,B}(\mathbb{Z}/N\mathbb{Z})) \le \mathcal{H}_p + \chi_p + 1$ for
  elementary abelian $p$-groups ($p \ge 5$, $N \ge 2$).
* `isElliptic_erratum4`, `prop_specialRk_counterexample_p5`, `not_prop_specialRk_general_pGroup`:
  concrete $p = 5$ counterexample ($N = 40302325$, $A = 34100403$, $B = 14547877$) showing that
  a general $5$-group curve can attain rank $\ge 8 > 7 = \mathcal{H}_5 + \chi_5 + 1$.
* `isElliptic_ex22`, `ex22_bound_eq_five`, `ex22_addEquiv`, `ex22_rank_eq_five`:
  sharpness witness at $p = 11$, $N = 187187$, achieving $(\mathbb{Z}/11\mathbb{Z})^5$.
* `isElliptic_ex23`, `ex23_bound_eq_eight`, `ex23_addEquiv`, `ex23_rank_eq_eight`:
  sharpness witness at $p = 13$, $N = 659902243$, achieving $(\mathbb{Z}/13\mathbb{Z})^8$.

## Source correspondence

* Section 4, Proposition 21 (, `main.tex`
  lines 879–931): `chiCurve`, `rank_eq_sum_primeFactors_of_isPGroup`,
  `rank_le_of_elementary_pGroup`, `prop_specialRk_counterexample_p5`,
  `not_prop_specialRk_general_pGroup`.
* Section 4, Example 22 (`main.tex` lines 933–941): `chiCurve_eleven_eq_zero`,
  `isElliptic_ex22`, `ex22_bound_eq_five`, `ex22_addEquiv`, `ex22_rank_eq_five`.
* Section 4, Example 23 (`main.tex` lines 943–957): `chiCurve_thirteen_eq_two_of_mod_157`,
  `isElliptic_ex23`, `ex23_bound_eq_eight`, `ex23_addEquiv`, `ex23_rank_eq_eight`.

## Formalization Notes

* Proposition 21 (`main.tex` lines 879–931) states the bound
  $\mathrm{rk}(E) \le \mathcal{H}_p + \chi_p + 1$ for any elliptic curve
  $E = E_{A,B}(\mathbb{Z}/N\mathbb{Z})$ whose point group is a $p$-group ($p \ge 5$). Its proof
  (line 914) implicitly assumes that a $p$-group $E_{A,B}(\mathbb{F}_q)$ must be isomorphic to
  $\mathbb{F}_p$ or $\mathbb{F}_p \oplus \mathbb{F}_p$, overlooking cyclic $p$-groups of order
  $p^k$ ($k \ge 2$) such as $\mathbb{Z}/25\mathbb{Z}$. For $p = 5$, the curve
  $E_{34100403, 14547877}(\mathbb{Z}/40302325\mathbb{Z})$ is a $5$-group with
  $\mathcal{H}_5 + \chi_5 + 1 = 7$ but rank $\ge 8$ (`prop_specialRk_counterexample_p5`,
  `not_prop_specialRk_general_pGroup`). Restricting to elementary abelian $p$-groups
  ($\forall P, p \cdot P = 0$) recovers the exact bound (`rank_le_of_elementary_pGroup`), and
  both Examples 22 and 23 remain sharp elementary abelian witnesses.
-/

public section

namespace Papers.arxiv_2010_15543

private lemma isElliptic_shortCurve_zmod_of_coprime {N : ℕ} {A B : ℤ} {d : ℕ}
    (h2 : Nat.Coprime 2 N) (hcop : Nat.Coprime d N)
    (hd : -(4 * A ^ 3 + 27 * B ^ 2) ≡ (d : ℤ) [ZMOD (N : ℤ)]) :
    (shortCurve (A : ZMod N) (B : ZMod N)).IsElliptic := by
  rw [isElliptic_shortCurve_iff, paperDiscriminant_def]
  refine ⟨(ZMod.isUnit_iff_coprime 2 N).mpr h2, ?_⟩
  have hcast : -(4 * (A : ZMod N) ^ 3 + 27 * (B : ZMod N) ^ 2) = (d : ZMod N) := by
    have h1 := (ZMod.intCast_eq_intCast_iff (-(4 * A ^ 3 + 27 * B ^ 2)) (d : ℤ) N).mpr hd
    simpa only [Int.cast_neg, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
      Int.cast_natCast] using h1
  rw [hcast]
  exact (ZMod.isUnit_iff_coprime d N).mpr hcop

/-! ### 1. The $\chi_p$ indicator -/

section ChiCurve

/-- Indicator `χ_p(E_{A,B})` equal to `2` if there exists a prime `q` for which `E_{A,B}(𝔽_q)` is
elliptic and isomorphic to `ZMod p × ZMod p`, and `0` otherwise. -/
noncomputable def chiCurve (p : ℕ) (A B : ℤ) : ℕ :=
  @ite ℕ
    (∃ (q : ℕ), ∃ (_ : Fact q.Prime),
      ∃ (_ : (shortCurve (A : ZMod q) (B : ZMod q)).IsElliptic),
        Nonempty ((shortCurve (A : ZMod q) (B : ZMod q)).toAffine.Point ≃+ ZMod p × ZMod p))
    (Classical.propDecidable _) 2 0

/-- Definitional unfolding of `chiCurve`. -/
theorem chiCurve_def (p : ℕ) (A B : ℤ) :
    chiCurve p A B =
      @ite ℕ
        (∃ (q : ℕ), ∃ (_ : Fact q.Prime),
          ∃ (_ : (shortCurve (A : ZMod q) (B : ZMod q)).IsElliptic),
            Nonempty ((shortCurve (A : ZMod q) (B : ZMod q)).toAffine.Point ≃+ ZMod p × ZMod p))
        (Classical.propDecidable _) 2 0 := by rfl

/-- `chiCurve p A B = 2` if and only if some prime-field reduction `E_{A,B}(𝔽_q)` is elliptic and
isomorphic to `ZMod p × ZMod p`. -/
@[simp]
theorem chiCurve_eq_two_iff (p : ℕ) (A B : ℤ) :
    chiCurve p A B = 2 ↔
      ∃ (q : ℕ), ∃ (_ : Fact q.Prime),
        ∃ (_ : (shortCurve (A : ZMod q) (B : ZMod q)).IsElliptic),
          Nonempty ((shortCurve (A : ZMod q) (B : ZMod q)).toAffine.Point ≃+ ZMod p × ZMod p) := by
  rw [chiCurve_def]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

/-- `chiCurve p A B = 0` if and only if no prime-field reduction `E_{A,B}(𝔽_q)` is elliptic and
isomorphic to `ZMod p × ZMod p`. -/
@[simp]
theorem chiCurve_eq_zero_iff (p : ℕ) (A B : ℤ) :
    chiCurve p A B = 0 ↔
      ¬ ∃ (q : ℕ), ∃ (_ : Fact q.Prime),
        ∃ (_ : (shortCurve (A : ZMod q) (B : ZMod q)).IsElliptic),
          Nonempty ((shortCurve (A : ZMod q) (B : ZMod q)).toAffine.Point ≃+ ZMod p × ZMod p) := by
  rw [chiCurve_def]
  split_ifs with h
  · exact iff_of_false (by decide) (not_not.mpr h)
  · exact iff_of_true rfl h

/-- The indicator `chiCurve p A B` is always at most `2`. -/
theorem chiCurve_le_two (p : ℕ) (A B : ℤ) : chiCurve p A B ≤ 2 := by
  rw [chiCurve_def]
  split_ifs <;> decide

/-- Equivalent characterization of `chiCurve p A B = 2` in terms of projective `RingPoint`s. -/
theorem chiCurve_eq_two_iff_ringPoint (p : ℕ) (A B : ℤ) :
    chiCurve p A B = 2 ↔
      ∃ (q : ℕ), ∃ (_ : Fact q.Prime),
        ∃ (_ : (shortCurve (A : ZMod q) (B : ZMod q)).IsElliptic),
          Nonempty (RingPoint (shortCurve (A : ZMod q) (B : ZMod q)) ≃+ ZMod p × ZMod p) := by
  rw [chiCurve_eq_two_iff]
  constructor
  · rintro ⟨q, hq, hE, ⟨e⟩⟩
    exact ⟨q, hq, hE, ⟨(RingPoint.toAffineAddEquiv _).trans e⟩⟩
  · rintro ⟨q, hq, hE, ⟨e⟩⟩
    exact ⟨q, hq, hE, ⟨(RingPoint.toAffineAddEquiv _).symm.trans e⟩⟩

/-- For `p = 11`, neither `11² - 11 + 1 = 111` nor `11² + 11 + 1 = 133` is prime, so
`chiCurve 11 A B = 0` for all integral coefficients `A, B`. -/
theorem chiCurve_eleven_eq_zero (A B : ℤ) : chiCurve 11 A B = 0 := by
  rw [chiCurve_eq_zero_iff]
  rintro ⟨q, hq, hE, hiso⟩
  have hqPrime : q.Prime := hq.out
  rcases washington_prop_4_16 (by decide : Nat.Prime 11) (by decide : 5 ≤ 11) _ hiso with rfl | rfl
  · exact not_prime_111_and_not_prime_133.1 hqPrime
  · exact not_prime_111_and_not_prime_133.2 hqPrime

/-- Whenever `A ≡ 0 [ZMOD 157]` and `B ≡ 15 [ZMOD 157]`, `E_{A,B}(𝔽_{157}) ≃+ (ZMod 13)²`, so
`chiCurve 13 A B = 2`. -/
theorem chiCurve_thirteen_eq_two_of_mod_157 {A B : ℤ}
    (hA : A ≡ 0 [ZMOD 157]) (hB : B ≡ 15 [ZMOD 157]) :
    chiCurve 13 A B = 2 := by
  have hA' : (A : ZMod 157) = 0 := by
    simpa only [Int.cast_zero] using (ZMod.intCast_eq_intCast_iff A 0 157).mpr hA
  have hB' : (B : ZMod 157) = 15 := by
    simpa only [Int.cast_ofNat] using (ZMod.intCast_eq_intCast_iff B 15 157).mpr hB
  have hW : shortCurve (A : ZMod 157) (B : ZMod 157) =
      WeierstrassCurve.mk 0 0 0 (0 : ZMod 157) 15 := by
    rw [hA', hB', shortCurve_def]
  have hE0 : (shortCurve ((0 : ℤ) : ZMod 157) ((15 : ℤ) : ZMod 157)).IsElliptic :=
    isElliptic_shortCurve_zmod_of_coprime (N := 157) (A := 0) (B := 15) (d := 48)
      (by norm_num) (by norm_num) (by decide)
  have hE : (shortCurve (A : ZMod 157) (B : ZMod 157)).IsElliptic := by
    rw [hA', hB']
    simpa only [Int.cast_zero, Int.cast_ofNat] using hE0
  have _ : Fact (Nat.Prime 157) := ⟨by decide⟩
  rw [chiCurve_eq_two_iff]
  refine ⟨157, inferInstance, hE, ?_⟩
  rw [hW]
  exact e_0_15_f157_addEquiv

/-- Whenever `A ≡ 0 [ZMOD 31]` and `B ≡ 11 [ZMOD 31]`, `E_{A,B}(𝔽_{31}) ≃+ (ZMod 5)²`, so
`chiCurve 5 A B = 2`. -/
theorem chiCurve_five_eq_two_of_mod_31 {A B : ℤ}
    (hA : A ≡ 0 [ZMOD 31]) (hB : B ≡ 11 [ZMOD 31]) :
    chiCurve 5 A B = 2 := by
  have hA' : (A : ZMod 31) = 0 := by
    simpa only [Int.cast_zero] using (ZMod.intCast_eq_intCast_iff A 0 31).mpr hA
  have hB' : (B : ZMod 31) = 11 := by
    simpa only [Int.cast_ofNat] using (ZMod.intCast_eq_intCast_iff B 11 31).mpr hB
  have hW : shortCurve (A : ZMod 31) (B : ZMod 31) =
      WeierstrassCurve.mk 0 0 0 (0 : ZMod 31) 11 := by
    rw [hA', hB', shortCurve_def]
  have hE0 : (shortCurve ((0 : ℤ) : ZMod 31) ((11 : ℤ) : ZMod 31)).IsElliptic :=
    isElliptic_shortCurve_zmod_of_coprime (N := 31) (A := 0) (B := 11) (d := 19)
      (by norm_num) (by norm_num) (by decide)
  have hE : (shortCurve (A : ZMod 31) (B : ZMod 31)).IsElliptic := by
    rw [hA', hB']
    simpa only [Int.cast_zero, Int.cast_ofNat] using hE0
  have _ : Fact (Nat.Prime 31) := ⟨by decide⟩
  rw [chiCurve_eq_two_iff]
  refine ⟨31, inferInstance, hE, ?_⟩
  rw [hW]
  exact e_0_11_f31_addEquiv

end ChiCurve

/-! ### 2. General $p$-group rank formula and sharp elementary-abelian rank bound -/

section RankBound

private lemma isPGroup_of_addEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H] {p : ℕ}
    (e : G ≃+ H) (hG : IsPGroup p (Multiplicative G)) :
    IsPGroup p (Multiplicative H) := by
  intro y
  obtain ⟨k, hk⟩ := hG (Multiplicative.ofAdd (e.symm (Multiplicative.toAdd y)))
  refine ⟨k, ?_⟩
  change (p ^ k) • Multiplicative.toAdd y = 0
  have hk' : (p ^ k) • e.symm (Multiplicative.toAdd y) = 0 := hk
  have hmap := congrArg e hk'
  rw [map_nsmul, e.apply_symm_apply, map_zero] at hmap
  exact hmap

private lemma isPGroup_of_nsmul_eq_zero {G : Type*} [AddCommGroup G] {p : ℕ}
    (h : ∀ x : G, p • x = 0) : IsPGroup p (Multiplicative G) := fun x ↦
  ⟨1, by
    change (p ^ 1) • Multiplicative.toAdd x = 0
    rw [pow_one]
    exact h (Multiplicative.toAdd x)⟩

private lemma isPGroup_pi_factor {ι : Type*} {G : ι → Type*} [∀ i, AddCommGroup (G i)] {p : ℕ}
    (h : IsPGroup p (Multiplicative (∀ i, G i))) (i : ι) :
    IsPGroup p (Multiplicative (G i)) := by
  classical
  intro x
  let f : ∀ j, G j := Function.update 0 i (Multiplicative.toAdd x)
  obtain ⟨k, hk⟩ := h (Multiplicative.ofAdd f)
  refine ⟨k, ?_⟩
  change (p ^ k) • Multiplicative.toAdd x = 0
  have hk' : (p ^ k) • f = 0 := hk
  have hi := congrFun hk' i
  simpa [f] using hi

private lemma nsmul_eq_zero_pi_factor {ι : Type*} {G : ι → Type*} [∀ i, AddCommGroup (G i)]
    {p : ℕ} (h : ∀ f : ∀ i, G i, p • f = 0) (i : ι) (x : G i) :
    p • x = 0 := by
  classical
  let f : ∀ j, G j := Function.update 0 i x
  have hi := congrFun (h f) i
  simpa [f] using hi

private lemma isPGroup_prod_of_isPGroup {G H : Type*} [AddCommGroup G] [AddCommGroup H] {p : ℕ}
    (hG : IsPGroup p (Multiplicative G)) (hH : IsPGroup p (Multiplicative H)) :
    IsPGroup p (Multiplicative (G × H)) := by
  intro x
  obtain ⟨k₁, hk₁⟩ := hG (Multiplicative.ofAdd (Multiplicative.toAdd x).1)
  obtain ⟨k₂, hk₂⟩ := hH (Multiplicative.ofAdd (Multiplicative.toAdd x).2)
  refine ⟨max k₁ k₂, ?_⟩
  change (p ^ max k₁ k₂) • Multiplicative.toAdd x = 0
  have h1 : (p ^ k₁) • (Multiplicative.toAdd x).1 = 0 := hk₁
  have h2 : (p ^ k₂) • (Multiplicative.toAdd x).2 = 0 := hk₂
  ext
  · change (p ^ max k₁ k₂) • (Multiplicative.toAdd x).1 = 0
    rw [show max k₁ k₂ = (max k₁ k₂ - k₁) + k₁ by omega, pow_add, mul_nsmul', h1, smul_zero]
  · change (p ^ max k₁ k₂) • (Multiplicative.toAdd x).2 = 0
    rw [show max k₁ k₂ = (max k₁ k₂ - k₂) + k₂ by omega, pow_add, mul_nsmul', h2, smul_zero]

private lemma isPGroup_of_natCard_eq_pow {G : Type*} [AddCommGroup G] [Finite G]
    {p k : ℕ} (hp : p.Prime) (hcard : Nat.card G = p ^ k) :
    IsPGroup p (Multiplicative G) := by
  have _ : Fact p.Prime := ⟨hp⟩
  rw [IsPGroup.iff_card]
  exact ⟨k, (Nat.card_congr Multiplicative.toAdd).trans hcard⟩

private lemma card_point_zmod_lt_sq {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (W : WeierstrassCurve (ZMod p)) [W.IsElliptic] :
    Nat.card W.toAffine.Point < p ^ 2 := by
  have hhasse := hasse_bound_zmod W
  by_contra hge
  push Not at hge
  have hpz : (3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp3
  have hgez : ((p : ℤ) ^ 2 : ℤ) ≤ (Nat.card W.toAffine.Point : ℤ) := by exact_mod_cast hge
  have hd : (p : ℤ) ^ 2 - (p : ℤ) - 1 ≤ (Nat.card W.toAffine.Point : ℤ) - ((p : ℤ) + 1) := by
    linarith
  have hd_pos : (0 : ℤ) ≤ (p : ℤ) ^ 2 - (p : ℤ) - 1 := by nlinarith
  have hsq : ((p : ℤ) ^ 2 - (p : ℤ) - 1) ^ 2 ≤
      ((Nat.card W.toAffine.Point : ℤ) - ((p : ℤ) + 1)) ^ 2 := by nlinarith
  have hgt : 4 * (p : ℤ) < ((p : ℤ) ^ 2 - (p : ℤ) - 1) ^ 2 := by
    have h1 : (2 * (p : ℤ) - 1) ≤ (p : ℤ) ^ 2 - (p : ℤ) - 1 := by nlinarith
    have h2 : (0 : ℤ) ≤ 2 * (p : ℤ) - 1 := by linarith
    nlinarith
  linarith

private lemma isPGroup_point_zmod_self_card {p e : ℕ} [Fact p.Prime] (he : 1 ≤ e) (A B : ℤ)
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic]
    (hP : IsPGroup p (Multiplicative
      (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))))) :
    Nat.card (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point = 1 ∨
      Nat.card (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point = p := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := three_le_of_isElliptic_shortCurve_zmod he (A := A) (B := B)
  have _ : (shortCurve (A : ZMod p) (B : ZMod p)).IsElliptic :=
    isElliptic_shortCurve_zmod_prime_of_pow he
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card (p := p)).mp hP
  have hcardE : Nat.card (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))) =
      p ^ k := (Nat.card_congr Multiplicative.toAdd).symm.trans hk
  rw [natCard_ringPoint_zmodPow p e he A B] at hcardE
  have hdvd : Nat.card (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point ∣ p ^ k :=
    ⟨p ^ (e - 1), by rw [mul_comm, hcardE]⟩
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hlt : p ^ m < p ^ 2 := by
    rw [← hm]
    exact card_point_zmod_lt_sq hp3 (shortCurve (A : ZMod p) (B : ZMod p))
  have hm2 : m < 2 := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
  interval_cases m
  · exact Or.inl (by simpa using hm)
  · exact Or.inr (by simpa using hm)

private lemma addGroupRank_zmod_le_one (n : ℕ) [NeZero n] : addGroupRank (ZMod n) ≤ 1 :=
  (addGroupRank_le_one_iff_isAddCyclic (G := ZMod n)).mpr inferInstance

private lemma addGroupRank_zmodPow_self_le_two {p e : ℕ} [Fact p.Prime] (he : 1 ≤ e) (A B : ℤ)
    [(shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e))).IsElliptic]
    (hP : IsPGroup p (Multiplicative
      (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))))) :
    addGroupRank (RingPoint (shortCurve (A : ZMod (p ^ e)) (B : ZMod (p ^ e)))) ≤ 2 := by
  have hp : p.Prime := Fact.out
  have _ : (shortCurve (A : ZMod p) (B : ZMod p)).IsElliptic :=
    isElliptic_shortCurve_zmod_prime_of_pow he
  have _ : Finite (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point :=
    Finite.of_equiv _ (RingPoint.toAffineAddEquiv (shortCurve (A : ZMod p) (B : ZMod p))).toEquiv
  have _ : NeZero (p ^ (e - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rcases isPGroup_point_zmod_self_card he A B hP with h1 | hpcard
  · have hcop : p.Coprime (Nat.card (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point) := by
      rw [h1]; exact Nat.coprime_one_right p
    let eqv := nonAnomalous_toAffine_addEquiv p e he A B hcop
    rw [addGroupRank_congr eqv]
    have hsub : Subsingleton (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point :=
      Finite.card_le_one_iff_subsingleton.mp h1.le
    have hr0 : addGroupRank (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point = 0 :=
      addGroupRank_eq_zero_iff.mpr hsub
    have hle := addGroupRank_prod_le
      (G := (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point) (H := ZMod (p ^ (e - 1)))
    have hr1 : addGroupRank (ZMod (p ^ (e - 1))) ≤ 1 := addGroupRank_zmod_le_one (p ^ (e - 1))
    omega
  · rcases anomalous_cyclic_or_split p e he A B hpcard with hCyc | hSpl
    · obtain ⟨eqv⟩ := hCyc
      rw [addGroupRank_congr eqv, addGroupRank_zmod_primePow hp he]
      decide
    · obtain ⟨eqv⟩ := hSpl
      rw [addGroupRank_congr eqv]
      have hle := addGroupRank_prod_le (G := ZMod p) (H := ZMod (p ^ (e - 1)))
      have hr1 : addGroupRank (ZMod p) = 1 := addGroupRank_zmod_prime hp
      have hr2 : addGroupRank (ZMod (p ^ (e - 1))) ≤ 1 := addGroupRank_zmod_le_one (p ^ (e - 1))
      omega

private lemma exponent_eq_one_of_isPGroup_ne {p q e : ℕ} (hp : p.Prime) [Fact q.Prime]
    (hqne : q ≠ p) (he : 1 ≤ e) (A B : ℤ)
    [(shortCurve (A : ZMod (q ^ e)) (B : ZMod (q ^ e))).IsElliptic]
    (hP : IsPGroup p (Multiplicative
      (RingPoint (shortCurve (A : ZMod (q ^ e)) (B : ZMod (q ^ e)))))) :
    e = 1 := by
  have _ : Fact p.Prime := ⟨hp⟩
  have hq : q.Prime := Fact.out
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card (p := p)).mp hP
  have hcardE : Nat.card (RingPoint (shortCurve (A : ZMod (q ^ e)) (B : ZMod (q ^ e)))) =
      p ^ k := (Nat.card_congr Multiplicative.toAdd).symm.trans hk
  rw [natCard_ringPoint_zmodPow q e he A B] at hcardE
  by_contra hne
  have he2 : 2 ≤ e := by omega
  have hq_dvd_pow : q ∣ q ^ (e - 1) := dvd_pow_self q (by omega)
  have hq_dvd_pk : q ∣ p ^ k := hq_dvd_pow.trans ⟨_, hcardE.symm⟩
  have hq_dvd_p : q ∣ p := hq.dvd_of_dvd_pow hq_dvd_pk
  exact hqne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hq_dvd_p)

private noncomputable def zmodPowOne_toAffineAddEquiv {q : ℕ} [Fact q.Prime] (A B : ℤ)
    [(shortCurve (A : ZMod (q ^ 1)) (B : ZMod (q ^ 1))).IsElliptic] :
    RingPoint (shortCurve (A : ZMod (q ^ 1)) (B : ZMod (q ^ 1))) ≃+
      (shortCurve (A : ZMod q) (B : ZMod q)).toAffine.Point := by
  have _ : (shortCurve (A : ZMod q) (B : ZMod q)).IsElliptic :=
    isElliptic_shortCurve_zmod_prime_of_pow (p := q) (e := 1) le_rfl
  refine AddEquiv.ofBijective (zmodProjToAffine q 1 le_rfl A B)
    ⟨?_, zmodProjToAffine_surjective le_rfl⟩
  rw [← AddMonoidHom.ker_eq_bot_iff, ker_zmodProjToAffine_eq_zmultiples]
  have hord : addOrderOf (genInfPoint q 1 le_rfl A B) = 1 := by
    rw [addOrderOf_genInfPoint]; simp
  have hzero : genInfPoint q 1 le_rfl A B = 0 := by
    have h := addOrderOf_nsmul_eq_zero (genInfPoint q 1 le_rfl A B)
    rwa [hord, one_nsmul] at h
  rw [hzero]
  exact AddSubgroup.zmultiples_zero_eq_bot

private lemma zmodPow_toAffine_nonempty_of_eq_one {q e : ℕ} [Fact q.Prime] (he : e = 1) (A B : ℤ)
    [(shortCurve (A : ZMod (q ^ e)) (B : ZMod (q ^ e))).IsElliptic] :
    Nonempty (RingPoint (shortCurve (A : ZMod (q ^ e)) (B : ZMod (q ^ e))) ≃+
      (shortCurve (A : ZMod q) (B : ZMod q)).toAffine.Point) := by
  subst he
  exact ⟨zmodPowOne_toAffineAddEquiv A B⟩

private lemma hassePrimeSet_finite (p : ℕ) : (hassePrimeSet p).Finite := by
  refine Set.Finite.subset (Set.finite_Icc (0 : ℤ) (3 * (p : ℤ) + 1)) ?_
  intro q hq
  rw [hassePrimeSet_def] at hq
  obtain ⟨hqpos, -, -, hqle⟩ := hq
  push_cast at hqle
  refine ⟨hqpos.le, ?_⟩
  have hsqrt : Real.sqrt (p : ℝ) ≤ (p : ℝ) := by
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    rcases eq_or_lt_of_le hp0 with hpz | hpp
    · rw [← hpz]; simp
    · have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
        have : 1 ≤ p := by exact_mod_cast (show (0 : ℝ) < (p : ℝ) from hpp)
        exact_mod_cast this
      exact Real.sqrt_le_iff.mpr ⟨hp0, by nlinarith⟩
  have hqr : (q : ℝ) ≤ 3 * (p : ℝ) + 1 := by linarith
  exact_mod_cast hqr

/-- General `p`-group rank formula for an elliptic curve over `ZMod N`: if `E_{A,B}(ZMod N)` is a
finite abelian `p`-group (`1 ≤ N`), then every prime factor `q ≠ p` of `N` has
`N.factorization q = 1`, every prime-power factor has rank at most `2`, and `addGroupRank` is the
exact sum of the ranks of the prime-power factors. -/
theorem rank_eq_sum_primeFactors_of_isPGroup {p N : ℕ} [NeZero N] (hp : p.Prime) (hN : 1 ≤ N)
    (A B : ℤ) [(shortCurve (A : ZMod N) (B : ZMod N)).IsElliptic]
    (hP : IsPGroup p (Multiplicative
      (RingPoint (shortCurve (A : ZMod N) (B : ZMod N))))) :
    (∀ q ∈ N.primeFactors, q ≠ p → N.factorization q = 1) ∧
    (∀ q : N.primeFactors,
      let _ : NeZero ((q : ℕ) ^ N.factorization q) :=
        ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors q.2).ne_zero⟩
      let _ : (shortCurve (A : ZMod ((q : ℕ) ^ N.factorization q))
          (B : ZMod ((q : ℕ) ^ N.factorization q))).IsElliptic :=
        isElliptic_shortCurve_zmod_of_dvd (Nat.ordProj_dvd N q)
      addGroupRank (RingPoint (shortCurve (A : ZMod ((q : ℕ) ^ N.factorization q))
        (B : ZMod ((q : ℕ) ^ N.factorization q)))) ≤ 2) ∧
    addGroupRank (RingPoint (shortCurve (A : ZMod N) (B : ZMod N))) =
      ∑ q : N.primeFactors,
        let _ : NeZero ((q : ℕ) ^ N.factorization q) :=
          ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors q.2).ne_zero⟩
        let _ : (shortCurve (A : ZMod ((q : ℕ) ^ N.factorization q))
            (B : ZMod ((q : ℕ) ^ N.factorization q))).IsElliptic :=
          isElliptic_shortCurve_zmod_of_dvd (Nat.ordProj_dvd N q)
        addGroupRank (RingPoint (shortCurve (A : ZMod ((q : ℕ) ^ N.factorization q))
          (B : ZMod ((q : ℕ) ^ N.factorization q)))) := by
  have _ (q : N.primeFactors) : NeZero ((q : ℕ) ^ N.factorization q) :=
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors q.2).ne_zero⟩
  have _ (q : N.primeFactors) :
      (shortCurve (A : ZMod ((q : ℕ) ^ N.factorization q))
        (B : ZMod ((q : ℕ) ^ N.factorization q))).IsElliptic :=
    isElliptic_shortCurve_zmod_of_dvd (Nat.ordProj_dvd N q)
  let eqv := shortCurve_zmod_primeFactors_addEquiv hN A B
  have hPpi : IsPGroup p (Multiplicative (∀ q : N.primeFactors,
      RingPoint (shortCurve (A : ZMod ((q : ℕ) ^ N.factorization q))
        (B : ZMod ((q : ℕ) ^ N.factorization q))))) :=
    isPGroup_of_addEquiv eqv hP
  have hPfac : ∀ q : N.primeFactors, IsPGroup p (Multiplicative
      (RingPoint (shortCurve (A : ZMod ((q : ℕ) ^ N.factorization q))
        (B : ZMod ((q : ℕ) ^ N.factorization q))))) :=
    fun q ↦ isPGroup_pi_factor hPpi q
  have hfac_eq_one : ∀ q ∈ N.primeFactors, q ≠ p → N.factorization q = 1 := by
    intro q hq hqne
    have _ : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
    have _ : (shortCurve (A : ZMod (q ^ N.factorization q))
        (B : ZMod (q ^ N.factorization q))).IsElliptic :=
      isElliptic_shortCurve_zmod_of_dvd (Nat.ordProj_dvd N q)
    have he1 : 1 ≤ N.factorization q :=
      Nat.pos_of_ne_zero ((Finsupp.mem_support_iff).mp ((Nat.support_factorization N).symm ▸ hq))
    exact exponent_eq_one_of_isPGroup_ne hp hqne he1 A B (hPfac ⟨q, hq⟩)
  refine ⟨hfac_eq_one, ?_, ?_⟩
  · intro q
    dsimp only
    have _ : Fact (q : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors q.2⟩
    have he1 : 1 ≤ N.factorization q :=
      Nat.pos_of_ne_zero ((Finsupp.mem_support_iff).mp ((Nat.support_factorization N).symm ▸ q.2))
    by_cases hqp : (q : ℕ) = p
    · have hPq : IsPGroup (q : ℕ) (Multiplicative
          (RingPoint (shortCurve (A : ZMod ((q : ℕ) ^ N.factorization q))
            (B : ZMod ((q : ℕ) ^ N.factorization q))))) := hqp ▸ hPfac q
      exact addGroupRank_zmodPow_self_le_two he1 A B hPq
    · have h1 : N.factorization q = 1 := hfac_eq_one q.1 q.2 hqp
      have _ : (shortCurve (A : ZMod (q : ℕ)) (B : ZMod (q : ℕ))).IsElliptic :=
        isElliptic_shortCurve_zmod_prime_of_pow (p := (q : ℕ)) (e := N.factorization q) he1
      obtain ⟨eqvq⟩ := zmodPow_toAffine_nonempty_of_eq_one (q := (q : ℕ)) h1 A B
      rw [addGroupRank_congr eqvq]
      exact addGroupRank_point_zmod_le_two _
  · rw [addGroupRank_congr eqv]
    exact addGroupRank_pi_of_isPGroup hp hPfac

/-- Sharp rank bound for elementary abelian `p`-groups (`p ≥ 5`, `N ≥ 2`): if every point on
`E_{A,B}(ZMod N)` satisfies `p • P = 0`, then
`addGroupRank (RingPoint (shortCurve (A : ZMod N) (B : ZMod N)))` is at most
`hassePrimeCount p + chiCurve p A B + 1`. -/
theorem rank_le_of_elementary_pGroup {p N : ℕ} [NeZero N] (hp : p.Prime) (hp5 : 5 ≤ p)
    (hN : 2 ≤ N) (A B : ℤ) [(shortCurve (A : ZMod N) (B : ZMod N)).IsElliptic]
    (hexp : ∀ P : RingPoint (shortCurve (A : ZMod N) (B : ZMod N)), p • P = 0) :
    addGroupRank (RingPoint (shortCurve (A : ZMod N) (B : ZMod N))) ≤
      hassePrimeCount p + chiCurve p A B + 1 := by
  classical
  have hN1 : 1 ≤ N := by omega
  have _ (q : N.primeFactors) : NeZero ((q : ℕ) ^ N.factorization q) :=
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors q.2).ne_zero⟩
  have _ (q : N.primeFactors) :
      (shortCurve (A : ZMod ((q : ℕ) ^ N.factorization q))
        (B : ZMod ((q : ℕ) ^ N.factorization q))).IsElliptic :=
    isElliptic_shortCurve_zmod_of_dvd (Nat.ordProj_dvd N q)
  have hP : IsPGroup p (Multiplicative (RingPoint (shortCurve (A : ZMod N) (B : ZMod N)))) :=
    isPGroup_of_nsmul_eq_zero hexp
  obtain ⟨hfac_one, hr_le2, hsum⟩ := rank_eq_sum_primeFactors_of_isPGroup hp hN1 A B hP
  let eqv := shortCurve_zmod_primeFactors_addEquiv hN1 A B
  have hexp_pi : ∀ f : (∀ q : N.primeFactors,
      RingPoint (shortCurve (A : ZMod ((q : ℕ) ^ N.factorization q))
        (B : ZMod ((q : ℕ) ^ N.factorization q)))), p • f = 0 := fun f ↦ by
    have h := congrArg eqv (hexp (eqv.symm f))
    simpa [map_nsmul] using h
  let r : N.primeFactors → ℕ := fun q ↦
    addGroupRank (RingPoint (shortCurve (A : ZMod ((q : ℕ) ^ N.factorization q))
      (B : ZMod ((q : ℕ) ^ N.factorization q))))
  have htrich : ∀ q : N.primeFactors, (q : ℕ) ≠ p →
      r q = 0 ∨
      (r q = 1 ∧ ((q : ℕ) : ℤ) ∈ hassePrimeSet p \ {(p : ℤ)}) ∨
      (r q = 2 ∧
        let _ : Fact (q : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors q.2⟩
        ∃ _ : (shortCurve (A : ZMod (q : ℕ)) (B : ZMod (q : ℕ))).IsElliptic,
          Nonempty ((shortCurve (A : ZMod (q : ℕ)) (B : ZMod (q : ℕ))).toAffine.Point ≃+
            ZMod p × ZMod p)) := by
    intro q hqne
    have _ : Fact (q : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors q.2⟩
    have hq1 : N.factorization q = 1 := hfac_one q.1 q.2 hqne
    have hEllq : (shortCurve (A : ZMod (q : ℕ)) (B : ZMod (q : ℕ))).IsElliptic :=
      isElliptic_shortCurve_zmod_prime_of_pow (p := (q : ℕ)) (e := N.factorization q) (by omega)
    obtain ⟨eqvq⟩ := zmodPow_toAffine_nonempty_of_eq_one (q := (q : ℕ)) hq1 A B
    have hrank_q : r q =
        addGroupRank (shortCurve (A : ZMod (q : ℕ)) (B : ZMod (q : ℕ))).toAffine.Point :=
      addGroupRank_congr eqvq
    have hexpq : ∀ P : (shortCurve (A : ZMod (q : ℕ)) (B : ZMod (q : ℕ))).toAffine.Point,
        p • P = 0 := fun P ↦ by
      have h1 := nsmul_eq_zero_pi_factor hexp_pi q (eqvq.symm P)
      have h2 := congrArg eqvq h1
      simpa [map_nsmul] using h2
    have _ : Finite (shortCurve (A : ZMod (q : ℕ)) (B : ZMod (q : ℕ))).toAffine.Point :=
      Finite.of_equiv _ eqvq.toEquiv
    rcases point_zmod_trichotomy_of_nsmul_eq_zero hp _ hexpq with hsub | h1 | h2
    · left
      rw [hrank_q]
      exact addGroupRank_eq_zero_iff.mpr hsub
    · obtain ⟨e1⟩ := h1
      right; left
      refine ⟨?_, ?_, ?_⟩
      · rw [hrank_q, addGroupRank_congr e1, addGroupRank_zmod_prime hp]
      · refine natCast_mem_hassePrimeSet_of_card_point_eq
          (shortCurve (A : ZMod (q : ℕ)) (B : ZMod (q : ℕ))) ?_
        rw [Nat.card_congr e1.toEquiv, Nat.card_zmod]
      · simp only [Set.mem_singleton_iff, Nat.cast_inj]
        exact hqne
    · obtain ⟨e2⟩ := h2
      right; right
      refine ⟨?_, hEllq, ⟨e2⟩⟩
      rw [hrank_q, addGroupRank_congr e2, addGroupRank_prod_zmod_prime hp]
  let S_eq : Finset N.primeFactors := Finset.univ.filter fun q ↦ (q : ℕ) = p
  let S_one : Finset N.primeFactors := Finset.univ.filter fun q ↦ (q : ℕ) ≠ p ∧ r q = 1
  let S_two : Finset N.primeFactors := Finset.univ.filter fun q ↦ (q : ℕ) ≠ p ∧ r q = 2
  have hsum_le : ∑ q : N.primeFactors, r q ≤
      (∑ q ∈ S_eq, r q) + (∑ q ∈ S_one, r q) + (∑ q ∈ S_two, r q) := by
    have hsub : ∀ q : N.primeFactors, r q ≤
        (if q ∈ S_eq then r q else 0) + (if q ∈ S_one then r q else 0) +
          (if q ∈ S_two then r q else 0) := by
      intro q
      by_cases hqp : (q : ℕ) = p
      · have hmem : q ∈ S_eq := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqp⟩
        simp [hmem]; omega
      · rcases htrich q hqp with h0 | ⟨h1, -⟩ | ⟨h2, -⟩
        · simp [h0]
        · have hmem : q ∈ S_one := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqp, h1⟩
          simp [hmem]; omega
        · have hmem : q ∈ S_two := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqp, h2⟩
          simp [hmem]
    calc ∑ q : N.primeFactors, r q
        ≤ ∑ q : N.primeFactors,
            ((if q ∈ S_eq then r q else 0) + (if q ∈ S_one then r q else 0) +
              (if q ∈ S_two then r q else 0)) :=
          Finset.sum_le_sum fun q _ ↦ hsub q
      _ = (∑ q ∈ S_eq, r q) + (∑ q ∈ S_one, r q) + (∑ q ∈ S_two, r q) := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
  have hSeq : ∑ q ∈ S_eq, r q ≤ 2 := by
    have hcard : S_eq.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
      Subtype.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    calc ∑ q ∈ S_eq, r q ≤ ∑ _q ∈ S_eq, 2 := Finset.sum_le_sum fun q _ ↦ hr_le2 q
      _ = S_eq.card * 2 := by simp
      _ ≤ 1 * 2 := Nat.mul_le_mul_right 2 hcard
      _ = 2 := by norm_num
  have hSone : ∑ q ∈ S_one, r q ≤ hassePrimeCount p - 1 := by
    have hsum1 : ∑ q ∈ S_one, r q = S_one.card := by
      calc ∑ q ∈ S_one, r q = ∑ _q ∈ S_one, 1 :=
            Finset.sum_congr rfl fun q hq ↦ (Finset.mem_filter.mp hq).2.2
        _ = S_one.card := by simp
    rw [hsum1]
    have himg : (S_one.image fun q : N.primeFactors ↦ ((q : ℕ) : ℤ) : Set ℤ) ⊆
        hassePrimeSet p \ {(p : ℤ)} := by
      rintro z hz
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hz
      obtain ⟨q, hq, rfl⟩ := hz
      obtain ⟨-, hqne, hr1⟩ := Finset.mem_filter.mp hq
      rcases htrich q hqne with h0 | ⟨-, hmem⟩ | ⟨h2, -⟩
      · omega
      · exact hmem
      · omega
    have hinj : Set.InjOn (fun q : N.primeFactors ↦ ((q : ℕ) : ℤ)) (S_one : Set N.primeFactors) :=
      fun a _ b _ hab ↦ Subtype.ext (Nat.cast_injective hab)
    have hfin : (hassePrimeSet p).Finite := hassePrimeSet_finite p
    have hncard_le : (S_one.image fun q : N.primeFactors ↦ ((q : ℕ) : ℤ)).card ≤
        (hassePrimeSet p \ {(p : ℤ)}).ncard := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard himg hfin.sdiff
    have hcard_eq : (S_one.image fun q : N.primeFactors ↦ ((q : ℕ) : ℤ)).card = S_one.card :=
      Finset.card_image_of_injOn hinj
    have hdiff : (hassePrimeSet p \ {(p : ℤ)}).ncard = hassePrimeCount p - 1 := by
      rw [Set.ncard_sdiff_singleton_of_mem (prime_self_mem_hassePrimeSet hp), hassePrimeCount_def]
    omega
  have hStwo : ∑ q ∈ S_two, r q ≤ chiCurve p A B := by
    by_cases hne : S_two.Nonempty
    · obtain ⟨q₀, hq₀⟩ := hne
      obtain ⟨-, hq₀ne, hr₀⟩ := Finset.mem_filter.mp hq₀
      have hq₀iso : ∃ (hF : Fact (q₀ : ℕ).Prime)
          (hE : (shortCurve (A : ZMod (q₀ : ℕ)) (B : ZMod (q₀ : ℕ))).IsElliptic),
          Nonempty ((shortCurve (A : ZMod (q₀ : ℕ)) (B : ZMod (q₀ : ℕ))).toAffine.Point ≃+
            ZMod p × ZMod p) := by
        rcases htrich q₀ hq₀ne with h0 | ⟨h1, -⟩ | ⟨-, hE, hiso⟩
        · omega
        · omega
        · exact ⟨⟨Nat.prime_of_mem_primeFactors q₀.2⟩, hE, hiso⟩
      obtain ⟨hF₀, hE₀, hiso₀⟩ := hq₀iso
      have hchi : chiCurve p A B = 2 :=
        (chiCurve_eq_two_iff p A B).mpr ⟨q₀.1, hF₀, hE₀, hiso₀⟩
      have hcard : S_two.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
        obtain ⟨-, hane, hra⟩ := Finset.mem_filter.mp ha
        obtain ⟨-, hbne, hrb⟩ := Finset.mem_filter.mp hb
        have ha_iso : ∃ (hFa : Fact (a : ℕ).Prime)
            (hEa : (shortCurve (A : ZMod (a : ℕ)) (B : ZMod (a : ℕ))).IsElliptic),
            Nonempty ((shortCurve (A : ZMod (a : ℕ)) (B : ZMod (a : ℕ))).toAffine.Point ≃+
              ZMod p × ZMod p) := by
          rcases htrich a hane with h0 | ⟨h1, -⟩ | ⟨-, hEa, hiso⟩
          · omega
          · omega
          · exact ⟨⟨Nat.prime_of_mem_primeFactors a.2⟩, hEa, hiso⟩
        have hb_iso : ∃ (hFb : Fact (b : ℕ).Prime)
            (hEb : (shortCurve (A : ZMod (b : ℕ)) (B : ZMod (b : ℕ))).IsElliptic),
            Nonempty ((shortCurve (A : ZMod (b : ℕ)) (B : ZMod (b : ℕ))).toAffine.Point ≃+
              ZMod p × ZMod p) := by
          rcases htrich b hbne with h0 | ⟨h1, -⟩ | ⟨-, hEb, hiso⟩
          · omega
          · omega
          · exact ⟨⟨Nat.prime_of_mem_primeFactors b.2⟩, hEb, hiso⟩
        obtain ⟨hFa, hEa, hisoa⟩ := ha_iso
        obtain ⟨hFb, hEb, hisob⟩ := hb_iso
        exact Subtype.ext (eq_of_nonempty_addEquiv_prod_zmod_prime hp hp5 _ _ hisoa hisob)
      rw [hchi]
      calc ∑ q ∈ S_two, r q ≤ ∑ _q ∈ S_two, 2 :=
            Finset.sum_le_sum fun q hq ↦ (Finset.mem_filter.mp hq).2.2.le
        _ = S_two.card * 2 := by simp
        _ ≤ 1 * 2 := Nat.mul_le_mul_right 2 hcard
        _ = 2 := by norm_num
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact Nat.zero_le _
  have h1le : 1 ≤ hassePrimeCount p := one_le_hassePrimeCount hp
  rw [hsum]
  change ∑ q : N.primeFactors, r q ≤ hassePrimeCount p + chiCurve p A B + 1
  omega

end RankBound

/-! ### 3. Concrete computation helpers for prime-field curves and anomalous splits -/

section ConcreteHelpers

private lemma natCard_shortCurve_zmod_eq (p : ℕ) [NeZero p] [Fact p.Prime] (A B : ZMod p)
    [(shortCurve A B).IsElliptic] :
    Nat.card (shortCurve A B).toAffine.Point =
      1 + ((Finset.univ : Finset (ZMod p × ZMod p)).filter
        fun xy ↦ xy.2 ^ 2 = xy.1 ^ 3 + A * xy.1 + B).card := by
  classical
  let W := shortCurve A B
  have hpred : ∀ xy : ZMod p × ZMod p,
      W.toAffine.Nonsingular xy.1 xy.2 ↔ xy.2 ^ 2 = xy.1 ^ 3 + A * xy.1 + B := fun xy ↦ by
    rw [← W.toAffine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
    simp [W, shortCurve_def]
  rw [Nat.card_congr W.toAffine.nonsingularPointEquiv]
  change Nat.card (Option {xy : ZMod p × ZMod p // W.toAffine.Nonsingular xy.1 xy.2}) = _
  rw [Nat.card_congr (Equiv.optionCongr (Equiv.subtypeEquivRight hpred)),
    Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_subtype, add_comm]

private lemma ringPoint_add_via_T {n : ℕ} [NeZero n] {A B : ZMod n} [(shortCurve A B).IsElliptic]
    {v w u : Fin 3 → ZMod n} (hv : Module.IsUnimodular (ZMod n) v)
    (hveq : (shortCurve A B).toProjective.Equation v)
    (hw : Module.IsUnimodular (ZMod n) w)
    (hweq : (shortCurve A B).toProjective.Equation w)
    (hu : Module.IsUnimodular (ZMod n) u)
    (hueq : (shortCurve A B).toProjective.Equation u)
    (c cinv : ZMod n) (hc : c * cinv = 1)
    (h0 : bosmaLenstraT A B v w 0 = c * u 0) (h1 : bosmaLenstraT A B v w 1 = c * u 1)
    (h2 : bosmaLenstraT A B v w 2 = c * u 2) :
    RingPoint.mk hv hveq + RingPoint.mk hw hweq = RingPoint.mk hu hueq := by
  let uc : (ZMod n)ˣ := ⟨c, cinv, hc, mul_comm c cinv ▸ hc⟩
  have hT : bosmaLenstraT A B v w = uc • u := by
    ext i; fin_cases i
    · simpa [Units.smul_def, uc] using h0
    · simpa [Units.smul_def, uc] using h1
    · simpa [Units.smul_def, uc] using h2
  rw [RingPoint.add_eq_mk_of_bosmaLenstra hv hveq hw hweq 0 1 (by simp)
    (hT ▸ (Units.isUnimodular_smul_iff uc).mpr hu)
    (hT ▸ ((shortCurve A B).toProjective.equation_smul u uc.isUnit).mpr hueq),
    RingPoint.mk_eq_mk_iff]
  exact ⟨uc, hT.symm⟩

private lemma not_isInfinity_of_isAffine {R : Type*} [CommRing R] {W : WeierstrassCurve R}
    {P : RingPoint W} (haff : P.IsAffine) : ¬ P.IsInfinity := by
  refine RingPoint.ind (fun v hv heq ↦ ?_) P haff
  rw [RingPoint.isAffine_mk_iff, RingPoint.isInfinity_mk_iff]
  exact not_not.mpr

private lemma isAffine_castAddEquiv {R : Type*} [CommRing R] [HasRankOneColumnCombination R]
    {W₁ W₂ : WeierstrassCurve R} [W₁.IsElliptic] [W₂.IsElliptic] (h : W₁ = W₂)
    {P : RingPoint W₁} (hP : P.IsAffine) : (RingPoint.castAddEquiv h P).IsAffine := by
  subst h
  simpa [ringPoint_cast_rfl] using hP

private def zmodAddEquivOfEq {m n : ℕ} (h : m = n) : ZMod m ≃+ ZMod n := by
  subst h; exact AddEquiv.refl _

/-- An anomalous curve over `ZMod (p ^ 2)` having an affine `p`-torsion point must split as
`ZMod p × ZMod p`. -/
private lemma anomalous_split_of_affine_torsion {p : ℕ} [Fact p.Prime] {A B : ℤ}
    [(shortCurve (A : ZMod (p ^ 2)) (B : ZMod (p ^ 2))).IsElliptic]
    (hanom : Nat.card (shortCurve (A : ZMod p) (B : ZMod p)).toAffine.Point = p)
    (P : RingPoint (shortCurve (A : ZMod (p ^ 2)) (B : ZMod (p ^ 2))))
    (hPaff : P.IsAffine) (hpP : p • P = 0) :
    Nonempty (RingPoint (shortCurve (A : ZMod (p ^ 2)) (B : ZMod (p ^ 2))) ≃+
      ZMod p × ZMod p) := by
  have hp : p.Prime := Fact.out
  rcases anomalous_cyclic_or_split p 2 (by decide) A B hanom with hCyc | hSpl
  · obtain ⟨eCyc⟩ := hCyc
    exfalso
    let E := RingPoint (shortCurve (A : ZMod (p ^ 2)) (B : ZMod (p ^ 2)))
    let g : E := genInfPoint p 2 (by decide) A B
    have hg_ord : addOrderOf g = p := by
      have h := addOrderOf_genInfPoint p 2 (by decide) A B
      simpa using h
    have hpg : p • g = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp hg_ord.dvd
    have hle : AddSubgroup.zmultiples g ≤ AddSubgroup.torsionBy E (p : ℤ) := by
      intro x hx
      obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
      change (p : ℤ) • (m • g) = 0
      rw [← mul_zsmul, mul_comm, mul_zsmul, natCast_zsmul, hpg, zsmul_zero]
    have hP_tor : P ∈ AddSubgroup.torsionBy E (p : ℤ) := by
      change (p : ℤ) • P = 0
      rwa [natCast_zsmul]
    have hcard_zmult : Nat.card (AddSubgroup.zmultiples g) = p := by
      rw [Nat.card_zmultiples, hg_ord]
    have hcard_tor : Nat.card (AddSubgroup.torsionBy E (p : ℤ)) = p := by
      have hPz : IsPGroup p (Multiplicative (ZMod (p ^ 2))) :=
        isPGroup_of_natCard_eq_pow hp (Nat.card_zmod (p ^ 2))
      have hPE : IsPGroup p (Multiplicative E) := isPGroup_of_addEquiv eCyc.symm hPz
      rw [natCard_torsionBy_eq_pow_addGroupRank_of_isPGroup hp hPE,
        addGroupRank_congr eCyc, addGroupRank_zmod_primePow hp (by decide), pow_one]
    have heq_sub : AddSubgroup.zmultiples g = AddSubgroup.torsionBy E (p : ℤ) := by
      apply SetLike.coe_injective
      refine Set.eq_of_subset_of_ncard_le hle ?_ (Set.toFinite _)
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact (hcard_tor.trans hcard_zmult.symm).le
    have hP_mem_ker : P ∈ (zmodProjToAffine p 2 (by decide) A B).ker := by
      rw [ker_zmodProjToAffine_eq_zmultiples, heq_sub]
      exact hP_tor
    have hPinf : P.IsInfinity :=
      (isInfinity_zmodPow_iff_toAffine_eq_zero (by decide) P).mpr hP_mem_ker
    exact not_isInfinity_of_isAffine hPaff hPinf
  · obtain ⟨eSpl⟩ := hSpl
    exact ⟨eSpl.trans ((AddEquiv.refl (ZMod p)).prodCongr (zmodAddEquivOfEq (by simp)))⟩

private noncomputable def addEquivZModOfNatCardPrime {G : Type*} [AddCommGroup G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card G = p) : G ≃+ ZMod p := by
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have hnt : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; exact hp.one_lt)
  let x : G := (exists_ne (0 : G)).choose
  have hx : x ≠ 0 := (exists_ne (0 : G)).choose_spec
  have hord_dvd : addOrderOf x ∣ p := by
    rw [← hcard]
    exact addOrderOf_dvd_natCard x
  have hord_ne1 : addOrderOf x ≠ 1 := fun h1 ↦ hx (by
    have h := addOrderOf_nsmul_eq_zero x
    rwa [h1, one_nsmul] at h)
  have hord : addOrderOf x = p := (hp.eq_one_or_self_of_dvd _ hord_dvd).resolve_left hord_ne1
  let f : ZMod p →+ G := ZMod.lift p ⟨zmultiplesHom G x, by
    change (p : ℤ) • x = 0
    rw [natCast_zsmul]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp hord.dvd⟩
  have hf1 : f 1 = x := by
    have h := ZMod.lift_coe (n := p) ⟨zmultiplesHom G x, by
      change (p : ℤ) • x = 0
      rw [natCast_zsmul]
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mp hord.dvd⟩ 1
    simpa [f] using h
  have hfinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have hfval : f a = a.val • x := by
      have ha' : a = a.val • (1 : ZMod p) := by rw [nsmul_one, ZMod.natCast_zmod_val]
      conv_lhs => rw [ha']
      rw [map_nsmul, hf1]
    rw [hfval] at ha
    have hdvd' : addOrderOf x ∣ a.val := addOrderOf_dvd_of_nsmul_eq_zero ha
    rw [hord] at hdvd'
    have hv0 : a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' (ZMod.val_lt a)
    exact (ZMod.val_eq_zero a).mp hv0
  have _ : Fintype G := Fintype.ofFinite G
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hfinj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_zmod, hcard]⟩
  exact (AddEquiv.ofBijective f hbij).symm

private lemma addGroupRank_pos_of_natCard_gt_one {G : Type*} [AddCommGroup G] [Finite G]
    (hgt : 1 < Nat.card G) : 1 ≤ addGroupRank G := by
  have hnt : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp hgt
  have hne : addGroupRank G ≠ 0 := by
    intro h0
    have hsub := addGroupRank_eq_zero_iff.mp h0
    exact not_subsingleton G hsub
  omega

private def addEquivProdPiFin (A : Type*) [AddCommGroup A] (n : ℕ) :
    A × (Fin n → A) ≃+ (Fin (n + 1) → A) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, Fin.tail f)
  left_inv p := Prod.ext (by simp) (by simp)
  right_inv f := Fin.cons_self_tail f
  map_add' p q := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [Fin.cons]
    · intro j; simp [Fin.cons]

private def addEquivPiFinFive (A : Type*) [AddCommGroup A] :
    (A × A) × (A × (A × A)) ≃+ (Fin 5 → A) :=
  let e1 : A ≃+ (Fin 1 → A) := (AddEquiv.funUnique (Fin 1) A).symm
  let e2 : A × A ≃+ (Fin 2 → A) := (AddEquiv.refl A |>.prodCongr e1).trans (addEquivProdPiFin A 1)
  let e3 : A × (A × A) ≃+ (Fin 3 → A) :=
    (AddEquiv.refl A |>.prodCongr e2).trans (addEquivProdPiFin A 2)
  let e4 : A × (A × (A × A)) ≃+ (Fin 4 → A) :=
    (AddEquiv.refl A |>.prodCongr e3).trans (addEquivProdPiFin A 3)
  (AddEquiv.prodAssoc (M := A) (N := A) (P := A × (A × A))).trans
    ((AddEquiv.refl A |>.prodCongr e4).trans (addEquivProdPiFin A 4))

private def addEquivPiFinEight (A : Type*) [AddCommGroup A] :
    (A × A) × (A × (A × (A × (A × (A × A))))) ≃+ (Fin 8 → A) :=
  let e1 : A ≃+ (Fin 1 → A) := (AddEquiv.funUnique (Fin 1) A).symm
  let e2 : A × A ≃+ (Fin 2 → A) := (AddEquiv.refl A |>.prodCongr e1).trans (addEquivProdPiFin A 1)
  let e3 : A × (A × A) ≃+ (Fin 3 → A) :=
    (AddEquiv.refl A |>.prodCongr e2).trans (addEquivProdPiFin A 2)
  let e4 : A × (A × (A × A)) ≃+ (Fin 4 → A) :=
    (AddEquiv.refl A |>.prodCongr e3).trans (addEquivProdPiFin A 3)
  let e5 : A × (A × (A × (A × A))) ≃+ (Fin 5 → A) :=
    (AddEquiv.refl A |>.prodCongr e4).trans (addEquivProdPiFin A 4)
  let e6 : A × (A × (A × (A × (A × A)))) ≃+ (Fin 6 → A) :=
    (AddEquiv.refl A |>.prodCongr e5).trans (addEquivProdPiFin A 5)
  let e7 : A × (A × (A × (A × (A × (A × A))))) ≃+ (Fin 7 → A) :=
    (AddEquiv.refl A |>.prodCongr e6).trans (addEquivProdPiFin A 6)
  (AddEquiv.prodAssoc (M := A) (N := A) (P := _)).trans
    ((AddEquiv.refl A |>.prodCongr e7).trans (addEquivProdPiFin A 7))

end ConcreteHelpers

section ConcreteWitnesses

local instance instFactPrime7_pgr : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance instFactPrime11_pgr : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance instFactPrime17_pgr : Fact (Nat.Prime 17) := ⟨by decide⟩
local instance instFactPrime19_pgr : Fact (Nat.Prime 19) := ⟨by decide⟩
local instance instFactPrime23_pgr : Fact (Nat.Prime 23) := ⟨by decide⟩

/-! ### 4. Counterexample at `p = 5` for general `p`-groups -/

section CounterexampleP5

/-- Ellipticity of `E_{34100403, 14547877}` over `ZMod 40302325`
(`40302325 = 5² · 7 · 17 · 19 · 23 · 31`). -/
theorem isElliptic_erratum4 :
    (shortCurve (34100403 : ZMod 40302325) 14547877).IsElliptic := by
  have h := isElliptic_shortCurve_zmod_of_coprime (N := 40302325)
    (A := 34100403) (B := 14547877) (d := 15609759)
    (by norm_num) (by norm_num) (by decide)
  simpa only [Int.cast_ofNat] using h

/-- Scoped ellipticity instance for the `p = 5` counterexample curve. -/
scoped instance instIsElliptic_erratum4 :
    (shortCurve (34100403 : ZMod 40302325) 14547877).IsElliptic :=
  isElliptic_erratum4

private lemma e_3_2_zmod25_split :
    ∃ _ : (shortCurve (3 : ZMod (5 ^ 2)) 2).IsElliptic,
      Nonempty (RingPoint (shortCurve (3 : ZMod (5 ^ 2)) 2) ≃+ ZMod 5 × ZMod 5) := by
  have hE25 : (shortCurve (3 : ZMod (5 ^ 2)) 2).IsElliptic := by
    have h := isElliptic_shortCurve_zmod_of_coprime (N := 5 ^ 2) (A := 3) (B := 2) (d := 9)
      (by norm_num) (by norm_num) (by decide)
    simpa only [Int.cast_ofNat] using h
  refine ⟨hE25, ?_⟩
  have hE25' : (shortCurve ((3 : ℤ) : ZMod (5 ^ 2)) ((2 : ℤ) : ZMod (5 ^ 2))).IsElliptic := by
    simpa only [Int.cast_ofNat] using hE25
  have _ : (shortCurve (3 : ZMod 5) 2).IsElliptic := by
    simpa only [Int.cast_ofNat] using
      isElliptic_shortCurve_zmod_prime_of_pow (p := 5) (e := 2) (by decide) (A := 3) (B := 2)
  have hanom : Nat.card (shortCurve ((3 : ℤ) : ZMod 5) ((2 : ℤ) : ZMod 5)).toAffine.Point = 5 := by
    simp only [Int.cast_ofNat]
    rw [natCard_shortCurve_zmod_eq 5 3 2]; decide
  have mkEq (x y z : ZMod (5 ^ 2)) (h : y ^ 2 * z = x ^ 3 + 3 * x * z ^ 2 + 2 * z ^ 3) :
      (shortCurve (3 : ZMod (5 ^ 2)) 2).toProjective.Equation ![x, y, z] := by
    rw [WeierstrassCurve.Projective.equation_iff]; simp [shortCurve_def, h]
  have hU2 (x y : ZMod (5 ^ 2)) : Module.IsUnimodular (ZMod (5 ^ 2)) ![x, y, 1] :=
    IsUnit.isUnimodular_pi (i := 2) (by simp)
  have hU1 (x z : ZMod (5 ^ 2)) : Module.IsUnimodular (ZMod (5 ^ 2)) ![x, 1, z] :=
    IsUnit.isUnimodular_pi (i := 1) (by simp)
  let P1 : RingPoint (shortCurve (3 : ZMod (5 ^ 2)) 2) :=
    RingPoint.mk (hU2 1 9) (mkEq 1 9 1 (by decide))
  let P2 : RingPoint (shortCurve (3 : ZMod (5 ^ 2)) 2) :=
    RingPoint.mk (hU2 12 4) (mkEq 12 4 1 (by decide))
  let P4 : RingPoint (shortCurve (3 : ZMod (5 ^ 2)) 2) :=
    RingPoint.mk (hU2 1 16) (mkEq 1 16 1 (by decide))
  let P5 : RingPoint (shortCurve (3 : ZMod (5 ^ 2)) 2) :=
    RingPoint.mk (hU1 0 0) (mkEq 0 1 0 (by decide))
  have h2 : 2 • P1 = P2 := by
    rw [two_nsmul]; exact ringPoint_add_via_T _ _ _ _ _ _ 7 18 (by decide)
      (by rw [bosmaLenstraT_zero]; decide) (by rw [bosmaLenstraT_one]; decide)
      (by rw [bosmaLenstraT_two]; decide)
  have h4 : 4 • P1 = P4 := by
    rw [show 4 • P1 = 2 • P1 + 2 • P1 by module, h2]
    exact ringPoint_add_via_T _ _ _ _ _ _ 12 23 (by decide)
      (by rw [bosmaLenstraT_zero]; decide) (by rw [bosmaLenstraT_one]; decide)
      (by rw [bosmaLenstraT_two]; decide)
  have h5P : 5 • P1 = 0 := by
    have h5 : 5 • P1 = P5 := by
      rw [show 5 • P1 = 4 • P1 + P1 by module, h4]
      exact ringPoint_add_via_T _ _ _ _ _ _ 3 17 (by decide)
        (by rw [bosmaLenstraT_zero]; decide) (by rw [bosmaLenstraT_one]; decide)
        (by rw [bosmaLenstraT_two]; decide)
    rw [h5, RingPoint.zero_def, RingPoint.mk_eq_mk_iff]
    exact ⟨1, by ext i; fin_cases i <;> simp⟩
  have hP1aff : P1.IsAffine := (RingPoint.isAffine_mk_iff _ _).mpr (by simp)
  have hcastEq : shortCurve (3 : ZMod (5 ^ 2)) 2 =
      shortCurve ((3 : ℤ) : ZMod (5 ^ 2)) ((2 : ℤ) : ZMod (5 ^ 2)) := by
    simp only [Int.cast_ofNat]
  let eCast := RingPoint.castAddEquiv hcastEq
  obtain ⟨eSpl⟩ := anomalous_split_of_affine_torsion (p := 5) (A := 3) (B := 2) hanom (eCast P1)
    (isAffine_castAddEquiv hcastEq hP1aff) (by rw [← map_nsmul, h5P, map_zero])
  exact ⟨eCast.trans eSpl⟩

/-- Counterexample at `p = 5`: for `N = 40302325 = 5² · 7 · 17 · 19 · 23 · 31`, `A = 34100403`,
and `B = 14547877`, the elliptic curve `E_{A,B}(ZMod N)` is a finite abelian `5`-group with
`hassePrimeCount 5 + chiCurve 5 A B + 1 = 7`, yet its rank is at least `8`. -/
theorem prop_specialRk_counterexample_p5 :
    IsPGroup 5 (Multiplicative (RingPoint (shortCurve (34100403 : ZMod 40302325) 14547877))) ∧
    hassePrimeCount 5 + chiCurve 5 34100403 14547877 + 1 = 7 ∧
    8 ≤ addGroupRank (RingPoint (shortCurve (34100403 : ZMod 40302325) 14547877)) ∧
    ¬ (addGroupRank (RingPoint (shortCurve (34100403 : ZMod 40302325) 14547877)) ≤
      hassePrimeCount 5 + chiCurve 5 34100403 14547877 + 1) := by
  have hp5 : Nat.Prime 5 := by decide
  have hchi : chiCurve 5 34100403 14547877 = 2 :=
    chiCurve_five_eq_two_of_mod_31 (by decide) (by decide)
  have hbound : hassePrimeCount 5 + chiCurve 5 34100403 14547877 + 1 = 7 := by
    rw [hassePrimeCount_five, hchi]
  have hE_int : (shortCurve ((34100403 : ℤ) : ZMod (25 * (7 * (17 * (19 * (23 * 31))))))
      ((14547877 : ℤ) : ZMod (25 * (7 * (17 * (19 * (23 * 31))))))).IsElliptic := by
    simpa only [Int.cast_ofNat] using isElliptic_erratum4
  have hE_25 : (shortCurve ((34100403 : ℤ) : ZMod 25) ((14547877 : ℤ) : ZMod 25)).IsElliptic :=
    isElliptic_shortCurve_zmod_of_dvd (M := 25) (N := 25 * (7 * (17 * (19 * (23 * 31)))))
      (dvd_mul_right 25 _)
  have hE_r1 : (shortCurve ((34100403 : ℤ) : ZMod (7 * (17 * (19 * (23 * 31)))))
      ((14547877 : ℤ) : ZMod (7 * (17 * (19 * (23 * 31)))))).IsElliptic :=
    isElliptic_shortCurve_zmod_of_dvd (M := 7 * (17 * (19 * (23 * 31))))
      (N := 25 * (7 * (17 * (19 * (23 * 31))))) (dvd_mul_left _ 25)
  have hE_7 : (shortCurve ((34100403 : ℤ) : ZMod 7) ((14547877 : ℤ) : ZMod 7)).IsElliptic :=
    isElliptic_shortCurve_zmod_of_dvd (M := 7) (N := 7 * (17 * (19 * (23 * 31))))
      (dvd_mul_right 7 _)
  have hE_r2 : (shortCurve ((34100403 : ℤ) : ZMod (17 * (19 * (23 * 31))))
      ((14547877 : ℤ) : ZMod (17 * (19 * (23 * 31))))).IsElliptic :=
    isElliptic_shortCurve_zmod_of_dvd (M := 17 * (19 * (23 * 31)))
      (N := 7 * (17 * (19 * (23 * 31)))) (dvd_mul_left _ 7)
  have hE_17 : (shortCurve ((34100403 : ℤ) : ZMod 17) ((14547877 : ℤ) : ZMod 17)).IsElliptic :=
    isElliptic_shortCurve_zmod_of_dvd (M := 17) (N := 17 * (19 * (23 * 31)))
      (dvd_mul_right 17 _)
  have hE_r3 : (shortCurve ((34100403 : ℤ) : ZMod (19 * (23 * 31)))
      ((14547877 : ℤ) : ZMod (19 * (23 * 31)))).IsElliptic :=
    isElliptic_shortCurve_zmod_of_dvd (M := 19 * (23 * 31)) (N := 17 * (19 * (23 * 31)))
      (dvd_mul_left _ 17)
  have hE_19 : (shortCurve ((34100403 : ℤ) : ZMod 19) ((14547877 : ℤ) : ZMod 19)).IsElliptic :=
    isElliptic_shortCurve_zmod_of_dvd (M := 19) (N := 19 * (23 * 31)) (dvd_mul_right 19 _)
  have hE_r4 : (shortCurve ((34100403 : ℤ) : ZMod (23 * 31))
      ((14547877 : ℤ) : ZMod (23 * 31))).IsElliptic :=
    isElliptic_shortCurve_zmod_of_dvd (M := 23 * 31) (N := 19 * (23 * 31)) (dvd_mul_left _ 19)
  have hE_23 : (shortCurve ((34100403 : ℤ) : ZMod 23) ((14547877 : ℤ) : ZMod 23)).IsElliptic :=
    isElliptic_shortCurve_zmod_of_dvd (M := 23) (N := 23 * 31) (dvd_mul_right 23 _)
  have hE_31 : (shortCurve ((34100403 : ℤ) : ZMod 31) ((14547877 : ℤ) : ZMod 31)).IsElliptic :=
    isElliptic_shortCurve_zmod_of_dvd (M := 31) (N := 23 * 31) (dvd_mul_left _ 23)
  let s0 := RingPoint.castAddEquiv (show shortCurve (34100403 : ZMod 40302325) 14547877 =
    shortCurve ((34100403 : ℤ) : ZMod (25 * (7 * (17 * (19 * (23 * 31))))))
      ((14547877 : ℤ) : ZMod (25 * (7 * (17 * (19 * (23 * 31)))))) by simp only [Int.cast_ofNat])
  let s1 := washington_split_addEquiv (N₁ := 25) (N₂ := 7 * (17 * (19 * (23 * 31))))
    (by norm_num) 34100403 14547877
  let s2 := washington_split_addEquiv (N₁ := 7) (N₂ := 17 * (19 * (23 * 31)))
    (by norm_num) 34100403 14547877
  let s3 := washington_split_addEquiv (N₁ := 17) (N₂ := 19 * (23 * 31))
    (by norm_num) 34100403 14547877
  let s4 := washington_split_addEquiv (N₁ := 19) (N₂ := 23 * 31)
    (by norm_num) 34100403 14547877
  let s5 := washington_split_addEquiv (N₁ := 23) (N₂ := 31)
    (by norm_num) 34100403 14547877
  let eSplit := s0.trans <| s1.trans <| (AddEquiv.refl _).prodCongr <|
    s2.trans <| (AddEquiv.refl _).prodCongr <|
    s3.trans <| (AddEquiv.refl _).prodCongr <|
    s4.trans <| (AddEquiv.refl _).prodCongr s5
  obtain ⟨hE25_std, ⟨e25_std⟩⟩ := e_3_2_zmod25_split
  let e25 : RingPoint (shortCurve ((34100403 : ℤ) : ZMod 25) ((14547877 : ℤ) : ZMod 25)) ≃+
      ZMod 5 × ZMod 5 :=
    (RingPoint.castAddEquiv (by
      have hA : ((34100403 : ℤ) : ZMod 25) = (3 : ZMod (5 ^ 2)) := by decide
      have hB : ((14547877 : ℤ) : ZMod 25) = (2 : ZMod (5 ^ 2)) := by decide
      rw [hA, hB])).trans e25_std
  have hP25 : IsPGroup 5 (Multiplicative
      (RingPoint (shortCurve ((34100403 : ℤ) : ZMod 25) ((14547877 : ℤ) : ZMod 25)))) :=
    isPGroup_of_natCard_eq_pow hp5 (k := 2) (by
      rw [Nat.card_congr e25.toEquiv, Nat.card_prod, Nat.card_zmod]; norm_num)
  have hr25 : addGroupRank
      (RingPoint (shortCurve ((34100403 : ℤ) : ZMod 25) ((14547877 : ℤ) : ZMod 25))) = 2 := by
    rw [addGroupRank_congr e25, addGroupRank_prod_zmod_prime hp5]
  have hcard7 : Nat.card
      (RingPoint (shortCurve ((34100403 : ℤ) : ZMod 7) ((14547877 : ℤ) : ZMod 7))) = 5 := by
    rw [Nat.card_congr (RingPoint.toAffineAddEquiv _).toEquiv,
      natCard_shortCurve_zmod_eq 7 _ _]; decide
  have hP7 : IsPGroup 5 (Multiplicative
      (RingPoint (shortCurve ((34100403 : ℤ) : ZMod 7) ((14547877 : ℤ) : ZMod 7)))) :=
    isPGroup_of_natCard_eq_pow hp5 (k := 1) (by simpa using hcard7)
  have hr7 : addGroupRank
      (RingPoint (shortCurve ((34100403 : ℤ) : ZMod 7) ((14547877 : ℤ) : ZMod 7))) = 1 := by
    rw [addGroupRank_congr (addEquivZModOfNatCardPrime hp5 hcard7), addGroupRank_zmod_prime hp5]
  have hcard17 : Nat.card
      (RingPoint (shortCurve ((34100403 : ℤ) : ZMod 17) ((14547877 : ℤ) : ZMod 17))) = 25 := by
    rw [Nat.card_congr (RingPoint.toAffineAddEquiv _).toEquiv,
      natCard_shortCurve_zmod_eq 17 _ _]; decide
  have hP17 : IsPGroup 5 (Multiplicative
      (RingPoint (shortCurve ((34100403 : ℤ) : ZMod 17) ((14547877 : ℤ) : ZMod 17)))) :=
    isPGroup_of_natCard_eq_pow hp5 (k := 2) (by simpa using hcard17)
  have hr17 : 1 ≤ addGroupRank
      (RingPoint (shortCurve ((34100403 : ℤ) : ZMod 17) ((14547877 : ℤ) : ZMod 17))) :=
    addGroupRank_pos_of_natCard_gt_one (by omega)
  have hcard19 : Nat.card
      (RingPoint (shortCurve ((34100403 : ℤ) : ZMod 19) ((14547877 : ℤ) : ZMod 19))) = 25 := by
    rw [Nat.card_congr (RingPoint.toAffineAddEquiv _).toEquiv,
      natCard_shortCurve_zmod_eq 19 _ _]; decide
  have hP19 : IsPGroup 5 (Multiplicative
      (RingPoint (shortCurve ((34100403 : ℤ) : ZMod 19) ((14547877 : ℤ) : ZMod 19)))) :=
    isPGroup_of_natCard_eq_pow hp5 (k := 2) (by simpa using hcard19)
  have hr19 : 1 ≤ addGroupRank
      (RingPoint (shortCurve ((34100403 : ℤ) : ZMod 19) ((14547877 : ℤ) : ZMod 19))) :=
    addGroupRank_pos_of_natCard_gt_one (by omega)
  have hcard23 : Nat.card
      (RingPoint (shortCurve ((34100403 : ℤ) : ZMod 23) ((14547877 : ℤ) : ZMod 23))) = 25 := by
    rw [Nat.card_congr (RingPoint.toAffineAddEquiv _).toEquiv,
      natCard_shortCurve_zmod_eq 23 _ _]; decide
  have hP23 : IsPGroup 5 (Multiplicative
      (RingPoint (shortCurve ((34100403 : ℤ) : ZMod 23) ((14547877 : ℤ) : ZMod 23)))) :=
    isPGroup_of_natCard_eq_pow hp5 (k := 2) (by simpa using hcard23)
  have hr23 : 1 ≤ addGroupRank
      (RingPoint (shortCurve ((34100403 : ℤ) : ZMod 23) ((14547877 : ℤ) : ZMod 23))) :=
    addGroupRank_pos_of_natCard_gt_one (by omega)
  obtain ⟨e31_aff⟩ := e_0_11_f31_addEquiv
  have hW31 : shortCurve ((34100403 : ℤ) : ZMod 31) ((14547877 : ℤ) : ZMod 31) =
      WeierstrassCurve.mk 0 0 0 (0 : ZMod 31) 11 := by
    have hA : ((34100403 : ℤ) : ZMod 31) = 0 := by decide
    have hB : ((14547877 : ℤ) : ZMod 31) = 11 := by decide
    rw [hA, hB, shortCurve_def]
  have hE31_mk : (WeierstrassCurve.mk 0 0 0 (0 : ZMod 31) 11).IsElliptic := hW31 ▸ hE_31
  let e31 : RingPoint (shortCurve ((34100403 : ℤ) : ZMod 31) ((14547877 : ℤ) : ZMod 31)) ≃+
      ZMod 5 × ZMod 5 :=
    ((RingPoint.castAddEquiv hW31).trans (RingPoint.toAffineAddEquiv _)).trans e31_aff
  have hP31 : IsPGroup 5 (Multiplicative
      (RingPoint (shortCurve ((34100403 : ℤ) : ZMod 31) ((14547877 : ℤ) : ZMod 31)))) :=
    isPGroup_of_natCard_eq_pow hp5 (k := 2) (by
      rw [Nat.card_congr e31.toEquiv, Nat.card_prod, Nat.card_zmod]; norm_num)
  have hr31 : addGroupRank
      (RingPoint (shortCurve ((34100403 : ℤ) : ZMod 31) ((14547877 : ℤ) : ZMod 31))) = 2 := by
    rw [addGroupRank_congr e31, addGroupRank_prod_zmod_prime hp5]
  have hP23_31 := isPGroup_prod_of_isPGroup hP23 hP31
  have hP19_31 := isPGroup_prod_of_isPGroup hP19 hP23_31
  have hP17_31 := isPGroup_prod_of_isPGroup hP17 hP19_31
  have hP7_31 := isPGroup_prod_of_isPGroup hP7 hP17_31
  have hPall := isPGroup_prod_of_isPGroup hP25 hP7_31
  have hPtotal : IsPGroup 5 (Multiplicative
      (RingPoint (shortCurve (34100403 : ZMod 40302325) 14547877))) :=
    isPGroup_of_addEquiv eSplit.symm hPall
  have hrank : 8 ≤ addGroupRank (RingPoint (shortCurve (34100403 : ZMod 40302325) 14547877)) := by
    rw [addGroupRank_congr eSplit,
      addGroupRank_prod_of_isPGroup hp5 hP25 hP7_31,
      addGroupRank_prod_of_isPGroup hp5 hP7 hP17_31,
      addGroupRank_prod_of_isPGroup hp5 hP17 hP19_31,
      addGroupRank_prod_of_isPGroup hp5 hP19 hP23_31,
      addGroupRank_prod_of_isPGroup hp5 hP23 hP31,
      hr25, hr7, hr31]
    omega
  exact ⟨hPtotal, hbound, hrank, by omega⟩

/-- Refutation of the universal rank bound `rk(E) ≤ H_p + χ_p + 1` for general `p`-groups (`p ≥ 5`,
`N ≥ 2`), witnessed by `prop_specialRk_counterexample_p5`. -/
theorem not_prop_specialRk_general_pGroup :
    ¬ ∀ (p : ℕ) (_ : p.Prime) (_ : 5 ≤ p) (N : ℕ) [NeZero N] (_ : 2 ≤ N) (A B : ℤ)
        [(shortCurve (A : ZMod N) (B : ZMod N)).IsElliptic],
        IsPGroup p (Multiplicative (RingPoint (shortCurve (A : ZMod N) (B : ZMod N)))) →
        addGroupRank (RingPoint (shortCurve (A : ZMod N) (B : ZMod N))) ≤
          hassePrimeCount p + chiCurve p A B + 1 := by
  intro hall
  obtain ⟨hP, -, -, hnot⟩ := prop_specialRk_counterexample_p5
  have hEll : (shortCurve ((34100403 : ℤ) : ZMod 40302325)
      ((14547877 : ℤ) : ZMod 40302325)).IsElliptic := by
    simpa only [Int.cast_ofNat] using isElliptic_erratum4
  let eCast := RingPoint.castAddEquiv (show shortCurve (34100403 : ZMod 40302325) 14547877 =
    shortCurve ((34100403 : ℤ) : ZMod 40302325) ((14547877 : ℤ) : ZMod 40302325) by
      simp only [Int.cast_ofNat])
  have hspec := hall 5 (by decide) (by decide) 40302325 (by decide) 34100403 14547877
    (isPGroup_of_addEquiv eCast hP)
  rw [← addGroupRank_congr eCast] at hspec
  exact hnot (by simpa only [Nat.cast_ofNat] using hspec)

end CounterexampleP5

/-! ### 5. Sharpness witness at `p = 11` (`N = 187187`) -/

section ExampleEleven

/-- Ellipticity of `E_{167707, 21664}` over `ZMod 187187` (`187187 = 7 · 11² · 13 · 17`). -/
theorem isElliptic_ex22 : (shortCurve (167707 : ZMod 187187) 21664).IsElliptic := by
  have h := isElliptic_shortCurve_zmod_of_coprime (N := 187187)
    (A := 167707) (B := 21664) (d := 1257) (by norm_num) (by norm_num) (by decide)
  simpa only [Int.cast_ofNat] using h

/-- Scoped ellipticity instance for the `p = 11` sharpness witness. -/
scoped instance instIsElliptic_ex22 : (shortCurve (167707 : ZMod 187187) 21664).IsElliptic :=
  isElliptic_ex22

/-- At `p = 11`, the sharp elementary-abelian rank bound evaluates to `5`. -/
theorem ex22_bound_eq_five : hassePrimeCount 11 + chiCurve 11 167707 21664 + 1 = 5 := by
  rw [hassePrimeCount_eleven, chiCurve_eleven_eq_zero]

private lemma e_1_5_zmod121_split :
    ∃ _ : (shortCurve (1 : ZMod (11 ^ 2)) 5).IsElliptic,
      Nonempty (RingPoint (shortCurve (1 : ZMod (11 ^ 2)) 5) ≃+ ZMod 11 × ZMod 11) := by
  have hE121 : (shortCurve (1 : ZMod (11 ^ 2)) 5).IsElliptic := by
    have h := isElliptic_shortCurve_zmod_of_coprime (N := 11 ^ 2) (A := 1) (B := 5) (d := 47)
      (by norm_num) (by norm_num) (by decide)
    simpa only [Int.cast_ofNat, Int.cast_one] using h
  refine ⟨hE121, ?_⟩
  have hE121' : (shortCurve ((1 : ℤ) : ZMod (11 ^ 2)) ((5 : ℤ) : ZMod (11 ^ 2))).IsElliptic := by
    simpa only [Int.cast_ofNat, Int.cast_one] using hE121
  have _ : (shortCurve (1 : ZMod 11) 5).IsElliptic := by
    simpa only [Int.cast_ofNat, Int.cast_one] using
      isElliptic_shortCurve_zmod_prime_of_pow (p := 11) (e := 2) (by decide) (A := 1) (B := 5)
  have hanom :
      Nat.card (shortCurve ((1 : ℤ) : ZMod 11) ((5 : ℤ) : ZMod 11)).toAffine.Point = 11 := by
    simp only [Int.cast_ofNat, Int.cast_one]
    rw [natCard_shortCurve_zmod_eq 11 1 5]; decide
  have mkEq (x y z : ZMod (11 ^ 2)) (h : y ^ 2 * z = x ^ 3 + 1 * x * z ^ 2 + 5 * z ^ 3) :
      (shortCurve (1 : ZMod (11 ^ 2)) 5).toProjective.Equation ![x, y, z] := by
    rw [WeierstrassCurve.Projective.equation_iff]; simp [shortCurve_def, h]
  have hU2 (x y : ZMod (11 ^ 2)) : Module.IsUnimodular (ZMod (11 ^ 2)) ![x, y, 1] :=
    IsUnit.isUnimodular_pi (i := 2) (by simp)
  have hU1 (x z : ZMod (11 ^ 2)) : Module.IsUnimodular (ZMod (11 ^ 2)) ![x, 1, z] :=
    IsUnit.isUnimodular_pi (i := 1) (by simp)
  let P1 : RingPoint (shortCurve (1 : ZMod (11 ^ 2)) 5) :=
    RingPoint.mk (hU2 0 48) (mkEq 0 48 1 (by decide))
  let P2 : RingPoint (shortCurve (1 : ZMod (11 ^ 2)) 5) :=
    RingPoint.mk (hU2 115 5) (mkEq 115 5 1 (by decide))
  let P4 : RingPoint (shortCurve (1 : ZMod (11 ^ 2)) 5) :=
    RingPoint.mk (hU2 57 119) (mkEq 57 119 1 (by decide))
  let P5 : RingPoint (shortCurve (1 : ZMod (11 ^ 2)) 5) :=
    RingPoint.mk (hU2 73 50) (mkEq 73 50 1 (by decide))
  let P10 : RingPoint (shortCurve (1 : ZMod (11 ^ 2)) 5) :=
    RingPoint.mk (hU2 0 73) (mkEq 0 73 1 (by decide))
  let P11 : RingPoint (shortCurve (1 : ZMod (11 ^ 2)) 5) :=
    RingPoint.mk (hU1 0 0) (mkEq 0 1 0 (by decide))
  have h2 : 2 • P1 = P2 := by
    rw [two_nsmul]; exact ringPoint_add_via_T _ _ _ _ _ _ 105 68 (by decide)
      (by rw [bosmaLenstraT_zero]; decide) (by rw [bosmaLenstraT_one]; decide)
      (by rw [bosmaLenstraT_two]; decide)
  have h4 : 4 • P1 = P4 := by
    rw [show 4 • P1 = 2 • P1 + 2 • P1 by module, h2]
    exact ringPoint_add_via_T _ _ _ _ _ _ 32 87 (by decide)
      (by rw [bosmaLenstraT_zero]; decide) (by rw [bosmaLenstraT_one]; decide)
      (by rw [bosmaLenstraT_two]; decide)
  have h5 : 5 • P1 = P5 := by
    rw [show 5 • P1 = 4 • P1 + P1 by module, h4]
    exact ringPoint_add_via_T _ _ _ _ _ _ 59 80 (by decide)
      (by rw [bosmaLenstraT_zero]; decide) (by rw [bosmaLenstraT_one]; decide)
      (by rw [bosmaLenstraT_two]; decide)
  have h10 : 10 • P1 = P10 := by
    rw [show 10 • P1 = 5 • P1 + 5 • P1 by module, h5]
    exact ringPoint_add_via_T _ _ _ _ _ _ 56 67 (by decide)
      (by rw [bosmaLenstraT_zero]; decide) (by rw [bosmaLenstraT_one]; decide)
      (by rw [bosmaLenstraT_two]; decide)
  have h11P : 11 • P1 = 0 := by
    have h11 : 11 • P1 = P11 := by
      rw [show 11 • P1 = 10 • P1 + P1 by module, h10]
      exact ringPoint_add_via_T _ _ _ _ _ _ 41 62 (by decide)
        (by rw [bosmaLenstraT_zero]; decide) (by rw [bosmaLenstraT_one]; decide)
        (by rw [bosmaLenstraT_two]; decide)
    rw [h11, RingPoint.zero_def, RingPoint.mk_eq_mk_iff]
    exact ⟨1, by ext i; fin_cases i <;> simp⟩
  have hP1aff : P1.IsAffine := (RingPoint.isAffine_mk_iff _ _).mpr (by simp)
  have hcastEq : shortCurve (1 : ZMod (11 ^ 2)) 5 =
      shortCurve ((1 : ℤ) : ZMod (11 ^ 2)) ((5 : ℤ) : ZMod (11 ^ 2)) := by
    simp only [Int.cast_ofNat, Int.cast_one]
  let eCast := RingPoint.castAddEquiv hcastEq
  obtain ⟨eSpl⟩ := anomalous_split_of_affine_torsion (p := 11) (A := 1) (B := 5) hanom (eCast P1)
    (isAffine_castAddEquiv hcastEq hP1aff) (by rw [← map_nsmul, h11P, map_zero])
  exact ⟨eCast.trans eSpl⟩

/-- Sharpness witness at `p = 11`: `E_{167707, 21664}(ZMod 187187) ≃+ (Fin 5 → ZMod 11)`. -/
theorem ex22_addEquiv :
    Nonempty (RingPoint (shortCurve (167707 : ZMod 187187) 21664) ≃+ (Fin 5 → ZMod 11)) := by
  have hp11 : Nat.Prime 11 := by decide
  have hE_int : (shortCurve ((167707 : ℤ) : ZMod (121 * (7 * (13 * 17))))
      ((21664 : ℤ) : ZMod (121 * (7 * (13 * 17))))).IsElliptic := by
    simpa only [Int.cast_ofNat] using isElliptic_ex22
  have hE_121 : (shortCurve ((167707 : ℤ) : ZMod 121) ((21664 : ℤ) : ZMod 121)).IsElliptic :=
    isElliptic_shortCurve_zmod_of_dvd (M := 121) (N := 121 * (7 * (13 * 17))) (dvd_mul_right 121 _)
  have hE_r1 : (shortCurve ((167707 : ℤ) : ZMod (7 * (13 * 17)))
      ((21664 : ℤ) : ZMod (7 * (13 * 17)))).IsElliptic :=
    isElliptic_shortCurve_zmod_of_dvd (M := 7 * (13 * 17)) (N := 121 * (7 * (13 * 17)))
      (dvd_mul_left _ 121)
  have hE_7 : (shortCurve ((167707 : ℤ) : ZMod 7) ((21664 : ℤ) : ZMod 7)).IsElliptic :=
    isElliptic_shortCurve_zmod_of_dvd (M := 7) (N := 7 * (13 * 17)) (dvd_mul_right 7 _)
  have hE_r2 : (shortCurve ((167707 : ℤ) : ZMod (13 * 17))
      ((21664 : ℤ) : ZMod (13 * 17))).IsElliptic :=
    isElliptic_shortCurve_zmod_of_dvd (M := 13 * 17) (N := 7 * (13 * 17)) (dvd_mul_left _ 7)
  have hE_13 : (shortCurve ((167707 : ℤ) : ZMod 13) ((21664 : ℤ) : ZMod 13)).IsElliptic :=
    isElliptic_shortCurve_zmod_of_dvd (M := 13) (N := 13 * 17) (dvd_mul_right 13 _)
  have hE_17 : (shortCurve ((167707 : ℤ) : ZMod 17) ((21664 : ℤ) : ZMod 17)).IsElliptic :=
    isElliptic_shortCurve_zmod_of_dvd (M := 17) (N := 13 * 17) (dvd_mul_left _ 13)
  let s0 := RingPoint.castAddEquiv (show shortCurve (167707 : ZMod 187187) 21664 =
    shortCurve ((167707 : ℤ) : ZMod (121 * (7 * (13 * 17))))
      ((21664 : ℤ) : ZMod (121 * (7 * (13 * 17)))) by simp only [Int.cast_ofNat])
  let s1 := washington_split_addEquiv (N₁ := 121) (N₂ := 7 * (13 * 17))
    (by norm_num) 167707 21664
  let s2 := washington_split_addEquiv (N₁ := 7) (N₂ := 13 * 17)
    (by norm_num) 167707 21664
  let s3 := washington_split_addEquiv (N₁ := 13) (N₂ := 17)
    (by norm_num) 167707 21664
  obtain ⟨hE121_std, ⟨e121_std⟩⟩ := e_1_5_zmod121_split
  let e121 : RingPoint (shortCurve ((167707 : ℤ) : ZMod 121) ((21664 : ℤ) : ZMod 121)) ≃+
      ZMod 11 × ZMod 11 :=
    (RingPoint.castAddEquiv (by
      have hA : ((167707 : ℤ) : ZMod 121) = (1 : ZMod (11 ^ 2)) := by decide
      have hB : ((21664 : ℤ) : ZMod 121) = (5 : ZMod (11 ^ 2)) := by decide
      rw [hA, hB])).trans e121_std
  have hcard7 : Nat.card
      (RingPoint (shortCurve ((167707 : ℤ) : ZMod 7) ((21664 : ℤ) : ZMod 7))) = 11 := by
    rw [Nat.card_congr (RingPoint.toAffineAddEquiv _).toEquiv,
      natCard_shortCurve_zmod_eq 7 _ _]; decide
  have hcard13 : Nat.card
      (RingPoint (shortCurve ((167707 : ℤ) : ZMod 13) ((21664 : ℤ) : ZMod 13))) = 11 := by
    rw [Nat.card_congr (RingPoint.toAffineAddEquiv _).toEquiv,
      natCard_shortCurve_zmod_eq 13 _ _]; decide
  have hcard17 : Nat.card
      (RingPoint (shortCurve ((167707 : ℤ) : ZMod 17) ((21664 : ℤ) : ZMod 17))) = 11 := by
    rw [Nat.card_congr (RingPoint.toAffineAddEquiv _).toEquiv,
      natCard_shortCurve_zmod_eq 17 _ _]; decide
  let e7 := addEquivZModOfNatCardPrime hp11 hcard7
  let e13 := addEquivZModOfNatCardPrime hp11 hcard13
  let e17 := addEquivZModOfNatCardPrime hp11 hcard17
  let eProd := s0.trans <| s1.trans <|
    e121.prodCongr <| s2.trans <| e7.prodCongr <| s3.trans <| e13.prodCongr e17
  exact ⟨eProd.trans (addEquivPiFinFive (ZMod 11))⟩

/-- The `p = 11` sharpness witness has exact rank `5`. -/
theorem ex22_rank_eq_five :
    addGroupRank (RingPoint (shortCurve (167707 : ZMod 187187) 21664)) = 5 := by
  obtain ⟨e⟩ := ex22_addEquiv
  rw [addGroupRank_congr e, addGroupRank_pi_zmod_prime (by decide)]

end ExampleEleven

/-! ### 6. Sharpness witness at `p = 13` (`N = 659902243`) -/

section ExampleThirteen

/-- Ellipticity of `E_{63707931, 239467091}` over `ZMod 659902243`
(`659902243 = 7 · 11 · 13² · 17 · 19 · 157`). -/
theorem isElliptic_ex23 : (shortCurve (63707931 : ZMod 659902243) 239467091).IsElliptic := by
  have h := isElliptic_shortCurve_zmod_of_coprime (N := 659902243)
    (A := 63707931) (B := 239467091) (d := 453559703) (by norm_num) (by norm_num) (by decide)
  simpa only [Int.cast_ofNat] using h

/-- Scoped ellipticity instance for the `p = 13` sharpness witness. -/
scoped instance instIsElliptic_ex23 :
    (shortCurve (63707931 : ZMod 659902243) 239467091).IsElliptic :=
  isElliptic_ex23

/-- At `p = 13` with `(A, B) ≡ (0, 15) (mod 157)`, the sharp elementary-abelian rank bound
evaluates to `8`. -/
theorem ex23_bound_eq_eight :
    hassePrimeCount 13 + chiCurve 13 63707931 239467091 + 1 = 8 := by
  rw [hassePrimeCount_thirteen,
    chiCurve_thirteen_eq_two_of_mod_157 (by decide) (by decide)]

/-- Sharpness witness at `p = 13`:
`E_{63707931, 239467091}(ZMod 659902243) ≃+ (Fin 8 → ZMod 13)`. -/
theorem ex23_addEquiv :
    Nonempty (RingPoint (shortCurve (63707931 : ZMod 659902243) 239467091) ≃+
      (Fin 8 → ZMod 13)) := by
  have hp13 : Nat.Prime 13 := by decide
  have hE_int : (shortCurve ((63707931 : ℤ) : ZMod (169 * (7 * (11 * (17 * (19 * 157))))))
      ((239467091 : ℤ) : ZMod (169 * (7 * (11 * (17 * (19 * 157))))))).IsElliptic := by
    simpa only [Int.cast_ofNat] using isElliptic_ex23
  have hE_169 : (shortCurve ((63707931 : ℤ) : ZMod 169) ((239467091 : ℤ) : ZMod 169)).IsElliptic :=
    isElliptic_shortCurve_zmod_of_dvd (M := 169) (N := 169 * (7 * (11 * (17 * (19 * 157)))))
      (dvd_mul_right 169 _)
  have hE_r1 : (shortCurve ((63707931 : ℤ) : ZMod (7 * (11 * (17 * (19 * 157)))))
      ((239467091 : ℤ) : ZMod (7 * (11 * (17 * (19 * 157)))))).IsElliptic :=
    isElliptic_shortCurve_zmod_of_dvd (M := 7 * (11 * (17 * (19 * 157))))
      (N := 169 * (7 * (11 * (17 * (19 * 157))))) (dvd_mul_left _ 169)
  have hE_7 : (shortCurve ((63707931 : ℤ) : ZMod 7) ((239467091 : ℤ) : ZMod 7)).IsElliptic :=
    isElliptic_shortCurve_zmod_of_dvd (M := 7) (N := 7 * (11 * (17 * (19 * 157))))
      (dvd_mul_right 7 _)
  have hE_r2 : (shortCurve ((63707931 : ℤ) : ZMod (11 * (17 * (19 * 157))))
      ((239467091 : ℤ) : ZMod (11 * (17 * (19 * 157))))).IsElliptic :=
    isElliptic_shortCurve_zmod_of_dvd (M := 11 * (17 * (19 * 157)))
      (N := 7 * (11 * (17 * (19 * 157)))) (dvd_mul_left _ 7)
  have hE_11 : (shortCurve ((63707931 : ℤ) : ZMod 11) ((239467091 : ℤ) : ZMod 11)).IsElliptic :=
    isElliptic_shortCurve_zmod_of_dvd (M := 11) (N := 11 * (17 * (19 * 157)))
      (dvd_mul_right 11 _)
  have hE_r3 : (shortCurve ((63707931 : ℤ) : ZMod (17 * (19 * 157)))
      ((239467091 : ℤ) : ZMod (17 * (19 * 157)))).IsElliptic :=
    isElliptic_shortCurve_zmod_of_dvd (M := 17 * (19 * 157)) (N := 11 * (17 * (19 * 157)))
      (dvd_mul_left _ 11)
  have hE_17 : (shortCurve ((63707931 : ℤ) : ZMod 17) ((239467091 : ℤ) : ZMod 17)).IsElliptic :=
    isElliptic_shortCurve_zmod_of_dvd (M := 17) (N := 17 * (19 * 157)) (dvd_mul_right 17 _)
  have hE_r4 : (shortCurve ((63707931 : ℤ) : ZMod (19 * 157))
      ((239467091 : ℤ) : ZMod (19 * 157))).IsElliptic :=
    isElliptic_shortCurve_zmod_of_dvd (M := 19 * 157) (N := 17 * (19 * 157)) (dvd_mul_left _ 17)
  have hE_19 : (shortCurve ((63707931 : ℤ) : ZMod 19) ((239467091 : ℤ) : ZMod 19)).IsElliptic :=
    isElliptic_shortCurve_zmod_of_dvd (M := 19) (N := 19 * 157) (dvd_mul_right 19 _)
  have hE_157 : (shortCurve ((63707931 : ℤ) : ZMod 157)
      ((239467091 : ℤ) : ZMod 157)).IsElliptic :=
    isElliptic_shortCurve_zmod_of_dvd (M := 157) (N := 19 * 157) (dvd_mul_left _ 19)
  let s0 := RingPoint.castAddEquiv (show shortCurve (63707931 : ZMod 659902243) 239467091 =
    shortCurve ((63707931 : ℤ) : ZMod (169 * (7 * (11 * (17 * (19 * 157))))))
      ((239467091 : ℤ) : ZMod (169 * (7 * (11 * (17 * (19 * 157)))))) by
      simp only [Int.cast_ofNat])
  let s1 := washington_split_addEquiv (N₁ := 169) (N₂ := 7 * (11 * (17 * (19 * 157))))
    (by norm_num) 63707931 239467091
  let s2 := washington_split_addEquiv (N₁ := 7) (N₂ := 11 * (17 * (19 * 157)))
    (by norm_num) 63707931 239467091
  let s3 := washington_split_addEquiv (N₁ := 11) (N₂ := 17 * (19 * 157))
    (by norm_num) 63707931 239467091
  let s4 := washington_split_addEquiv (N₁ := 17) (N₂ := 19 * 157)
    (by norm_num) 63707931 239467091
  let s5 := washington_split_addEquiv (N₁ := 19) (N₂ := 157)
    (by norm_num) 63707931 239467091
  have _ := isElliptic_e16_zmod169
  obtain ⟨-, -, -, -, -, -, -, -, ⟨e169_std⟩⟩ := e_1_6_zmod169_split
  let e169 : RingPoint (shortCurve ((63707931 : ℤ) : ZMod 169) ((239467091 : ℤ) : ZMod 169)) ≃+
      ZMod 13 × ZMod 13 :=
    (RingPoint.castAddEquiv (by
      have hA : ((63707931 : ℤ) : ZMod 169) = (1 : ZMod (13 ^ 2)) := by decide
      have hB : ((239467091 : ℤ) : ZMod 169) = (6 : ZMod (13 ^ 2)) := by decide
      rw [hA, hB])).trans e169_std
  have hcard7 : Nat.card
      (RingPoint (shortCurve ((63707931 : ℤ) : ZMod 7) ((239467091 : ℤ) : ZMod 7))) = 13 := by
    rw [Nat.card_congr (RingPoint.toAffineAddEquiv _).toEquiv,
      natCard_shortCurve_zmod_eq 7 _ _]; decide
  have hcard11 : Nat.card
      (RingPoint (shortCurve ((63707931 : ℤ) : ZMod 11) ((239467091 : ℤ) : ZMod 11))) = 13 := by
    rw [Nat.card_congr (RingPoint.toAffineAddEquiv _).toEquiv,
      natCard_shortCurve_zmod_eq 11 _ _]; decide
  have hcard17 : Nat.card
      (RingPoint (shortCurve ((63707931 : ℤ) : ZMod 17) ((239467091 : ℤ) : ZMod 17))) = 13 := by
    rw [Nat.card_congr (RingPoint.toAffineAddEquiv _).toEquiv,
      natCard_shortCurve_zmod_eq 17 _ _]; decide
  have hcard19 : Nat.card
      (RingPoint (shortCurve ((63707931 : ℤ) : ZMod 19) ((239467091 : ℤ) : ZMod 19))) = 13 := by
    rw [Nat.card_congr (RingPoint.toAffineAddEquiv _).toEquiv,
      natCard_shortCurve_zmod_eq 19 _ _]; decide
  let e7 := addEquivZModOfNatCardPrime hp13 hcard7
  let e11 := addEquivZModOfNatCardPrime hp13 hcard11
  let e17 := addEquivZModOfNatCardPrime hp13 hcard17
  let e19 := addEquivZModOfNatCardPrime hp13 hcard19
  obtain ⟨e157_aff⟩ := e_0_15_f157_addEquiv
  have hW157 : shortCurve ((63707931 : ℤ) : ZMod 157) ((239467091 : ℤ) : ZMod 157) =
      WeierstrassCurve.mk 0 0 0 (0 : ZMod 157) 15 := by
    have hA : ((63707931 : ℤ) : ZMod 157) = 0 := by decide
    have hB : ((239467091 : ℤ) : ZMod 157) = 15 := by decide
    rw [hA, hB, shortCurve_def]
  have hE157_mk : (WeierstrassCurve.mk 0 0 0 (0 : ZMod 157) 15).IsElliptic := hW157 ▸ hE_157
  let e157 : RingPoint (shortCurve ((63707931 : ℤ) : ZMod 157) ((239467091 : ℤ) : ZMod 157)) ≃+
      ZMod 13 × ZMod 13 :=
    ((RingPoint.castAddEquiv hW157).trans (RingPoint.toAffineAddEquiv _)).trans e157_aff
  let eProd := s0.trans <| s1.trans <|
    e169.prodCongr <| s2.trans <| e7.prodCongr <| s3.trans <| e11.prodCongr <|
    s4.trans <| e17.prodCongr <| s5.trans <| e19.prodCongr e157
  exact ⟨eProd.trans (addEquivPiFinEight (ZMod 13))⟩

/-- The `p = 13` sharpness witness has exact rank `8`. -/
theorem ex23_rank_eq_eight :
    addGroupRank (RingPoint (shortCurve (63707931 : ZMod 659902243) 239467091)) = 8 := by
  obtain ⟨e⟩ := ex23_addEquiv
  rw [addGroupRank_congr e, addGroupRank_pi_zmod_prime (by decide)]

end ExampleThirteen

end ConcreteWitnesses

end Papers.arxiv_2010_15543
