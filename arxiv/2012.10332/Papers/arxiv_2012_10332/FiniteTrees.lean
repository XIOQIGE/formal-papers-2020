module

/- Source paper attribution (adapted work):
Will Boultinghouse, Jane Long, Olena Kozhushkina, and Justin Trulen,
"2-Adic Valuations of Quadratic Sequences", arXiv:2012.10332 (2020-12-18;
Journal of Integer Sequences 24 (2021), 22), https://arxiv.org/abs/2012.10332.
Copyright (c) 2020 The authors. Licensed under Creative Commons Attribution 4.0
International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. See README.md. -/

public import Papers.arxiv_2012_10332.Defs

/-!
# Bounded Cases and Finite $2$-Adic Valuation Trees

Formalization of Section 4 of Boultinghouse–Long–Kozhushkina–Trulen (arXiv:2012.10332):
absence of $2$-adic roots in Case 3(c), unboundedness of odd-slope linear sequences
(Claim `\ref{SuppLemm7}`), exact level-$1$ valuations and minimal period $2$
(Lemma `\ref{FinLem1}`), intermediate-level single-branch splitting for $1 \le i < \ell$
(Lemma `\ref{FinLem2}`), final-level termination and exact valuations at level $\ell$
(Lemma `\ref{FinLem3}`), and the finite-tree and minimal-period theorem
(Proposition `\ref{FinThm}`).

## Main declarations

- Absence of $2$-adic roots and linear unboundedness:
  `no_padicInt_root_of_case3c`, `suppLemm7_linear_unbounded`.
- Exact $2$-adic valuation formulas along completed-square congruence classes:
  `quadValSeq_level_ell_of_dvd`,
  `quadValSeq_level_ell_of_not_dvd`,
  `quadValSeq_of_mod_two_pow_eq_half`.
- Level-$1$ finite trees (Lemma `\ref{FinLem1}`) and erratum counterexamples:
  `finLem1_case_even_zero_odd_one`,
  `finLem1_case_even_one_odd_zero`,
  `finLem1_case_five_zero`,
  `finLem1_case_five_two`,
  `finLem1_summary`,
  `erratum_finLem1_counterexample_m2`,
  `erratum_finLem1_counterexample_m3`.
- Higher-level trees (Lemmas `\ref{FinLem2}`, `\ref{FinLem3}`), erratum counterexamples, and
  Proposition `\ref{FinThm}`:
  `nonterminalTreeNodes_eq_singleton_case3c`,
  `finLem2_intermediate_level`,
  `finLem3_final_level`,
  `erratum_finLem3_counterexample_congr`,
  `erratum_finLem3_counterexample_not_congr`,
  `finThm_isFiniteValTree`,
  `finThm_minimalPeriod`.

## Source correspondence

- `arxiv3.tex` (Section 4, lines 341–533):
  - Section 4 opening (`lines 343–350`): `no_padicInt_root_of_case3c`.
  - `\label{FinThm}` (`lines 351–353`): `finThm_isFiniteValTree`, `finThm_minimalPeriod`.
  - `\label{FinLem1}` (`lines 356–432`): `finLem1_case_even_zero_odd_one`,
    `finLem1_case_even_one_odd_zero`, `finLem1_case_five_zero`, `finLem1_case_five_two`,
    `finLem1_summary`, `erratum_finLem1_counterexample_m2`,
    `erratum_finLem1_counterexample_m3`.
  - `\label{SuppLemm7}` (`lines 440–445`): `suppLemm7_linear_unbounded`.
  - `\label{FinLem2}` (`lines 434–486`): `quadValSeq_of_mod_two_pow_eq_half`,
    `nonterminalTreeNodes_eq_singleton_case3c`, `finLem2_intermediate_level`.
  - `\label{FinLem3}` (`lines 488–532`): `quadValSeq_level_ell_of_dvd`,
    `quadValSeq_level_ell_of_not_dvd`, `finLem3_final_level`,
    `erratum_finLem3_counterexample_congr`, `erratum_finLem3_counterexample_not_congr`.

## Formalization Notes

- In Lemma `\ref{FinLem1}` (`arxiv3.tex`, lines 357 and 364), the residues $m = 2$ and $m = 3$
  are swapped between the two pairings: the paper groups $m \in \{2, 7\}$ with $b \equiv 0 \pmod 4$
  (and $m \in \{3, 6\}$ with $b \equiv 2 \pmod 4$) for the $(0, 1)$ pattern, whereas the true
  grouping is $m \in \{3, 7\}$ with $b \equiv 0 \pmod 4$ (and $m \in \{2, 6\}$ with
  $b \equiv 2 \pmod 4$), as witnessed by $f(n) = n^2 - 2$ (`erratum_finLem1_counterexample_m2`)
  and $f(n) = n^2 - 3$ (`erratum_finLem1_counterexample_m3`).
- In Lemma `\ref{FinLem3}` (`arxiv3.tex`, lines 508–522), the two congruence branches
  $a n + k \equiv 0 \pmod{2^\ell}$ and $a n + k \not\equiv 0 \pmod{2^\ell}$ for the second child
  $n = 2^\ell q + 2^{\ell - 1} + r_{\ell - 2}$ are swapped: the valuation depends only on whether
  $2^\ell \mid a n + k$, identically to the first child, as witnessed by $f(n) = n^2 + 4n - 16$
  (`erratum_finLem3_counterexample_congr`) and $f(n) = n^2 - 20$
  (`erratum_finLem3_counterexample_not_congr`).
-/

public section

open Polynomial PaperLib

namespace Papers.arxiv_2012_10332

section RootsAndLinear

private lemma k_sq_sub_mul_eq_two_pow_mul {a b c k Δ : ℤ} {ℓ : ℕ}
    (hb : b = 2 * k) (hℓ : 1 ≤ ℓ) (hdisc : b ^ 2 - 4 * a * c = 4 ^ ℓ * Δ) :
    k ^ 2 - a * c = (2 : ℤ) ^ (2 * (ℓ - 1)) * Δ := by
  have hℓ_eq : ℓ = (ℓ - 1) + 1 := by omega
  have h4 : (4 : ℤ) * (k ^ 2 - a * c) = 4 * (4 ^ (ℓ - 1) * Δ) := by
    calc
      (4 : ℤ) * (k ^ 2 - a * c) = b ^ 2 - 4 * a * c := by rw [hb]; ring
      _ = 4 ^ ℓ * Δ := hdisc
      _ = 4 ^ ((ℓ - 1) + 1) * Δ := by rw [← hℓ_eq]
      _ = 4 * (4 ^ (ℓ - 1) * Δ) := by rw [pow_succ']; ring
  have hkac : k ^ 2 - a * c = 4 ^ (ℓ - 1) * Δ := mul_left_cancel₀ (by norm_num) h4
  have hpow : (4 : ℤ) ^ (ℓ - 1) = (2 : ℤ) ^ (2 * (ℓ - 1)) := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul]
  rw [hkac, hpow]

private lemma isUnit_intCast_two_of_odd {a : ℤ} (ha : Odd a) : IsUnit (a : ℤ_[2]) := by
  have hval0 : PadicInt.enatVal (a : ℤ_[2]) = 0 := by
    simpa only [mul_one, Int.cast_one, PadicInt.enatVal_one] using enatVal_odd_mul ha (z := 1)
  have ha_ne : (a : ℤ_[2]) ≠ 0 := by
    rw [← PadicInt.enatVal_ne_top_iff, hval0]
    decide
  rw [PadicInt.isUnit_iff, PadicInt.norm_eq_zpow_neg_enatVal ha_ne, hval0]
  simp

/-- If $b$ is even, $b^2 - 4 a c = 4^\ell \Delta$ with $\ell \ge 1$, and
$\Delta \equiv m \pmod{8}$ for $m \in \{2, 3, 5, 6, 7\}$, then the quadratic $a x^2 + b x + c$
has no root in $\mathbb{Z}_2$. -/
theorem no_padicInt_root_of_case3c {a b c Δ m : ℤ} {ℓ : ℕ}
    (hb : Even b) (hℓ : 1 ≤ ℓ)
    (hdisc : b ^ 2 - 4 * a * c = 4 ^ ℓ * Δ)
    (hm : m ∈ ({2, 3, 5, 6, 7} : Set ℤ)) (hΔ : Δ ≡ m [ZMOD 8]) :
    ∀ x : ℤ_[2], (quadPoly a b c).aeval x ≠ 0 := by
  intro x hx
  obtain ⟨k, hk⟩ := hb
  have hb' : b = 2 * k := by rw [hk, two_mul]
  have hkac : k ^ 2 - a * c = (2 : ℤ) ^ (2 * (ℓ - 1)) * Δ :=
    k_sq_sub_mul_eq_two_pow_mul hb' hℓ hdisc
  rw [quadPoly_aeval_padicInt, hb'] at hx
  have hsq : ((a : ℤ_[2]) * x + (k : ℤ_[2])) ^ 2 =
      ((2 : ℤ_[2]) ^ (ℓ - 1)) ^ 2 * (Δ : ℤ_[2]) := by
    have h1 : ((a : ℤ_[2]) * x + (k : ℤ_[2])) ^ 2 = ((k ^ 2 - a * c : ℤ) : ℤ_[2]) := by
      push_cast at hx ⊢
      linear_combination (a : ℤ_[2]) * hx
    rw [h1, hkac]
    push_cast
    rw [← pow_mul, mul_comm (ℓ - 1) 2]
  set z : ℤ_[2] := (a : ℤ_[2]) * x + (k : ℤ_[2])
  have hval_sq := congrArg PadicInt.enatVal hsq
  have hp2 : PadicInt.enatVal (2 : ℤ_[2]) = 1 := by
    simpa only [Nat.cast_ofNat] using PadicInt.enatVal_p (p := 2)
  rw [PadicInt.enatVal_pow, PadicInt.enatVal_mul, PadicInt.enatVal_pow, PadicInt.enatVal_pow,
    hp2, mul_one] at hval_sq
  have hle_z : ((ℓ - 1 : ℕ) : ℕ∞) ≤ PadicInt.enatVal z := by
    cases hz : PadicInt.enatVal z with
    | top => exact le_top
    | coe v =>
      rw [hz] at hval_sq
      have hle2 : ((2 * (ℓ - 1) : ℕ) : ℕ∞) ≤ ((2 * v : ℕ) : ℕ∞) := by
        have h1 : ((2 : ℕ) : ℕ∞) * ((ℓ - 1 : ℕ) : ℕ∞) ≤ ((2 : ℕ) : ℕ∞) * (v : ℕ∞) := by
          rw [hval_sq]
          exact le_self_add
        simpa only [Nat.cast_mul] using h1
      have hv : 2 * (ℓ - 1) ≤ 2 * v := by exact_mod_cast hle2
      exact_mod_cast (by omega : ℓ - 1 ≤ v)
  have hdvd : ((2 : ℕ) : ℤ_[2]) ^ (ℓ - 1) ∣ z :=
    (PadicInt.le_enatVal_iff_pow_dvd z (ℓ - 1)).mp hle_z
  obtain ⟨y, hy⟩ := hdvd
  rw [Nat.cast_ofNat] at hy
  have hmul : ((2 : ℤ_[2]) ^ (ℓ - 1)) ^ 2 * y ^ 2 =
      ((2 : ℤ_[2]) ^ (ℓ - 1)) ^ 2 * (Δ : ℤ_[2]) := by
    calc
      ((2 : ℤ_[2]) ^ (ℓ - 1)) ^ 2 * y ^ 2 = ((2 : ℤ_[2]) ^ (ℓ - 1) * y) ^ 2 := by ring
      _ = z ^ 2 := by rw [← hy]
      _ = ((2 : ℤ_[2]) ^ (ℓ - 1)) ^ 2 * (Δ : ℤ_[2]) := hsq
  have h2ne : ((2 : ℤ_[2]) ^ (ℓ - 1)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (pow_ne_zero (ℓ - 1) (by norm_num))
  have hy_sq : y ^ 2 - (Δ : ℤ_[2]) = 0 := sub_eq_zero.mpr (mul_left_cancel₀ h2ne hmul)
  exact PadicInt.not_exists_sq_sub_eq_zero_of_modEq_eight hm hΔ y hy_sq

/-- For odd $a \in \mathbb{Z}$ and any $k \in \mathbb{Z}$, the $2$-adic
valuation sequence of $g(n) = a n + k$ attains arbitrarily large finite values on $\mathbb{N}$. -/
theorem suppLemm7_linear_unbounded {a k : ℤ} (ha : Odd a) :
    ∀ M : ℕ, ∃ n : ℕ, a * (n : ℤ) + k ≠ 0 ∧ M ≤ padicValInt 2 (a * (n : ℤ) + k) ∧
      (M : ℕ∞) ≤ PadicInt.enatVal ((a * (n : ℤ) + k : ℤ) : ℤ_[2]) := by
  intro M
  let P : ℤ[X] := Polynomial.C a * Polynomial.X + Polynomial.C k
  have ha_ne : a ≠ 0 := by
    obtain ⟨t, rfl⟩ := ha
    omega
  have hP_ne : P ≠ 0 := by
    intro h0
    apply ha_ne
    have hcoeff := congrArg (fun Q : ℤ[X] ↦ Q.coeff 1) h0
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_C, Polynomial.coeff_zero] at hcoeff
    norm_num at hcoeff
    exact hcoeff
  obtain ⟨u, hu⟩ := isUnit_intCast_two_of_odd ha
  let ξ : ℤ_[2] := -((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * (k : ℤ_[2])
  have hξ : P.aeval ξ = 0 := by
    have haeval : P.aeval ξ = (a : ℤ_[2]) * ξ + (k : ℤ_[2]) := by simp [P]
    rw [haeval, ← hu]
    calc
      (u : ℤ_[2]) * ξ + (k : ℤ_[2])
          = -(((u : ℤ_[2]) * ((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2])) * (k : ℤ_[2])) + (k : ℤ_[2]) := by
            dsimp [ξ]
            ring
      _ = -(1 * (k : ℤ_[2])) + (k : ℤ_[2]) := by rw [Units.mul_inv]
      _ = 0 := by ring
  obtain ⟨n, hne, hpad, hseq⟩ := Polynomial.exists_le_padicValSeq_of_root hP_ne hξ M
  have hev : P.eval (n : ℤ) = a * (n : ℤ) + k := by simp [P]
  rw [hev] at hne hpad
  rw [Polynomial.padicValSeq_apply, hev] at hseq
  exact ⟨n, hne, hpad, hseq⟩

end RootsAndLinear

section ValuationFormulas

private lemma enatVal_two_pow_mul (e : ℕ) (z : ℤ) :
    PadicInt.enatVal (((2 : ℤ) ^ e * z : ℤ) : ℤ_[2]) =
      (e : ℕ∞) + PadicInt.enatVal (z : ℤ_[2]) := by
  rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, PadicInt.enatVal_mul, PadicInt.enatVal_pow]
  have hp2 : PadicInt.enatVal (2 : ℤ_[2]) = 1 := by
    simpa only [Nat.cast_ofNat] using PadicInt.enatVal_p (p := 2)
  rw [hp2, mul_one]

private lemma enatVal_eq_of_dvd_not_dvd {z : ℤ} {e : ℕ}
    (hdvd : (2 : ℤ) ^ e ∣ z) (hndvd : ¬ ((2 : ℤ) ^ (e + 1) ∣ z)) :
    PadicInt.enatVal (z : ℤ_[2]) = (e : ℕ∞) := by
  obtain ⟨w, rfl⟩ := hdvd
  have hw_odd : Odd w := by
    rw [← Int.not_even_iff_odd]
    rintro ⟨t, rfl⟩
    apply hndvd
    refine ⟨t, ?_⟩
    rw [pow_succ]
    ring
  rw [enatVal_two_pow_mul]
  have hw0 : PadicInt.enatVal (w : ℤ_[2]) = 0 := by
    simpa only [mul_one, Int.cast_one, PadicInt.enatVal_one] using enatVal_odd_mul hw_odd (z := 1)
  rw [hw0, add_zero]

private lemma enatVal_sq_sub_of_even {u Δ m : ℤ} (hu : Even u) (hΔ : Δ ≡ m [ZMOD 8]) :
    ((m = 3 ∨ m = 5 ∨ m = 7) → PadicInt.enatVal ((u ^ 2 - Δ : ℤ) : ℤ_[2]) = 0) ∧
      ((m = 2 ∨ m = 6) → PadicInt.enatVal ((u ^ 2 - Δ : ℤ) : ℤ_[2]) = 1) := by
  obtain ⟨t, rfl⟩ := hu
  obtain ⟨j, hj⟩ := Int.modEq_iff_dvd.mp hΔ
  have hΔ_eq : Δ = m - 8 * j := by linarith
  have hsq : (t + t) ^ 2 - Δ = 4 * t ^ 2 + 8 * j - m := by rw [hΔ_eq]; ring
  constructor
  · intro hm
    rw [hsq]
    refine enatVal_eq_of_dvd_not_dvd (e := 0) (by simp) ?_
    rintro ⟨q, hq⟩
    rcases hm with rfl | rfl | rfl <;> omega
  · intro hm
    rw [hsq]
    refine enatVal_eq_of_dvd_not_dvd (e := 1) ?_ ?_
    · rcases hm with rfl | rfl
      · exact ⟨2 * t ^ 2 + 4 * j - 1, by ring⟩
      · exact ⟨2 * t ^ 2 + 4 * j - 3, by ring⟩
    · rintro ⟨q, hq⟩
      rcases hm with rfl | rfl <;> omega

private lemma enatVal_sq_sub_of_odd {u Δ m : ℤ} (hu : Odd u) (hΔ : Δ ≡ m [ZMOD 8]) :
    ((m = 2 ∨ m = 6) → PadicInt.enatVal ((u ^ 2 - Δ : ℤ) : ℤ_[2]) = 0) ∧
      ((m = 3 ∨ m = 7) → PadicInt.enatVal ((u ^ 2 - Δ : ℤ) : ℤ_[2]) = 1) ∧
      (m = 5 → PadicInt.enatVal ((u ^ 2 - Δ : ℤ) : ℤ_[2]) = 2) := by
  obtain ⟨t, rfl⟩ := hu
  obtain ⟨j, hj⟩ := Int.modEq_iff_dvd.mp hΔ
  have hΔ_eq : Δ = m - 8 * j := by linarith
  obtain ⟨w, hw⟩ : ∃ w : ℤ, (2 * t + 1) ^ 2 - Δ = 8 * w + (1 - m) := by
    rcases Int.even_or_odd t with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · exact ⟨2 * s ^ 2 + s + j, by rw [hΔ_eq]; ring⟩
    · exact ⟨2 * s ^ 2 + 3 * s + 1 + j, by rw [hΔ_eq]; ring⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hm
    rw [hw]
    refine enatVal_eq_of_dvd_not_dvd (e := 0) (by simp) ?_
    rintro ⟨q, hq⟩
    rcases hm with rfl | rfl <;> omega
  · intro hm
    rw [hw]
    refine enatVal_eq_of_dvd_not_dvd (e := 1) ?_ ?_
    · rcases hm with rfl | rfl
      · exact ⟨4 * w - 1, by ring⟩
      · exact ⟨4 * w - 3, by ring⟩
    · rintro ⟨q, hq⟩
      rcases hm with rfl | rfl <;> omega
  · rintro rfl
    rw [hw]
    refine enatVal_eq_of_dvd_not_dvd (e := 2) ⟨2 * w - 1, by ring⟩ ?_
    rintro ⟨q, hq⟩
    omega

/-- Exact level-$\ell$ valuation when $2^\ell \mid a n + k$: for $a$ odd, $b = 2k$,
$b^2 - 4 a c = 4^\ell \Delta$ ($\ell \ge 1$), and $\Delta \equiv m \pmod{8}$, we obtain
$\nu_2(f(n)) = 2(\ell - 1)$ when $m \in \{3, 5, 7\}$ and $\nu_2(f(n)) = 2\ell - 1$ when
$m \in \{2, 6\}$. -/
theorem quadValSeq_level_ell_of_dvd {a b c k Δ m : ℤ} {ℓ n : ℕ}
    (ha : Odd a) (hb : b = 2 * k) (hℓ : 1 ≤ ℓ)
    (hdisc : b ^ 2 - 4 * a * c = 4 ^ ℓ * Δ) (hΔ : Δ ≡ m [ZMOD 8])
    (hdvd : (2 : ℤ) ^ ℓ ∣ a * (n : ℤ) + k) :
    ((m = 3 ∨ m = 5 ∨ m = 7) → quadValSeq a b c n = ((2 * (ℓ - 1) : ℕ) : ℕ∞)) ∧
      ((m = 2 ∨ m = 6) → quadValSeq a b c n = ((2 * ℓ - 1 : ℕ) : ℕ∞)) := by
  have hkac := k_sq_sub_mul_eq_two_pow_mul hb hℓ hdisc
  have hℓ_eq : (ℓ - 1) + 1 = ℓ := Nat.sub_add_cancel hℓ
  have hpow2 : (2 : ℤ) ^ ℓ = (2 : ℤ) ^ (ℓ - 1) * 2 := by
    conv_lhs => rw [← hℓ_eq]
    rw [pow_succ]
  obtain ⟨v, hv⟩ := hdvd
  have hlin : a * (n : ℤ) + k = (2 : ℤ) ^ (ℓ - 1) * (2 * v) := by
    rw [hv, hpow2]
    ring
  have hexpr : (a * (n : ℤ) + k) ^ 2 - (k ^ 2 - a * c) =
      (2 : ℤ) ^ (2 * (ℓ - 1)) * ((2 * v) ^ 2 - Δ) := by
    rw [hlin, hkac, mul_pow, ← pow_mul, mul_comm (ℓ - 1) 2]
    ring
  have hval : quadValSeq a b c n =
      ((2 * (ℓ - 1) : ℕ) : ℕ∞) + PadicInt.enatVal (((2 * v) ^ 2 - Δ : ℤ) : ℤ_[2]) := by
    rw [quadValSeq_completing_square ha hb, hexpr, enatVal_two_pow_mul]
  have hev : Even (2 * v) := ⟨v, by ring⟩
  have htab := enatVal_sq_sub_of_even hev hΔ
  constructor
  · intro hm
    rw [hval, htab.1 hm, add_zero]
  · intro hm
    rw [hval, htab.2 hm]
    have hnat : 2 * (ℓ - 1) + 1 = 2 * ℓ - 1 := by omega
    rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) by rfl, ← Nat.cast_add, hnat]

/-- Exact level-$\ell$ valuation when $2^{\ell - 1} \mid a n + k$ and $2^\ell \nmid a n + k$: for
$a$ odd, $b = 2k$, $b^2 - 4 a c = 4^\ell \Delta$ ($\ell \ge 1$), and $\Delta \equiv m \pmod{8}$,
we obtain $\nu_2(f(n)) = 2(\ell - 1)$ for $m \in \{2, 6\}$, $2\ell - 1$ for $m \in \{3, 7\}$, and
$2\ell$ for $m = 5$. -/
theorem quadValSeq_level_ell_of_not_dvd {a b c k Δ m : ℤ} {ℓ n : ℕ}
    (ha : Odd a) (hb : b = 2 * k) (hℓ : 1 ≤ ℓ)
    (hdisc : b ^ 2 - 4 * a * c = 4 ^ ℓ * Δ) (hΔ : Δ ≡ m [ZMOD 8])
    (hdvd_prev : (2 : ℤ) ^ (ℓ - 1) ∣ a * (n : ℤ) + k)
    (hndvd : ¬ ((2 : ℤ) ^ ℓ ∣ a * (n : ℤ) + k)) :
    ((m = 2 ∨ m = 6) → quadValSeq a b c n = ((2 * (ℓ - 1) : ℕ) : ℕ∞)) ∧
      ((m = 3 ∨ m = 7) → quadValSeq a b c n = ((2 * ℓ - 1 : ℕ) : ℕ∞)) ∧
      (m = 5 → quadValSeq a b c n = ((2 * ℓ : ℕ) : ℕ∞)) := by
  have hkac := k_sq_sub_mul_eq_two_pow_mul hb hℓ hdisc
  have hℓ_eq : (ℓ - 1) + 1 = ℓ := Nat.sub_add_cancel hℓ
  have hpow2 : (2 : ℤ) ^ ℓ = (2 : ℤ) ^ (ℓ - 1) * 2 := by
    conv_lhs => rw [← hℓ_eq]
    rw [pow_succ]
  obtain ⟨u, hu⟩ := hdvd_prev
  have hu_odd : Odd u := by
    rw [← Int.not_even_iff_odd]
    rintro ⟨t, rfl⟩
    apply hndvd
    refine ⟨t, ?_⟩
    rw [hu, hpow2]
    ring
  have hexpr : (a * (n : ℤ) + k) ^ 2 - (k ^ 2 - a * c) =
      (2 : ℤ) ^ (2 * (ℓ - 1)) * (u ^ 2 - Δ) := by
    rw [hu, hkac, mul_pow, ← pow_mul, mul_comm (ℓ - 1) 2]
    ring
  have hval : quadValSeq a b c n =
      ((2 * (ℓ - 1) : ℕ) : ℕ∞) + PadicInt.enatVal ((u ^ 2 - Δ : ℤ) : ℤ_[2]) := by
    rw [quadValSeq_completing_square ha hb, hexpr, enatVal_two_pow_mul]
  have htab := enatVal_sq_sub_of_odd hu_odd hΔ
  refine ⟨?_, ?_, ?_⟩
  · intro hm
    rw [hval, htab.1 hm, add_zero]
  · intro hm
    rw [hval, htab.2.1 hm]
    have hnat : 2 * (ℓ - 1) + 1 = 2 * ℓ - 1 := by omega
    rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) by rfl, ← Nat.cast_add, hnat]
  · intro hm
    rw [hval, htab.2.2 hm]
    have hnat : 2 * (ℓ - 1) + 2 = 2 * ℓ := by omega
    rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) by norm_num, ← Nat.cast_add, hnat]

/-- Valuation formulas at intermediate levels $1 \le i < \ell$: if $2^{i - 1} \mid a n + k$ and
$2^i \nmid a n + k$, then $\nu_2(f(n)) = 2(i - 1)$; if $2^i \mid a n + k$, then
$\nu_2(f(n)) \ge 2 i$. -/
theorem quadValSeq_of_mod_two_pow_eq_half {a b c k Δ : ℤ} {ℓ i n : ℕ}
    (ha : Odd a) (hb : b = 2 * k) (hℓ : 2 ≤ ℓ) (hi : 1 ≤ i) (hil : i < ℓ)
    (hdisc : b ^ 2 - 4 * a * c = 4 ^ ℓ * Δ) :
    (((2 : ℤ) ^ (i - 1) ∣ a * (n : ℤ) + k) → ¬ ((2 : ℤ) ^ i ∣ a * (n : ℤ) + k) →
      quadValSeq a b c n = ((2 * (i - 1) : ℕ) : ℕ∞)) ∧
    (((2 : ℤ) ^ i ∣ a * (n : ℤ) + k) → ((2 * i : ℕ) : ℕ∞) ≤ quadValSeq a b c n) := by
  have hkac := k_sq_sub_mul_eq_two_pow_mul hb (by omega : 1 ≤ ℓ) hdisc
  constructor
  · intro hdvd_prev hndvd
    obtain ⟨u, hu⟩ := hdvd_prev
    have hi_eq : (i - 1) + 1 = i := Nat.sub_add_cancel hi
    have hpow2 : (2 : ℤ) ^ i = (2 : ℤ) ^ (i - 1) * 2 := by
      conv_lhs => rw [← hi_eq]
      rw [pow_succ]
    have hu_odd : Odd u := by
      rw [← Int.not_even_iff_odd]
      rintro ⟨t, rfl⟩
      apply hndvd
      refine ⟨t, ?_⟩
      rw [hu, hpow2]
      ring
    have hexp : 2 * (ℓ - 1) = 2 * (i - 1) + 2 * (ℓ - i) := by omega
    have hexpr : (a * (n : ℤ) + k) ^ 2 - (k ^ 2 - a * c) =
        (2 : ℤ) ^ (2 * (i - 1)) * (u ^ 2 - (2 : ℤ) ^ (2 * (ℓ - i)) * Δ) := by
      rw [hu, hkac, mul_pow, ← pow_mul, mul_comm (i - 1) 2, hexp, pow_add]
      ring
    rw [quadValSeq_completing_square ha hb, hexpr, enatVal_two_pow_mul]
    have hdiff_odd : Odd (u ^ 2 - (2 : ℤ) ^ (2 * (ℓ - i)) * Δ) := by
      obtain ⟨t, rfl⟩ := hu_odd
      have hpos : 2 * (ℓ - i) = (2 * (ℓ - i) - 1) + 1 := by omega
      rw [hpos, pow_succ']
      exact ⟨2 * t ^ 2 + 2 * t - (2 : ℤ) ^ (2 * (ℓ - i) - 1) * Δ, by ring⟩
    have h0 : PadicInt.enatVal ((u ^ 2 - (2 : ℤ) ^ (2 * (ℓ - i)) * Δ : ℤ) : ℤ_[2]) = 0 := by
      simpa only [mul_one, Int.cast_one, PadicInt.enatVal_one] using
        enatVal_odd_mul hdiff_odd (z := 1)
    rw [h0, add_zero]
  · intro hdvd
    obtain ⟨u, hu⟩ := hdvd
    have hexp : 2 * (ℓ - 1) = 2 * i + 2 * (ℓ - 1 - i) := by omega
    have hexpr : (a * (n : ℤ) + k) ^ 2 - (k ^ 2 - a * c) =
        (2 : ℤ) ^ (2 * i) * (u ^ 2 - (2 : ℤ) ^ (2 * (ℓ - 1 - i)) * Δ) := by
      rw [hu, hkac, mul_pow, ← pow_mul, mul_comm i 2, hexp, pow_add]
      ring
    rw [quadValSeq_completing_square ha hb, hexpr, enatVal_two_pow_mul]
    exact le_self_add

end ValuationFormulas

section LevelOneTrees

private lemma even_half_of_modEq_zero {b k : ℤ} (hb : b = 2 * k) (h0 : b ≡ 0 [ZMOD 4]) :
    Even k := by
  obtain ⟨q, hq⟩ := Int.modEq_zero_iff_dvd.mp h0
  exact ⟨q, by omega⟩

private lemma odd_half_of_modEq_two {b k : ℤ} (hb : b = 2 * k) (h2 : b ≡ 2 [ZMOD 4]) :
    Odd k := by
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp h2
  exact ⟨-q, by omega⟩

private lemma two_dvd_linear_iff_of_even_half {a k : ℤ} (ha : Odd a) (hk : Even k) (n : ℕ) :
    (2 : ℤ) ∣ a * (n : ℤ) + k ↔ Even n := by
  obtain ⟨s, rfl⟩ := ha
  obtain ⟨t, rfl⟩ := hk
  constructor
  · rintro ⟨q, hq⟩
    have hne : Even (n : ℤ) := ⟨q - s * (n : ℤ) - t, by linarith⟩
    obtain ⟨m, hm⟩ := hne
    exact ⟨m.toNat, by omega⟩
  · rintro ⟨r, rfl⟩
    exact ⟨(2 * s + 1) * (r : ℤ) + t, by push_cast; ring⟩

private lemma two_dvd_linear_iff_of_odd_half {a k : ℤ} (ha : Odd a) (hk : Odd k) (n : ℕ) :
    (2 : ℤ) ∣ a * (n : ℤ) + k ↔ ¬ Even n := by
  obtain ⟨s, rfl⟩ := ha
  obtain ⟨t, rfl⟩ := hk
  constructor
  · rintro ⟨q, hq⟩ ⟨r, rfl⟩
    push_cast at hq
    have h2 : (2 : ℤ) * ((2 * s + 1) * (r : ℤ) + t - q) = -1 := by linarith
    omega
  · intro hne
    rw [Nat.not_even_iff_odd] at hne
    obtain ⟨r, rfl⟩ := hne
    exact ⟨(2 * s + 1) * (r : ℤ) + s + t + 1, by push_cast; ring⟩

private lemma isFiniteValTree_one_and_minimalPeriod_two_of_parity {a b c : ℤ} {v₀ v₁ : ℕ∞}
    (hne : v₀ ≠ v₁) (hval : ∀ n : ℕ, quadValSeq a b c n = if Even n then v₀ else v₁) :
    IsFiniteValTree a b c 1 ∧ Function.IsMinimalPeriod (quadValSeq a b c) 2 := by
  have hfin : IsFiniteValTree a b c 1 := by
    rw [isFiniteValTree_iff]
    refine ⟨le_rfl, fun r hr ↦ ?_, fun _ hk _ ↦ hk⟩
    have hr01 : r = 0 ∨ r = 1 := by
      rw [pow_one] at hr
      omega
    rw [isTerminalNode_iff]
    rcases hr01 with rfl | rfl
    · refine ⟨v₀, fun q ↦ ?_⟩
      rw [hval]
      simp
    · refine ⟨v₁, fun q ↦ ?_⟩
      rw [hval]
      simp
  have hper2 : Function.Periodic (quadValSeq a b c) (2 ^ 1) := by
    intro n
    rw [pow_one, hval, hval]
    have hiff : Even (n + 2) ↔ Even n := by simp [Nat.even_add]
    simp [hiff]
  have hnot1 : 1 ≤ 1 → ¬ Function.Periodic (quadValSeq a b c) (2 ^ (1 - 1)) := by
    intro _ hper1
    have h01 := hper1 0
    rw [show 1 - 1 = 0 by decide, pow_zero, zero_add, hval 1, hval 0] at h01
    have h0e : Even (0 : ℕ) := ⟨0, rfl⟩
    have h1o : ¬ Even (1 : ℕ) := by decide
    simp [h0e, h1o] at h01
    exact hne h01.symm
  exact ⟨hfin, by simpa using Function.isMinimalPeriod_eq_of_periodic_two_pow hper2 hnot1⟩

/-- Level-$1$ alternating $(0, 1)$ valuation formula: when
$\ell = 1$ and either $m \in \{3, 7\}$ with $b \equiv 0 \pmod{4}$ or $m \in \{2, 6\}$ with
$b \equiv 2 \pmod{4}$, $\nu_2(f(n))$ equals $0$ for $n$ even and $1$ for $n$ odd. -/
theorem finLem1_case_even_zero_odd_one {a b c Δ m : ℤ}
    (ha : Odd a) (hb : Even b) (hdisc : b ^ 2 - 4 * a * c = 4 * Δ) (hΔ : Δ ≡ m [ZMOD 8])
    (hcase : ((m = 3 ∨ m = 7) ∧ b ≡ 0 [ZMOD 4]) ∨ ((m = 2 ∨ m = 6) ∧ b ≡ 2 [ZMOD 4])) :
    ∀ n : ℕ, quadValSeq a b c n = if Even n then 0 else 1 := by
  obtain ⟨k, hk⟩ := hb
  have hb' : b = 2 * k := by rw [hk, two_mul]
  have hdisc1 : b ^ 2 - 4 * a * c = 4 ^ 1 * Δ := by simpa using hdisc
  intro n
  rcases hcase with ⟨hm, hb0⟩ | ⟨hm, hb2⟩
  · have hdvd_iff := two_dvd_linear_iff_of_even_half ha (even_half_of_modEq_zero hb' hb0) n
    split_ifs with hn
    · have h := (quadValSeq_level_ell_of_dvd ha hb' le_rfl hdisc1 hΔ
        (by rw [pow_one]; exact hdvd_iff.mpr hn)).1 (by rcases hm with rfl | rfl <;> simp)
      simpa using h
    · have h := (quadValSeq_level_ell_of_not_dvd ha hb' le_rfl hdisc1 hΔ (by simp)
        (by rw [pow_one, hdvd_iff]; exact hn)).2.1 hm
      simpa using h
  · have hdvd_iff := two_dvd_linear_iff_of_odd_half ha (odd_half_of_modEq_two hb' hb2) n
    split_ifs with hn
    · have h := (quadValSeq_level_ell_of_not_dvd ha hb' le_rfl hdisc1 hΔ (by simp)
        (by rw [pow_one, hdvd_iff, not_not]; exact hn)).1 hm
      simpa using h
    · have h := (quadValSeq_level_ell_of_dvd ha hb' le_rfl hdisc1 hΔ
        (by rw [pow_one]; exact hdvd_iff.mpr hn)).2 hm
      simpa using h

/-- Level-$1$ alternating $(1, 0)$ valuation formula: when
$\ell = 1$ and either $m \in \{2, 6\}$ with $b \equiv 0 \pmod{4}$ or $m \in \{3, 7\}$ with
$b \equiv 2 \pmod{4}$, $\nu_2(f(n))$ equals $1$ for $n$ even and $0$ for $n$ odd. -/
theorem finLem1_case_even_one_odd_zero {a b c Δ m : ℤ}
    (ha : Odd a) (hb : Even b) (hdisc : b ^ 2 - 4 * a * c = 4 * Δ) (hΔ : Δ ≡ m [ZMOD 8])
    (hcase : ((m = 2 ∨ m = 6) ∧ b ≡ 0 [ZMOD 4]) ∨ ((m = 3 ∨ m = 7) ∧ b ≡ 2 [ZMOD 4])) :
    ∀ n : ℕ, quadValSeq a b c n = if Even n then 1 else 0 := by
  obtain ⟨k, hk⟩ := hb
  have hb' : b = 2 * k := by rw [hk, two_mul]
  have hdisc1 : b ^ 2 - 4 * a * c = 4 ^ 1 * Δ := by simpa using hdisc
  intro n
  rcases hcase with ⟨hm, hb0⟩ | ⟨hm, hb2⟩
  · have hdvd_iff := two_dvd_linear_iff_of_even_half ha (even_half_of_modEq_zero hb' hb0) n
    split_ifs with hn
    · have h := (quadValSeq_level_ell_of_dvd ha hb' le_rfl hdisc1 hΔ
        (by rw [pow_one]; exact hdvd_iff.mpr hn)).2 hm
      simpa using h
    · have h := (quadValSeq_level_ell_of_not_dvd ha hb' le_rfl hdisc1 hΔ (by simp)
        (by rw [pow_one, hdvd_iff]; exact hn)).1 hm
      simpa using h
  · have hdvd_iff := two_dvd_linear_iff_of_odd_half ha (odd_half_of_modEq_two hb' hb2) n
    split_ifs with hn
    · have h := (quadValSeq_level_ell_of_not_dvd ha hb' le_rfl hdisc1 hΔ (by simp)
        (by rw [pow_one, hdvd_iff, not_not]; exact hn)).2.1 hm
      simpa using h
    · have h := (quadValSeq_level_ell_of_dvd ha hb' le_rfl hdisc1 hΔ
        (by rw [pow_one]; exact hdvd_iff.mpr hn)).1 (by rcases hm with rfl | rfl <;> simp)
      simpa using h

/-- Level-$1$ $(0, 2)$ valuation formula: when $\ell = 1$, $m = 5$, and
$b \equiv 0 \pmod{4}$, $\nu_2(f(n))$ equals $0$ for $n$ even and $2$ for $n$ odd. -/
theorem finLem1_case_five_zero {a b c Δ m : ℤ}
    (ha : Odd a) (hb : Even b) (hdisc : b ^ 2 - 4 * a * c = 4 * Δ) (hΔ : Δ ≡ m [ZMOD 8])
    (hm : m = 5) (hb0 : b ≡ 0 [ZMOD 4]) :
    ∀ n : ℕ, quadValSeq a b c n = if Even n then 0 else 2 := by
  obtain ⟨k, hk⟩ := hb
  have hb' : b = 2 * k := by rw [hk, two_mul]
  have hdisc1 : b ^ 2 - 4 * a * c = 4 ^ 1 * Δ := by simpa using hdisc
  have hdvd_iff := two_dvd_linear_iff_of_even_half ha (even_half_of_modEq_zero hb' hb0)
  intro n
  split_ifs with hn
  · have h := (quadValSeq_level_ell_of_dvd ha hb' le_rfl hdisc1 hΔ
      (by rw [pow_one]; exact (hdvd_iff n).mpr hn)).1 (by simp [hm])
    simpa using h
  · have h := (quadValSeq_level_ell_of_not_dvd ha hb' le_rfl hdisc1 hΔ (by simp)
      (by rw [pow_one, hdvd_iff n]; exact hn)).2.2 hm
    simpa using h

/-- Level-$1$ $(2, 0)$ valuation formula: when $\ell = 1$, $m = 5$, and
$b \equiv 2 \pmod{4}$, $\nu_2(f(n))$ equals $2$ for $n$ even and $0$ for $n$ odd. -/
theorem finLem1_case_five_two {a b c Δ m : ℤ}
    (ha : Odd a) (hb : Even b) (hdisc : b ^ 2 - 4 * a * c = 4 * Δ) (hΔ : Δ ≡ m [ZMOD 8])
    (hm : m = 5) (hb2 : b ≡ 2 [ZMOD 4]) :
    ∀ n : ℕ, quadValSeq a b c n = if Even n then 2 else 0 := by
  obtain ⟨k, hk⟩ := hb
  have hb' : b = 2 * k := by rw [hk, two_mul]
  have hdisc1 : b ^ 2 - 4 * a * c = 4 ^ 1 * Δ := by simpa using hdisc
  have hdvd_iff := two_dvd_linear_iff_of_odd_half ha (odd_half_of_modEq_two hb' hb2)
  intro n
  split_ifs with hn
  · have h := (quadValSeq_level_ell_of_not_dvd ha hb' le_rfl hdisc1 hΔ (by simp)
      (by rw [pow_one, hdvd_iff n, not_not]; exact hn)).2.2 hm
    simpa using h
  · have h := (quadValSeq_level_ell_of_dvd ha hb' le_rfl hdisc1 hΔ
      (by rw [pow_one]; exact (hdvd_iff n).mpr hn)).1 (by simp [hm])
    simpa using h

/-- Level-$1$ finite tree and period-$2$ summary: for $\ell = 1$ and $m \in \{2, 3, 5, 6, 7\}$,
the $2$-adic valuation tree is finite of $1$ level and `quadValSeq a b c` has minimal period $2$.
-/
theorem finLem1_summary {a b c Δ m : ℤ}
    (ha : Odd a) (hb : Even b) (hdisc : b ^ 2 - 4 * a * c = 4 * Δ)
    (hm : m ∈ ({2, 3, 5, 6, 7} : Set ℤ)) (hΔ : Δ ≡ m [ZMOD 8]) :
    IsFiniteValTree a b c 1 ∧ Function.IsMinimalPeriod (quadValSeq a b c) 2 := by
  have hb_mod : b ≡ 0 [ZMOD 4] ∨ b ≡ 2 [ZMOD 4] := by
    obtain ⟨k, rfl⟩ := hb
    rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · left
      exact Int.modEq_iff_dvd.mpr ⟨-t, by ring⟩
    · right
      exact Int.modEq_iff_dvd.mpr ⟨-t, by ring⟩
  rcases hb_mod with hb0 | hb2
  · rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact isFiniteValTree_one_and_minimalPeriod_two_of_parity (by decide)
        (finLem1_case_even_one_odd_zero ha hb hdisc hΔ (Or.inl ⟨Or.inl rfl, hb0⟩))
    · exact isFiniteValTree_one_and_minimalPeriod_two_of_parity (by decide)
        (finLem1_case_even_zero_odd_one ha hb hdisc hΔ (Or.inl ⟨Or.inl rfl, hb0⟩))
    · exact isFiniteValTree_one_and_minimalPeriod_two_of_parity (by decide)
        (finLem1_case_five_zero ha hb hdisc hΔ rfl hb0)
    · exact isFiniteValTree_one_and_minimalPeriod_two_of_parity (by decide)
        (finLem1_case_even_one_odd_zero ha hb hdisc hΔ (Or.inl ⟨Or.inr rfl, hb0⟩))
    · exact isFiniteValTree_one_and_minimalPeriod_two_of_parity (by decide)
        (finLem1_case_even_zero_odd_one ha hb hdisc hΔ (Or.inl ⟨Or.inr rfl, hb0⟩))
  · rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact isFiniteValTree_one_and_minimalPeriod_two_of_parity (by decide)
        (finLem1_case_even_zero_odd_one ha hb hdisc hΔ (Or.inr ⟨Or.inl rfl, hb2⟩))
    · exact isFiniteValTree_one_and_minimalPeriod_two_of_parity (by decide)
        (finLem1_case_even_one_odd_zero ha hb hdisc hΔ (Or.inr ⟨Or.inl rfl, hb2⟩))
    · exact isFiniteValTree_one_and_minimalPeriod_two_of_parity (by decide)
        (finLem1_case_five_two ha hb hdisc hΔ rfl hb2)
    · exact isFiniteValTree_one_and_minimalPeriod_two_of_parity (by decide)
        (finLem1_case_even_zero_odd_one ha hb hdisc hΔ (Or.inr ⟨Or.inr rfl, hb2⟩))
    · exact isFiniteValTree_one_and_minimalPeriod_two_of_parity (by decide)
        (finLem1_case_even_one_odd_zero ha hb hdisc hΔ (Or.inr ⟨Or.inr rfl, hb2⟩))

/-- Counterexample witnessing the $m = 2 \leftrightarrow 3$ pairing discrepancy at $\ell = 1$:
for $f(n) = n^2 - 2$ ($b^2 - 4 a c = 4 \cdot 2$, $m = 2$, $b \equiv 0 \pmod{4}$),
$\nu_2(f(0)) = 1$ and $\nu_2(f(1)) = 0$. -/
theorem erratum_finLem1_counterexample_m2 :
    quadValSeq 1 0 (-2) 0 = 1 ∧ quadValSeq 1 0 (-2) 1 = 0 := by
  constructor
  · rw [quadValSeq_eq_enatVal_eval, quadEval_apply]
    refine enatVal_eq_of_dvd_not_dvd (e := 1) ⟨-1, by norm_num⟩ ?_
    rintro ⟨q, hq⟩
    omega
  · rw [quadValSeq_eq_enatVal_eval, quadEval_apply]
    refine enatVal_eq_of_dvd_not_dvd (e := 0) (by simp) ?_
    rintro ⟨q, hq⟩
    omega

/-- Counterexample witnessing the $m = 2 \leftrightarrow 3$ pairing discrepancy at $\ell = 1$:
for $f(n) = n^2 - 3$ ($b^2 - 4 a c = 4 \cdot 3$, $m = 3$, $b \equiv 0 \pmod{4}$),
$\nu_2(f(0)) = 0$ and $\nu_2(f(1)) = 1$. -/
theorem erratum_finLem1_counterexample_m3 :
    quadValSeq 1 0 (-3) 0 = 0 ∧ quadValSeq 1 0 (-3) 1 = 1 := by
  constructor
  · rw [quadValSeq_eq_enatVal_eval, quadEval_apply]
    refine enatVal_eq_of_dvd_not_dvd (e := 0) (by simp) ?_
    rintro ⟨q, hq⟩
    omega
  · rw [quadValSeq_eq_enatVal_eval, quadEval_apply]
    refine enatVal_eq_of_dvd_not_dvd (e := 1) ⟨-1, by norm_num⟩ ?_
    rintro ⟨q, hq⟩
    omega

end LevelOneTrees

section HigherLevelTrees

private lemma existsUnique_lt_two_pow_dvd_linear {a k : ℤ} (ha : Odd a) (i : ℕ) :
    ∃! r : ℕ, r < 2 ^ i ∧ (2 : ℤ) ^ i ∣ a * (r : ℤ) + k := by
  obtain ⟨u, hu⟩ := isUnit_intCast_two_of_odd ha
  let ξ : ℤ_[2] := -((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * (k : ℤ_[2])
  let r₀ : ℕ := ξ.appr i
  have hr₀_lt : r₀ < 2 ^ i := ξ.appr_lt i
  have hr₀_dvd_zp : ((2 : ℕ) : ℤ_[2]) ^ i ∣ ((a * (r₀ : ℤ) + k : ℤ) : ℤ_[2]) := by
    have hspec : ((2 : ℕ) : ℤ_[2]) ^ i ∣ ξ - (r₀ : ℤ_[2]) := by
      simpa [Ideal.mem_span_singleton, r₀] using PadicInt.appr_spec i ξ
    have hmul : ((a * (r₀ : ℤ) + k : ℤ) : ℤ_[2]) = -(u : ℤ_[2]) * (ξ - (r₀ : ℤ_[2])) := by
      push_cast
      rw [← hu]
      calc
        (u : ℤ_[2]) * (r₀ : ℤ_[2]) + (k : ℤ_[2])
            = (u : ℤ_[2]) * (r₀ : ℤ_[2]) +
                ((u : ℤ_[2]) * ((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2])) * (k : ℤ_[2]) := by
              rw [Units.mul_inv, one_mul]
        _ = -(u : ℤ_[2]) * (-((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * (k : ℤ_[2]) - (r₀ : ℤ_[2])) := by ring
    rw [hmul]
    exact dvd_mul_of_dvd_right hspec _
  have hr₀_dvd : (2 : ℤ) ^ i ∣ a * (r₀ : ℤ) + k := by
    simpa only [Nat.cast_ofNat] using
      (PadicInt.pow_p_dvd_int_iff (p := 2) i (a * (r₀ : ℤ) + k)).mp hr₀_dvd_zp
  refine ⟨r₀, ⟨hr₀_lt, hr₀_dvd⟩, fun r ⟨hr_lt, hr_dvd⟩ ↦ ?_⟩
  have hdiff_dvd : (2 : ℤ) ^ i ∣ a * ((r : ℤ) - (r₀ : ℤ)) := by
    have hsub := dvd_sub hr_dvd hr₀_dvd
    simpa only [show a * (r : ℤ) + k - (a * (r₀ : ℤ) + k) = a * ((r : ℤ) - (r₀ : ℤ)) by ring]
      using hsub
  have hcop : IsCoprime ((2 : ℤ) ^ i) a := by
    obtain ⟨t, rfl⟩ := ha
    have h2 : IsCoprime (2 : ℤ) (2 * t + 1) := ⟨-t, 1, by ring⟩
    exact h2.pow_left
  have hdvd_sub : (2 : ℤ) ^ i ∣ (r : ℤ) - (r₀ : ℤ) := hcop.dvd_of_dvd_mul_left hdiff_dvd
  obtain ⟨q, hq⟩ := hdvd_sub
  have hpow_pos : (0 : ℤ) < (2 : ℤ) ^ i := by positivity
  have hlt1 : (r : ℤ) < (2 : ℤ) ^ i := by exact_mod_cast hr_lt
  have hlt2 : (r₀ : ℤ) < (2 : ℤ) ^ i := by exact_mod_cast hr₀_lt
  have hq0 : q = 0 := by nlinarith
  have heq : (r : ℤ) = (r₀ : ℤ) := by nlinarith
  exact_mod_cast heq

private lemma dvd_linear_add_mul_pow {a k : ℤ} {j : ℕ} {r : ℕ}
    (hdvd : (2 : ℤ) ^ j ∣ a * (r : ℤ) + k) (q : ℕ) :
    (2 : ℤ) ^ j ∣ a * ((2 ^ j * q + r : ℕ) : ℤ) + k := by
  have heq : a * ((2 ^ j * q + r : ℕ) : ℤ) + k =
      (2 : ℤ) ^ j * (a * (q : ℤ)) + (a * (r : ℤ) + k) := by
    push_cast
    ring
  rw [heq]
  exact dvd_add (dvd_mul_right _ _) hdvd

private lemma quadValSeq_ne_add_two_pow_case3c {a b c k Δ m : ℤ} {ℓ j r : ℕ}
    (ha : Odd a) (hb : b = 2 * k) (hℓ : 1 ≤ ℓ) (hjl : j < ℓ)
    (hdisc : b ^ 2 - 4 * a * c = 4 ^ ℓ * Δ)
    (hm : m ∈ ({2, 3, 5, 6, 7} : Set ℤ)) (hΔ : Δ ≡ m [ZMOD 8])
    (hdvd : (2 : ℤ) ^ j ∣ a * (r : ℤ) + k) :
    quadValSeq a b c r ≠ quadValSeq a b c (r + 2 ^ j) := by
  obtain ⟨β, hβ⟩ := hdvd
  have hnext : a * ((r + 2 ^ j : ℕ) : ℤ) + k = (2 : ℤ) ^ j * (β + a) := by
    push_cast
    calc
      a * ((r : ℤ) + (2 : ℤ) ^ j) + k = (a * (r : ℤ) + k) + (2 : ℤ) ^ j * a := by ring
      _ = (2 : ℤ) ^ j * β + (2 : ℤ) ^ j * a := by rw [hβ]
      _ = (2 : ℤ) ^ j * (β + a) := by ring
  have hdvd_next : (2 : ℤ) ^ j ∣ a * ((r + 2 ^ j : ℕ) : ℤ) + k := ⟨β + a, hnext⟩
  have hparity :
      ((2 : ℤ) ^ (j + 1) ∣ a * (r : ℤ) + k ∧
        ¬ ((2 : ℤ) ^ (j + 1) ∣ a * ((r + 2 ^ j : ℕ) : ℤ) + k)) ∨
      (¬ ((2 : ℤ) ^ (j + 1) ∣ a * (r : ℤ) + k) ∧
        (2 : ℤ) ^ (j + 1) ∣ a * ((r + 2 ^ j : ℕ) : ℤ) + k) := by
    have hpow_ne : (2 : ℤ) ^ j ≠ 0 := by positivity
    rcases Int.even_or_odd β with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · left
      refine ⟨⟨t, by rw [hβ, pow_succ]; ring⟩, ?_⟩
      rintro ⟨q, hq⟩
      obtain ⟨s, rfl⟩ := ha
      have hmul : (2 : ℤ) ^ j * ((t + t) + (2 * s + 1)) = (2 : ℤ) ^ j * (2 * q) := by
        rw [← hnext, hq, pow_succ]
        ring
      have hcancel := mul_left_cancel₀ hpow_ne hmul
      omega
    · right
      obtain ⟨s, rfl⟩ := ha
      refine ⟨?_, ⟨t + s + 1, by rw [hnext, pow_succ]; ring⟩⟩
      rintro ⟨q, hq⟩
      have hmul : (2 : ℤ) ^ j * (2 * t + 1) = (2 : ℤ) ^ j * (2 * q) := by
        rw [← hβ, hq, pow_succ]
        ring
      have hcancel := mul_left_cancel₀ hpow_ne hmul
      omega
  have hcomp : ∀ n₁ n₂ : ℕ,
      (2 : ℤ) ^ (j + 1) ∣ a * (n₁ : ℤ) + k →
      (2 : ℤ) ^ j ∣ a * (n₂ : ℤ) + k →
      ¬ ((2 : ℤ) ^ (j + 1) ∣ a * (n₂ : ℤ) + k) →
      quadValSeq a b c n₁ ≠ quadValSeq a b c n₂ := by
    intro n₁ n₂ h1 h2prev h2not
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hjl) with hlt | heq
    · have h2le : 2 ≤ ℓ := by omega
      have hge := (quadValSeq_of_mod_two_pow_eq_half ha hb h2le (Nat.succ_pos j) hlt hdisc).2 h1
      have heq2 := (quadValSeq_of_mod_two_pow_eq_half ha hb h2le (Nat.succ_pos j) hlt hdisc).1
        (by simpa using h2prev) h2not
      intro hsame
      rw [hsame, heq2] at hge
      have hle : 2 * (j + 1) ≤ 2 * j := by exact_mod_cast hge
      omega
    · have hj_eq : ℓ - 1 = j := by omega
      have hsucc : j + 1 = ℓ := heq
      rw [hsucc] at h1 h2not
      rw [← hj_eq] at h2prev
      have hv1 := quadValSeq_level_ell_of_dvd ha hb hℓ hdisc hΔ h1
      have hv2 := quadValSeq_level_ell_of_not_dvd ha hb hℓ hdisc hΔ h2prev h2not
      intro hsame
      rcases hm with rfl | rfl | rfl | rfl | rfl
      · rw [hv1.2 (Or.inl rfl), hv2.1 (Or.inl rfl)] at hsame
        have hnat : 2 * ℓ - 1 = 2 * (ℓ - 1) := by exact_mod_cast hsame
        omega
      · rw [hv1.1 (Or.inl rfl), hv2.2.1 (Or.inl rfl)] at hsame
        have hnat : 2 * (ℓ - 1) = 2 * ℓ - 1 := by exact_mod_cast hsame
        omega
      · rw [hv1.1 (Or.inr (Or.inl rfl)), hv2.2.2 rfl] at hsame
        have hnat : 2 * (ℓ - 1) = 2 * ℓ := by exact_mod_cast hsame
        omega
      · rw [hv1.2 (Or.inr rfl), hv2.1 (Or.inr rfl)] at hsame
        have hnat : 2 * ℓ - 1 = 2 * (ℓ - 1) := by exact_mod_cast hsame
        omega
      · rw [hv1.1 (Or.inr (Or.inr rfl)), hv2.2.1 (Or.inr rfl)] at hsame
        have hnat : 2 * (ℓ - 1) = 2 * ℓ - 1 := by exact_mod_cast hsame
        omega
  rcases hparity with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hcomp r (r + 2 ^ j) h1 hdvd_next h2
  · exact (hcomp (r + 2 ^ j) r h2 ⟨β, hβ⟩ h1).symm

private lemma not_isTerminalNode_case3c_of_dvd {a b c k Δ m : ℤ} {ℓ j r : ℕ}
    (ha : Odd a) (hb : b = 2 * k) (hℓ : 1 ≤ ℓ) (hjl : j < ℓ)
    (hdisc : b ^ 2 - 4 * a * c = 4 ^ ℓ * Δ)
    (hm : m ∈ ({2, 3, 5, 6, 7} : Set ℤ)) (hΔ : Δ ≡ m [ZMOD 8])
    (hdvd : (2 : ℤ) ^ j ∣ a * (r : ℤ) + k) :
    ¬ isTerminalNode a b c j r := by
  intro ht
  obtain ⟨v, hv⟩ := (isTerminalNode_iff a b c j r).mp ht
  have h0 : quadValSeq a b c r = v := by simpa using hv 0
  have h1 : quadValSeq a b c (r + 2 ^ j) = v := by
    simpa [mul_one, add_comm] using hv 1
  exact quadValSeq_ne_add_two_pow_case3c ha hb hℓ hjl hdisc hm hΔ hdvd (h0.trans h1.symm)

private lemma val_intermediate_terminal {a b c k Δ : ℤ} {ℓ i r : ℕ}
    (ha : Odd a) (hb : b = 2 * k) (hℓ : 2 ≤ ℓ) (hi : 1 ≤ i) (hil : i < ℓ)
    (hdisc : b ^ 2 - 4 * a * c = 4 ^ ℓ * Δ)
    (hdvd_prev : (2 : ℤ) ^ (i - 1) ∣ a * (r : ℤ) + k)
    (hndvd : ¬ ((2 : ℤ) ^ i ∣ a * (r : ℤ) + k)) :
    ∀ q : ℕ, quadValSeq a b c (2 ^ i * q + r) = ((2 * (i - 1) : ℕ) : ℕ∞) := by
  intro q
  have hlin : a * ((2 ^ i * q + r : ℕ) : ℤ) + k =
      (2 : ℤ) ^ i * (a * (q : ℤ)) + (a * (r : ℤ) + k) := by
    push_cast
    ring
  have hprev : (2 : ℤ) ^ (i - 1) ∣ a * ((2 ^ i * q + r : ℕ) : ℤ) + k := by
    rw [hlin]
    exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow 2 (Nat.sub_le i 1)) _) hdvd_prev
  have hnot : ¬ ((2 : ℤ) ^ i ∣ a * ((2 ^ i * q + r : ℕ) : ℤ) + k) := by
    rw [hlin]
    intro h
    exact hndvd ((dvd_add_right (dvd_mul_right _ _)).mp h)
  exact (quadValSeq_of_mod_two_pow_eq_half ha hb hℓ hi hil hdisc).1 hprev hnot

private lemma isTerminalNode_level_ell_of_dvd_prev {a b c k Δ m : ℤ} {ℓ r : ℕ}
    (ha : Odd a) (hb : b = 2 * k) (hℓ : 1 ≤ ℓ)
    (hdisc : b ^ 2 - 4 * a * c = 4 ^ ℓ * Δ)
    (hm : m ∈ ({2, 3, 5, 6, 7} : Set ℤ)) (hΔ : Δ ≡ m [ZMOD 8])
    (hdvd_prev : (2 : ℤ) ^ (ℓ - 1) ∣ a * (r : ℤ) + k) :
    isTerminalNode a b c ℓ r := by
  rw [isTerminalNode_iff]
  have hq_lin : ∀ q : ℕ, a * ((2 ^ ℓ * q + r : ℕ) : ℤ) + k =
      (2 : ℤ) ^ ℓ * (a * (q : ℤ)) + (a * (r : ℤ) + k) := fun q ↦ by
    push_cast
    ring
  have hq_prev : ∀ q : ℕ, (2 : ℤ) ^ (ℓ - 1) ∣ a * ((2 ^ ℓ * q + r : ℕ) : ℤ) + k := fun q ↦ by
    rw [hq_lin q]
    exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow 2 (Nat.sub_le ℓ 1)) _) hdvd_prev
  by_cases hdvd : (2 : ℤ) ^ ℓ ∣ a * (r : ℤ) + k
  · have hq_dvd : ∀ q : ℕ, (2 : ℤ) ^ ℓ ∣ a * ((2 ^ ℓ * q + r : ℕ) : ℤ) + k := fun q ↦ by
      rw [hq_lin q]
      exact dvd_add (dvd_mul_right _ _) hdvd
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact ⟨((2 * ℓ - 1 : ℕ) : ℕ∞), fun q ↦
        (quadValSeq_level_ell_of_dvd ha hb hℓ hdisc hΔ (hq_dvd q)).2 (Or.inl rfl)⟩
    · exact ⟨((2 * (ℓ - 1) : ℕ) : ℕ∞), fun q ↦
        (quadValSeq_level_ell_of_dvd ha hb hℓ hdisc hΔ (hq_dvd q)).1 (Or.inl rfl)⟩
    · exact ⟨((2 * (ℓ - 1) : ℕ) : ℕ∞), fun q ↦
        (quadValSeq_level_ell_of_dvd ha hb hℓ hdisc hΔ (hq_dvd q)).1 (Or.inr (Or.inl rfl))⟩
    · exact ⟨((2 * ℓ - 1 : ℕ) : ℕ∞), fun q ↦
        (quadValSeq_level_ell_of_dvd ha hb hℓ hdisc hΔ (hq_dvd q)).2 (Or.inr rfl)⟩
    · exact ⟨((2 * (ℓ - 1) : ℕ) : ℕ∞), fun q ↦
        (quadValSeq_level_ell_of_dvd ha hb hℓ hdisc hΔ (hq_dvd q)).1 (Or.inr (Or.inr rfl))⟩
  · have hq_ndvd : ∀ q : ℕ, ¬ ((2 : ℤ) ^ ℓ ∣ a * ((2 ^ ℓ * q + r : ℕ) : ℤ) + k) := fun q h ↦ by
      rw [hq_lin q] at h
      exact hdvd ((dvd_add_right (dvd_mul_right _ _)).mp h)
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact ⟨((2 * (ℓ - 1) : ℕ) : ℕ∞), fun q ↦
        (quadValSeq_level_ell_of_not_dvd ha hb hℓ hdisc hΔ (hq_prev q) (hq_ndvd q)).1 (Or.inl rfl)⟩
    · exact ⟨((2 * ℓ - 1 : ℕ) : ℕ∞), fun q ↦
        (quadValSeq_level_ell_of_not_dvd ha hb hℓ hdisc hΔ (hq_prev q) (hq_ndvd q)).2.1
          (Or.inl rfl)⟩
    · exact ⟨((2 * ℓ : ℕ) : ℕ∞), fun q ↦
        (quadValSeq_level_ell_of_not_dvd ha hb hℓ hdisc hΔ (hq_prev q) (hq_ndvd q)).2.2 rfl⟩
    · exact ⟨((2 * (ℓ - 1) : ℕ) : ℕ∞), fun q ↦
        (quadValSeq_level_ell_of_not_dvd ha hb hℓ hdisc hΔ (hq_prev q) (hq_ndvd q)).1 (Or.inr rfl)⟩
    · exact ⟨((2 * ℓ - 1 : ℕ) : ℕ∞), fun q ↦
        (quadValSeq_level_ell_of_not_dvd ha hb hℓ hdisc hΔ (hq_prev q) (hq_ndvd q)).2.1
          (Or.inr rfl)⟩

/-- Exact singleton characterization of `nonterminalTreeNodes a b c i` for $0 \le i < \ell$ in
Case 3(c): there is a unique residue $r < 2^i$ with $2^i \mid a r + k$, and
`nonterminalTreeNodes a b c i = {r}`. -/
theorem nonterminalTreeNodes_eq_singleton_case3c {a b c k Δ m : ℤ} {ℓ i : ℕ}
    (ha : Odd a) (hb : b = 2 * k) (hℓ : 1 ≤ ℓ) (hil : i < ℓ)
    (hdisc : b ^ 2 - 4 * a * c = 4 ^ ℓ * Δ)
    (hm : m ∈ ({2, 3, 5, 6, 7} : Set ℤ)) (hΔ : Δ ≡ m [ZMOD 8]) :
    ∃ r : ℕ, r < 2 ^ i ∧ (2 : ℤ) ^ i ∣ a * (r : ℤ) + k ∧
      nonterminalTreeNodes a b c i = {r} := by
  obtain ⟨r₀, ⟨hr₀_lt, hr₀_dvd⟩, hr₀_uniq⟩ := existsUnique_lt_two_pow_dvd_linear (k := k) ha i
  refine ⟨r₀, hr₀_lt, hr₀_dvd, ?_⟩
  ext r
  rw [Set.mem_singleton_iff, mem_nonterminalTreeNodes_iff_all_le]
  constructor
  · rintro ⟨hr_lt, hanc⟩
    have hdvd_all : ∀ j ≤ i, (2 : ℤ) ^ j ∣ a * (r : ℤ) + k := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have hprev := ih (Nat.le_of_succ_le hj)
        by_contra hnot
        have h2le : 2 ≤ ℓ := by omega
        have hmod_eq : (r : ℤ) = (2 : ℤ) ^ (j + 1) * ((r / 2 ^ (j + 1) : ℕ) : ℤ) +
            ((r % 2 ^ (j + 1) : ℕ) : ℤ) := by
          exact_mod_cast (Nat.div_add_mod r (2 ^ (j + 1))).symm
        have hlin_mod : a * (r : ℤ) + k =
            (2 : ℤ) ^ (j + 1) * (a * ((r / 2 ^ (j + 1) : ℕ) : ℤ)) +
              (a * ((r % 2 ^ (j + 1) : ℕ) : ℤ) + k) := by
          rw [hmod_eq]
          ring
        have hmod_prev : (2 : ℤ) ^ j ∣ a * ((r % 2 ^ (j + 1) : ℕ) : ℤ) + k := by
          rw [hlin_mod] at hprev
          exact (dvd_add_right (dvd_mul_of_dvd_left (pow_dvd_pow 2 (Nat.le_succ j)) _)).mp hprev
        have hmod_not : ¬ ((2 : ℤ) ^ (j + 1) ∣ a * ((r % 2 ^ (j + 1) : ℕ) : ℤ) + k) := by
          intro h
          apply hnot
          rw [hlin_mod]
          exact dvd_add (dvd_mul_right _ _) h
        have hterm : isTerminalNode a b c (j + 1) (r % 2 ^ (j + 1)) := by
          rw [isTerminalNode_iff]
          exact ⟨((2 * j : ℕ) : ℕ∞),
            val_intermediate_terminal ha hb h2le (Nat.succ_pos j) (by omega) hdisc
              (by simpa using hmod_prev) hmod_not⟩
        exact hanc (j + 1) hj hterm
    exact hr₀_uniq r ⟨hr_lt, hdvd_all i le_rfl⟩
  · intro hr_eq
    rw [hr_eq]
    refine ⟨hr₀_lt, fun j hj ↦ ?_⟩
    have hmod_eq : (r₀ : ℤ) = (2 : ℤ) ^ j * ((r₀ / 2 ^ j : ℕ) : ℤ) +
        ((r₀ % 2 ^ j : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod r₀ (2 ^ j)).symm
    have hlin_mod : a * (r₀ : ℤ) + k =
        (2 : ℤ) ^ j * (a * ((r₀ / 2 ^ j : ℕ) : ℤ)) + (a * ((r₀ % 2 ^ j : ℕ) : ℤ) + k) := by
      rw [hmod_eq]
      ring
    have hj_dvd : (2 : ℤ) ^ j ∣ a * ((r₀ % 2 ^ j : ℕ) : ℤ) + k := by
      have hj_r₀ : (2 : ℤ) ^ j ∣ a * (r₀ : ℤ) + k :=
        (pow_dvd_pow (2 : ℤ) hj).trans hr₀_dvd
      rw [hlin_mod] at hj_r₀
      exact (dvd_add_right (dvd_mul_right _ _)).mp hj_r₀
    exact not_isTerminalNode_case3c_of_dvd ha hb hℓ (by omega) hdisc hm hΔ hj_dvd

/-- Intermediate-level tree structure: for $\ell \ge 2$ and $1 \le i < \ell$, level $i$ of the
$2$-adic valuation tree has a unique nonterminal node (whose residue class has valuation at least
$2 i$) and a unique terminal node (whose residue class has constant valuation $2(i - 1)$). -/
theorem finLem2_intermediate_level {a b c Δ m : ℤ} {ℓ i : ℕ}
    (ha : Odd a) (hb : Even b) (hℓ : 2 ≤ ℓ) (hi : 1 ≤ i) (hil : i < ℓ)
    (hdisc : b ^ 2 - 4 * a * c = 4 ^ ℓ * Δ)
    (hm : m ∈ ({2, 3, 5, 6, 7} : Set ℤ)) (hΔ : Δ ≡ m [ZMOD 8]) :
    (∃! r : ℕ, r ∈ nonterminalTreeNodes a b c i) ∧
      (∃! r : ℕ, r ∈ terminalTreeNodes a b c i) ∧
      (∀ r ∈ nonterminalTreeNodes a b c i,
        ∀ q : ℕ, ((2 * i : ℕ) : ℕ∞) ≤ quadValSeq a b c (2 ^ i * q + r)) ∧
      (∀ r ∈ terminalTreeNodes a b c i,
        ∀ q : ℕ, quadValSeq a b c (2 ^ i * q + r) = ((2 * (i - 1) : ℕ) : ℕ∞)) := by
  obtain ⟨k, hk⟩ := hb
  have hb' : b = 2 * k := by rw [hk, two_mul]
  have hℓ1 : 1 ≤ ℓ := by omega
  obtain ⟨r₁, hr₁_lt, hr₁_dvd, hnt_eq⟩ :=
    nonterminalTreeNodes_eq_singleton_case3c ha hb' hℓ1 hil hdisc hm hΔ
  obtain ⟨r₀, hr₀_lt, hr₀_dvd, hnt_prev⟩ :=
    nonterminalTreeNodes_eq_singleton_case3c ha hb' hℓ1 (by omega : i - 1 < ℓ) hdisc hm hΔ
  have hi_eq : (i - 1) + 1 = i := Nat.sub_add_cancel hi
  have hval_eq : valTreeNodes a b c i = {r₀, r₀ + 2 ^ (i - 1)} := by
    ext r
    rw [← hi_eq, valTreeNodes_succ]
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨r', hr', hnt', hch⟩
      have hr'_mem : r' ∈ nonterminalTreeNodes a b c (i - 1) :=
        mem_nonterminalTreeNodes_iff.mpr ⟨hr', hnt'⟩
      rw [hnt_prev, Set.mem_singleton_iff] at hr'_mem
      subst hr'_mem
      exact hch
    · intro hch
      have hr₀_mem : r₀ ∈ nonterminalTreeNodes a b c (i - 1) := by rw [hnt_prev]; rfl
      obtain ⟨hr₀_val, hr₀_nt⟩ := mem_nonterminalTreeNodes_iff.mp hr₀_mem
      exact ⟨r₀, hr₀_val, hr₀_nt, hch⟩
  have hr₁_in_val : r₁ ∈ valTreeNodes a b c i := by
    have : r₁ ∈ nonterminalTreeNodes a b c i := by rw [hnt_eq]; rfl
    exact (mem_nonterminalTreeNodes_iff.mp this).1
  rw [hval_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hr₁_in_val
  have hne_children : r₀ ≠ r₀ + 2 ^ (i - 1) := by
    have hpos : 0 < 2 ^ (i - 1) := pow_pos (by decide) (i - 1)
    omega
  have hterm_eq : ∃ r₂ : ℕ, terminalTreeNodes a b c i = {r₂} ∧
      (2 : ℤ) ^ (i - 1) ∣ a * (r₂ : ℤ) + k ∧ ¬ ((2 : ℤ) ^ i ∣ a * (r₂ : ℤ) + k) := by
    have hchild_dvd : (2 : ℤ) ^ (i - 1) ∣ a * ((r₀ + 2 ^ (i - 1) : ℕ) : ℤ) + k := by
      have heq : a * ((r₀ + 2 ^ (i - 1) : ℕ) : ℤ) + k =
          (a * (r₀ : ℤ) + k) + (2 : ℤ) ^ (i - 1) * a := by
        push_cast
        ring
      rw [heq]
      exact dvd_add hr₀_dvd (dvd_mul_right _ _)
    have hnot_both : ∀ r' ∈ ({r₀, r₀ + 2 ^ (i - 1)} : Set ℕ), r' ≠ r₁ →
        ¬ ((2 : ℤ) ^ i ∣ a * (r' : ℤ) + k) := by
      intro r' hr' hne hdvd'
      have hr'_lt : r' < 2 ^ i := by
        rw [← hval_eq] at hr'
        exact lt_two_pow_of_mem_valTreeNodes hr'
      obtain ⟨_, _, huniq⟩ := existsUnique_lt_two_pow_dvd_linear (k := k) ha i
      have h1 := huniq r₁ ⟨hr₁_lt, hr₁_dvd⟩
      have h2 := huniq r' ⟨hr'_lt, hdvd'⟩
      exact hne (h2.trans h1.symm)
    rcases hr₁_in_val with h_eq | h_eq
    · have hndvd_right : ¬ ((2 : ℤ) ^ i ∣ a * ((r₀ + 2 ^ (i - 1) : ℕ) : ℤ) + k) :=
        hnot_both (r₀ + 2 ^ (i - 1)) (by simp) (by omega)
      refine ⟨r₀ + 2 ^ (i - 1), ?_, hchild_dvd, hndvd_right⟩
      ext r
      simp only [mem_terminalTreeNodes_iff, hval_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hr_eq | hr_eq, ht⟩
        · exfalso
          rw [hr_eq] at ht
          have hnt : r₀ ∈ nonterminalTreeNodes a b c i := by rw [hnt_eq, h_eq]; rfl
          exact (mem_nonterminalTreeNodes_iff.mp hnt).2 ht
        · exact hr_eq
      · rintro rfl
        refine ⟨Or.inr rfl, (isTerminalNode_iff a b c i _).mpr ⟨((2 * (i - 1) : ℕ) : ℕ∞), ?_⟩⟩
        exact val_intermediate_terminal ha hb' hℓ hi hil hdisc hchild_dvd hndvd_right
    · have hndvd_left : ¬ ((2 : ℤ) ^ i ∣ a * (r₀ : ℤ) + k) :=
        hnot_both r₀ (by simp) (by omega)
      refine ⟨r₀, ?_, hr₀_dvd, hndvd_left⟩
      ext r
      simp only [mem_terminalTreeNodes_iff, hval_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hr_eq | hr_eq, ht⟩
        · exact hr_eq
        · exfalso
          rw [hr_eq] at ht
          have hnt : r₀ + 2 ^ (i - 1) ∈ nonterminalTreeNodes a b c i := by rw [hnt_eq, h_eq]; rfl
          exact (mem_nonterminalTreeNodes_iff.mp hnt).2 ht
      · rintro rfl
        refine ⟨Or.inl rfl, (isTerminalNode_iff a b c i _).mpr ⟨((2 * (i - 1) : ℕ) : ℕ∞), ?_⟩⟩
        exact val_intermediate_terminal ha hb' hℓ hi hil hdisc hr₀_dvd hndvd_left
  obtain ⟨r₂, hterm_sing, hr₂_prev, hr₂_not⟩ := hterm_eq
  refine ⟨⟨r₁, by rw [hnt_eq]; rfl,
      fun r hr ↦ by rw [hnt_eq, Set.mem_singleton_iff] at hr; exact hr⟩,
    ⟨r₂, by rw [hterm_sing]; rfl,
      fun r hr ↦ by rw [hterm_sing, Set.mem_singleton_iff] at hr; exact hr⟩,
    fun r hr q ↦ ?_, fun r hr q ↦ ?_⟩
  · rw [hnt_eq, Set.mem_singleton_iff] at hr
    subst hr
    exact (quadValSeq_of_mod_two_pow_eq_half ha hb' hℓ hi hil hdisc).2
      (dvd_linear_add_mul_pow hr₁_dvd q)
  · rw [hterm_sing, Set.mem_singleton_iff] at hr
    subst hr
    exact val_intermediate_terminal ha hb' hℓ hi hil hdisc hr₂_prev hr₂_not q

/-- Final-level tree valuations: for $\ell \ge 2$ with $b^2 - 4ac = 4^\ell \Delta$
and $r \in \mathrm{nonterminalTreeNodes}\ a\ b\ c\ (\ell - 1)$, both children $r$ and
$r + 2^{\ell - 1}$ are terminal at level $\ell$, and on both child residue classes the exact
valuation depends only on whether $a n + k \equiv 0 \pmod{2^\ell}$. -/
theorem finLem3_final_level {a b c k Δ m : ℤ} {ℓ r : ℕ}
    (ha : Odd a) (hb : b = 2 * k) (hℓ : 2 ≤ ℓ)
    (hdisc : b ^ 2 - 4 * a * c = 4 ^ ℓ * Δ)
    (hm : m ∈ ({2, 3, 5, 6, 7} : Set ℤ)) (hΔ : Δ ≡ m [ZMOD 8])
    (hr : r ∈ nonterminalTreeNodes a b c (ℓ - 1)) :
    r ∈ terminalTreeNodes a b c ℓ ∧
      r + 2 ^ (ℓ - 1) ∈ terminalTreeNodes a b c ℓ ∧
      ∀ q : ℕ, ∀ n : ℕ, (n = 2 ^ ℓ * q + r ∨ n = 2 ^ ℓ * q + 2 ^ (ℓ - 1) + r) →
        (a * (n : ℤ) + k ≡ 0 [ZMOD 2 ^ ℓ] →
          ((m = 3 ∨ m = 5 ∨ m = 7) → quadValSeq a b c n = ((2 * (ℓ - 1) : ℕ) : ℕ∞)) ∧
          ((m = 2 ∨ m = 6) → quadValSeq a b c n = ((2 * ℓ - 1 : ℕ) : ℕ∞))) ∧
        (¬ (a * (n : ℤ) + k ≡ 0 [ZMOD 2 ^ ℓ]) →
          ((m = 2 ∨ m = 6) → quadValSeq a b c n = ((2 * (ℓ - 1) : ℕ) : ℕ∞)) ∧
          ((m = 3 ∨ m = 7) → quadValSeq a b c n = ((2 * ℓ - 1 : ℕ) : ℕ∞)) ∧
          (m = 5 → quadValSeq a b c n = ((2 * ℓ : ℕ) : ℕ∞))) := by
  have hℓ1 : 1 ≤ ℓ := by omega
  obtain ⟨r₀, _, hr₀_dvd, hnt_eq⟩ :=
    nonterminalTreeNodes_eq_singleton_case3c ha hb hℓ1 (by omega : ℓ - 1 < ℓ) hdisc hm hΔ
  have hr_eq : r = r₀ := by
    rw [hnt_eq, Set.mem_singleton_iff] at hr
    exact hr
  subst hr_eq
  obtain ⟨hr_val, hr_nt⟩ := mem_nonterminalTreeNodes_iff.mp hr
  have hℓ_succ : (ℓ - 1) + 1 = ℓ := Nat.sub_add_cancel hℓ1
  have hr_val_ℓ : r ∈ valTreeNodes a b c ℓ := by
    rw [← hℓ_succ, valTreeNodes_succ]
    exact ⟨r, hr_val, hr_nt, Or.inl rfl⟩
  have hr2_val_ℓ : r + 2 ^ (ℓ - 1) ∈ valTreeNodes a b c ℓ := by
    rw [← hℓ_succ, valTreeNodes_succ]
    exact ⟨r, hr_val, hr_nt, Or.inr rfl⟩
  have hr2_dvd : (2 : ℤ) ^ (ℓ - 1) ∣ a * ((r + 2 ^ (ℓ - 1) : ℕ) : ℤ) + k := by
    have heq : a * ((r + 2 ^ (ℓ - 1) : ℕ) : ℤ) + k =
        (a * (r : ℤ) + k) + (2 : ℤ) ^ (ℓ - 1) * a := by
      push_cast
      ring
    rw [heq]
    exact dvd_add hr₀_dvd (dvd_mul_right _ _)
  refine ⟨mem_terminalTreeNodes_iff.mpr
      ⟨hr_val_ℓ, isTerminalNode_level_ell_of_dvd_prev ha hb hℓ1 hdisc hm hΔ hr₀_dvd⟩,
    mem_terminalTreeNodes_iff.mpr
      ⟨hr2_val_ℓ, isTerminalNode_level_ell_of_dvd_prev ha hb hℓ1 hdisc hm hΔ hr2_dvd⟩,
    fun q n hn ↦ ?_⟩
  have hn_prev : (2 : ℤ) ^ (ℓ - 1) ∣ a * (n : ℤ) + k := by
    rcases hn with rfl | rfl
    · have heq : a * ((2 ^ ℓ * q + r : ℕ) : ℤ) + k =
          (2 : ℤ) ^ ℓ * (a * (q : ℤ)) + (a * (r : ℤ) + k) := by
        push_cast
        ring
      rw [heq]
      exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow 2 (Nat.sub_le ℓ 1)) _) hr₀_dvd
    · have heq : a * ((2 ^ ℓ * q + 2 ^ (ℓ - 1) + r : ℕ) : ℤ) + k =
          (2 : ℤ) ^ ℓ * (a * (q : ℤ)) + (a * ((r + 2 ^ (ℓ - 1) : ℕ) : ℤ) + k) := by
        push_cast
        ring
      rw [heq]
      exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow 2 (Nat.sub_le ℓ 1)) _) hr2_dvd
  constructor
  · intro hmod
    exact quadValSeq_level_ell_of_dvd ha hb hℓ1 hdisc hΔ (Int.modEq_zero_iff_dvd.mp hmod)
  · intro hnot
    refine quadValSeq_level_ell_of_not_dvd ha hb hℓ1 hdisc hΔ hn_prev ?_
    intro hdvd
    exact hnot (Int.modEq_zero_iff_dvd.mpr hdvd)

/-- Counterexample witnessing the second-child congruent branch discrepancy at level $\ell$:
for $f(n) = n^2 + 4n - 16$ ($\ell = 2$, $\Delta = 5$, $k = 2$), $0$ is nonterminal at level $1$,
$n = 2^2 \cdot 0 + 2^1 + 0 = 2$ satisfies $a n + k \equiv 0 \pmod{4}$, and $\nu_2(f(2)) = 2$
(rather than $2\ell = 4$). -/
theorem erratum_finLem3_counterexample_congr :
    0 ∈ nonterminalTreeNodes 1 4 (-16) 1 ∧
      1 * (2 : ℤ) + 2 ≡ 0 [ZMOD 2 ^ 2] ∧
      quadValSeq 1 4 (-16) 2 = 2 := by
  have hnt : 0 ∈ nonterminalTreeNodes 1 4 (-16) 1 := by
    obtain ⟨r, hr_lt, hr_dvd, hsing⟩ := nonterminalTreeNodes_eq_singleton_case3c
      (a := 1) (b := 4) (c := -16) (k := 2) (Δ := 5) (m := 5) (ℓ := 2) (i := 1)
      ⟨0, by norm_num⟩ (by norm_num) (by decide) (by decide) (by norm_num) (by simp)
      Int.ModEq.rfl
    have hr0 : r = 0 := by
      obtain ⟨q, hq⟩ := hr_dvd
      omega
    rw [hsing, hr0, Set.mem_singleton_iff]
  refine ⟨hnt, Int.modEq_zero_iff_dvd.mpr ⟨1, by norm_num⟩, ?_⟩
  rw [quadValSeq_eq_enatVal_eval, quadEval_apply]
  refine enatVal_eq_of_dvd_not_dvd (e := 2) ⟨-1, by norm_num⟩ ?_
  rintro ⟨q, hq⟩
  omega

/-- Counterexample witnessing the second-child noncongruent branch discrepancy at level $\ell$:
for $f(n) = n^2 - 20$ ($\ell = 2$, $\Delta = 5$, $k = 0$), $0$ is
nonterminal at level $1$, $n = 2^2 \cdot 0 + 2^1 + 0 = 2$ satisfies
$a n + k \not\equiv 0 \pmod{4}$, and $\nu_2(f(2)) = 4$ (rather than $2(\ell - 1) = 2$). -/
theorem erratum_finLem3_counterexample_not_congr :
    0 ∈ nonterminalTreeNodes 1 0 (-20) 1 ∧
      ¬ (1 * (2 : ℤ) + 0 ≡ 0 [ZMOD 2 ^ 2]) ∧
      quadValSeq 1 0 (-20) 2 = 4 := by
  have hnt : 0 ∈ nonterminalTreeNodes 1 0 (-20) 1 := by
    obtain ⟨r, hr_lt, hr_dvd, hsing⟩ := nonterminalTreeNodes_eq_singleton_case3c
      (a := 1) (b := 0) (c := -20) (k := 0) (Δ := 5) (m := 5) (ℓ := 2) (i := 1)
      ⟨0, by norm_num⟩ (by norm_num) (by decide) (by decide) (by norm_num) (by simp)
      Int.ModEq.rfl
    have hr0 : r = 0 := by
      obtain ⟨q, hq⟩ := hr_dvd
      omega
    rw [hsing, hr0, Set.mem_singleton_iff]
  refine ⟨hnt, ?_, ?_⟩
  · intro hmod
    obtain ⟨q, hq⟩ := Int.modEq_zero_iff_dvd.mp hmod
    omega
  · rw [quadValSeq_eq_enatVal_eval, quadEval_apply]
    refine enatVal_eq_of_dvd_not_dvd (e := 4) ⟨-1, by norm_num⟩ ?_
    rintro ⟨q, hq⟩
    omega

/-- Finite-tree structure: if $a$ is odd, $b$ is even,
$b^2 - 4 a c = 4^\ell \Delta$ with $\ell \ge 1$, and $\Delta \equiv m \pmod{8}$ for
$m \in \{2, 3, 5, 6, 7\}$, then the $2$-adic valuation tree of $a n^2 + b n + c$ is finite of
exactly $\ell$ levels. -/
theorem finThm_isFiniteValTree {a b c Δ m : ℤ} {ℓ : ℕ}
    (ha : Odd a) (hb : Even b) (hℓ : 1 ≤ ℓ)
    (hdisc : b ^ 2 - 4 * a * c = 4 ^ ℓ * Δ)
    (hm : m ∈ ({2, 3, 5, 6, 7} : Set ℤ)) (hΔ : Δ ≡ m [ZMOD 8]) :
    IsFiniteValTree a b c ℓ := by
  obtain ⟨k, hk⟩ := hb
  have hb' : b = 2 * k := by rw [hk, two_mul]
  rw [isFiniteValTree_iff_nonterminal_empty]
  refine ⟨hℓ, ?_, fun i _ hil ↦ ?_⟩
  · ext r'
    simp only [Set.mem_empty_iff_false, iff_false, mem_nonterminalTreeNodes_iff, not_and, not_not]
    intro hr'_val
    have hℓ_succ : (ℓ - 1) + 1 = ℓ := Nat.sub_add_cancel hℓ
    rw [← hℓ_succ, valTreeNodes_succ] at hr'_val
    obtain ⟨r₀, hr₀_val, hr₀_nt, hch⟩ := hr'_val
    obtain ⟨r_u, _, hr_u_dvd, hsing⟩ :=
      nonterminalTreeNodes_eq_singleton_case3c ha hb' hℓ (by omega : ℓ - 1 < ℓ) hdisc hm hΔ
    have hr₀_eq : r₀ = r_u := by
      have hmem : r₀ ∈ nonterminalTreeNodes a b c (ℓ - 1) :=
        mem_nonterminalTreeNodes_iff.mpr ⟨hr₀_val, hr₀_nt⟩
      rw [hsing, Set.mem_singleton_iff] at hmem
      exact hmem
    subst hr₀_eq
    have hr'_dvd : (2 : ℤ) ^ (ℓ - 1) ∣ a * (r' : ℤ) + k := by
      rcases hch with rfl | rfl
      · exact hr_u_dvd
      · have heq : a * ((r₀ + 2 ^ (ℓ - 1) : ℕ) : ℤ) + k =
            (a * (r₀ : ℤ) + k) + (2 : ℤ) ^ (ℓ - 1) * a := by
          push_cast
          ring
        rw [heq]
        exact dvd_add hr_u_dvd (dvd_mul_right _ _)
    exact isTerminalNode_level_ell_of_dvd_prev ha hb' hℓ hdisc hm hΔ hr'_dvd
  · obtain ⟨r, -, -, hsing⟩ := nonterminalTreeNodes_eq_singleton_case3c ha hb' hℓ hil hdisc hm hΔ
    exact ⟨r, by rw [hsing]; rfl⟩

/-- Boundedness and minimal period: when $a$ is odd, $b$ is even, and
$b^2 - 4 a c = 4^\ell \Delta$ ($\ell \ge 1$), `quadValSeq a b c` is bounded and has minimal
positive period $2^\ell$. -/
theorem finThm_minimalPeriod {a b c Δ m : ℤ} {ℓ : ℕ}
    (ha : Odd a) (hb : Even b) (hℓ : 1 ≤ ℓ)
    (hdisc : b ^ 2 - 4 * a * c = 4 ^ ℓ * Δ)
    (hm : m ∈ ({2, 3, 5, 6, 7} : Set ℤ)) (hΔ : Δ ≡ m [ZMOD 8]) :
    IsBoundedValSeq (quadValSeq a b c) ∧ Function.IsMinimalPeriod (quadValSeq a b c) (2 ^ ℓ) := by
  have hfin : IsFiniteValTree a b c ℓ := finThm_isFiniteValTree ha hb hℓ hdisc hm hΔ
  have ha_ne : a ≠ 0 := by
    obtain ⟨t, rfl⟩ := ha
    omega
  refine ⟨isBoundedValSeq_of_isFiniteValTree ha_ne hfin, ?_⟩
  refine Function.isMinimalPeriod_eq_of_periodic_two_pow
    (periodic_two_pow_of_isFiniteValTree hfin) (fun _ hper ↦ ?_)
  obtain ⟨k, hk⟩ := hb
  have hb' : b = 2 * k := by rw [hk, two_mul]
  obtain ⟨r, -, hr_dvd, -⟩ :=
    nonterminalTreeNodes_eq_singleton_case3c ha hb' hℓ (by omega : ℓ - 1 < ℓ) hdisc hm hΔ
  have hne := quadValSeq_ne_add_two_pow_case3c ha hb' hℓ (by omega : ℓ - 1 < ℓ) hdisc hm hΔ hr_dvd
  exact hne (hper r).symm

end HigherLevelTrees

end Papers.arxiv_2012_10332
