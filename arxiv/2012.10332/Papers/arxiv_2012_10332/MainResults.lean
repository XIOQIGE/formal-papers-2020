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
public import Papers.arxiv_2012_10332.InfiniteTrees
public import Papers.arxiv_2012_10332.FiniteTrees
public import Papers.arxiv_2012_10332.TreeStructure

/-!
# 2-Adic Valuations of Quadratic Sequences: Main Theorems and Appendix Examples

Synthesis of Theorems 1 and 2 of Boultinghouse, Long,
Kozhushkina, and Trulen (`arXiv:2012.10332`), together with formal verification of the four
concrete quadratic examples in the Appendix.

## Main declarations

- `mainThm1`: Theorem 1, complete parity and discriminant classification of
  $(\nu_2(a n^2 + b n + c))_{n \ge 0}$ when $a \neq 0$ and $a, b, c$ are not all even.
- `mainThm2`, `mainThm2_exists_inv`: Theorem 2, minimal period $2^\ell$ and
  the seven-branch closed-form $2$-adic valuation table for Case 3(c) with $\ell \ge 2$.
- Appendix concrete examples:
  `appendix_f1_unbounded`, `appendix_f2_unbounded`, `erratum_appendix_f2_counterexample`,
  `appendix_f3_finite_tree`, `appendix_f4_finite_tree`.

## Source correspondence

- `arxiv3.tex`:
  - Theorem 1 `\label{MainThm1}` (`lines 123–138`): `mainThm1`.
  - Theorem 2 `\label{MainThm2}` (`lines 142–163`): `mainThm2`, `mainThm2_exists_inv`.
  - Appendix Figure 3 `\label{fig:Ex8}` (`lines 681–700`, $f_1(n) = 4n^2 + 13n - 25$):
    `appendix_f1_unbounded`.
  - Appendix Figure 4 `\label{fig:Ex7}` (`lines 702–721`, $f_2(n) = 13n^2 + 12n - 28$):
    `appendix_f2_unbounded`, `erratum_appendix_f2_counterexample`.
  - Appendix Figure 5 `\label{fig:Ex5}` (`lines 723–742`, $f_3(n) = 15n^2 + 1142n + 25559$):
    `appendix_f3_finite_tree`.
  - Appendix Figure 6 `\label{fig:Ex6}` (`lines 745–764`, $f_4(n) = 5n^2 + 106n + 1125$):
    `appendix_f4_finite_tree`.

## Formalization Notes

- In Appendix Figure 4 (`\label{fig:Ex7}`, `arxiv3.tex`, line 719), the caption states that
  $f_2(n) = 13n^2 + 12n - 28$ satisfies Case 3(a) while writing $12^2 - 4 \cdot 13(-28) =
  4^3(1 - 8(-3))$; since the discriminant is $1600 = 4^3 \cdot 25 \neq 0$ with $25 \equiv 1
  \pmod{8}$, $f_2$ actually falls under Case 3(b) (`erratum_appendix_f2_counterexample`).
- In Appendix Figure 3 (`arxiv3.tex`, line 689), the table row label prints $\nu_2(f_{12}(n))$
  instead of $\nu_2(f_1(n))$.
-/

public section

open PaperLib

namespace Papers.arxiv_2012_10332

section MainTheorems

/-- **Theorem 1**: complete classification of the $2$-adic valuation sequence
$(\nu_2(a n^2 + b n + c))_{n \ge 0}$ for $a, b, c \in \mathbb{Z}$ with $a \neq 0$ and $a, b, c$
not all even, covering parity exhaustiveness and all seven subcases (1), (2), (3)(a)–(c), (4),
and (5). -/
theorem mainThm1 {a b c : ℤ} (ha : a ≠ 0)
    (hnot_all_even : ¬ (Even a ∧ Even b ∧ Even c)) :
    quadPoly a b c ≠ 0 ∧
      ((Even a ∧ Even b ∧ Odd c) ∨
        (Even a ∧ Odd b) ∨
        (Odd a ∧ Even b) ∨
        (Odd a ∧ Odd b ∧ Even c) ∨
        (Odd a ∧ Odd b ∧ Odd c)) ∧
      (Even a → Even b → Odd c → ∀ n : ℕ, quadValSeq a b c n = 0) ∧
      (Even a → Odd b →
        IsStrictlyUnboundedValSeq a b c ∧ IsUnboundedValSeq (quadValSeq a b c)) ∧
      (Odd a → Even b →
        ((b ^ 2 - 4 * a * c = 0 →
            IsStrictlyUnboundedValSeq a b c ∧ IsUnboundedValSeq (quadValSeq a b c)) ∧
          (∀ (ℓ : ℕ) (Δ : ℤ), 1 ≤ ℓ → b ^ 2 - 4 * a * c = 4 ^ ℓ * Δ → Δ ≡ 1 [ZMOD 8] →
            IsStrictlyUnboundedValSeq a b c ∧ IsUnboundedValSeq (quadValSeq a b c)) ∧
          (∀ (ℓ : ℕ) (Δ m : ℤ), 1 ≤ ℓ → b ^ 2 - 4 * a * c = 4 ^ ℓ * Δ →
            m ∈ ({2, 3, 5, 6, 7} : Set ℤ) → Δ ≡ m [ZMOD 8] →
            IsBoundedValSeq (quadValSeq a b c) ∧
              Function.IsMinimalPeriod (quadValSeq a b c) (2 ^ ℓ)))) ∧
      (Odd a → Odd b → Even c →
        IsStrictlyUnboundedValSeq a b c ∧ IsUnboundedValSeq (quadValSeq a b c)) ∧
      (Odd a → Odd b → Odd c → ∀ n : ℕ, quadValSeq a b c n = 0) := by
  refine ⟨quadPoly_ne_zero ha, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases Int.even_or_odd a with haE | haO <;>
      rcases Int.even_or_odd b with hbE | hbO <;>
      rcases Int.even_or_odd c with hcE | hcO
    · exact absurd ⟨haE, hbE, hcE⟩ hnot_all_even
    · exact Or.inl ⟨haE, hbE, hcO⟩
    · exact Or.inr (Or.inl ⟨haE, hbO⟩)
    · exact Or.inr (Or.inl ⟨haE, hbO⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨haO, hbE⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨haO, hbE⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨haO, hbO, hcE⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨haO, hbO, hcO⟩)))
  · exact fun haE hbE hcO ↦ quadValSeq_eq_zero_of_even_even_odd haE hbE hcO
  · exact fun haE hbO ↦ infCase1_unbounded haE hbO
  · intro haO hbE
    refine ⟨?_, ?_, ?_⟩
    · exact fun hdisc ↦ infSpecCor_unbounded haO hbE hdisc
    · exact fun ℓ Δ hℓ hdisc hΔ ↦ infSpecThm_unbounded haO hbE hℓ hdisc hΔ
    · exact fun ℓ Δ m hℓ hdisc hm hΔ ↦ finThm_minimalPeriod haO hbE hℓ hdisc hm hΔ
  · exact fun haO hbO hcE ↦ infCase2_unbounded haO hbO hcE
  · exact fun haO hbO hcO ↦ quadValSeq_eq_zero_of_odd_odd_odd haO hbO hcO

/-- **Theorem 2**: when $a$ is odd, $b$ is even,
$b^2 - 4 a c = 4^\ell \Delta$ with $\ell \ge 2$, $\Delta \equiv m \pmod{8}$ for
$m \in \{2, 3, 5, 6, 7\}$, and $a \cdot a^{-1} \equiv 1 \pmod{2^\ell}$, the sequence
$(\nu_2(f(n)))_{n \ge 0}$ is bounded with minimal period $2^\ell$ and satisfies the seven-case
closed-form valuation formula in terms of $a^{-1}$ and $b / 2$. -/
theorem mainThm2 {a b c Δ m aInv : ℤ} {ℓ : ℕ}
    (ha : Odd a) (hb : Even b) (hℓ : 2 ≤ ℓ)
    (hdisc : b ^ 2 - 4 * a * c = 4 ^ ℓ * Δ)
    (hm : m ∈ ({2, 3, 5, 6, 7} : Set ℤ)) (hΔ : Δ ≡ m [ZMOD 8])
    (haInv : a * aInv ≡ 1 [ZMOD (2 : ℤ) ^ ℓ]) :
    IsBoundedValSeq (quadValSeq a b c) ∧
      Function.IsMinimalPeriod (quadValSeq a b c) (2 ^ ℓ) ∧
      ∀ n : ℕ,
        (((n : ℤ) ≡ aInv * (1 - b / 2) [ZMOD 2]) → quadValSeq a b c n = 0) ∧
        (∀ i : ℕ, 2 ≤ i → i < ℓ →
          ((n : ℤ) ≡ aInv * ((2 : ℤ) ^ (i - 1) - b / 2) [ZMOD (2 : ℤ) ^ i]) →
          quadValSeq a b c n = ((2 * (i - 1) : ℕ) : ℕ∞)) ∧
        (((n : ℤ) ≡ aInv * ((2 : ℤ) ^ (ℓ - 1) - b / 2) [ZMOD (2 : ℤ) ^ ℓ]) →
          (m = 6 ∨ m = 2) → quadValSeq a b c n = ((2 * (ℓ - 1) : ℕ) : ℕ∞)) ∧
        (((n : ℤ) ≡ aInv * ((2 : ℤ) ^ (ℓ - 1) - b / 2) [ZMOD (2 : ℤ) ^ ℓ]) →
          (m = 7 ∨ m = 3) → quadValSeq a b c n = ((2 * ℓ - 1 : ℕ) : ℕ∞)) ∧
        (((n : ℤ) ≡ aInv * ((2 : ℤ) ^ (ℓ - 1) - b / 2) [ZMOD (2 : ℤ) ^ ℓ]) →
          m = 5 → quadValSeq a b c n = ((2 * ℓ : ℕ) : ℕ∞)) ∧
        (((n : ℤ) ≡ aInv * ((2 : ℤ) ^ ℓ - b / 2) [ZMOD (2 : ℤ) ^ ℓ]) →
          (m = 6 ∨ m = 2) → quadValSeq a b c n = ((2 * ℓ - 1 : ℕ) : ℕ∞)) ∧
        (((n : ℤ) ≡ aInv * ((2 : ℤ) ^ ℓ - b / 2) [ZMOD (2 : ℤ) ^ ℓ]) →
          (m = 7 ∨ m = 5 ∨ m = 3) → quadValSeq a b c n = ((2 * (ℓ - 1) : ℕ) : ℕ∞)) := by
  have hb_half : b = 2 * (b / 2) := (Int.mul_ediv_cancel' (even_iff_two_dvd.mp hb)).symm
  obtain ⟨hbnd, hper⟩ := finThm_minimalPeriod ha hb (by omega) hdisc hm hΔ
  refine ⟨hbnd, hper, fun n ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := finCor ha hb_half hℓ hdisc hΔ haInv n
  refine ⟨h1, h2, ?_, ?_, ?_, ?_, ?_⟩
  · intro hn hm62
    exact (h3 hn).1 hm62.symm
  · intro hn hm73
    exact (h3 hn).2.1 hm73.symm
  · intro hn hm5
    exact (h3 hn).2.2 hm5
  · intro hn hm62
    exact (h4 hn).1 hm62.symm
  · intro hn hm753
    exact (h4 hn).2 (by rcases hm753 with rfl | rfl | rfl <;> simp)

/-- Existential-inverse formulation of `mainThm2`: when $a$ is odd, $b$ is even,
$b^2 - 4 a c = 4^\ell \Delta$ with $\ell \ge 2$, and $\Delta \equiv m \pmod{8}$ for
$m \in \{2, 3, 5, 6, 7\}$, there exists a modular inverse $a^{-1}$ of $a$ modulo $2^\ell$
satisfying the closed-form valuation table of Theorem 2. -/
theorem mainThm2_exists_inv {a b c Δ m : ℤ} {ℓ : ℕ}
    (ha : Odd a) (hb : Even b) (hℓ : 2 ≤ ℓ)
    (hdisc : b ^ 2 - 4 * a * c = 4 ^ ℓ * Δ)
    (hm : m ∈ ({2, 3, 5, 6, 7} : Set ℤ)) (hΔ : Δ ≡ m [ZMOD 8]) :
    ∃ aInv : ℤ, a * aInv ≡ 1 [ZMOD (2 : ℤ) ^ ℓ] ∧
      IsBoundedValSeq (quadValSeq a b c) ∧
      Function.IsMinimalPeriod (quadValSeq a b c) (2 ^ ℓ) ∧
      ∀ n : ℕ,
        (((n : ℤ) ≡ aInv * (1 - b / 2) [ZMOD 2]) → quadValSeq a b c n = 0) ∧
        (∀ i : ℕ, 2 ≤ i → i < ℓ →
          ((n : ℤ) ≡ aInv * ((2 : ℤ) ^ (i - 1) - b / 2) [ZMOD (2 : ℤ) ^ i]) →
          quadValSeq a b c n = ((2 * (i - 1) : ℕ) : ℕ∞)) ∧
        (((n : ℤ) ≡ aInv * ((2 : ℤ) ^ (ℓ - 1) - b / 2) [ZMOD (2 : ℤ) ^ ℓ]) →
          (m = 6 ∨ m = 2) → quadValSeq a b c n = ((2 * (ℓ - 1) : ℕ) : ℕ∞)) ∧
        (((n : ℤ) ≡ aInv * ((2 : ℤ) ^ (ℓ - 1) - b / 2) [ZMOD (2 : ℤ) ^ ℓ]) →
          (m = 7 ∨ m = 3) → quadValSeq a b c n = ((2 * ℓ - 1 : ℕ) : ℕ∞)) ∧
        (((n : ℤ) ≡ aInv * ((2 : ℤ) ^ (ℓ - 1) - b / 2) [ZMOD (2 : ℤ) ^ ℓ]) →
          m = 5 → quadValSeq a b c n = ((2 * ℓ : ℕ) : ℕ∞)) ∧
        (((n : ℤ) ≡ aInv * ((2 : ℤ) ^ ℓ - b / 2) [ZMOD (2 : ℤ) ^ ℓ]) →
          (m = 6 ∨ m = 2) → quadValSeq a b c n = ((2 * ℓ - 1 : ℕ) : ℕ∞)) ∧
        (((n : ℤ) ≡ aInv * ((2 : ℤ) ^ ℓ - b / 2) [ZMOD (2 : ℤ) ^ ℓ]) →
          (m = 7 ∨ m = 5 ∨ m = 3) → quadValSeq a b c n = ((2 * (ℓ - 1) : ℕ) : ℕ∞)) := by
  obtain ⟨aInv, haInv⟩ := exists_odd_mul_inv_mod_two_pow ha ℓ
  exact ⟨aInv, haInv, mainThm2 ha hb hℓ hdisc hm hΔ haInv⟩

end MainTheorems

section AppendixExamples

private lemma enatVal_eq_of_dvd_not_dvd {z : ℤ} {e : ℕ}
    (hdvd : (2 : ℤ) ^ e ∣ z) (hndvd : ¬ ((2 : ℤ) ^ (e + 1) ∣ z)) :
    PadicInt.enatVal (z : ℤ_[2]) = (e : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · by_contra hlt
    rw [not_le] at hlt
    have hge : ((e + 1 : ℕ) : ℕ∞) ≤ PadicInt.enatVal (z : ℤ_[2]) := Order.add_one_le_of_lt hlt
    exact hndvd ((PadicInt.pow_p_dvd_int_iff (p := 2) (e + 1) z).mp
      ((PadicInt.le_enatVal_iff_pow_dvd (z : ℤ_[2]) (e + 1)).mp hge))
  · exact (PadicInt.le_enatVal_iff_pow_dvd (z : ℤ_[2]) e).mpr
      ((PadicInt.pow_p_dvd_int_iff (p := 2) e z).mpr hdvd)

/-- Appendix Figure 3: for $f_1(n) = 4 n^2 + 13 n - 25$, $a = 4$ is even and
$b = 13$ is odd (Theorem 1 Case 2), so $(\nu_2(f_1(n)))_{n \ge 0}$ is strictly unbounded with a
unique infinite branch, and $\nu_2(f_1(0)) = 0$, $\nu_2(f_1(1)) = 3$, $\nu_2(f_1(9)) = 5$. -/
theorem appendix_f1_unbounded :
    IsStrictlyUnboundedValSeq 4 13 (-25) ∧
      (∃! br : ℕ → ℕ, IsInfiniteBranch 4 13 (-25) br) ∧
      quadValSeq 4 13 (-25) 0 = 0 ∧
      quadValSeq 4 13 (-25) 1 = 3 ∧
      quadValSeq 4 13 (-25) 9 = 5 := by
  have ha : Even (4 : ℤ) := ⟨2, by norm_num⟩
  have hb : Odd (13 : ℤ) := ⟨6, by norm_num⟩
  refine ⟨(infCase1_unbounded ha hb).1, (infCase1_existsUnique_infiniteBranch (c := -25) ha hb).1,
    ?_, ?_, ?_⟩
  · rw [quadValSeq_eq_enatVal_eval, quadEval_apply]
    refine enatVal_eq_of_dvd_not_dvd (e := 0) (by simp) ?_
    rintro ⟨q, hq⟩
    omega
  · rw [quadValSeq_eq_enatVal_eval, quadEval_apply]
    refine enatVal_eq_of_dvd_not_dvd (e := 3) ⟨-1, by norm_num⟩ ?_
    rintro ⟨q, hq⟩
    omega
  · rw [quadValSeq_eq_enatVal_eval, quadEval_apply]
    refine enatVal_eq_of_dvd_not_dvd (e := 5) ⟨13, by norm_num⟩ ?_
    rintro ⟨q, hq⟩
    omega

/-- Appendix Figure 4: for $f_2(n) = 13 n^2 + 12 n - 28$, $a = 13$ is odd,
$b = 12$ is even, and $12^2 - 4 \cdot 13 \cdot (-28) = 4^3 \cdot 25$ with $25 \equiv 1 \pmod{8}$
(Theorem 1 Case 3(b)), so $(\nu_2(f_2(n)))_{n \ge 0}$ is strictly unbounded with two infinite
branches, and $\nu_2(f_2(0)) = 2$, $\nu_2(f_2(2)) = 4$, $\nu_2(f_2(6)) = 9$. -/
theorem appendix_f2_unbounded :
    IsStrictlyUnboundedValSeq 13 12 (-28) ∧
      (∃ br₁ br₂ : ℕ → ℕ, br₁ ≠ br₂ ∧
        {br : ℕ → ℕ | IsInfiniteBranch 13 12 (-28) br} = {br₁, br₂}) ∧
      quadValSeq 13 12 (-28) 0 = 2 ∧
      quadValSeq 13 12 (-28) 2 = 4 ∧
      quadValSeq 13 12 (-28) 6 = 9 := by
  have ha : Odd (13 : ℤ) := ⟨6, by norm_num⟩
  have hb : Even (12 : ℤ) := ⟨6, by norm_num⟩
  have hdisc : (12 : ℤ) ^ 2 - 4 * 13 * (-28) = 4 ^ 3 * 25 := by norm_num
  have hΔ : (25 : ℤ) ≡ 1 [ZMOD 8] := Int.modEq_iff_dvd.mpr ⟨-3, by norm_num⟩
  refine ⟨(infSpecThm_unbounded ha hb (by decide) hdisc hΔ).1,
    infSpecThm_two_infiniteBranches ha hb (by decide) hdisc hΔ, ?_, ?_, ?_⟩
  · rw [quadValSeq_eq_enatVal_eval, quadEval_apply]
    refine enatVal_eq_of_dvd_not_dvd (e := 2) ⟨-7, by norm_num⟩ ?_
    rintro ⟨q, hq⟩
    omega
  · rw [quadValSeq_eq_enatVal_eval, quadEval_apply]
    refine enatVal_eq_of_dvd_not_dvd (e := 4) ⟨3, by norm_num⟩ ?_
    rintro ⟨q, hq⟩
    omega
  · rw [quadValSeq_eq_enatVal_eval, quadEval_apply]
    refine enatVal_eq_of_dvd_not_dvd (e := 9) ⟨1, by norm_num⟩ ?_
    rintro ⟨q, hq⟩
    omega

/-- Counterexample witnessing the caption label slip in Appendix Figure 4 (`\label{fig:Ex7}`,
`arxiv3.tex`, line 719): $f_2(n) = 13 n^2 + 12 n - 28$ has nonzero discriminant
$12^2 - 4 \cdot 13 \cdot (-28) = 1600 \neq 0$, so it does not satisfy Case 3(a)
($b^2 - 4ac = 0$) and has two infinite branches rather than one. -/
theorem erratum_appendix_f2_counterexample :
    (12 : ℤ) ^ 2 - 4 * 13 * (-28) ≠ 0 ∧
      ∃ br₁ br₂ : ℕ → ℕ, br₁ ≠ br₂ ∧
        {br : ℕ → ℕ | IsInfiniteBranch 13 12 (-28) br} = {br₁, br₂} :=
  ⟨by norm_num, appendix_f2_unbounded.2.1⟩

/-- Appendix Figure 5: for $f_3(n) = 15 n^2 + 1142 n + 25559$, $a = 15$ is odd,
$b = 1142$ is even, and $1142^2 - 4 \cdot 15 \cdot 25559 = 4^7 \cdot (-14)$ with
$-14 \equiv 2 \pmod{8}$ (Theorem 1 Case 3(c) and Theorem 2 with $\ell = 7, m = 2$), so its tree
is finite of $7$ levels, $(\nu_2(f_3(n)))_{n \ge 0}$ is bounded with minimal period $2^7 = 128$,
and $\nu_2(f_3(0)) = 0$, $\nu_2(f_3(1)) = 2$, $\nu_2(f_3(3)) = 6$, $\nu_2(f_3(11)) = 10$. -/
theorem appendix_f3_finite_tree :
    IsFiniteValTree 15 1142 25559 7 ∧
      IsBoundedValSeq (quadValSeq 15 1142 25559) ∧
      Function.IsMinimalPeriod (quadValSeq 15 1142 25559) (2 ^ 7) ∧
      quadValSeq 15 1142 25559 0 = 0 ∧
      quadValSeq 15 1142 25559 1 = 2 ∧
      quadValSeq 15 1142 25559 3 = 6 ∧
      quadValSeq 15 1142 25559 11 = 10 := by
  have ha : Odd (15 : ℤ) := ⟨7, by norm_num⟩
  have hb : Even (1142 : ℤ) := ⟨571, by norm_num⟩
  have hdisc : (1142 : ℤ) ^ 2 - 4 * 15 * 25559 = 4 ^ 7 * (-14) := by norm_num
  have hΔ : (-14 : ℤ) ≡ 2 [ZMOD 8] := Int.modEq_iff_dvd.mpr ⟨2, by norm_num⟩
  obtain ⟨hbnd, hper⟩ := finThm_minimalPeriod ha hb (by decide) hdisc (by simp) hΔ
  refine ⟨finThm_isFiniteValTree ha hb (by decide) hdisc (by simp) hΔ,
    hbnd, hper, ?_, ?_, ?_, ?_⟩
  · rw [quadValSeq_eq_enatVal_eval, quadEval_apply]
    refine enatVal_eq_of_dvd_not_dvd (e := 0) (by simp) ?_
    rintro ⟨q, hq⟩
    omega
  · rw [quadValSeq_eq_enatVal_eval, quadEval_apply]
    refine enatVal_eq_of_dvd_not_dvd (e := 2) ⟨6679, by norm_num⟩ ?_
    rintro ⟨q, hq⟩
    omega
  · rw [quadValSeq_eq_enatVal_eval, quadEval_apply]
    refine enatVal_eq_of_dvd_not_dvd (e := 6) ⟨455, by norm_num⟩ ?_
    rintro ⟨q, hq⟩
    omega
  · rw [quadValSeq_eq_enatVal_eval, quadEval_apply]
    refine enatVal_eq_of_dvd_not_dvd (e := 10) ⟨39, by norm_num⟩ ?_
    rintro ⟨q, hq⟩
    omega

/-- Appendix Figure 6: for $f_4(n) = 5 n^2 + 106 n + 1125$, $a = 5$ is odd,
$b = 106$ is even, and $106^2 - 4 \cdot 5 \cdot 1125 = 4^5 \cdot (-11)$ with
$-11 \equiv 5 \pmod{8}$ (Theorem 1 Case 3(c) and Theorem 2 with $\ell = 5, m = 5$), so its tree
is finite of $5$ levels, $(\nu_2(f_4(n)))_{n \ge 0}$ is bounded with minimal period $2^5 = 32$,
and $\nu_2(f_4(0)) = 0$, $\nu_2(f_4(1)) = 2$, $\nu_2(f_4(3)) = 4$, $\nu_2(f_4(7)) = 6$,
$\nu_2(f_4(15)) = 8$. -/
theorem appendix_f4_finite_tree :
    IsFiniteValTree 5 106 1125 5 ∧
      IsBoundedValSeq (quadValSeq 5 106 1125) ∧
      Function.IsMinimalPeriod (quadValSeq 5 106 1125) (2 ^ 5) ∧
      quadValSeq 5 106 1125 0 = 0 ∧
      quadValSeq 5 106 1125 1 = 2 ∧
      quadValSeq 5 106 1125 3 = 4 ∧
      quadValSeq 5 106 1125 7 = 6 ∧
      quadValSeq 5 106 1125 15 = 8 := by
  have ha : Odd (5 : ℤ) := ⟨2, by norm_num⟩
  have hb : Even (106 : ℤ) := ⟨53, by norm_num⟩
  have hdisc : (106 : ℤ) ^ 2 - 4 * 5 * 1125 = 4 ^ 5 * (-11) := by norm_num
  have hΔ : (-11 : ℤ) ≡ 5 [ZMOD 8] := Int.modEq_iff_dvd.mpr ⟨2, by norm_num⟩
  obtain ⟨hbnd, hper⟩ := finThm_minimalPeriod ha hb (by decide) hdisc (by simp) hΔ
  refine ⟨finThm_isFiniteValTree ha hb (by decide) hdisc (by simp) hΔ,
    hbnd, hper, ?_, ?_, ?_, ?_, ?_⟩
  · rw [quadValSeq_eq_enatVal_eval, quadEval_apply]
    refine enatVal_eq_of_dvd_not_dvd (e := 0) (by simp) ?_
    rintro ⟨q, hq⟩
    omega
  · rw [quadValSeq_eq_enatVal_eval, quadEval_apply]
    refine enatVal_eq_of_dvd_not_dvd (e := 2) ⟨309, by norm_num⟩ ?_
    rintro ⟨q, hq⟩
    omega
  · rw [quadValSeq_eq_enatVal_eval, quadEval_apply]
    refine enatVal_eq_of_dvd_not_dvd (e := 4) ⟨93, by norm_num⟩ ?_
    rintro ⟨q, hq⟩
    omega
  · rw [quadValSeq_eq_enatVal_eval, quadEval_apply]
    refine enatVal_eq_of_dvd_not_dvd (e := 6) ⟨33, by norm_num⟩ ?_
    rintro ⟨q, hq⟩
    omega
  · rw [quadValSeq_eq_enatVal_eval, quadEval_apply]
    refine enatVal_eq_of_dvd_not_dvd (e := 8) ⟨15, by norm_num⟩ ?_
    rintro ⟨q, hq⟩
    omega

end AppendixExamples

end Papers.arxiv_2012_10332
