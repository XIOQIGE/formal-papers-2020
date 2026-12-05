module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Altug Alkan, Nathan Fox, Orhan Ozgur Aybar,
   Zehra Akdeniz, "On Some Solutions to Hofstadter's $V$-Recurrence", arXiv:2002.03396,
   https://arxiv.org/abs/2002.03396v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2002_03396.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Companion $H$-Recurrence Solution Families

This module formalizes under standard Lean axioms the companion $H$-recurrence
($H(n) = H(n - H(n - 2)) + H(n - H(n - 3))$) solution families studied by Altug Alkan, Nathan Fox,
Orhan Ozgur Aybar, and Zehra Akdeniz in Section 3.3 of "On Some Solutions to Hofstadter's
$V$-Recurrence" (`arXiv:2002.03396v1`).

## Main declarations

- `Papers.arxiv_2002_03396.tabIch1`, `Papers.arxiv_2002_03396.tabIch2`,
  `Papers.arxiv_2002_03396.tabIch3`, `Papers.arxiv_2002_03396.tabIch4`,
  `Papers.arxiv_2002_03396.tabIch1_closedForm`, `Papers.arxiv_2002_03396.tabIch2_closedForm`,
  `Papers.arxiv_2002_03396.tabIch3_closedForm`, `Papers.arxiv_2002_03396.tabIch4_closedForm`:
  the four representative initial condition lists for period-5 constant/linear interleaved
  solutions to the $H$-recurrence, together with their closed forms and infinite liveness proofs.
- `Papers.arxiv_2002_03396.hFamilyFIc`, `Papers.arxiv_2002_03396.hFamilyGIc`,
  `Papers.arxiv_2002_03396.thm_infh_golomb_drift`, `Papers.arxiv_2002_03396.thm_infh`,
  `Papers.arxiv_2002_03396.thm_infh_single`: rational initial-condition extractors for the
  auxiliary Golomb-like system and the general theorem characterizing period-5 Golomb-interleaved
  solutions to the $H$-recurrence, along with its $r_3 = 1$ specialization.
- `Papers.arxiv_2002_03396.hProp6Prefix`,
  `Papers.arxiv_2002_03396.counterexample_thm_infh_numerator_offsets`,
  `Papers.arxiv_2002_03396.hCounterIc`,
  `Papers.arxiv_2002_03396.hCounterIc_conditions_and_refutation`: concrete witnesses illustrating
  the statement adjustments needed in Section 3.3.

## Source correspondence

- `AANFOOAZA_Vpaper.tex`, Section 3.3, Table 5 (,
  lines 928-938): representative initial conditions for the `C,C,C,L,L`, `C,C,L,C,L`, and two
  `C,C,L,L,L` period-5 solution families of $H$.
- `AANFOOAZA_Vpaper.tex`, Section 3.3, Theorem 2
  (, lines 940-1077): infinite family of period-5 Golomb-interleaved solutions
  to $H$.

## Formalization Notes

In `AANFOOAZA_Vpaper.tex` (`arXiv:2002.03396v1`), Theorem 2 (, lines 940-993)
contains several minor typographical and indexing discrepancies relative to its proof (lines
995-1077) and its applications in Section 3.4:
1. In Restriction 3 (, line 977), $V_G(K + 3 - b_1)$ is written in place of
   $H_G(K + 3 - b_1)$.
2. In Restriction 7 (, lines 985 and 989), the numerators of the extracted initial
   conditions subtract $b_0$ and $b_1$ rather than $b_2$ and $b_4$ (and the third displayed $f$
   term has a misplaced parenthesis $K - 5(n_0 - 2 + 2)$). As verified in
   `counterexample_thm_infh_numerator_offsets`, subtracting $b_0$ and $b_1$ on the Section 3.4
   example $(K, b_0, b_1, b_2, b_4, a_f, a_g, m) = (12, 11, 14, 2, -2, 4, 1, 1)$ yields
   non-integer rational entries and terminates the auxiliary Golomb-like recurrence at index $3$.
3. Because 1-based indexing places the $n_0 = \lfloor (K + 1) / 5 \rfloor$ extracted terms at
   indices $1, \ldots, n_0$, the formula for $H_G(K + 5k + 2)$ and $H_G(K + 5k + 4)$ (`k ≥ 0`)
   evaluates $f$ and $g$ at $k + n_0 + 1$ rather than $k$.
4. In Restriction 6 (, line 981), only the single term $H_G(K - 2) = 5m$ is
   constrained, whereas the Case $0$ and Case $1$ parent indices $K + 5(k - f(k - 1)) - b_2$ and
   $K + 5(k - g(k - 1)) + 1 - b_4$ can reach earlier indices $K + 3 - 5i$ ($1 \le i \le r_3$) when
   $n_0 \ge 2$, and the upper/lower bounds in Restriction 7 subtract $c_g = (b_2 - 2)/5$ and
   $c_f = (b_4 + 2)/5$ (with the $n_0$ index shift) rather than adding them. As verified in
   `hCounterIc_conditions_and_refutation`, `hCounterIc` satisfies all parameter conditions and
   Restrictions 1-6 (including $H_G(K - 2) = 5m$) on $(12, 11, 14, 2, -2, 4, 1, 1)$ with
   extracted Golomb initial conditions $[0, 1]$ and $[1, 1]$, yet $H_G(12) = 16 \ne 11$ and
   $H_G(14)$ is undefined. Both `thm_infh` and `thm_infh_single` formalize the sharp repaired
   statements (and omit the parameter assumptions $b_0 \equiv 1 \pmod 5$,
   $b_1 \equiv 4 \pmod 5$, and $a_f + a_g > 0$, which are not needed once `ic` satisfies the
   initial-condition hypotheses; positive Golomb drift from $a_f + a_g > 0$ is recorded separately
   in `thm_infh_golomb_drift`).
-/

public section

namespace Papers.arxiv_2002_03396

/-! ### Private evaluation and liveness helpers for `generateH` -/

private lemma evalH_init {ic : List ℤ} {n : ℕ} {val : ℤ}
    (hn1 : 1 ≤ n) (hn : n ≤ ic.length) (hget : ic[n - 1]? = some val) :
    generateH ic n = some val := by
  rw [generateH_of_le_length ic hn1 hn]
  exact hget

private lemma evalH_step {ic : List ℤ} {n m₁ m₂ p₁ p₂ : ℕ} {v₁ v₂ u₁ u₂ val : ℤ}
    (hlen : ic.length < n) (hn : 3 < n)
    (hm₁ : n - 2 = m₁) (hm₂ : n - 3 = m₂)
    (hv₁ : generateH ic m₁ = some v₁) (hv₂ : generateH ic m₂ = some v₂)
    (hp₁a : 1 ≤ (n : ℤ) - v₁) (hp₁b : (n : ℤ) - v₁ < (n : ℤ))
    (hp₂a : 1 ≤ (n : ℤ) - v₂) (hp₂b : (n : ℤ) - v₂ < (n : ℤ))
    (hp₁ : ((n : ℤ) - v₁).toNat = p₁) (hp₂ : ((n : ℤ) - v₂).toNat = p₂)
    (hu₁ : generateH ic p₁ = some u₁) (hu₂ : generateH ic p₂ = some u₂)
    (hsum : u₁ + u₂ = val) :
    generateH ic n = some val := by
  subst hm₁ hm₂ hp₁ hp₂ hsum
  exact generateH_eq_some_of_step hlen hn hv₁ hv₂ hp₁a hp₁b hp₂a hp₂b hu₁ hu₂

private lemma isInfiniteSeq_of_period5 {ic : List ℤ} (N : ℕ) (hlen : N ≤ ic.length + 1)
    (htail : ∀ k : ℕ,
      (∃ v : ℤ, generateH ic (N + 5 * k) = some v) ∧
      (∃ v : ℤ, generateH ic (N + 5 * k + 1) = some v) ∧
      (∃ v : ℤ, generateH ic (N + 5 * k + 2) = some v) ∧
      (∃ v : ℤ, generateH ic (N + 5 * k + 3) = some v) ∧
      (∃ v : ℤ, generateH ic (N + 5 * k + 4) = some v)) :
    IsInfiniteSeq (generateH ic) := by
  rw [isInfiniteSeq_iff]
  intro n hn1
  by_cases hlt : n < N
  · exact ⟨ic[n - 1]'(by omega), generateH_eq_some_getElem ic hn1 (by omega)⟩
  · obtain ⟨k, hrem⟩ :
        ∃ k : ℕ, n = N + 5 * k ∨ n = N + 5 * k + 1 ∨ n = N + 5 * k + 2 ∨
          n = N + 5 * k + 3 ∨ n = N + 5 * k + 4 := ⟨(n - N) / 5, by omega⟩
    rcases htail k with ⟨h0, h1, h2, h3, h4⟩
    rcases hrem with rfl | rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4

/-! ### Period-5 constant/linear interleaved solutions to the $H$-recurrence -/

/-- Representative initial condition list for the `C,C,C,L,L` period-5 family of solutions to the
$H$-recurrence. -/
def tabIch1 : List ℤ := [5, 3, 0, -1, -1, 5, 0, 1, 4, 2, 5, 3, 10]

/-- Unfolding identity for `tabIch1`. -/
theorem tabIch1_def : tabIch1 = [5, 3, 0, -1, -1, 5, 0, 1, 4, 2, 5, 3, 10] := by rfl

/-- `tabIch1` has length `13`. -/
@[simp, grind =]
theorem length_tabIch1 : tabIch1.length = 13 := by decide

/-- Closed-form period-5 interleaving (`C,C,C,L,L`) generated from `tabIch1` for all `k ≥ 2`. -/
theorem tabIch1_closedForm {k : ℕ} (hk : 2 ≤ k) :
    generateH tabIch1 (5 * k) = some 2 ∧
    generateH tabIch1 (5 * k + 1) = some 5 ∧
    generateH tabIch1 (5 * k + 2) = some 3 ∧
    generateH tabIch1 (5 * k + 3) = some (5 * (k : ℤ)) ∧
    generateH tabIch1 (5 * k + 4) = some (5 * (k : ℤ) - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero =>
    have h11 : generateH tabIch1 11 = some 5 := evalH_init (by decide) (by decide) rfl
    have h12 : generateH tabIch1 12 = some 3 := evalH_init (by decide) (by decide) rfl
    have h9 : generateH tabIch1 9 = some 4 := evalH_init (by decide) (by decide) rfl
    refine ⟨evalH_init (by decide) (by decide) rfl, h11, h12,
      evalH_init (by decide) (by decide) rfl, ?_⟩
    exact evalH_step (by decide) (by omega) rfl rfl h12 h11
      (by omega) (by omega) (by omega) (by omega) rfl rfl h11 h9 (by omega)
  | succ d ih =>
    rcases ih (by omega) with ⟨ih0, ih1, ih2, ih3, ih4⟩
    have h5 : generateH tabIch1 5 = some (-1) := evalH_init (by decide) (by decide) rfl
    have h6 : generateH tabIch1 6 = some 5 := evalH_init (by decide) (by decide) rfl
    have h7 : generateH tabIch1 7 = some 0 := evalH_init (by decide) (by decide) rfl
    have h8 : generateH tabIch1 8 = some 1 := evalH_init (by decide) (by decide) rfl
    have hc0 : generateH tabIch1 (5 * (2 + (d + 1))) = some 2 :=
      evalH_step (by simp; omega) (by omega) (by omega) (by omega) ih3 ih2
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h5 ih2 (by omega)
    have hc1 : generateH tabIch1 (5 * (2 + (d + 1)) + 1) = some 5 :=
      evalH_step (by simp; omega) (by omega) (by omega) (by omega) ih4 ih3
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h7 h6 (by omega)
    have hc2 : generateH tabIch1 (5 * (2 + (d + 1)) + 2) = some 3 :=
      evalH_step (by simp; omega) (by omega) (by omega) (by omega) hc0 ih4
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hc0 h8 (by omega)
    have hc3 : generateH tabIch1 (5 * (2 + (d + 1)) + 3) = some (5 * ((2 + (d + 1) : ℕ) : ℤ)) :=
      evalH_step (by simp; omega) (by omega) (by omega) (by omega) hc1 hc0
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ih3 hc1 (by omega)
    have hc4 :
        generateH tabIch1 (5 * (2 + (d + 1)) + 4) = some (5 * ((2 + (d + 1) : ℕ) : ℤ) - 1) :=
      evalH_step (by simp; omega) (by omega) (by omega) (by omega) hc2 hc1
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hc1 ih4 (by omega)
    exact ⟨hc0, hc1, hc2, hc3, hc4⟩

/-- `tabIch1` generates an infinite solution to the $H$-recurrence. -/
theorem tabIch1_isInfiniteSeq : IsInfiniteSeq (generateH tabIch1) := by
  refine isInfiniteSeq_of_period5 10 (by decide) (fun k => ?_)
  have hk := tabIch1_closedForm (k := k + 2) (by omega)
  have e0 : 10 + 5 * k = 5 * (k + 2) := by omega
  rw [e0]
  exact ⟨⟨_, hk.1⟩, ⟨_, hk.2.1⟩, ⟨_, hk.2.2.1⟩, ⟨_, hk.2.2.2.1⟩, ⟨_, hk.2.2.2.2⟩⟩

/-- Representative initial condition list for the `C,C,L,C,L` period-5 family of solutions to the
$H$-recurrence. -/
def tabIch2 : List ℤ := [2, 0, 5, 0, 0, 0, 5, 5, 5, 3, 2]

/-- Unfolding identity for `tabIch2`. -/
theorem tabIch2_def : tabIch2 = [2, 0, 5, 0, 0, 0, 5, 5, 5, 3, 2] := by rfl

/-- `tabIch2` has length `11`. -/
@[simp, grind =]
theorem length_tabIch2 : tabIch2.length = 11 := by decide

/-- Closed-form period-5 interleaving (`C,C,L,C,L`) generated from `tabIch2` for all `k ≥ 2`. -/
theorem tabIch2_closedForm {k : ℕ} (hk : 2 ≤ k) :
    generateH tabIch2 (5 * k) = some 3 ∧
    generateH tabIch2 (5 * k + 1) = some 2 ∧
    generateH tabIch2 (5 * k + 2) = some (5 * (k : ℤ)) ∧
    generateH tabIch2 (5 * k + 3) = some 5 ∧
    generateH tabIch2 (5 * k + 4) = some (5 * (k : ℤ)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero =>
    have h4 : generateH tabIch2 4 = some 0 := evalH_init (by decide) (by decide) rfl
    have h7 : generateH tabIch2 7 = some 5 := evalH_init (by decide) (by decide) rfl
    have h9 : generateH tabIch2 9 = some 5 := evalH_init (by decide) (by decide) rfl
    have h10 : generateH tabIch2 10 = some 3 := evalH_init (by decide) (by decide) rfl
    have h11 : generateH tabIch2 11 = some 2 := evalH_init (by decide) (by decide) rfl
    have h12 : generateH tabIch2 12 = some 10 :=
      evalH_step (by decide) (by omega) rfl rfl h10 h9
        (by omega) (by omega) (by omega) (by omega) rfl rfl h9 h7 (by omega)
    have h13 : generateH tabIch2 13 = some 5 :=
      evalH_step (by decide) (by omega) rfl rfl h11 h10
        (by omega) (by omega) (by omega) (by omega) rfl rfl h11 h10 (by omega)
    have h14 : generateH tabIch2 14 = some 10 :=
      evalH_step (by decide) (by omega) rfl rfl h12 h11
        (by omega) (by omega) (by omega) (by omega) rfl rfl h4 h12 (by omega)
    exact ⟨h10, h11, h12, h13, h14⟩
  | succ d ih =>
    rcases ih (by omega) with ⟨ih0, ih1, ih2, ih3, ih4⟩
    have h4 : generateH tabIch2 4 = some 0 := evalH_init (by decide) (by decide) rfl
    have h5 : generateH tabIch2 5 = some 0 := evalH_init (by decide) (by decide) rfl
    have h6 : generateH tabIch2 6 = some 0 := evalH_init (by decide) (by decide) rfl
    have h7 : generateH tabIch2 7 = some 5 := evalH_init (by decide) (by decide) rfl
    have hc0 : generateH tabIch2 (5 * (2 + (d + 1))) = some 3 :=
      evalH_step (by simp; omega) (by omega) (by omega) (by omega) ih3 ih2
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ih0 h5 (by omega)
    have hc1 : generateH tabIch2 (5 * (2 + (d + 1)) + 1) = some 2 :=
      evalH_step (by simp; omega) (by omega) (by omega) (by omega) ih4 ih3
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h6 ih1 (by omega)
    have hc2 : generateH tabIch2 (5 * (2 + (d + 1)) + 2) = some (5 * ((2 + (d + 1) : ℕ) : ℤ)) :=
      evalH_step (by simp; omega) (by omega) (by omega) (by omega) hc0 ih4
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ih4 h7 (by omega)
    have hc3 : generateH tabIch2 (5 * (2 + (d + 1)) + 3) = some 5 :=
      evalH_step (by simp; omega) (by omega) (by omega) (by omega) hc1 hc0
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hc1 hc0 (by omega)
    have hc4 : generateH tabIch2 (5 * (2 + (d + 1)) + 4) = some (5 * ((2 + (d + 1) : ℕ) : ℤ)) :=
      evalH_step (by simp; omega) (by omega) (by omega) (by omega) hc2 hc1
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h4 hc2 (by omega)
    exact ⟨hc0, hc1, hc2, hc3, hc4⟩

/-- `tabIch2` generates an infinite solution to the $H$-recurrence. -/
theorem tabIch2_isInfiniteSeq : IsInfiniteSeq (generateH tabIch2) := by
  refine isInfiniteSeq_of_period5 10 (by decide) (fun k => ?_)
  have hk := tabIch2_closedForm (k := k + 2) (by omega)
  have e0 : 10 + 5 * k = 5 * (k + 2) := by omega
  rw [e0]
  exact ⟨⟨_, hk.1⟩, ⟨_, hk.2.1⟩, ⟨_, hk.2.2.1⟩, ⟨_, hk.2.2.2.1⟩, ⟨_, hk.2.2.2.2⟩⟩

/-- First representative initial condition list for a `C,C,L,L,L` period-5 family of solutions to
the $H$-recurrence (with two congruent linear branches modulo `5`). -/
def tabIch3 : List ℤ := [7, 0, -3, 0, 4, 7, 5, 0, 7, 4, 0, 8, 7, 5, 4, 7, 15, 12, 10]

/-- Unfolding identity for `tabIch3`. -/
theorem tabIch3_def : tabIch3 = [7, 0, -3, 0, 4, 7, 5, 0, 7, 4, 0, 8, 7, 5, 4, 7, 15, 12, 10] := by
  rfl

/-- `tabIch3` has length `19`. -/
@[simp, grind =]
theorem length_tabIch3 : tabIch3.length = 19 := by decide

/-- Closed-form period-5 interleaving (`C,C,L,L,L`) generated from `tabIch3` for all `k ≥ 3`. -/
theorem tabIch3_closedForm {k : ℕ} (hk : 3 ≤ k) :
    generateH tabIch3 (5 * k) = some 4 ∧
    generateH tabIch3 (5 * k + 1) = some 7 ∧
    generateH tabIch3 (5 * k + 2) = some (5 * (k : ℤ)) ∧
    generateH tabIch3 (5 * k + 3) = some (5 * (k : ℤ) - 3) ∧
    generateH tabIch3 (5 * k + 4) = some (5 * (k : ℤ) - 5) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero =>
    exact ⟨evalH_init (by decide) (by decide) rfl,
      evalH_init (by decide) (by decide) rfl,
      evalH_init (by decide) (by decide) rfl,
      evalH_init (by decide) (by decide) rfl,
      evalH_init (by decide) (by decide) rfl⟩
  | succ d ih =>
    rcases ih (by omega) with ⟨_, ih1, ih2, ih3, ih4⟩
    have h4 : generateH tabIch3 4 = some 0 := evalH_init (by decide) (by decide) rfl
    have h5 : generateH tabIch3 5 = some 4 := evalH_init (by decide) (by decide) rfl
    have h8 : generateH tabIch3 8 = some 0 := evalH_init (by decide) (by decide) rfl
    have h9 : generateH tabIch3 9 = some 7 := evalH_init (by decide) (by decide) rfl
    have h11 : generateH tabIch3 11 = some 0 := evalH_init (by decide) (by decide) rfl
    have h12 : generateH tabIch3 12 = some 8 := evalH_init (by decide) (by decide) rfl
    have hc0 : generateH tabIch3 (5 * (3 + (d + 1))) = some 4 :=
      evalH_step (by simp; omega) (by omega) (by omega) (by omega) ih3 ih2
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h8 h5 (by omega)
    have hc1 : generateH tabIch3 (5 * (3 + (d + 1)) + 1) = some 7 :=
      evalH_step (by simp; omega) (by omega) (by omega) (by omega) ih4 ih3
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h11 h9 (by omega)
    have hc2 : generateH tabIch3 (5 * (3 + (d + 1)) + 2) = some (5 * ((3 + (d + 1) : ℕ) : ℤ)) :=
      evalH_step (by simp; omega) (by omega) (by omega) (by omega) hc0 ih4
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ih3 h12 (by omega)
    have hc3 :
        generateH tabIch3 (5 * (3 + (d + 1)) + 3) = some (5 * ((3 + (d + 1) : ℕ) : ℤ) - 3) :=
      evalH_step (by simp; omega) (by omega) (by omega) (by omega) hc1 hc0
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ih1 ih4 (by omega)
    have hc4 :
        generateH tabIch3 (5 * (3 + (d + 1)) + 4) = some (5 * ((3 + (d + 1) : ℕ) : ℤ) - 5) :=
      evalH_step (by simp; omega) (by omega) (by omega) (by omega) hc2 hc1
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h4 ih2 (by omega)
    exact ⟨hc0, hc1, hc2, hc3, hc4⟩

/-- `tabIch3` generates an infinite solution to the $H$-recurrence. -/
theorem tabIch3_isInfiniteSeq : IsInfiniteSeq (generateH tabIch3) := by
  refine isInfiniteSeq_of_period5 15 (by decide) (fun k => ?_)
  have hk := tabIch3_closedForm (k := k + 3) (by omega)
  have e0 : 15 + 5 * k = 5 * (k + 3) := by omega
  rw [e0]
  exact ⟨⟨_, hk.1⟩, ⟨_, hk.2.1⟩, ⟨_, hk.2.2.1⟩, ⟨_, hk.2.2.2.1⟩, ⟨_, hk.2.2.2.2⟩⟩

/-- Second representative initial condition list for a `C,C,L,L,L` period-5 family of solutions to
the $H$-recurrence (with distinct linear branches modulo `5`). -/
def tabIch4 : List ℤ := [6, 1, 0, 3, 3, 0, 6, 4, -1, 3, 6, 0, 12, 4, 3, 6, 16, 14, 9]

/-- Unfolding identity for `tabIch4`. -/
theorem tabIch4_def : tabIch4 = [6, 1, 0, 3, 3, 0, 6, 4, -1, 3, 6, 0, 12, 4, 3, 6, 16, 14, 9] := by
  rfl

/-- `tabIch4` has length `19`. -/
@[simp, grind =]
theorem length_tabIch4 : tabIch4.length = 19 := by decide

/-- Closed-form period-5 interleaving (`C,C,L,L,L`) generated from `tabIch4` for all `k ≥ 3`. -/
theorem tabIch4_closedForm {k : ℕ} (hk : 3 ≤ k) :
    generateH tabIch4 (5 * k) = some 3 ∧
    generateH tabIch4 (5 * k + 1) = some 6 ∧
    generateH tabIch4 (5 * k + 2) = some (5 * (k : ℤ) + 1) ∧
    generateH tabIch4 (5 * k + 3) = some (5 * (k : ℤ) - 1) ∧
    generateH tabIch4 (5 * k + 4) = some (5 * (k : ℤ) - 6) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero =>
    exact ⟨evalH_init (by decide) (by decide) rfl,
      evalH_init (by decide) (by decide) rfl,
      evalH_init (by decide) (by decide) rfl,
      evalH_init (by decide) (by decide) rfl,
      evalH_init (by decide) (by decide) rfl⟩
  | succ d ih =>
    rcases ih (by omega) with ⟨_, _, ih2, ih3, ih4⟩
    have h3 : generateH tabIch4 3 = some 0 := evalH_init (by decide) (by decide) rfl
    have h4 : generateH tabIch4 4 = some 3 := evalH_init (by decide) (by decide) rfl
    have h6 : generateH tabIch4 6 = some 0 := evalH_init (by decide) (by decide) rfl
    have h7 : generateH tabIch4 7 = some 6 := evalH_init (by decide) (by decide) rfl
    have h12 : generateH tabIch4 12 = some 0 := evalH_init (by decide) (by decide) rfl
    have h13 : generateH tabIch4 13 = some 12 := evalH_init (by decide) (by decide) rfl
    have hc0 : generateH tabIch4 (5 * (3 + (d + 1))) = some 3 :=
      evalH_step (by simp; omega) (by omega) (by omega) (by omega) ih3 ih2
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h6 h4 (by omega)
    have hc1 : generateH tabIch4 (5 * (3 + (d + 1)) + 1) = some 6 :=
      evalH_step (by simp; omega) (by omega) (by omega) (by omega) ih4 ih3
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h12 h7 (by omega)
    have hc2 :
        generateH tabIch4 (5 * (3 + (d + 1)) + 2) = some (5 * ((3 + (d + 1) : ℕ) : ℤ) + 1) :=
      evalH_step (by simp; omega) (by omega) (by omega) (by omega) hc0 ih4
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ih4 h13 (by omega)
    have hc3 :
        generateH tabIch4 (5 * (3 + (d + 1)) + 3) = some (5 * ((3 + (d + 1) : ℕ) : ℤ) - 1) :=
      evalH_step (by simp; omega) (by omega) (by omega) (by omega) hc1 hc0
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ih2 hc0 (by omega)
    have hc4 :
        generateH tabIch4 (5 * (3 + (d + 1)) + 4) = some (5 * ((3 + (d + 1) : ℕ) : ℤ) - 6) :=
      evalH_step (by simp; omega) (by omega) (by omega) (by omega) hc2 hc1
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h3 ih3 (by omega)
    exact ⟨hc0, hc1, hc2, hc3, hc4⟩

/-- `tabIch4` generates an infinite solution to the $H$-recurrence. -/
theorem tabIch4_isInfiniteSeq : IsInfiniteSeq (generateH tabIch4) := by
  refine isInfiniteSeq_of_period5 15 (by decide) (fun k => ?_)
  have hk := tabIch4_closedForm (k := k + 3) (by omega)
  have e0 : 15 + 5 * k = 5 * (k + 3) := by omega
  rw [e0]
  exact ⟨⟨_, hk.1⟩, ⟨_, hk.2.1⟩, ⟨_, hk.2.2.1⟩, ⟨_, hk.2.2.2.1⟩, ⟨_, hk.2.2.2.2⟩⟩

/-! ### Extracted Golomb initial conditions and infinite family of $H$-solutions -/

/-- Rational initial-condition list of length `⌊(K + 1) / 5⌋` extracted for the first component
$f$ of the auxiliary Golomb-like system from an $H$-recurrence initial condition `ic`, subtracting
the residue-$2$ offset `b₂` at indices `K - 5 * (n₀ - j) + 2`. -/
def hFamilyFIc (K b₂ : ℤ) (ic : List ℤ) : List ℚ :=
  (List.range ((K + 1) / 5).toNat).map fun (j : ℕ) =>
    (((ic.getD ((K - 5 * (((K + 1) / 5) - (j : ℤ)) + 2).toNat - 1) 0) - b₂ : ℤ) : ℚ) / 5

/-- Unfolding identity for `hFamilyFIc`. -/
theorem hFamilyFIc_def (K b₂ : ℤ) (ic : List ℤ) :
    hFamilyFIc K b₂ ic =
      (List.range ((K + 1) / 5).toNat).map fun (j : ℕ) =>
        (((ic.getD ((K - 5 * (((K + 1) / 5) - (j : ℤ)) + 2).toNat - 1) 0) - b₂ : ℤ) : ℚ) / 5 := by
  rfl

/-- Length of `hFamilyFIc K b₂ ic`. -/
@[simp, grind =]
theorem length_hFamilyFIc (K b₂ : ℤ) (ic : List ℤ) :
    (hFamilyFIc K b₂ ic).length = ((K + 1) / 5).toNat := by
  simp [hFamilyFIc]

/-- Element lookup in `hFamilyFIc K b₂ ic` for `j < ((K + 1) / 5).toNat`. -/
theorem getElem?_hFamilyFIc (K b₂ : ℤ) (ic : List ℤ) {j : ℕ}
    (hj : j < ((K + 1) / 5).toNat) :
    (hFamilyFIc K b₂ ic)[j]? =
      some ((((ic.getD ((K - 5 * (((K + 1) / 5) - (j : ℤ)) + 2).toNat - 1) 0) - b₂ : ℤ) : ℚ) /
        5) := by
  rw [hFamilyFIc, List.getElem?_map, List.getElem?_range hj]
  rfl

/-- Connection between `(hFamilyFIc K b₂ ic)[j]?` and `generateH ic` when `7 ≤ K` and
`ic.length = (K - 1).toNat`. -/
theorem getElem?_hFamilyFIc_of_generateH {K b₂ : ℤ} {ic : List ℤ} {j : ℕ} {v : ℤ}
    (hK : 7 ≤ K) (hic : ic.length = (K - 1).toNat) (hj : j < ((K + 1) / 5).toNat)
    (hH : generateH ic (K - 5 * (((K + 1) / 5) - (j : ℤ)) + 2).toNat = some v) :
    (hFamilyFIc K b₂ ic)[j]? = some (((v - b₂ : ℤ) : ℚ) / 5) := by
  set idx : ℕ := (K - 5 * (((K + 1) / 5) - (j : ℤ)) + 2).toNat
  have hidx1 : 1 ≤ idx := by omega
  have hidx_hi : idx ≤ ic.length := by omega
  have hget := generateH_eq_some_getElem ic hidx1 hidx_hi
  rw [hH] at hget
  injection hget with hv
  rw [getElem?_hFamilyFIc K b₂ ic hj]
  have hd : ic.getD (idx - 1) 0 = v := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some, hv]
  rw [hd]

/-- Inverse lookup recovering `generateH ic` at `K - 5 * (((K + 1) / 5) - j) + 2` from an integer
entry of `hFamilyFIc K b₂ ic`. -/
theorem generateH_of_getElem?_hFamilyFIc {K b₂ : ℤ} {ic : List ℤ} {j : ℕ} {z : ℤ}
    (hK : 7 ≤ K) (hic : ic.length = (K - 1).toNat) (hj : j < ((K + 1) / 5).toNat)
    (hf : (hFamilyFIc K b₂ ic)[j]? = some (z : ℚ)) :
    generateH ic (K - 5 * (((K + 1) / 5) - (j : ℤ)) + 2).toNat = some (5 * z + b₂) := by
  set idx : ℕ := (K - 5 * (((K + 1) / 5) - (j : ℤ)) + 2).toNat
  have hidx1 : 1 ≤ idx := by omega
  have hidx_hi : idx ≤ ic.length := by omega
  set v : ℤ := ic[idx - 1]'(by omega)
  have hH : generateH ic idx = some v := generateH_eq_some_getElem ic hidx1 hidx_hi
  have hf' := getElem?_hFamilyFIc_of_generateH (b₂ := b₂) hK hic hj hH
  rw [hf] at hf'
  injection hf' with hq
  have h5 : (((v - b₂ : ℤ) : ℚ)) = (((5 * z : ℤ) : ℚ)) := by
    push_cast at hq ⊢
    linarith
  have hv : v - b₂ = 5 * z := Int.cast_injective h5
  exact hH.trans (congrArg some (by omega))

/-- Rational initial-condition list of length `⌊(K + 1) / 5⌋` extracted for the second component
$g$ of the auxiliary Golomb-like system from an $H$-recurrence initial condition `ic`, subtracting
the residue-$3$ offset `b₄` at indices `K - 5 * (n₀ - j) + 4`. -/
def hFamilyGIc (K b₄ : ℤ) (ic : List ℤ) : List ℚ :=
  (List.range ((K + 1) / 5).toNat).map fun (j : ℕ) =>
    (((ic.getD ((K - 5 * (((K + 1) / 5) - (j : ℤ)) + 4).toNat - 1) 0) - b₄ : ℤ) : ℚ) / 5

/-- Unfolding identity for `hFamilyGIc`. -/
theorem hFamilyGIc_def (K b₄ : ℤ) (ic : List ℤ) :
    hFamilyGIc K b₄ ic =
      (List.range ((K + 1) / 5).toNat).map fun (j : ℕ) =>
        (((ic.getD ((K - 5 * (((K + 1) / 5) - (j : ℤ)) + 4).toNat - 1) 0) - b₄ : ℤ) : ℚ) / 5 := by
  rfl

/-- Length of `hFamilyGIc K b₄ ic`. -/
@[simp, grind =]
theorem length_hFamilyGIc (K b₄ : ℤ) (ic : List ℤ) :
    (hFamilyGIc K b₄ ic).length = ((K + 1) / 5).toNat := by
  simp [hFamilyGIc]

/-- Element lookup in `hFamilyGIc K b₄ ic` for `j < ((K + 1) / 5).toNat`. -/
theorem getElem?_hFamilyGIc (K b₄ : ℤ) (ic : List ℤ) {j : ℕ}
    (hj : j < ((K + 1) / 5).toNat) :
    (hFamilyGIc K b₄ ic)[j]? =
      some ((((ic.getD ((K - 5 * (((K + 1) / 5) - (j : ℤ)) + 4).toNat - 1) 0) - b₄ : ℤ) : ℚ) /
        5) := by
  rw [hFamilyGIc, List.getElem?_map, List.getElem?_range hj]
  rfl

/-- Connection between `(hFamilyGIc K b₄ ic)[j]?` and `generateH ic` when `7 ≤ K` and
`ic.length = (K - 1).toNat`. -/
theorem getElem?_hFamilyGIc_of_generateH {K b₄ : ℤ} {ic : List ℤ} {j : ℕ} {v : ℤ}
    (hK : 7 ≤ K) (hic : ic.length = (K - 1).toNat) (hj : j < ((K + 1) / 5).toNat)
    (hH : generateH ic (K - 5 * (((K + 1) / 5) - (j : ℤ)) + 4).toNat = some v) :
    (hFamilyGIc K b₄ ic)[j]? = some (((v - b₄ : ℤ) : ℚ) / 5) := by
  set idx : ℕ := (K - 5 * (((K + 1) / 5) - (j : ℤ)) + 4).toNat
  have hidx1 : 1 ≤ idx := by omega
  have hidx_hi : idx ≤ ic.length := by omega
  have hget := generateH_eq_some_getElem ic hidx1 hidx_hi
  rw [hH] at hget
  injection hget with hv
  rw [getElem?_hFamilyGIc K b₄ ic hj]
  have hd : ic.getD (idx - 1) 0 = v := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some, hv]
  rw [hd]

/-- Inverse lookup recovering `generateH ic` at `K - 5 * (((K + 1) / 5) - j) + 4` from an integer
entry of `hFamilyGIc K b₄ ic`. -/
theorem generateH_of_getElem?_hFamilyGIc {K b₄ : ℤ} {ic : List ℤ} {j : ℕ} {z : ℤ}
    (hK : 7 ≤ K) (hic : ic.length = (K - 1).toNat) (hj : j < ((K + 1) / 5).toNat)
    (hg : (hFamilyGIc K b₄ ic)[j]? = some (z : ℚ)) :
    generateH ic (K - 5 * (((K + 1) / 5) - (j : ℤ)) + 4).toNat = some (5 * z + b₄) := by
  set idx : ℕ := (K - 5 * (((K + 1) / 5) - (j : ℤ)) + 4).toNat
  have hidx1 : 1 ≤ idx := by omega
  have hidx_hi : idx ≤ ic.length := by omega
  set v : ℤ := ic[idx - 1]'(by omega)
  have hH : generateH ic idx = some v := generateH_eq_some_getElem ic hidx1 hidx_hi
  have hg' := getElem?_hFamilyGIc_of_generateH (b₄ := b₄) hK hic hj hH
  rw [hg] at hg'
  injection hg' with hq
  have h5 : (((v - b₄ : ℤ) : ℚ)) = (((5 * z : ℤ) : ℚ)) := by
    push_cast at hq ⊢
    linarith
  have hv : v - b₄ = 5 * z := Int.cast_injective h5
  exact hH.trans (congrArg some (by omega))

/-- Positive net additive drift $d_f + d_g > 0$ of the auxiliary Golomb-like system associated with
the $H$-recurrence parameters when $b_2 \equiv 2 \pmod 5$, $b_4 \equiv 3 \pmod 5$,
$a_f \equiv 4 \pmod 5$, $a_g \equiv 1 \pmod 5$, and $a_f + a_g > 0$. -/
theorem thm_infh_golomb_drift {b₂ b₄ af ag : ℤ}
    (hb₂_mod : b₂ % 5 = 2) (hb₄_mod : b₄ % 5 = 3)
    (haf : af % 5 = 4) (hag : ag % 5 = 1) (hafg : 0 < af + ag) :
    0 < (b₄ - b₂ + af) / 5 + (b₂ - b₄ + ag) / 5 := by
  omega

/-- General period-5 Golomb-interleaved solution family for the $H$-recurrence. Starting at index
`K`, any initial condition list `ic` of length `K - 1` satisfying the parent-spot and residue-class
constraints generates an infinite $H$-sequence whose five residue classes modulo `5` follow
`5k + b₀`, `5k + b₁`, `5 * f(k + n₀ + 1) + b₂`, `5m`, and `5 * g(k + n₀ + 1) + b₄`, where
`n₀ = ⌊(K + 1) / 5⌋` and `(f, g)` is the auxiliary Golomb-like system extracted via `hFamilyFIc`
and `hFamilyGIc`. Note that the congruences `b₀ % 5 = 1`, `b₁ % 5 = 4`, and `0 < af + ag` are
not needed once `ic` satisfies the initial-condition hypotheses (they serve in applications to
place initial-condition constraints in disjoint residue classes modulo `5` and ensure positive
Golomb drift as in `thm_infh_golomb_drift`). -/
theorem thm_infh {K b₀ b₁ b₂ b₄ af ag m : ℤ} {ic : List ℤ}
    (hb₀_lo : 6 ≤ b₀) (hb₀_hi : b₀ < K + 2)
    (hb₁_lo : 9 ≤ b₁) (hb₁_hi : b₁ < K + 3)
    (hb₂_mod : b₂ % 5 = 2) (hb₄_mod : b₄ % 5 = 3)
    (haf : af % 5 = 4) (hag : ag % 5 = 1) (hm : 1 ≤ m)
    (hmK : 5 * m ≤ K - 1) (hic : ic.length = (K - 1).toNat)
    (h1 : generateH ic (K + 2 - b₀).toNat = some af)
    (h2 : generateH ic (K + 4 - b₁).toNat = some ag)
    (h3 : ∃ u₁ u₂ : ℤ,
      generateH ic (K + 3 - b₀).toNat = some u₁ ∧
      generateH ic (K + 3 - b₁).toNat = some u₂ ∧ u₁ + u₂ = 5 * m)
    (h4 : ∀ i : ℤ, 1 ≤ i → i ≤ m → generateH ic (K - 5 * i).toNat = some (b₀ - 5 * i))
    (h5 : ∀ i : ℤ, 1 ≤ i → i ≤ m → generateH ic (K + 1 - 5 * i).toNat = some (b₁ - 5 * i))
    (h67 :
      let n₀ : ℕ := ((K + 1) / 5).toNat
      let cf : ℤ := (b₄ + 2) / 5
      let df : ℤ := (b₄ - b₂ + af) / 5
      let cg : ℤ := (b₂ - 2) / 5
      let dg : ℤ := (b₂ - b₄ + ag) / 5
      let f := golombF cf df cg dg (hFamilyFIc K b₂ ic) (hFamilyGIc K b₄ ic)
      let g := golombG cf df cg dg (hFamilyFIc K b₂ ic) (hFamilyGIc K b₄ ic)
      ∃ r₃ : ℤ, 1 ≤ r₃ ∧ 5 * r₃ ≤ K + 2 ∧
        (∀ i : ℤ, 1 ≤ i → i ≤ r₃ → generateH ic (K + 3 - 5 * i).toNat = some (5 * m)) ∧
        (∀ n : ℕ, n₀ < n → ∃ fn1 fn gn1 gn : ℤ,
          f (n - 1) = some (fn1 : ℚ) ∧ f n = some (fn : ℚ) ∧
          g (n - 1) = some (gn1 : ℚ) ∧ g n = some (gn : ℚ) ∧
          -cg ≤ fn1 ∧ fn1 ≤ (n : ℤ) - 2 - (n₀ : ℤ) + r₃ - cg ∧
          -cg ≤ fn ∧ fn ≤ (n : ℤ) - 1 - cg ∧
          1 - cf ≤ gn1 ∧ gn1 ≤ (n : ℤ) - 1 - cf ∧
          gn1 ≤ (n : ℤ) - 1 - (n₀ : ℤ) + r₃ - cf)) :
    IsInfiniteSeq (generateH ic) ∧
    ∀ k : ℕ, ∃ fk gk : ℤ,
      golombF ((b₄ + 2) / 5) ((b₄ - b₂ + af) / 5) ((b₂ - 2) / 5) ((b₂ - b₄ + ag) / 5)
        (hFamilyFIc K b₂ ic) (hFamilyGIc K b₄ ic) (k + ((K + 1) / 5).toNat + 1) = some (fk : ℚ) ∧
      golombG ((b₄ + 2) / 5) ((b₄ - b₂ + af) / 5) ((b₂ - 2) / 5) ((b₂ - b₄ + ag) / 5)
        (hFamilyFIc K b₂ ic) (hFamilyGIc K b₄ ic) (k + ((K + 1) / 5).toNat + 1) = some (gk : ℚ) ∧
      generateH ic (K.toNat + 5 * k) = some (5 * (k : ℤ) + b₀) ∧
      generateH ic (K.toNat + 5 * k + 1) = some (5 * (k : ℤ) + b₁) ∧
      generateH ic (K.toNat + 5 * k + 2) = some (5 * fk + b₂) ∧
      generateH ic (K.toNat + 5 * k + 3) = some (5 * m) ∧
      generateH ic (K.toNat + 5 * k + 4) = some (5 * gk + b₄) := by
  let n₀ : ℕ := ((K + 1) / 5).toNat
  let cf : ℤ := (b₄ + 2) / 5
  let df : ℤ := (b₄ - b₂ + af) / 5
  let cg : ℤ := (b₂ - 2) / 5
  let dg : ℤ := (b₂ - b₄ + ag) / 5
  let fIc : List ℚ := hFamilyFIc K b₂ ic
  let gIc : List ℚ := hFamilyGIc K b₄ ic
  let f := golombF cf df cg dg fIc gIc
  let g := golombG cf df cg dg fIc gIc
  obtain ⟨r₃, hr₃_lo, hr₃_hi, h6, h7⟩ := h67
  have hK7 : 7 ≤ K := by omega
  have hb₂_eq : b₂ = 5 * cg + 2 := by omega
  have hb₄_eq : b₄ = 5 * cf - 2 := by omega
  have hdf_eq : 5 * df = b₄ - b₂ + af := by omega
  have hdg_eq : 5 * dg = b₂ - b₄ + ag := by omega
  have hmain : ∀ k : ℕ, ∃ fk gk : ℤ,
      f (k + n₀ + 1) = some (fk : ℚ) ∧
      g (k + n₀ + 1) = some (gk : ℚ) ∧
      generateH ic (K.toNat + 5 * k) = some (5 * (k : ℤ) + b₀) ∧
      generateH ic (K.toNat + 5 * k + 1) = some (5 * (k : ℤ) + b₁) ∧
      generateH ic (K.toNat + 5 * k + 2) = some (5 * fk + b₂) ∧
      generateH ic (K.toNat + 5 * k + 3) = some (5 * m) ∧
      generateH ic (K.toNat + 5 * k + 4) = some (5 * gk + b₄) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      obtain ⟨fn1, fn, gn1, gn, hfn1, hfn, hgn1, hgn,
        hfn1_lo, hfn1_hi, hfn_lo, _, hgn1_lo, _, hgn1_hi2⟩ := h7 (k + n₀ + 1) (by omega)
      have hlookup0 : ∀ s : ℤ, -m ≤ s → s < (k : ℤ) →
          generateH ic (K + 5 * s).toNat = some (5 * s + b₀) := by
        intro s hs_lo hs_hi
        by_cases hs0 : s < 0
        · have heq : (K + 5 * s).toNat = (K - 5 * (-s)).toNat := by omega
          rw [heq]
          exact (h4 (-s) (by omega) (by omega)).trans (congrArg some (by omega))
        · have heq : (K + 5 * s).toNat = K.toNat + 5 * s.toNat := by omega
          rw [heq]
          obtain ⟨_, _, _, _, h0, _⟩ := ih s.toNat (by omega)
          exact h0.trans (congrArg some (by omega))
      have hlookup1 : ∀ s : ℤ, -m ≤ s → s < (k : ℤ) →
          generateH ic (K + 5 * s + 1).toNat = some (5 * s + b₁) := by
        intro s hs_lo hs_hi
        by_cases hs0 : s < 0
        · have heq : (K + 5 * s + 1).toNat = (K + 1 - 5 * (-s)).toNat := by omega
          rw [heq]
          exact (h5 (-s) (by omega) (by omega)).trans (congrArg some (by omega))
        · have heq : (K + 5 * s + 1).toNat = K.toNat + 5 * s.toNat + 1 := by omega
          rw [heq]
          obtain ⟨_, _, _, _, _, h1', _⟩ := ih s.toNat (by omega)
          exact h1'.trans (congrArg some (by omega))
      have hlookup3 : ∀ s : ℤ, -r₃ ≤ s → s < (k : ℤ) →
          generateH ic (K + 5 * s + 3).toNat = some (5 * m) := by
        intro s hs_lo hs_hi
        by_cases hs0 : s < 0
        · have heq : (K + 5 * s + 3).toNat = (K + 3 - 5 * (-s)).toNat := by omega
          rw [heq]
          exact h6 (-s) (by omega) (by omega)
        · have heq : (K + 5 * s + 3).toNat = K.toNat + 5 * s.toNat + 3 := by omega
          rw [heq]
          obtain ⟨_, _, _, _, _, _, _, h3', _⟩ := ih s.toNat (by omega)
          exact h3'
      have hlookup2 : ∀ (t : ℕ) (z : ℤ), 1 ≤ t → t ≤ k + n₀ → f t = some (z : ℚ) →
          generateH ic (K + 5 * ((t : ℤ) - (n₀ : ℤ) - 1) + 2).toNat = some (5 * z + b₂) := by
        intro t z ht1 ht_hi hft
        by_cases ht_le : t ≤ n₀
        · have hlenF : t ≤ fIc.length := by simp [fIc, n₀, ht_le]
          have hgetF : fIc[t - 1]? = some (z : ℚ) := by
            rw [← golombF_of_le_length cf df cg dg fIc gIc ht1 hlenF]
            exact hft
          have heq : (K + 5 * ((t : ℤ) - (n₀ : ℤ) - 1) + 2).toNat =
              (K - 5 * (((K + 1) / 5) - ((t - 1 : ℕ) : ℤ)) + 2).toNat := by omega
          rw [heq]
          exact generateH_of_getElem?_hFamilyFIc hK7 hic (by omega) hgetF
        · set k' : ℕ := t - n₀ - 1
          obtain ⟨fk', _, hfk', _, _, _, h2', _⟩ := ih k' (by omega)
          have htk' : t = k' + n₀ + 1 := by omega
          rw [htk'] at hft
          rw [hft] at hfk'
          have hzeq : z = fk' := Int.cast_injective (Option.some.inj hfk')
          have heq : (K + 5 * ((t : ℤ) - (n₀ : ℤ) - 1) + 2).toNat = K.toNat + 5 * k' + 2 := by
            omega
          rw [heq, hzeq]
          exact h2'
      have hlookup4 : ∀ (t : ℕ) (z : ℤ), 1 ≤ t → t ≤ k + n₀ → g t = some (z : ℚ) →
          generateH ic (K + 5 * ((t : ℤ) - (n₀ : ℤ) - 1) + 4).toNat = some (5 * z + b₄) := by
        intro t z ht1 ht_hi hgt
        by_cases ht_le : t ≤ n₀
        · have hlenG : t ≤ gIc.length := by simp [gIc, n₀, ht_le]
          have hgetG : gIc[t - 1]? = some (z : ℚ) := by
            rw [← golombG_of_le_length cf df cg dg fIc gIc ht1 hlenG]
            exact hgt
          have heq : (K + 5 * ((t : ℤ) - (n₀ : ℤ) - 1) + 4).toNat =
              (K - 5 * (((K + 1) / 5) - ((t - 1 : ℕ) : ℤ)) + 4).toNat := by omega
          rw [heq]
          exact generateH_of_getElem?_hFamilyGIc hK7 hic (by omega) hgetG
        · set k' : ℕ := t - n₀ - 1
          obtain ⟨_, gk', _, hgk', _, _, _, _, h4'⟩ := ih k' (by omega)
          have htk' : t = k' + n₀ + 1 := by omega
          rw [htk'] at hgt
          rw [hgt] at hgk'
          have hzeq : z = gk' := Int.cast_injective (Option.some.inj hgk')
          have heq : (K + 5 * ((t : ℤ) - (n₀ : ℤ) - 1) + 4).toNat = K.toNat + 5 * k' + 4 := by
            omega
          rw [heq, hzeq]
          exact h4'
      -- Case r = 0: K + 5k
      have hc0 : generateH ic (K.toNat + 5 * k) = some (5 * (k : ℤ) + b₀) :=
        evalH_step (by omega) (by omega)
          (m₁ := (K + 5 * ((k : ℤ) - 1) + 3).toNat)
          (m₂ := (K + 5 * (((k + n₀ : ℕ) : ℤ) - (n₀ : ℤ) - 1) + 2).toNat)
          (p₁ := (K + 5 * ((k : ℤ) - m)).toNat)
          (p₂ := (K + 5 * ((k : ℤ) - fn1 - cg - 1) + 3).toNat)
          (by omega) (by omega)
          (hlookup3 ((k : ℤ) - 1) (by omega) (by omega))
          (hlookup2 (k + n₀) fn1 (by omega) (by omega) (by simpa using hfn1))
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (hlookup0 ((k : ℤ) - m) (by omega) (by omega))
          (hlookup3 ((k : ℤ) - fn1 - cg - 1) (by omega) (by omega))
          (by omega)
      -- Case r = 1: K + 5k + 1
      have hc1 : generateH ic (K.toNat + 5 * k + 1) = some (5 * (k : ℤ) + b₁) :=
        evalH_step (by omega) (by omega)
          (m₁ := (K + 5 * (((k + n₀ : ℕ) : ℤ) - (n₀ : ℤ) - 1) + 4).toNat)
          (m₂ := (K + 5 * ((k : ℤ) - 1) + 3).toNat)
          (p₁ := (K + 5 * ((k : ℤ) - gn1 - cf) + 3).toNat)
          (p₂ := (K + 5 * ((k : ℤ) - m) + 1).toNat)
          (by omega) (by omega)
          (hlookup4 (k + n₀) gn1 (by omega) (by omega) (by simpa using hgn1))
          (hlookup3 ((k : ℤ) - 1) (by omega) (by omega))
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (hlookup3 ((k : ℤ) - gn1 - cf) (by omega) (by omega))
          (hlookup1 ((k : ℤ) - m) (by omega) (by omega))
          (by omega)
      -- Case r = 2: K + 5k + 2
      have hlenF_lt : (hFamilyFIc K b₂ ic).length < k + n₀ + 1 := by simp [n₀]
      obtain ⟨_, z₁, z₂, hgz₁, htF_lo, htF_hi, hgz₂, hfn_eq⟩ := (golombF_step_iff hlenF_lt).1 hfn
      have hz₁ : z₁ = gn1 := by
        have hgn1' : g (k + n₀) = some (gn1 : ℚ) := by simpa using hgn1
        have hgz₁' : g (k + n₀) = some (z₁ : ℚ) := by simpa [g, fIc, gIc, cf, df, cg, dg] using hgz₁
        rw [hgn1'] at hgz₁'
        exact Int.cast_injective (Option.some.inj hgz₁'.symm)
      rw [hz₁] at htF_lo htF_hi hgz₂
      have hfn_z₂ : fn = z₂ + df := Int.cast_injective hfn_eq
      set tF : ℕ := (((k + n₀ + 1 : ℕ) : ℤ) - gn1 - cf).toNat
      have hgz₂_g : g tF = some (z₂ : ℚ) := by simpa [g, fIc, gIc, cf, df, cg, dg, tF] using hgz₂
      have hc2 : generateH ic (K.toNat + 5 * k + 2) = some (5 * fn + b₂) :=
        evalH_step (by omega) (by omega)
          (m₁ := K.toNat + 5 * k)
          (m₂ := (K + 5 * (((k + n₀ : ℕ) : ℤ) - (n₀ : ℤ) - 1) + 4).toNat)
          (p₁ := (K + 2 - b₀).toNat)
          (p₂ := (K + 5 * ((tF : ℤ) - (n₀ : ℤ) - 1) + 4).toNat)
          (by omega) (by omega)
          hc0
          (hlookup4 (k + n₀) gn1 (by omega) (by omega) (by simpa using hgn1))
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          h1
          (hlookup4 tF z₂ (by omega) (by omega) hgz₂_g)
          (by omega)
      -- Case r = 3: K + 5k + 3
      obtain ⟨u₁, u₂, hu₁, hu₂, hsum3⟩ := h3
      have hc3 : generateH ic (K.toNat + 5 * k + 3) = some (5 * m) :=
        evalH_step (by omega) (by omega)
          (m₁ := K.toNat + 5 * k + 1) (m₂ := K.toNat + 5 * k)
          (p₁ := (K + 3 - b₁).toNat) (p₂ := (K + 3 - b₀).toNat)
          (by omega) (by omega) hc1 hc0
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          hu₂ hu₁ (by omega)
      -- Case r = 4: K + 5k + 4
      have hlenG_lt : (hFamilyGIc K b₄ ic).length < k + n₀ + 1 := by simp [n₀]
      obtain ⟨w₁, w₂, hfw₁, htG_lo, htG_hi, hfw₂, hgn_eq⟩ := (golombG_step_iff hlenG_lt).1 hgn
      have hw₁ : w₁ = fn := by
        rw [hfn] at hfw₁
        exact Int.cast_injective (Option.some.inj hfw₁.symm)
      rw [hw₁] at htG_lo htG_hi hfw₂
      have hgn_w₂ : gn = w₂ + dg := Int.cast_injective hgn_eq
      set tG : ℕ := (((k + n₀ + 1 : ℕ) : ℤ) - fn - cg).toNat
      have hfw₂_f : f tG = some (w₂ : ℚ) := by simpa [f, fIc, gIc, cf, df, cg, dg, tG] using hfw₂
      have hu_tG : generateH ic (K + 5 * ((tG : ℤ) - (n₀ : ℤ) - 1) + 2).toNat =
          some (5 * w₂ + b₂) := by
        by_cases htG_eq : tG = k + n₀ + 1
        · have hfn_f : f (k + n₀ + 1) = some (fn : ℚ) := by simpa [f, fIc, gIc] using hfn
          rw [htG_eq, hfn_f] at hfw₂_f
          have hw₂ : w₂ = fn := Int.cast_injective (Option.some.inj hfw₂_f.symm)
          have heq : (K + 5 * ((tG : ℤ) - (n₀ : ℤ) - 1) + 2).toNat = K.toNat + 5 * k + 2 := by
            omega
          rw [heq, hw₂]
          exact hc2
        · exact hlookup2 tG w₂ (by omega) (by omega) hfw₂_f
      have hc4 : generateH ic (K.toNat + 5 * k + 4) = some (5 * gn + b₄) :=
        evalH_step (by omega) (by omega)
          (m₁ := K.toNat + 5 * k + 2) (m₂ := K.toNat + 5 * k + 1)
          (p₁ := (K + 5 * ((tG : ℤ) - (n₀ : ℤ) - 1) + 2).toNat)
          (p₂ := (K + 4 - b₁).toNat)
          (by omega) (by omega) hc2 hc1
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          hu_tG h2 (by omega)
      exact ⟨fn, gn, hfn, hgn, hc0, hc1, hc2, hc3, hc4⟩
  refine ⟨isInfiniteSeq_of_period5 K.toNat (by omega) (fun k => ?_), hmain⟩
  obtain ⟨fk, gk, _, _, hc0, hc1, hc2, hc3, hc4⟩ := hmain k
  exact ⟨⟨_, hc0⟩, ⟨_, hc1⟩, ⟨_, hc2⟩, ⟨_, hc3⟩, ⟨_, hc4⟩⟩

/-- Specialization of `thm_infh` to `r₃ = 1`, where only the single residue-`K + 3` initial
condition `generateH ic (K - 2).toNat = some (5 * m)` is constrained and the Golomb upper bounds
are correspondingly tightened by `n₀`. -/
theorem thm_infh_single {K b₀ b₁ b₂ b₄ af ag m : ℤ} {ic : List ℤ}
    (hb₀_lo : 6 ≤ b₀) (hb₀_hi : b₀ < K + 2)
    (hb₁_lo : 9 ≤ b₁) (hb₁_hi : b₁ < K + 3)
    (hb₂_mod : b₂ % 5 = 2) (hb₄_mod : b₄ % 5 = 3)
    (haf : af % 5 = 4) (hag : ag % 5 = 1) (hm : 1 ≤ m)
    (hmK : 5 * m ≤ K - 1) (hic : ic.length = (K - 1).toNat)
    (h1 : generateH ic (K + 2 - b₀).toNat = some af)
    (h2 : generateH ic (K + 4 - b₁).toNat = some ag)
    (h3 : ∃ u₁ u₂ : ℤ,
      generateH ic (K + 3 - b₀).toNat = some u₁ ∧
      generateH ic (K + 3 - b₁).toNat = some u₂ ∧ u₁ + u₂ = 5 * m)
    (h4 : ∀ i : ℤ, 1 ≤ i → i ≤ m → generateH ic (K - 5 * i).toNat = some (b₀ - 5 * i))
    (h5 : ∀ i : ℤ, 1 ≤ i → i ≤ m → generateH ic (K + 1 - 5 * i).toNat = some (b₁ - 5 * i))
    (h6 : generateH ic (K - 2).toNat = some (5 * m))
    (h7 :
      let n₀ : ℕ := ((K + 1) / 5).toNat
      let cf : ℤ := (b₄ + 2) / 5
      let df : ℤ := (b₄ - b₂ + af) / 5
      let cg : ℤ := (b₂ - 2) / 5
      let dg : ℤ := (b₂ - b₄ + ag) / 5
      let f := golombF cf df cg dg (hFamilyFIc K b₂ ic) (hFamilyGIc K b₄ ic)
      let g := golombG cf df cg dg (hFamilyFIc K b₂ ic) (hFamilyGIc K b₄ ic)
      ∀ n : ℕ, n₀ < n → ∃ fn1 fn gn1 gn : ℤ,
        f (n - 1) = some (fn1 : ℚ) ∧ f n = some (fn : ℚ) ∧
        g (n - 1) = some (gn1 : ℚ) ∧ g n = some (gn : ℚ) ∧
        -cg ≤ fn1 ∧ fn1 ≤ (n : ℤ) - 1 - (n₀ : ℤ) - cg ∧
        -cg ≤ fn ∧ fn ≤ (n : ℤ) - 1 - cg ∧
        1 - cf ≤ gn1 ∧ gn1 ≤ (n : ℤ) - (n₀ : ℤ) - cf) :
    IsInfiniteSeq (generateH ic) ∧
    ∀ k : ℕ, ∃ fk gk : ℤ,
      golombF ((b₄ + 2) / 5) ((b₄ - b₂ + af) / 5) ((b₂ - 2) / 5) ((b₂ - b₄ + ag) / 5)
        (hFamilyFIc K b₂ ic) (hFamilyGIc K b₄ ic) (k + ((K + 1) / 5).toNat + 1) = some (fk : ℚ) ∧
      golombG ((b₄ + 2) / 5) ((b₄ - b₂ + af) / 5) ((b₂ - 2) / 5) ((b₂ - b₄ + ag) / 5)
        (hFamilyFIc K b₂ ic) (hFamilyGIc K b₄ ic) (k + ((K + 1) / 5).toNat + 1) = some (gk : ℚ) ∧
      generateH ic (K.toNat + 5 * k) = some (5 * (k : ℤ) + b₀) ∧
      generateH ic (K.toNat + 5 * k + 1) = some (5 * (k : ℤ) + b₁) ∧
      generateH ic (K.toNat + 5 * k + 2) = some (5 * fk + b₂) ∧
      generateH ic (K.toNat + 5 * k + 3) = some (5 * m) ∧
      generateH ic (K.toNat + 5 * k + 4) = some (5 * gk + b₄) := by
  refine thm_infh hb₀_lo hb₀_hi hb₁_lo hb₁_hi hb₂_mod hb₄_mod haf hag hm hmK hic
    h1 h2 h3 h4 h5 ⟨1, by omega, by omega, ?_, ?_⟩
  · intro i hi1 hi_hi
    have hi : i = 1 := by omega
    subst hi
    have heq : (K + 3 - 5 * (1 : ℤ)).toNat = (K - 2).toNat := by omega
    rw [heq]
    exact h6
  · intro n hn
    obtain ⟨fn1, fn, gn1, gn, hfn1, hfn, hgn1, hgn,
      hfn1_lo, hfn1_hi, hfn_lo, hfn_hi, hgn1_lo, hgn1_hi⟩ := h7 n hn
    exact ⟨fn1, fn, gn1, gn, hfn1, hfn, hgn1, hgn,
      hfn1_lo, by omega, hfn_lo, hfn_hi, hgn1_lo, by omega, by omega⟩

/-! ### Witnesses for the initial-condition and range adjustments -/

/-- Length-11 prefix generated by `[3, 1, 4, 2]` under the $H$-recurrence, used on parameter tuple
`(K, b₀, b₁, b₂, b₄, af, ag, m) = (12, 11, 14, 2, -2, 4, 1, 1)`. -/
def hProp6Prefix : List ℤ := [3, 1, 4, 2, 5, 3, 6, 9, 7, 5, 3]

/-- Unfolding identity for `hProp6Prefix`. -/
theorem hProp6Prefix_def : hProp6Prefix = [3, 1, 4, 2, 5, 3, 6, 9, 7, 5, 3] := by rfl

/-- `hProp6Prefix` has length `11`. -/
@[simp, grind =]
theorem length_hProp6Prefix : hProp6Prefix.length = 11 := by decide

/-- On `(K, b₀, b₁, b₂, b₄, af, ag, m) = (12, 11, 14, 2, -2, 4, 1, 1)` and `hProp6Prefix`,
subtracting `b₀ = 11` and `b₁ = 14` rather than `b₂ = 2` and `b₄ = -2` produces non-integer
rational initial conditions `[-9/5, -4/5]` and `[-11/5, -11/5]`, causing the auxiliary Golomb-like
system `(cf, df, cg, dg) = (0, 0, 0, 1)` to terminate at index `3`. -/
theorem counterexample_thm_infh_numerator_offsets :
    hFamilyFIc 12 11 hProp6Prefix = [-9 / 5, -4 / 5] ∧
    hFamilyGIc 12 14 hProp6Prefix = [-11 / 5, -11 / 5] ∧
    golombF 0 0 0 1 (hFamilyFIc 12 11 hProp6Prefix) (hFamilyGIc 12 14 hProp6Prefix) 3 = none ∧
    golombG 0 0 0 1 (hFamilyFIc 12 11 hProp6Prefix) (hFamilyGIc 12 14 hProp6Prefix) 3 = none := by
  have hr2 : List.range ((12 + 1 : ℤ) / 5).toNat = [0, 1] := by decide
  have hfIc : hFamilyFIc 12 11 hProp6Prefix = [-9 / 5, -4 / 5] := by
    rw [hFamilyFIc, hr2, hProp6Prefix]
    norm_num
  have hgIc : hFamilyGIc 12 14 hProp6Prefix = [-11 / 5, -11 / 5] := by
    rw [hFamilyGIc, hr2, hProp6Prefix]
    norm_num
  have hf3 :
      golombF 0 0 0 1 (hFamilyFIc 12 11 hProp6Prefix) (hFamilyGIc 12 14 hProp6Prefix) 3 = none := by
    rw [hfIc, hgIc, golombF_of_lt_length 0 0 0 1 [-9 / 5, -4 / 5] [-11 / 5, -11 / 5] (by decide),
      golombG_of_le_length 0 0 0 1 [-9 / 5, -4 / 5] [-11 / 5, -11 / 5] (by decide) (by decide)]
    have hden : (-11 / 5 : ℚ).den ≠ 1 := by
      intro hd
      have hnum := Rat.intCast_num_of_den_eq_one hd
      have hmul : (((5 * (-11 / 5 : ℚ).num : ℤ) : ℚ)) = ((-11 : ℤ) : ℚ) := by
        push_cast
        linarith
      have h5 := Int.cast_injective hmul
      omega
    simp [hden]
  have hg3 :
      golombG 0 0 0 1 (hFamilyFIc 12 11 hProp6Prefix) (hFamilyGIc 12 14 hProp6Prefix) 3 = none := by
    rw [golombG_of_lt_length 0 0 0 1 _ _ (by simp), hf3]
    rfl
  exact ⟨hfIc, hgIc, hf3, hg3⟩

/-- Length-11 initial condition obtained from `hProp6Prefix` by replacing index `5` (`K + 3 - 5*2`)
with `10`, demonstrating that constraining only `H_G(K - 2) = 5m` when `n₀ = 2` allows `H_G(12)`
to deviate from `b₀ = 11` and `H_G(14)` to fail to exist. -/
def hCounterIc : List ℤ := [3, 1, 4, 2, 10, 3, 6, 9, 7, 5, 3]

/-- Unfolding identity for `hCounterIc`. -/
theorem hCounterIc_def : hCounterIc = [3, 1, 4, 2, 10, 3, 6, 9, 7, 5, 3] := by rfl

/-- `hCounterIc` has length `11`. -/
@[simp, grind =]
theorem length_hCounterIc : hCounterIc.length = 11 := by decide

/-- Even with the repaired `b₂ = 2` and `b₄ = -2` offsets in `hFamilyFIc` and `hFamilyGIc`, on
`(K, b₀, b₁, b₂, b₄, af, ag, m) = (12, 11, 14, 2, -2, 4, 1, 1)`, `hCounterIc` satisfies every
parameter assumption and single-point initial-condition constraint (including
`generateH hCounterIc 10 = some 5` and extracted Golomb initial conditions `[0, 1]` and `[1, 1]`),
yet `generateH hCounterIc 12 = some 16 ≠ some 11` and `generateH hCounterIc 14 = none`
(`SeqDies (generateH hCounterIc)`). -/
theorem hCounterIc_conditions_and_refutation :
    hCounterIc.length = (12 - 1 : ℤ).toNat ∧
    generateH hCounterIc (12 + 2 - 11 : ℤ).toNat = some 4 ∧
    generateH hCounterIc (12 + 4 - 14 : ℤ).toNat = some 1 ∧
    (∃ u₁ u₂ : ℤ,
      generateH hCounterIc (12 + 3 - 11 : ℤ).toNat = some u₁ ∧
      generateH hCounterIc (12 + 3 - 14 : ℤ).toNat = some u₂ ∧ u₁ + u₂ = 5 * 1) ∧
    (∀ i : ℤ, 1 ≤ i → i ≤ 1 →
      generateH hCounterIc (12 - 5 * i).toNat = some (11 - 5 * i)) ∧
    (∀ i : ℤ, 1 ≤ i → i ≤ 1 →
      generateH hCounterIc (12 + 1 - 5 * i).toNat = some (14 - 5 * i)) ∧
    generateH hCounterIc (12 - 2 : ℤ).toNat = some (5 * 1) ∧
    hFamilyFIc 12 2 hCounterIc = [0, 1] ∧
    hFamilyGIc 12 (-2) hCounterIc = [1, 1] ∧
    generateH hCounterIc 12 = some 16 ∧
    generateH hCounterIc 12 ≠ some 11 ∧
    generateH hCounterIc 13 = some 14 ∧
    generateH hCounterIc 14 = none ∧
    SeqDies (generateH hCounterIc) := by
  have h1 : generateH hCounterIc 1 = some 3 := evalH_init (by decide) (by decide) rfl
  have h2 : generateH hCounterIc 2 = some 1 := evalH_init (by decide) (by decide) rfl
  have h3 : generateH hCounterIc 3 = some 4 := evalH_init (by decide) (by decide) rfl
  have h4 : generateH hCounterIc 4 = some 2 := evalH_init (by decide) (by decide) rfl
  have h5 : generateH hCounterIc 5 = some 10 := evalH_init (by decide) (by decide) rfl
  have h7 : generateH hCounterIc 7 = some 6 := evalH_init (by decide) (by decide) rfl
  have h8 : generateH hCounterIc 8 = some 9 := evalH_init (by decide) (by decide) rfl
  have h9 : generateH hCounterIc 9 = some 7 := evalH_init (by decide) (by decide) rfl
  have h10 : generateH hCounterIc 10 = some 5 := evalH_init (by decide) (by decide) rfl
  have h11 : generateH hCounterIc 11 = some 3 := evalH_init (by decide) (by decide) rfl
  have h12 : generateH hCounterIc 12 = some 16 :=
    evalH_step (by decide) (by omega) rfl rfl h10 h9
      (by omega) (by omega) (by omega) (by omega) rfl rfl h7 h5 (by omega)
  have h13 : generateH hCounterIc 13 = some 14 :=
    evalH_step (by decide) (by omega) rfl rfl h11 h10
      (by omega) (by omega) (by omega) (by omega) rfl rfl h10 h8 (by omega)
  have h14 : generateH hCounterIc 14 = none :=
    generateH_eq_none_of_bad_spot (by decide) h12 h11 (by omega)
  have hr2 : List.range ((12 + 1 : ℤ) / 5).toNat = [0, 1] := by decide
  refine ⟨by decide, h3, h2, ⟨2, 3, h4, h1, by omega⟩, ?_, ?_, h10, ?_, ?_,
    h12, by rw [h12]; decide, h13, h14, (seqDies_def _).2 ⟨14, by omega, h14⟩⟩
  · intro i hi1 hi_hi
    have hi : i = 1 := by omega
    subst hi
    exact h7
  · intro i hi1 hi_hi
    have hi : i = 1 := by omega
    subst hi
    exact h8
  · rw [hFamilyFIc, hr2, hCounterIc]; norm_num
  · rw [hFamilyGIc, hr2, hCounterIc]; norm_num

end Papers.arxiv_2002_03396

end
