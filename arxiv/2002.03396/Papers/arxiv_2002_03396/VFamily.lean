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
import Mathlib.Tactic.Ring

/-!
# Solutions to Hofstadter's $V$-Recurrence

This module formalizes under standard Lean axioms the period-$5$ constant/linear interleaved
solutions and the infinite family of Golomb-interleaved solutions to Hofstadter's $V$-recurrence
$V(n) = V(n - V(n - 1)) + V(n - V(n - 4))$ from Section 3 of Altug Alkan, Nathan Fox, Orhan Ozgur
Aybar, and Zehra Akdeniz, "On Some Solutions to Hofstadter's $V$-Recurrence" (`arXiv:2002.03396v1`).

## Main declarations

- `Papers.arxiv_2002_03396.tabIcv1`, `Papers.arxiv_2002_03396.tabIcv2`,
  `Papers.arxiv_2002_03396.tabIcv3`, `Papers.arxiv_2002_03396.tabIcv4`, together with
  `Papers.arxiv_2002_03396.tabIcv1_closedForm`, `Papers.arxiv_2002_03396.tabIcv1_isInfinite`,
  `Papers.arxiv_2002_03396.tabIcv2_closedForm`, `Papers.arxiv_2002_03396.tabIcv2_isInfinite`,
  `Papers.arxiv_2002_03396.tabIcv3_closedForm`, `Papers.arxiv_2002_03396.tabIcv3_isInfinite`,
  `Papers.arxiv_2002_03396.tabIcv4_closedForm`, and
  `Papers.arxiv_2002_03396.tabIcv4_isInfinite`: representative initial conditions and exact
  eventual period-$5$ closed forms for the four constant/linear interleaved $V$-families.
- `Papers.arxiv_2002_03396.vFamilyFIc`, `Papers.arxiv_2002_03396.vFamilyGIc`,
  `Papers.arxiv_2002_03396.length_vFamilyFIc`, `Papers.arxiv_2002_03396.length_vFamilyGIc`,
  `Papers.arxiv_2002_03396.getElem?_vFamilyFIc`, and
  `Papers.arxiv_2002_03396.getElem?_vFamilyGIc`: extraction of the rational Golomb-system
  initial condition lists from an initial segment of $V_G$.
- `Papers.arxiv_2002_03396.thm_infv`, `Papers.arxiv_2002_03396.thm_infv_single`, and
  `Papers.arxiv_2002_03396.thm_infv_golomb_drift`: the infinite family of period-$5$
  Golomb-interleaved solutions to the $V$-recurrence, its $r_3 = 1$ specialization, and positive
  net drift $d_f + d_g > 0$ of the associated Golomb-like system.
- `Papers.arxiv_2002_03396.vCounterIc`,
  `Papers.arxiv_2002_03396.vCounterIc_conditions_and_refutation`,
  `Papers.arxiv_2002_03396.vSignCounterIc`, and
  `Papers.arxiv_2002_03396.counterexample_thm_infv_sign_offset`: concrete counterexamples
  witnessing the statement discrepancies in the unamended formulation of the infinite-family
  theorem.

## Source correspondence

- `AANFOOAZA_Vpaper.tex`, Section 3, Table 4 (,
  lines 499-509): representative initial conditions for the four period-$5$ constant/linear
  solution families of the $V$-recurrence.
- `AANFOOAZA_Vpaper.tex`, Section 3.2, Theorem 1
  (, lines 652-789): general infinite family of period-$5$ Golomb-interleaved
  solutions to the $V$-recurrence.

## Formalization Notes

In `arXiv:2002.03396v1`, Section 3.2, Theorem 1 (, lines 675-704) exhibits three
indexing and sign discrepancies relative to its proof and its applications in Propositions 4 and 5:

1. **1-based Golomb index shift**: Item 7 supplies $n_0 = \lfloor (K - 1) / 5 \rfloor$ initial
   terms to the 1-indexed sequences $f$ and $g$ (occupying indices $1, \dots, n_0$), so the term
   governing $V_G(K + 5k)$ and $V_G(K + 5k + 1)$ for $k \ge 0$ is $f(k + n_0 + 1)$ and
   $g(k + n_0 + 1)$ rather than $f(k)$ and $g(k)$.
2. **Earlier residue-$K+3$ constant terms**: Item 5 only constrains $V_G(K - 2) = 5m$ ($i = 1$),
   whereas for $n_0 \ge 2$ the parent index $K + 5(k - g(k + n_0 + 1) - c_f) + 3$ (and its $f$
   counterpart) can land on earlier initial-condition indices $K + 3 - 5i$ with $2 \le i \le r_3$.
   `vCounterIc` and `vCounterIc_conditions_and_refutation` exhibit a concrete 21-term initial
   condition for $(K, b_0, b_1, b_2, b_4, a_f, a_g, m) = (22, 1, -1, 17, 23, 2, 8, 2)$ satisfying
   all unamended hypotheses with $V_G(20) = 10$ while $V_G(10) = 15$, causing $V_G(24) = 22 \ne 17$.
3. **Sign of $c_f$ and $c_g$ in Item 7 bounds**: Item 7 writes $f(n) \le n + (b_0 - 1) / 5$ and
   $g(n - 1), g(n) \le n + (b_1 + 1) / 5$, whereas positivity of the Golomb parent indices
   $n - g(n - 1) - (b_1 + 1) / 5 \ge 1$ and $n - f(n) - (b_0 - 1) / 5 \ge 1$ requires subtracting
   $c_f = (b_1 + 1) / 5$ and $c_g = (b_0 - 1) / 5$ (and bounding below by $-c_g$ and $1 - c_f$).
   `vSignCounterIc` and `counterexample_thm_infv_sign_offset` witness this at $(K, b_0, b_1) =
   (10, 6, 4)$ where $g(1) = 1 \le 2 + 1$ yet $f(2)$ is undefined at parent index $2 - 1 - 1 = 0$.

`thm_infv` and `thm_infv_single` formalize the repaired statement (and omit the three unused
parameter assumptions $b_2 \equiv 2 \pmod{5}$, $b_4 \equiv 3 \pmod{5}$, and $a_f + a_g > 0$ from
the inductive step, recording $d_f + d_g > 0$ separately in `thm_infv_golomb_drift`).
-/

public section

namespace Papers.arxiv_2002_03396

/-! ### Private evaluation and liveness helpers -/

private lemma list_getD_eq_getElem :
    ∀ (l : List ℤ) (i : ℕ) (hi : i < l.length), l.getD i 0 = l[i]
  | [], _, hi => by simp at hi
  | _ :: _, 0, _ => rfl
  | _ :: tl, i + 1, hi => list_getD_eq_getElem tl i (by simpa using hi)

private lemma generateV_ic {ic : List ℤ} {n : ℕ} {v : ℤ}
    (hn1 : 1 ≤ n) (hn : n ≤ ic.length) (h : ic[n - 1]? = some v) :
    generateV ic n = some v := by
  rw [generateV_of_le_length ic hn1 hn, h]

private lemma generateV_step_at {ic : List ℤ} {n m₁ m₂ q₁ q₂ : ℕ} {v₁ v₂ u₁ u₂ val : ℤ}
    (hlen : ic.length < n) (hn : 4 < n)
    (hm₁ : n - 1 = m₁) (hm₂ : n - 4 = m₂)
    (hv₁ : generateV ic m₁ = some v₁) (hv₂ : generateV ic m₂ = some v₂)
    (hq₁ : 1 ≤ q₁ ∧ q₁ < n ∧ (q₁ : ℤ) = (n : ℤ) - v₁)
    (hq₂ : 1 ≤ q₂ ∧ q₂ < n ∧ (q₂ : ℤ) = (n : ℤ) - v₂)
    (hu₁ : generateV ic q₁ = some u₁) (hu₂ : generateV ic q₂ = some u₂)
    (hsum : u₁ + u₂ = val) :
    generateV ic n = some val := by
  have ht₁ : ((n : ℤ) - v₁).toNat = q₁ := by omega
  have ht₂ : ((n : ℤ) - v₂).toNat = q₂ := by omega
  rw [← hsum]
  exact generateV_eq_some_of_step hlen hn (hm₁ ▸ hv₁) (hm₂ ▸ hv₂)
    (by omega) (by omega) (by omega) (by omega) (ht₁ ▸ hu₁) (ht₂ ▸ hu₂)

private lemma isInfiniteSeq_of_eventually {ic : List ℤ} {N : ℕ}
    (hle : N ≤ ic.length + 1)
    (hafter : ∀ n : ℕ, N ≤ n → ∃ v : ℤ, generateV ic n = some v) :
    IsInfiniteSeq (generateV ic) := by
  rw [isInfiniteSeq_iff]
  intro n hn1
  by_cases hn : n ≤ ic.length
  · exact ⟨ic[n - 1]'(by omega), generateV_eq_some_getElem ic hn1 hn⟩
  · exact hafter n (by omega)

private lemma isInfiniteSeq_of_period5 {ic : List ℤ} {k₀ : ℕ}
    (hle : 5 * k₀ ≤ ic.length + 1)
    (hblk : ∀ k : ℕ, k₀ ≤ k →
      (∃ v₀ : ℤ, generateV ic (5 * k) = some v₀) ∧
      (∃ v₁ : ℤ, generateV ic (5 * k + 1) = some v₁) ∧
      (∃ v₂ : ℤ, generateV ic (5 * k + 2) = some v₂) ∧
      (∃ v₃ : ℤ, generateV ic (5 * k + 3) = some v₃) ∧
      (∃ v₄ : ℤ, generateV ic (5 * k + 4) = some v₄)) :
    IsInfiniteSeq (generateV ic) := by
  refine isInfiniteSeq_of_eventually hle fun n hn => ?_
  have hk : k₀ ≤ n / 5 := by omega
  obtain ⟨h0, h1, h2, h3, h4⟩ := hblk (n / 5) hk
  have hmod : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases hmod with hr | hr | hr | hr | hr
  · rwa [show n = 5 * (n / 5) by omega]
  · rwa [show n = 5 * (n / 5) + 1 by omega]
  · rwa [show n = 5 * (n / 5) + 2 by omega]
  · rwa [show n = 5 * (n / 5) + 3 by omega]
  · rwa [show n = 5 * (n / 5) + 4 by omega]

/-! ### Period-5 constant/linear interleaved solutions -/

/-- Representative initial condition list `[5, 4, 0, 0, 0, 5, 0, 5, 5, 1, 5, 4]` for the
`C,C,C,L,L` period-$5$ solution family of Hofstadter's $V$-recurrence. -/
def tabIcv1 : List ℤ := [5, 4, 0, 0, 0, 5, 0, 5, 5, 1, 5, 4]

/-- Unfolding identity for `tabIcv1`. -/
theorem tabIcv1_def : tabIcv1 = [5, 4, 0, 0, 0, 5, 0, 5, 5, 1, 5, 4] := by rfl

/-- `tabIcv1` has length `12`. -/
@[simp, grind =]
theorem length_tabIcv1 : tabIcv1.length = 12 := by decide

/-- Representative initial condition list `[4, 0, 5, -2, 1, 3, -3, 5, 3, 0, 4, 10, 5, 8]` for the
`C,C,L,C,L` period-$5$ solution family of Hofstadter's $V$-recurrence. -/
def tabIcv2 : List ℤ := [4, 0, 5, -2, 1, 3, -3, 5, 3, 0, 4, 10, 5, 8]

/-- Unfolding identity for `tabIcv2`. -/
theorem tabIcv2_def : tabIcv2 = [4, 0, 5, -2, 1, 3, -3, 5, 3, 0, 4, 10, 5, 8] := by rfl

/-- `tabIcv2` has length `14`. -/
@[simp, grind =]
theorem length_tabIcv2 : tabIcv2.length = 14 := by decide

/-- Representative initial condition list for the first `C,L,C,L,L` period-$5$ solution family of
Hofstadter's $V$-recurrence (with constant residues $8 \equiv 3$ and $14 \equiv 4 \pmod{5}$). -/
def tabIcv3 : List ℤ :=
  [0, 14, -4, -7, 8, 5, 14, -2, -2, 8, 0, 0, 6, 3, 18, 15, 14, 11, 8, 8, 20, 14, 16, 13, 8, 25]

/-- Unfolding identity for `tabIcv3`. -/
theorem tabIcv3_def :
    tabIcv3 =
      [0, 14, -4, -7, 8, 5, 14, -2, -2, 8, 0, 0, 6, 3, 18, 15, 14, 11, 8, 8, 20, 14, 16, 13, 8,
        25] := by
  rfl

/-- `tabIcv3` has length `26`. -/
@[simp, grind =]
theorem length_tabIcv3 : tabIcv3.length = 26 := by decide

/-- Representative initial condition list for the second `C,L,C,L,L` period-$5$ solution family of
Hofstadter's $V$-recurrence (with constant residues $11 \equiv 1$ and $2 \equiv 2 \pmod{5}$). -/
def tabIcv4 : List ℤ := [0, 2, -2, -6, 11, 6, 2, 3, 0, 11, 0, 2, 8, -2, 11, 15, 2, 13]

/-- Unfolding identity for `tabIcv4`. -/
theorem tabIcv4_def :
    tabIcv4 = [0, 2, -2, -6, 11, 6, 2, 3, 0, 11, 0, 2, 8, -2, 11, 15, 2, 13] := by rfl

/-- `tabIcv4` has length `18`. -/
@[simp, grind =]
theorem length_tabIcv4 : tabIcv4.length = 18 := by decide

/-- Exact eventual period-$5$ closed form of `generateV tabIcv1` for all `k ≥ 2`. -/
theorem tabIcv1_closedForm {k : ℕ} (hk : 2 ≤ k) :
    generateV tabIcv1 (5 * k) = some 1 ∧
    generateV tabIcv1 (5 * k + 1) = some 5 ∧
    generateV tabIcv1 (5 * k + 2) = some 4 ∧
    generateV tabIcv1 (5 * k + 3) = some (5 * (k : ℤ)) ∧
    generateV tabIcv1 (5 * k + 4) = some (5 * (k : ℤ)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hlen : tabIcv1.length = 12 := rfl
    have hm4 : ∀ m : ℕ, 1 ≤ m → m < k →
        generateV tabIcv1 (5 * m + 4) = some (5 * (m : ℤ)) := fun m hm1 hmk => by
      rcases eq_or_lt_of_le hm1 with rfl | hm2
      · exact generateV_ic (by omega) (by omega) rfl
      · exact (ih m hmk hm2).2.2.2.2
    have h0 : generateV tabIcv1 (5 * k) = some 1 := by
      rcases eq_or_lt_of_le hk with rfl | hk3
      · exact generateV_ic (by omega) (by omega) rfl
      · exact generateV_step_at (by omega) (by omega) (m₁ := 5 * (k - 1) + 4)
          (m₂ := 5 * (k - 1) + 1) (by omega) (by omega)
          (hm4 (k - 1) (by omega) (by omega)) ((ih (k - 1) (by omega) (by omega)).2.1)
          (q₁ := 5) (q₂ := 5 * (k - 1)) (by omega) (by omega)
          (generateV_ic (by omega) (by omega) rfl) ((ih (k - 1) (by omega) (by omega)).1)
          (by omega)
    have h1 : generateV tabIcv1 (5 * k + 1) = some 5 := by
      rcases eq_or_lt_of_le hk with rfl | hk3
      · exact generateV_ic (by omega) (by omega) rfl
      · exact generateV_step_at (by omega) (by omega) (m₁ := 5 * k) (m₂ := 5 * (k - 1) + 2)
          (by omega) (by omega) h0 ((ih (k - 1) (by omega) (by omega)).2.2.1)
          (q₁ := 5 * k) (q₂ := 5 * (k - 1) + 2) (by omega) (by omega)
          h0 ((ih (k - 1) (by omega) (by omega)).2.2.1) (by omega)
    have h2 : generateV tabIcv1 (5 * k + 2) = some 4 := by
      rcases eq_or_lt_of_le hk with rfl | hk3
      · exact generateV_ic (by omega) (by omega) rfl
      · exact generateV_step_at (by omega) (by omega) (m₁ := 5 * k + 1) (m₂ := 5 * (k - 1) + 3)
          (by omega) (by omega) h1 ((ih (k - 1) (by omega) (by omega)).2.2.2.1)
          (q₁ := 5 * (k - 1) + 2) (q₂ := 7) (by omega) (by omega)
          ((ih (k - 1) (by omega) (by omega)).2.2.1) (generateV_ic (by omega) (by omega) rfl)
          (by omega)
    have h3 : generateV tabIcv1 (5 * k + 3) = some (5 * (k : ℤ)) :=
      generateV_step_at (by omega) (by omega) (m₁ := 5 * k + 2) (m₂ := 5 * (k - 1) + 4)
        (by omega) (by omega) h2 (hm4 (k - 1) (by omega) (by omega))
        (q₁ := 5 * (k - 1) + 4) (q₂ := 8) (by omega) (by omega)
        (hm4 (k - 1) (by omega) (by omega)) (generateV_ic (by omega) (by omega) rfl) (by omega)
    have h4 : generateV tabIcv1 (5 * k + 4) = some (5 * (k : ℤ)) :=
      generateV_step_at (by omega) (by omega) (m₁ := 5 * k + 3) (m₂ := 5 * k)
        (by omega) (by omega) h3 h0 (q₁ := 4) (q₂ := 5 * k + 3) (by omega) (by omega)
        (generateV_ic (by omega) (by omega) rfl) h3 (by omega)
    exact ⟨h0, h1, h2, h3, h4⟩

/-- The sequence generated from `tabIcv1` lives forever. -/
theorem tabIcv1_isInfinite : IsInfiniteSeq (generateV tabIcv1) :=
  isInfiniteSeq_of_period5 (k₀ := 2) (by decide) fun k hk => by
    obtain ⟨h0, h1, h2, h3, h4⟩ := tabIcv1_closedForm hk
    exact ⟨⟨_, h0⟩, ⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, ⟨_, h4⟩⟩

/-- Exact eventual period-$5$ closed form of `generateV tabIcv2` for all `k ≥ 3`. -/
theorem tabIcv2_closedForm {k : ℕ} (hk : 3 ≤ k) :
    generateV tabIcv2 (5 * k) = some 1 ∧
    generateV tabIcv2 (5 * k + 1) = some 4 ∧
    generateV tabIcv2 (5 * k + 2) = some (5 * (k : ℤ)) ∧
    generateV tabIcv2 (5 * k + 3) = some 5 ∧
    generateV tabIcv2 (5 * k + 4) = some (5 * (k : ℤ) - 2) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hlen : tabIcv2.length = 14 := rfl
    have hm : ∀ m : ℕ, 2 ≤ m → m < k →
        generateV tabIcv2 (5 * m + 1) = some 4 ∧
        generateV tabIcv2 (5 * m + 2) = some (5 * (m : ℤ)) ∧
        generateV tabIcv2 (5 * m + 3) = some 5 ∧
        generateV tabIcv2 (5 * m + 4) = some (5 * (m : ℤ) - 2) := fun m hm2 hmk => by
      rcases eq_or_lt_of_le hm2 with rfl | hm3
      · exact ⟨generateV_ic (by omega) (by omega) rfl, generateV_ic (by omega) (by omega) rfl,
          generateV_ic (by omega) (by omega) rfl, generateV_ic (by omega) (by omega) rfl⟩
      · exact (ih m hmk hm3).2
    obtain ⟨hm1, hm2, hm3, hm4⟩ := hm (k - 1) (by omega) (by omega)
    have h0 : generateV tabIcv2 (5 * k) = some 1 :=
      generateV_step_at (by omega) (by omega) (m₁ := 5 * (k - 1) + 4) (m₂ := 5 * (k - 1) + 1)
        (by omega) (by omega) hm4 hm1 (q₁ := 7) (q₂ := 5 * (k - 1) + 1) (by omega) (by omega)
        (generateV_ic (by omega) (by omega) rfl) hm1 (by omega)
    have h1 : generateV tabIcv2 (5 * k + 1) = some 4 :=
      generateV_step_at (by omega) (by omega) (m₁ := 5 * k) (m₂ := 5 * (k - 1) + 2)
        (by omega) (by omega) h0 hm2 (q₁ := 5 * k) (q₂ := 6) (by omega) (by omega)
        h0 (generateV_ic (by omega) (by omega) rfl) (by omega)
    have h2 : generateV tabIcv2 (5 * k + 2) = some (5 * (k : ℤ)) :=
      generateV_step_at (by omega) (by omega) (m₁ := 5 * k + 1) (m₂ := 5 * (k - 1) + 3)
        (by omega) (by omega) h1 hm3 (q₁ := 5 * (k - 1) + 3) (q₂ := 5 * (k - 1) + 2)
        (by omega) (by omega) hm3 hm2 (by omega)
    have h3 : generateV tabIcv2 (5 * k + 3) = some 5 :=
      generateV_step_at (by omega) (by omega) (m₁ := 5 * k + 2) (m₂ := 5 * (k - 1) + 4)
        (by omega) (by omega) h2 hm4 (q₁ := 3) (q₂ := 10) (by omega) (by omega)
        (generateV_ic (by omega) (by omega) rfl) (generateV_ic (by omega) (by omega) rfl)
        (by omega)
    have h4 : generateV tabIcv2 (5 * k + 4) = some (5 * (k : ℤ) - 2) :=
      generateV_step_at (by omega) (by omega) (m₁ := 5 * k + 3) (m₂ := 5 * k)
        (by omega) (by omega) h3 h0 (q₁ := 5 * (k - 1) + 4) (q₂ := 5 * k + 3)
        (by omega) (by omega) hm4 h3 (by omega)
    exact ⟨h0, h1, h2, h3, h4⟩

/-- The sequence generated from `tabIcv2` lives forever. -/
theorem tabIcv2_isInfinite : IsInfiniteSeq (generateV tabIcv2) :=
  isInfiniteSeq_of_period5 (k₀ := 3) (by decide) fun k hk => by
    obtain ⟨h0, h1, h2, h3, h4⟩ := tabIcv2_closedForm hk
    exact ⟨⟨_, h0⟩, ⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, ⟨_, h4⟩⟩

/-- Exact eventual period-$5$ closed form of `generateV tabIcv3` for all `k ≥ 4`. -/
theorem tabIcv3_closedForm {k : ℕ} (hk : 4 ≤ k) :
    generateV tabIcv3 (5 * k) = some 8 ∧
    generateV tabIcv3 (5 * k + 1) = some (5 * (k : ℤ)) ∧
    generateV tabIcv3 (5 * k + 2) = some 14 ∧
    generateV tabIcv3 (5 * k + 3) = some (5 * (k : ℤ) - 4) ∧
    generateV tabIcv3 (5 * k + 4) = some (5 * (k : ℤ) - 7) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hlen : tabIcv3.length = 26 := rfl
    rcases eq_or_lt_of_le hk with rfl | hk5
    · exact ⟨generateV_ic (by omega) (by omega) rfl, generateV_ic (by omega) (by omega) rfl,
        generateV_ic (by omega) (by omega) rfl, generateV_ic (by omega) (by omega) rfl,
        generateV_ic (by omega) (by omega) rfl⟩
    · have hm2 : ∀ m : ℕ, 3 ≤ m → m < k → generateV tabIcv3 (5 * m + 2) = some 14 :=
        fun m hm3 hmk => by
          rcases eq_or_lt_of_le hm3 with rfl | hm4
          · exact generateV_ic (by omega) (by omega) rfl
          · exact (ih m hmk hm4).2.2.1
      have hm4 : ∀ m : ℕ, 2 ≤ m → m < k →
          generateV tabIcv3 (5 * m + 4) = some (5 * (m : ℤ) - 7) := fun m hm2' hmk => by
        by_cases hlt : m < 4
        · have hcases : m = 2 ∨ m = 3 := by omega
          rcases hcases with rfl | rfl <;> exact generateV_ic (by omega) (by omega) rfl
        · exact (ih m hmk (by omega)).2.2.2.2
      obtain ⟨_, ih1, ih2, ih3, ih4⟩ := ih (k - 1) (by omega) (by omega)
      have h0 : generateV tabIcv3 (5 * k) = some 8 := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk5) with rfl | hk6
        · exact generateV_ic (by omega) (by omega) rfl
        · exact generateV_step_at (by omega) (by omega) (m₁ := 5 * (k - 1) + 4)
            (m₂ := 5 * (k - 1) + 1) (by omega) (by omega) ih4 ih1 (q₁ := 12) (q₂ := 5)
            (by omega) (by omega) (generateV_ic (by omega) (by omega) rfl)
            (generateV_ic (by omega) (by omega) rfl) (by omega)
      have h1 : generateV tabIcv3 (5 * k + 1) = some (5 * (k : ℤ)) := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk5) with rfl | hk6
        · exact generateV_ic (by omega) (by omega) rfl
        · exact generateV_step_at (by omega) (by omega) (m₁ := 5 * k) (m₂ := 5 * (k - 1) + 2)
            (by omega) (by omega) h0 ih2 (q₁ := 5 * (k - 2) + 3) (q₂ := 5 * (k - 3) + 2)
            (by omega) (by omega) ((ih (k - 2) (by omega) (by omega)).2.2.2.1)
            (hm2 (k - 3) (by omega) (by omega)) (by omega)
      have h2 : generateV tabIcv3 (5 * k + 2) = some 14 :=
        generateV_step_at (by omega) (by omega) (m₁ := 5 * k + 1) (m₂ := 5 * (k - 1) + 3)
          (by omega) (by omega) h1 ih3 (q₁ := 2) (q₂ := 11) (by omega) (by omega)
          (generateV_ic (by omega) (by omega) rfl) (generateV_ic (by omega) (by omega) rfl)
          (by omega)
      have h3 : generateV tabIcv3 (5 * k + 3) = some (5 * (k : ℤ) - 4) :=
        generateV_step_at (by omega) (by omega) (m₁ := 5 * k + 2) (m₂ := 5 * (k - 1) + 4)
          (by omega) (by omega) h2 ih4 (q₁ := 5 * (k - 3) + 4) (q₂ := 15) (by omega) (by omega)
          (hm4 (k - 3) (by omega) (by omega)) (generateV_ic (by omega) (by omega) rfl) (by omega)
      have h4 : generateV tabIcv3 (5 * k + 4) = some (5 * (k : ℤ) - 7) :=
        generateV_step_at (by omega) (by omega) (m₁ := 5 * k + 3) (m₂ := 5 * k)
          (by omega) (by omega) h3 h0 (q₁ := 8) (q₂ := 5 * (k - 1) + 1) (by omega) (by omega)
          (generateV_ic (by omega) (by omega) rfl) ih1 (by omega)
      exact ⟨h0, h1, h2, h3, h4⟩

/-- The sequence generated from `tabIcv3` lives forever. -/
theorem tabIcv3_isInfinite : IsInfiniteSeq (generateV tabIcv3) :=
  isInfiniteSeq_of_period5 (k₀ := 4) (by decide) fun k hk => by
    obtain ⟨h0, h1, h2, h3, h4⟩ := tabIcv3_closedForm hk
    exact ⟨⟨_, h0⟩, ⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, ⟨_, h4⟩⟩

/-- Exact eventual period-$5$ closed form of `generateV tabIcv4` for all `k ≥ 3`. -/
theorem tabIcv4_closedForm {k : ℕ} (hk : 3 ≤ k) :
    generateV tabIcv4 (5 * k) = some 11 ∧
    generateV tabIcv4 (5 * k + 1) = some (5 * (k : ℤ)) ∧
    generateV tabIcv4 (5 * k + 2) = some 2 ∧
    generateV tabIcv4 (5 * k + 3) = some (5 * (k : ℤ) - 2) ∧
    generateV tabIcv4 (5 * k + 4) = some (5 * (k : ℤ) - 6) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hlen : tabIcv4.length = 18 := rfl
    have hm0 : ∀ m : ℕ, 1 ≤ m → m < k → generateV tabIcv4 (5 * m) = some 11 := fun m hm1 hmk => by
      by_cases hlt : m < 3
      · have hcases : m = 1 ∨ m = 2 := by omega
        rcases hcases with rfl | rfl <;> exact generateV_ic (by omega) (by omega) rfl
      · exact (ih m hmk (by omega)).1
    have hm3 : ∀ m : ℕ, 1 ≤ m → m < k →
        generateV tabIcv4 (5 * m + 3) = some (5 * (m : ℤ) - 2) := fun m hm1 hmk => by
      by_cases hlt : m < 3
      · have hcases : m = 1 ∨ m = 2 := by omega
        rcases hcases with rfl | rfl <;> exact generateV_ic (by omega) (by omega) rfl
      · exact (ih m hmk (by omega)).2.2.2.1
    have h0123 :
        generateV tabIcv4 (5 * k) = some 11 ∧
        generateV tabIcv4 (5 * k + 1) = some (5 * (k : ℤ)) ∧
        generateV tabIcv4 (5 * k + 2) = some 2 ∧
        generateV tabIcv4 (5 * k + 3) = some (5 * (k : ℤ) - 2) := by
      rcases eq_or_lt_of_le hk with rfl | hk4
      · exact ⟨generateV_ic (by omega) (by omega) rfl, generateV_ic (by omega) (by omega) rfl,
          generateV_ic (by omega) (by omega) rfl, generateV_ic (by omega) (by omega) rfl⟩
      · obtain ⟨_, ih1, ih2, ih3, ih4⟩ := ih (k - 1) (by omega) (by omega)
        have h0 : generateV tabIcv4 (5 * k) = some 11 :=
          generateV_step_at (by omega) (by omega) (m₁ := 5 * (k - 1) + 4) (m₂ := 5 * (k - 1) + 1)
            (by omega) (by omega) ih4 ih1 (q₁ := 11) (q₂ := 5) (by omega) (by omega)
            (generateV_ic (by omega) (by omega) rfl) (generateV_ic (by omega) (by omega) rfl)
            (by omega)
        have h1 : generateV tabIcv4 (5 * k + 1) = some (5 * (k : ℤ)) :=
          generateV_step_at (by omega) (by omega) (m₁ := 5 * k) (m₂ := 5 * (k - 1) + 2)
            (by omega) (by omega) h0 ih2 (q₁ := 5 * (k - 2)) (q₂ := 5 * (k - 1) + 4)
            (by omega) (by omega) (hm0 (k - 2) (by omega) (by omega)) ih4 (by omega)
        have h2 : generateV tabIcv4 (5 * k + 2) = some 2 :=
          generateV_step_at (by omega) (by omega) (m₁ := 5 * k + 1) (m₂ := 5 * (k - 1) + 3)
            (by omega) (by omega) h1 ih3 (q₁ := 2) (q₂ := 9) (by omega) (by omega)
            (generateV_ic (by omega) (by omega) rfl) (generateV_ic (by omega) (by omega) rfl)
            (by omega)
        have h3 : generateV tabIcv4 (5 * k + 3) = some (5 * (k : ℤ) - 2) :=
          generateV_step_at (by omega) (by omega) (m₁ := 5 * k + 2) (m₂ := 5 * (k - 1) + 4)
            (by omega) (by omega) h2 ih4 (q₁ := 5 * k + 1) (q₂ := 14) (by omega) (by omega)
            h1 (generateV_ic (by omega) (by omega) rfl) (by omega)
        exact ⟨h0, h1, h2, h3⟩
    obtain ⟨h0, h1, h2, h3⟩ := h0123
    have h4 : generateV tabIcv4 (5 * k + 4) = some (5 * (k : ℤ) - 6) :=
      generateV_step_at (by omega) (by omega) (m₁ := 5 * k + 3) (m₂ := 5 * k)
        (by omega) (by omega) h3 h0 (q₁ := 6) (q₂ := 5 * (k - 2) + 3) (by omega) (by omega)
        (generateV_ic (by omega) (by omega) rfl) (hm3 (k - 2) (by omega) (by omega)) (by omega)
    exact ⟨h0, h1, h2, h3, h4⟩

/-- The sequence generated from `tabIcv4` lives forever. -/
theorem tabIcv4_isInfinite : IsInfiniteSeq (generateV tabIcv4) :=
  isInfiniteSeq_of_period5 (k₀ := 3) (by decide) fun k hk => by
    obtain ⟨h0, h1, h2, h3, h4⟩ := tabIcv4_closedForm hk
    exact ⟨⟨_, h0⟩, ⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, ⟨_, h4⟩⟩

/-! ### Infinite family of Golomb-interleaved solutions to the $V$-recurrence -/

/-- Rational initial condition list extracted for the first Golomb-like component $f$ from the
terms of `ic` at 1-based indices $K - 5 n_0, K - 5 (n_0 - 1), \dots, K - 5$, where
$n_0 = \lfloor (K - 1) / 5 \rfloor$. -/
def vFamilyFIc (K b₀ : ℤ) (ic : List ℤ) : List ℚ :=
  (List.range ((K - 1) / 5).toNat).map fun (j : ℕ) =>
    (((ic.getD ((K - 5 * (((K - 1) / 5) - (j : ℤ))).toNat - 1) 0) - b₀ : ℤ) : ℚ) / 5

/-- Rational initial condition list extracted for the second Golomb-like component $g$ from the
terms of `ic` at 1-based indices $K - 5 n_0 + 1, K - 5 (n_0 - 1) + 1, \dots, K - 4$, where
$n_0 = \lfloor (K - 1) / 5 \rfloor$. -/
def vFamilyGIc (K b₁ : ℤ) (ic : List ℤ) : List ℚ :=
  (List.range ((K - 1) / 5).toNat).map fun (j : ℕ) =>
    (((ic.getD ((K - 5 * (((K - 1) / 5) - (j : ℤ)) + 1).toNat - 1) 0) - b₁ : ℤ) : ℚ) / 5

/-- Unfolding identity for `vFamilyFIc`. -/
theorem vFamilyFIc_def (K b₀ : ℤ) (ic : List ℤ) :
    vFamilyFIc K b₀ ic =
      (List.range ((K - 1) / 5).toNat).map fun (j : ℕ) =>
        (((ic.getD ((K - 5 * (((K - 1) / 5) - (j : ℤ))).toNat - 1) 0) - b₀ : ℤ) : ℚ) / 5 := by
  rfl

/-- Unfolding identity for `vFamilyGIc`. -/
theorem vFamilyGIc_def (K b₁ : ℤ) (ic : List ℤ) :
    vFamilyGIc K b₁ ic =
      (List.range ((K - 1) / 5).toNat).map fun (j : ℕ) =>
        (((ic.getD ((K - 5 * (((K - 1) / 5) - (j : ℤ)) + 1).toNat - 1) 0) - b₁ : ℤ) : ℚ) /
          5 := by
  rfl

/-- Length of `vFamilyFIc K b₀ ic`. -/
@[simp] theorem length_vFamilyFIc (K b₀ : ℤ) (ic : List ℤ) :
    (vFamilyFIc K b₀ ic).length = ((K - 1) / 5).toNat := by
  simp [vFamilyFIc]

/-- Length of `vFamilyGIc K b₁ ic`. -/
@[simp] theorem length_vFamilyGIc (K b₁ : ℤ) (ic : List ℤ) :
    (vFamilyGIc K b₁ ic).length = ((K - 1) / 5).toNat := by
  simp [vFamilyGIc]

/-- Lookup characterization connecting `(vFamilyFIc K b₀ ic)[j]?` to `generateV ic` when
`ic.length = (K - 1).toNat` (note that `j < ((K - 1) / 5).toNat` already forces `6 ≤ K`). -/
theorem getElem?_vFamilyFIc {K b₀ : ℤ} {ic : List ℤ} {j : ℕ}
    (hic : ic.length = (K - 1).toNat) (hj : j < ((K - 1) / 5).toNat) :
    ∃ v : ℤ,
      generateV ic (K - 5 * (((K - 1) / 5) - (j : ℤ))).toNat = some v ∧
      (vFamilyFIc K b₀ ic)[j]? = some ((((v - b₀ : ℤ) : ℚ) / 5)) := by
  let idx : ℕ := (K - 5 * (((K - 1) / 5) - (j : ℤ))).toNat
  have hidx1 : 1 ≤ idx := by omega
  have hidx_le : idx ≤ ic.length := by omega
  refine ⟨ic[idx - 1]'(by omega), generateV_eq_some_getElem ic hidx1 hidx_le, ?_⟩
  rw [vFamilyFIc, List.getElem?_map, List.getElem?_range hj, Option.map_some,
    Option.some.injEq, list_getD_eq_getElem ic (idx - 1) (by omega)]

/-- Lookup characterization connecting `(vFamilyGIc K b₁ ic)[j]?` to `generateV ic` when
`ic.length = (K - 1).toNat` (note that `j < ((K - 1) / 5).toNat` already forces `6 ≤ K`). -/
theorem getElem?_vFamilyGIc {K b₁ : ℤ} {ic : List ℤ} {j : ℕ}
    (hic : ic.length = (K - 1).toNat) (hj : j < ((K - 1) / 5).toNat) :
    ∃ v : ℤ,
      generateV ic (K - 5 * (((K - 1) / 5) - (j : ℤ)) + 1).toNat = some v ∧
      (vFamilyGIc K b₁ ic)[j]? = some ((((v - b₁ : ℤ) : ℚ) / 5)) := by
  let idx : ℕ := (K - 5 * (((K - 1) / 5) - (j : ℤ)) + 1).toNat
  have hidx1 : 1 ≤ idx := by omega
  have hidx_le : idx ≤ ic.length := by omega
  refine ⟨ic[idx - 1]'(by omega), generateV_eq_some_getElem ic hidx1 hidx_le, ?_⟩
  rw [vFamilyGIc, List.getElem?_map, List.getElem?_range hj, Option.map_some,
    Option.some.injEq, list_getD_eq_getElem ic (idx - 1) (by omega)]

private lemma golombF_ic_to_generateV {K b₀ cf df cg dg : ℤ} {ic : List ℤ} {gIc : List ℚ}
    {t : ℕ} {z : ℤ} (hic : ic.length = (K - 1).toNat) (ht1 : 1 ≤ t)
    (ht : t ≤ ((K - 1) / 5).toNat)
    (hf : golombF cf df cg dg (vFamilyFIc K b₀ ic) gIc t = some (z : ℚ)) :
    generateV ic (K + 5 * ((t : ℤ) - ((K - 1) / 5) - 1)).toNat = some (5 * z + b₀) := by
  rw [golombF_of_le_length cf df cg dg _ gIc ht1 (by simpa using ht)] at hf
  obtain ⟨v, hv, hget⟩ := getElem?_vFamilyFIc (b₀ := b₀) hic (j := t - 1) (by omega)
  rw [hget, Option.some.injEq] at hf
  have hq : ((v - b₀ : ℤ) : ℚ) = ((5 * z : ℤ) : ℚ) := by push_cast at hf ⊢; linarith
  have hvz : v = 5 * z + b₀ := by
    have := Int.cast_inj.1 hq
    omega
  have hidx : (K - 5 * (((K - 1) / 5) - (((t - 1 : ℕ) : ℤ)))).toNat =
      (K + 5 * ((t : ℤ) - ((K - 1) / 5) - 1)).toNat := by
    congr 1; omega
  rw [← hidx, hv, hvz]

private lemma golombG_ic_to_generateV {K b₁ cf df cg dg : ℤ} {ic : List ℤ} {fIc : List ℚ}
    {t : ℕ} {z : ℤ} (hic : ic.length = (K - 1).toNat) (ht1 : 1 ≤ t)
    (ht : t ≤ ((K - 1) / 5).toNat)
    (hg : golombG cf df cg dg fIc (vFamilyGIc K b₁ ic) t = some (z : ℚ)) :
    generateV ic (K + 5 * ((t : ℤ) - ((K - 1) / 5) - 1) + 1).toNat = some (5 * z + b₁) := by
  rw [golombG_of_le_length cf df cg dg fIc _ ht1 (by simpa using ht)] at hg
  obtain ⟨v, hv, hget⟩ := getElem?_vFamilyGIc (b₁ := b₁) hic (j := t - 1) (by omega)
  rw [hget, Option.some.injEq] at hg
  have hq : ((v - b₁ : ℤ) : ℚ) = ((5 * z : ℤ) : ℚ) := by push_cast at hg ⊢; linarith
  have hvz : v = 5 * z + b₁ := by
    have := Int.cast_inj.1 hq
    omega
  have hidx : (K - 5 * (((K - 1) / 5) - (((t - 1 : ℕ) : ℤ))) + 1).toNat =
      (K + 5 * ((t : ℤ) - ((K - 1) / 5) - 1) + 1).toNat := by
    congr 1; omega
  rw [← hidx, hv, hvz]

/-- Positive net drift $d_f + d_g > 0$ of the Golomb-like system parameters
$d_f = (b_1 - b_0 + a_f) / 5$ and $d_g = (b_0 - b_1 + a_g) / 5$ under the congruence conditions
$b_0 \equiv 1$, $b_1 \equiv 4$, $a_f \equiv 2$, $a_g \equiv 3 \pmod{5}$ and $a_f + a_g > 0$. -/
theorem thm_infv_golomb_drift {b₀ b₁ af ag : ℤ}
    (hb₀ : b₀ % 5 = 1) (hb₁ : b₁ % 5 = 4)
    (haf : af % 5 = 2) (hag : ag % 5 = 3) (hafg : 0 < af + ag) :
    0 < (b₁ - b₀ + af) / 5 + (b₀ - b₁ + ag) / 5 := by
  omega

/-- Infinite family of period-$5$ Golomb-interleaved solutions to Hofstadter's $V$-recurrence
starting from index $K \ge 6$. Once `ic` satisfies the initial-condition hypotheses, the inductive
step does not require $b_2 \equiv 2 \pmod{5}$, $b_4 \equiv 3 \pmod{5}$, or $a_f + a_g > 0$ (which
are omitted here for generality; see `thm_infv_golomb_drift` for $d_f + d_g > 0$). -/
theorem thm_infv {K b₀ b₁ b₂ b₄ af ag m : ℤ} {ic : List ℤ}
    (hb₀ : b₀ % 5 = 1) (hb₁ : b₁ % 5 = 4)
    (hb₂_lo : 7 ≤ b₂) (hb₂_hi : b₂ < K + 3)
    (hb₄_lo : 8 ≤ b₄) (hb₄_hi : b₄ < K + 5)
    (haf : af % 5 = 2) (hag : ag % 5 = 3) (hm : 1 ≤ m)
    (hK : 6 ≤ K) (hmK : 5 * m ≤ K + 1) (hic : ic.length = (K - 1).toNat)
    (h1 : generateV ic (K + 5 - b₄).toNat = some af)
    (h2 : generateV ic (K + 6 - b₂).toNat = some ag)
    (h3 : ∃ u₁ u₂ : ℤ,
      generateV ic (K + 3 - b₂).toNat = some u₁ ∧
      generateV ic (K + 8 - b₄).toNat = some u₂ ∧ u₁ + u₂ = 5 * m)
    (h4 : ∀ i : ℤ, 1 ≤ i → i ≤ m → generateV ic (K + 2 - 5 * i).toNat = some (b₂ - 5 * i))
    (h6 : ∀ i : ℤ, 1 ≤ i → i ≤ m → generateV ic (K + 4 - 5 * i).toNat = some (b₄ - 5 * i))
    (h57 : ∃ r₃ : ℤ, 1 ≤ r₃ ∧ 5 * r₃ ≤ K + 2 ∧
      (∀ i : ℤ, 1 ≤ i → i ≤ r₃ → generateV ic (K + 3 - 5 * i).toNat = some (5 * m)) ∧
      (∀ n : ℕ, ((K - 1) / 5).toNat < n →
        ∃ fn gn1 gn : ℤ,
          golombF ((b₁ + 1) / 5) ((b₁ - b₀ + af) / 5) ((b₀ - 1) / 5) ((b₀ - b₁ + ag) / 5)
            (vFamilyFIc K b₀ ic) (vFamilyGIc K b₁ ic) n = some (fn : ℚ) ∧
          golombG ((b₁ + 1) / 5) ((b₁ - b₀ + af) / 5) ((b₀ - 1) / 5) ((b₀ - b₁ + ag) / 5)
            (vFamilyFIc K b₀ ic) (vFamilyGIc K b₁ ic) (n - 1) = some (gn1 : ℚ) ∧
          golombG ((b₁ + 1) / 5) ((b₁ - b₀ + af) / 5) ((b₀ - 1) / 5) ((b₀ - b₁ + ag) / 5)
            (vFamilyFIc K b₀ ic) (vFamilyGIc K b₁ ic) n = some (gn : ℚ) ∧
          -((b₀ - 1) / 5) ≤ fn ∧ fn ≤ (n : ℤ) - 1 - (b₀ - 1) / 5 ∧
          fn ≤ (n : ℤ) - 1 - (((K - 1) / 5).toNat : ℤ) + r₃ - (b₀ - 1) / 5 ∧
          1 - (b₁ + 1) / 5 ≤ gn1 ∧ gn1 ≤ (n : ℤ) - 1 - (b₁ + 1) / 5 ∧
          1 - (b₁ + 1) / 5 ≤ gn ∧
          gn ≤ (n : ℤ) - 1 - (((K - 1) / 5).toNat : ℤ) + r₃ - (b₁ + 1) / 5)) :
    IsInfiniteSeq (generateV ic) ∧
    ∀ k : ℕ, ∃ fk gk : ℤ,
      golombF ((b₁ + 1) / 5) ((b₁ - b₀ + af) / 5) ((b₀ - 1) / 5) ((b₀ - b₁ + ag) / 5)
        (vFamilyFIc K b₀ ic) (vFamilyGIc K b₁ ic) (k + ((K - 1) / 5).toNat + 1) =
          some (fk : ℚ) ∧
      golombG ((b₁ + 1) / 5) ((b₁ - b₀ + af) / 5) ((b₀ - 1) / 5) ((b₀ - b₁ + ag) / 5)
        (vFamilyFIc K b₀ ic) (vFamilyGIc K b₁ ic) (k + ((K - 1) / 5).toNat + 1) =
          some (gk : ℚ) ∧
      generateV ic (K.toNat + 5 * k) = some (5 * fk + b₀) ∧
      generateV ic (K.toNat + 5 * k + 1) = some (5 * gk + b₁) ∧
      generateV ic (K.toNat + 5 * k + 2) = some (5 * (k : ℤ) + b₂) ∧
      generateV ic (K.toNat + 5 * k + 3) = some (5 * m) ∧
      generateV ic (K.toNat + 5 * k + 4) = some (5 * (k : ℤ) + b₄) := by
  let n₀ : ℕ := ((K - 1) / 5).toNat
  let cf : ℤ := (b₁ + 1) / 5
  let df : ℤ := (b₁ - b₀ + af) / 5
  let cg : ℤ := (b₀ - 1) / 5
  let dg : ℤ := (b₀ - b₁ + ag) / 5
  let fIc : List ℚ := vFamilyFIc K b₀ ic
  let gIc : List ℚ := vFamilyGIc K b₁ ic
  obtain ⟨r₃, hr₃_pos, hr₃_hi, h5, h7⟩ := h57
  obtain ⟨u₃₁, u₃₂, hu₃₁, hu₃₂, hu₃_sum⟩ := h3
  have hn₀_pos : 1 ≤ n₀ := by omega
  have hmain : ∀ k : ℕ, ∃ fk gk : ℤ,
      golombF cf df cg dg fIc gIc (k + n₀ + 1) = some (fk : ℚ) ∧
      golombG cf df cg dg fIc gIc (k + n₀ + 1) = some (gk : ℚ) ∧
      generateV ic (K.toNat + 5 * k) = some (5 * fk + b₀) ∧
      generateV ic (K.toNat + 5 * k + 1) = some (5 * gk + b₁) ∧
      generateV ic (K.toNat + 5 * k + 2) = some (5 * (k : ℤ) + b₂) ∧
      generateV ic (K.toNat + 5 * k + 3) = some (5 * m) ∧
      generateV ic (K.toNat + 5 * k + 4) = some (5 * (k : ℤ) + b₄) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      obtain ⟨fk, gk1, gk, hfk, hgk1, hgk, hfk_lo, hfk_hi1, hfk_hi2,
          hgk1_lo, hgk1_hi, hgk_lo, hgk_hi⟩ := h7 (k + n₀ + 1) (by omega)
      rw [show k + n₀ + 1 - 1 = k + n₀ by omega] at hgk1
      change golombF cf df cg dg fIc gIc (k + n₀ + 1) = some (fk : ℚ) at hfk
      change golombG cf df cg dg fIc gIc (k + n₀) = some (gk1 : ℚ) at hgk1
      change golombG cf df cg dg fIc gIc (k + n₀ + 1) = some (gk : ℚ) at hgk
      have hG_at : ∀ t : ℕ, 1 ≤ t → t ≤ k + n₀ → ∀ z : ℤ,
          golombG cf df cg dg fIc gIc t = some (z : ℚ) →
          generateV ic (K + 5 * ((t : ℤ) - ((K - 1) / 5) - 1) + 1).toNat =
            some (5 * z + b₁) := fun t ht1 ht z hz => by
        by_cases hle : t ≤ n₀
        · exact golombG_ic_to_generateV hic ht1 hle hz
        · obtain ⟨_, gk', _, hgk', _, hV1', _⟩ := ih (t - n₀ - 1) (by omega)
          rw [show t - n₀ - 1 + n₀ + 1 = t by omega] at hgk'
          rw [hz] at hgk'
          have hzg : z = gk' := Int.cast_inj.1 (Option.some.inj hgk')
          have hidx : (K + 5 * ((t : ℤ) - ((K - 1) / 5) - 1) + 1).toNat =
              K.toNat + 5 * (t - n₀ - 1) + 1 := by omega
          rw [hidx, hzg]; exact hV1'
      have hprev_b4 : generateV ic (K.toNat + 5 * k - 1) = some (5 * ((k : ℤ) - 1) + b₄) := by
        rcases eq_or_ne k 0 with rfl | hk0
        · rw [show K.toNat + 5 * 0 - 1 = (K + 4 - 5 * 1).toNat by omega,
            ← show b₄ - 5 * 1 = 5 * (((0 : ℕ) : ℤ) - 1) + b₄ by omega]
          exact h6 1 le_rfl hm
        · rw [show K.toNat + 5 * k - 1 = K.toNat + 5 * (k - 1) + 4 by omega,
            ← show (5 * (((k - 1 : ℕ) : ℤ)) + b₄) = 5 * ((k : ℤ) - 1) + b₄ by omega]
          exact (ih (k - 1) (by omega)).choose_spec.choose_spec.2.2.2.2.2.2
      have hV0 : generateV ic (K.toNat + 5 * k) = some (5 * fk + b₀) := by
        have hlenF : fIc.length < k + n₀ + 1 := by simp [fIc, n₀]
        obtain ⟨_, z₁, z₂, hg₁, hidx₁a, hidx₁b, hg₂, hf_eq⟩ := (golombF_step_iff hlenF).1 hfk
        rw [show k + n₀ + 1 - 1 = k + n₀ by omega, hgk1] at hg₁
        have hz₁ : z₁ = gk1 := Int.cast_inj.1 (Option.some.inj hg₁.symm)
        rw [hz₁] at hidx₁a hidx₁b hg₂
        have hfk_eq : fk = z₂ + df := Int.cast_inj.1 hf_eq
        let t₁ : ℕ := (((k + n₀ + 1 : ℕ) : ℤ) - gk1 - cf).toNat
        have hg_lag := hG_at (k + n₀) (by omega) le_rfl gk1 hgk1
        have hu₂ := hG_at t₁ (by omega) (by omega) z₂ hg₂
        exact generateV_step_at (by omega) (by omega)
          (m₁ := K.toNat + 5 * k - 1)
          (m₂ := (K + 5 * (((k + n₀ : ℕ) : ℤ) - ((K - 1) / 5) - 1) + 1).toNat)
          rfl (by omega) hprev_b4 hg_lag
          (q₁ := (K + 5 - b₄).toNat)
          (q₂ := (K + 5 * ((t₁ : ℤ) - ((K - 1) / 5) - 1) + 1).toNat)
          (by omega) (by omega) h1 hu₂ (by omega)
      have hF_at : ∀ t : ℕ, 1 ≤ t → t ≤ k + n₀ + 1 → ∀ z : ℤ,
          golombF cf df cg dg fIc gIc t = some (z : ℚ) →
          generateV ic (K + 5 * ((t : ℤ) - ((K - 1) / 5) - 1)).toNat =
            some (5 * z + b₀) := fun t ht1 ht z hz => by
        by_cases hle : t ≤ n₀
        · exact golombF_ic_to_generateV hic ht1 hle hz
        · by_cases hEq : t = k + n₀ + 1
          · subst hEq; rw [hfk] at hz
            have hzf : z = fk := Int.cast_inj.1 (Option.some.inj hz.symm)
            have hidx : (K + 5 * (((k + n₀ + 1 : ℕ) : ℤ) - ((K - 1) / 5) - 1)).toNat =
                K.toNat + 5 * k := by omega
            rw [hidx, hzf]; exact hV0
          · obtain ⟨fk', _, hfk', _, hV0', _⟩ := ih (t - n₀ - 1) (by omega)
            rw [show t - n₀ - 1 + n₀ + 1 = t by omega] at hfk'
            rw [hz] at hfk'
            have hzf : z = fk' := Int.cast_inj.1 (Option.some.inj hfk')
            have hidx : (K + 5 * ((t : ℤ) - ((K - 1) / 5) - 1)).toNat =
                K.toNat + 5 * (t - n₀ - 1) := by omega
            rw [hidx, hzf]; exact hV0'
      have hprev_b2 : generateV ic (K.toNat + 5 * k + 1 - 4) =
          some (5 * ((k : ℤ) - 1) + b₂) := by
        rcases eq_or_ne k 0 with rfl | hk0
        · rw [show K.toNat + 5 * 0 + 1 - 4 = (K + 2 - 5 * 1).toNat by omega,
            ← show b₂ - 5 * 1 = 5 * (((0 : ℕ) : ℤ) - 1) + b₂ by omega]
          exact h4 1 le_rfl hm
        · rw [show K.toNat + 5 * k + 1 - 4 = K.toNat + 5 * (k - 1) + 2 by omega,
            ← show (5 * (((k - 1 : ℕ) : ℤ)) + b₂) = 5 * ((k : ℤ) - 1) + b₂ by omega]
          exact (ih (k - 1) (by omega)).choose_spec.choose_spec.2.2.2.2.1
      have hV1 : generateV ic (K.toNat + 5 * k + 1) = some (5 * gk + b₁) := by
        have hlenG : gIc.length < k + n₀ + 1 := by simp [gIc, n₀]
        obtain ⟨w₁, w₂, hf₁, hidx₂a, hidx₂b, hf₂, hg_eq⟩ := (golombG_step_iff hlenG).1 hgk
        rw [hfk] at hf₁
        have hw₁ : w₁ = fk := Int.cast_inj.1 (Option.some.inj hf₁.symm)
        rw [hw₁] at hidx₂a hidx₂b hf₂
        have hgk_eq : gk = w₂ + dg := Int.cast_inj.1 hg_eq
        let t₂ : ℕ := (((k + n₀ + 1 : ℕ) : ℤ) - fk - cg).toNat
        have hu₁ := hF_at t₂ (by omega) (by omega) w₂ hf₂
        exact generateV_step_at (by omega) (by omega)
          (m₁ := K.toNat + 5 * k) (m₂ := K.toNat + 5 * k + 1 - 4) (by omega) rfl hV0 hprev_b2
          (q₁ := (K + 5 * ((t₂ : ℤ) - ((K - 1) / 5) - 1)).toNat) (q₂ := (K + 6 - b₂).toNat)
          (by omega) (by omega) hu₁ h2 (by omega)
      have hmod3_lt : ∀ s : ℤ, -r₃ ≤ s → s < (k : ℤ) →
          generateV ic (K + 5 * s + 3).toNat = some (5 * m) := fun s hs_lo hs_hi => by
        by_cases hs0 : 0 ≤ s
        · rw [show (K + 5 * s + 3).toNat = K.toNat + 5 * s.toNat + 3 by omega]
          exact (ih s.toNat (by omega)).choose_spec.choose_spec.2.2.2.2.2.1
        · rw [show (K + 5 * s + 3).toNat = (K + 3 - 5 * (-s)).toNat by congr 1; omega]
          exact h5 (-s) (by omega) (by omega)
      have hV2 : generateV ic (K.toNat + 5 * k + 2) = some (5 * (k : ℤ) + b₂) := by
        have hlag4 : generateV ic (K.toNat + 5 * k + 2 - 4) = some (5 * m) := by
          rw [show K.toNat + 5 * k + 2 - 4 = (K + 5 * ((k : ℤ) - 1) + 3).toNat by omega]
          exact hmod3_lt ((k : ℤ) - 1) (by omega) (by omega)
        have hu₁ := hmod3_lt ((k : ℤ) - gk - cf) (by omega) (by omega)
        have hu₂ : generateV ic (K + 2 + 5 * ((k : ℤ) - m)).toNat =
            some (5 * ((k : ℤ) - m) + b₂) := by
          by_cases hkm : m ≤ (k : ℤ)
          · rw [show (K + 2 + 5 * ((k : ℤ) - m)).toNat =
                K.toNat + 5 * ((k : ℤ) - m).toNat + 2 by omega,
              ← show (5 * (((k : ℤ) - m).toNat : ℤ) + b₂) = 5 * ((k : ℤ) - m) + b₂ by omega]
            exact (ih ((k : ℤ) - m).toNat (by omega)).choose_spec.choose_spec.2.2.2.2.1
          · rw [show (K + 2 + 5 * ((k : ℤ) - m)).toNat =
                (K + 2 - 5 * (m - (k : ℤ))).toNat by congr 1; omega,
              ← show b₂ - 5 * (m - (k : ℤ)) = 5 * ((k : ℤ) - m) + b₂ by ring]
            exact h4 (m - (k : ℤ)) (by omega) (by omega)
        exact generateV_step_at (by omega) (by omega)
          (m₁ := K.toNat + 5 * k + 1) (m₂ := K.toNat + 5 * k + 2 - 4) (by omega) rfl hV1 hlag4
          (q₁ := (K + 5 * ((k : ℤ) - gk - cf) + 3).toNat)
          (q₂ := (K + 2 + 5 * ((k : ℤ) - m)).toNat)
          (by omega) (by omega) hu₁ hu₂ (by omega)
      have hV3 : generateV ic (K.toNat + 5 * k + 3) = some (5 * m) :=
        generateV_step_at (by omega) (by omega)
          (m₁ := K.toNat + 5 * k + 2) (m₂ := K.toNat + 5 * k - 1) (by omega) (by omega)
          hV2 hprev_b4 (q₁ := (K + 3 - b₂).toNat) (q₂ := (K + 8 - b₄).toNat)
          (by omega) (by omega) hu₃₁ hu₃₂ hu₃_sum
      have hV4 : generateV ic (K.toNat + 5 * k + 4) = some (5 * (k : ℤ) + b₄) := by
        have hu₁ : generateV ic (K + 4 + 5 * ((k : ℤ) - m)).toNat =
            some (5 * ((k : ℤ) - m) + b₄) := by
          by_cases hkm : m ≤ (k : ℤ)
          · rw [show (K + 4 + 5 * ((k : ℤ) - m)).toNat =
                K.toNat + 5 * ((k : ℤ) - m).toNat + 4 by omega,
              ← show (5 * (((k : ℤ) - m).toNat : ℤ) + b₄) = 5 * ((k : ℤ) - m) + b₄ by omega]
            exact (ih ((k : ℤ) - m).toNat (by omega)).choose_spec.choose_spec.2.2.2.2.2.2
          · rw [show (K + 4 + 5 * ((k : ℤ) - m)).toNat =
                (K + 4 - 5 * (m - (k : ℤ))).toNat by congr 1; omega,
              ← show b₄ - 5 * (m - (k : ℤ)) = 5 * ((k : ℤ) - m) + b₄ by ring]
            exact h6 (m - (k : ℤ)) (by omega) (by omega)
        have hu₂ : generateV ic (K + 5 * ((k : ℤ) - fk - cg) + 3).toNat = some (5 * m) := by
          by_cases hEq : (k : ℤ) - fk - cg = (k : ℤ)
          · rw [hEq, show (K + 5 * (k : ℤ) + 3).toNat = K.toNat + 5 * k + 3 by omega]
            exact hV3
          · exact hmod3_lt ((k : ℤ) - fk - cg) (by omega) (by omega)
        exact generateV_step_at (by omega) (by omega)
          (m₁ := K.toNat + 5 * k + 3) (m₂ := K.toNat + 5 * k) (by omega) (by omega) hV3 hV0
          (q₁ := (K + 4 + 5 * ((k : ℤ) - m)).toNat)
          (q₂ := (K + 5 * ((k : ℤ) - fk - cg) + 3).toNat)
          (by omega) (by omega) hu₁ hu₂ (by omega)
      exact ⟨fk, gk, hfk, hgk, hV0, hV1, hV2, hV3, hV4⟩
  refine ⟨isInfiniteSeq_of_eventually (N := K.toNat) (by omega) fun n hn => ?_, hmain⟩
  let k : ℕ := (n - K.toNat) / 5
  obtain ⟨fk, gk, _, _, hV0, hV1, hV2, hV3, hV4⟩ := hmain k
  have hmod : (n - K.toNat) % 5 = 0 ∨ (n - K.toNat) % 5 = 1 ∨ (n - K.toNat) % 5 = 2 ∨
      (n - K.toNat) % 5 = 3 ∨ (n - K.toNat) % 5 = 4 := by omega
  rcases hmod with hr | hr | hr | hr | hr
  · exact ⟨_, by rwa [show n = K.toNat + 5 * k by omega]⟩
  · exact ⟨_, by rwa [show n = K.toNat + 5 * k + 1 by omega]⟩
  · exact ⟨_, by rwa [show n = K.toNat + 5 * k + 2 by omega]⟩
  · exact ⟨_, by rwa [show n = K.toNat + 5 * k + 3 by omega]⟩
  · exact ⟨_, by rwa [show n = K.toNat + 5 * k + 4 by omega]⟩

/-- Specialization of `thm_infv` to $r_3 = 1$, where only the single initial-condition value
$V_G(K - 2) = 5m$ at residue $K + 3 \pmod{5}$ is prescribed. -/
theorem thm_infv_single {K b₀ b₁ b₂ b₄ af ag m : ℤ} {ic : List ℤ}
    (hb₀ : b₀ % 5 = 1) (hb₁ : b₁ % 5 = 4)
    (hb₂_lo : 7 ≤ b₂) (hb₂_hi : b₂ < K + 3)
    (hb₄_lo : 8 ≤ b₄) (hb₄_hi : b₄ < K + 5)
    (haf : af % 5 = 2) (hag : ag % 5 = 3) (hm : 1 ≤ m)
    (hK : 6 ≤ K) (hmK : 5 * m ≤ K + 1) (hic : ic.length = (K - 1).toNat)
    (h1 : generateV ic (K + 5 - b₄).toNat = some af)
    (h2 : generateV ic (K + 6 - b₂).toNat = some ag)
    (h3 : ∃ u₁ u₂ : ℤ,
      generateV ic (K + 3 - b₂).toNat = some u₁ ∧
      generateV ic (K + 8 - b₄).toNat = some u₂ ∧ u₁ + u₂ = 5 * m)
    (h4 : ∀ i : ℤ, 1 ≤ i → i ≤ m → generateV ic (K + 2 - 5 * i).toNat = some (b₂ - 5 * i))
    (h5 : generateV ic (K - 2).toNat = some (5 * m))
    (h6 : ∀ i : ℤ, 1 ≤ i → i ≤ m → generateV ic (K + 4 - 5 * i).toNat = some (b₄ - 5 * i))
    (h7 : ∀ n : ℕ, ((K - 1) / 5).toNat < n →
      ∃ fn gn1 gn : ℤ,
        golombF ((b₁ + 1) / 5) ((b₁ - b₀ + af) / 5) ((b₀ - 1) / 5) ((b₀ - b₁ + ag) / 5)
          (vFamilyFIc K b₀ ic) (vFamilyGIc K b₁ ic) n = some (fn : ℚ) ∧
        golombG ((b₁ + 1) / 5) ((b₁ - b₀ + af) / 5) ((b₀ - 1) / 5) ((b₀ - b₁ + ag) / 5)
          (vFamilyFIc K b₀ ic) (vFamilyGIc K b₁ ic) (n - 1) = some (gn1 : ℚ) ∧
        golombG ((b₁ + 1) / 5) ((b₁ - b₀ + af) / 5) ((b₀ - 1) / 5) ((b₀ - b₁ + ag) / 5)
          (vFamilyFIc K b₀ ic) (vFamilyGIc K b₁ ic) n = some (gn : ℚ) ∧
        -((b₀ - 1) / 5) ≤ fn ∧
        fn ≤ (n : ℤ) - ((K - 1) / 5) - (b₀ - 1) / 5 ∧
        1 - (b₁ + 1) / 5 ≤ gn1 ∧ gn1 ≤ (n : ℤ) - 1 - (b₁ + 1) / 5 ∧
        1 - (b₁ + 1) / 5 ≤ gn ∧
        gn ≤ (n : ℤ) - ((K - 1) / 5) - (b₁ + 1) / 5) :
    IsInfiniteSeq (generateV ic) ∧
    ∀ k : ℕ, ∃ fk gk : ℤ,
      golombF ((b₁ + 1) / 5) ((b₁ - b₀ + af) / 5) ((b₀ - 1) / 5) ((b₀ - b₁ + ag) / 5)
        (vFamilyFIc K b₀ ic) (vFamilyGIc K b₁ ic) (k + ((K - 1) / 5).toNat + 1) =
          some (fk : ℚ) ∧
      golombG ((b₁ + 1) / 5) ((b₁ - b₀ + af) / 5) ((b₀ - 1) / 5) ((b₀ - b₁ + ag) / 5)
        (vFamilyFIc K b₀ ic) (vFamilyGIc K b₁ ic) (k + ((K - 1) / 5).toNat + 1) =
          some (gk : ℚ) ∧
      generateV ic (K.toNat + 5 * k) = some (5 * fk + b₀) ∧
      generateV ic (K.toNat + 5 * k + 1) = some (5 * gk + b₁) ∧
      generateV ic (K.toNat + 5 * k + 2) = some (5 * (k : ℤ) + b₂) ∧
      generateV ic (K.toNat + 5 * k + 3) = some (5 * m) ∧
      generateV ic (K.toNat + 5 * k + 4) = some (5 * (k : ℤ) + b₄) := by
  refine thm_infv hb₀ hb₁ hb₂_lo hb₂_hi hb₄_lo hb₄_hi haf hag hm hK hmK hic h1 h2 h3 h4 h6
    ⟨1, le_rfl, by omega, fun i hi1 hi => ?_, fun n hn => ?_⟩
  · obtain rfl : i = 1 := by omega
    rwa [show (K + 3 - 5 * (1 : ℤ)).toNat = (K - 2).toNat by congr 1; ring]
  · obtain ⟨fn, gn1, gn, hfn, hgn1, hgn, hfn_lo, hfn_hi, hgn1_lo, hgn1_hi, hgn_lo, hgn_hi⟩ :=
      h7 n hn
    exact ⟨fn, gn1, gn, hfn, hgn1, hgn, hfn_lo, by omega, by omega, hgn1_lo, hgn1_hi, hgn_lo,
      by omega⟩

/-! ### Counterexamples to the unamended formulation -/

/-- Twenty-one-term initial condition list modifying only index $10$ ($10 \mapsto 15$) of the
canonical $(K, b_0, b_1, b_2, b_4, a_f, a_g, m) = (22, 1, -1, 17, 23, 2, 8, 2)$ prefix so that
$V_G(K - 2) = V_G(20) = 10$ still holds while $V_G(24) = 22 \ne 17$. -/
def vCounterIc : List ℤ :=
  [3, 1, 4, 2, 5, 3, 6, 4, 7, 15, 8, 6, 9, 7, 10, 13, 6, 14, 12, 10, 18]

/-- Unfolding identity for `vCounterIc`. -/
theorem vCounterIc_def :
    vCounterIc =
      [3, 1, 4, 2, 5, 3, 6, 4, 7, 15, 8, 6, 9, 7, 10, 13, 6, 14, 12, 10, 18] := by
  rfl

/-- `vCounterIc` has length `21`. -/
@[simp, grind =]
theorem length_vCounterIc : vCounterIc.length = 21 := by decide

/-- Verification that `vCounterIc` satisfies all parameter conditions, initial-condition
equations (with $V_G(K - 2) = 10$), and extracted Golomb initial lists `[0, 1, 1, 1]` and
`[1, 1, 2, 3]` at $(K, b_0, b_1, b_2, b_4, a_f, a_g, m) = (22, 1, -1, 17, 23, 2, 8, 2)$, yet
produces `generateV vCounterIc 24 = some 22 ≠ some 17`. -/
theorem vCounterIc_conditions_and_refutation :
    vCounterIc.length = (22 - 1 : ℤ).toNat ∧
    ((1 : ℤ) % 5 = 1 ∧ (-1 : ℤ) % 5 = 4 ∧
      (17 : ℤ) % 5 = 2 ∧ (7 : ℤ) ≤ 17 ∧ (17 : ℤ) < 22 + 3 ∧
      (23 : ℤ) % 5 = 3 ∧ (8 : ℤ) ≤ 23 ∧ (23 : ℤ) < 22 + 5 ∧
      (2 : ℤ) % 5 = 2 ∧ (8 : ℤ) % 5 = 3 ∧ (0 : ℤ) < 2 + 8 ∧ (1 : ℤ) ≤ 2) ∧
    generateV vCounterIc (22 + 5 - 23 : ℤ).toNat = some 2 ∧
    generateV vCounterIc (22 + 6 - 17 : ℤ).toNat = some 8 ∧
    (∃ u₁ u₂ : ℤ,
      generateV vCounterIc (22 + 3 - 17 : ℤ).toNat = some u₁ ∧
      generateV vCounterIc (22 + 8 - 23 : ℤ).toNat = some u₂ ∧ u₁ + u₂ = 5 * 2) ∧
    (∀ i : ℤ, 1 ≤ i → i ≤ 2 →
      generateV vCounterIc (22 + 2 - 5 * i).toNat = some (17 - 5 * i)) ∧
    generateV vCounterIc (22 - 2 : ℤ).toNat = some (5 * 2) ∧
    (∀ i : ℤ, 1 ≤ i → i ≤ 2 →
      generateV vCounterIc (22 + 4 - 5 * i).toNat = some (23 - 5 * i)) ∧
    vFamilyFIc 22 1 vCounterIc = [0, 1, 1, 1] ∧
    vFamilyGIc 22 (-1) vCounterIc = [1, 1, 2, 3] ∧
    generateV vCounterIc 22 = some 6 ∧
    generateV vCounterIc 23 = some 14 ∧
    generateV vCounterIc 24 = some 22 ∧
    generateV vCounterIc 24 ≠ some (5 * (0 : ℤ) + 17) := by
  have hlen : vCounterIc.length = 21 := rfl
  have hr4 : List.range ((22 - 1 : ℤ) / 5).toNat = [0, 1, 2, 3] := rfl
  have hfIc : vFamilyFIc 22 1 vCounterIc = [0, 1, 1, 1] := by
    rw [vFamilyFIc, hr4]; dsimp [vCounterIc, List.getD]; norm_num
  have hgIc : vFamilyGIc 22 (-1) vCounterIc = [1, 1, 2, 3] := by
    rw [vFamilyGIc, hr4]; dsimp [vCounterIc, List.getD]; norm_num
  have h22 : generateV vCounterIc 22 = some 6 :=
    generateV_step_at (by omega) (by omega) (m₁ := 21) (m₂ := 18) rfl rfl
      (generateV_ic (by omega) (by omega) rfl) (generateV_ic (by omega) (by omega) rfl)
      (q₁ := 4) (q₂ := 8) (by omega) (by omega)
      (generateV_ic (by omega) (by omega) rfl) (generateV_ic (by omega) (by omega) rfl) rfl
  have h23 : generateV vCounterIc 23 = some 14 :=
    generateV_step_at (by omega) (by omega) (m₁ := 22) (m₂ := 19) rfl rfl
      h22 (generateV_ic (by omega) (by omega) rfl)
      (q₁ := 17) (q₂ := 11) (by omega) (by omega)
      (generateV_ic (by omega) (by omega) rfl) (generateV_ic (by omega) (by omega) rfl) rfl
  have h24 : generateV vCounterIc 24 = some 22 :=
    generateV_step_at (by omega) (by omega) (m₁ := 23) (m₂ := 20) rfl rfl
      h23 (generateV_ic (by omega) (by omega) rfl)
      (q₁ := 10) (q₂ := 14) (by omega) (by omega)
      (generateV_ic (by omega) (by omega) rfl) (generateV_ic (by omega) (by omega) rfl) rfl
  refine ⟨rfl, by omega, generateV_ic (by omega) (by omega) rfl,
    generateV_ic (by omega) (by omega) rfl,
    ⟨4, 6, generateV_ic (by omega) (by omega) rfl, generateV_ic (by omega) (by omega) rfl, rfl⟩,
    fun i hi1 hi2 => ?_, generateV_ic (by omega) (by omega) rfl, fun i hi1 hi2 => ?_,
    hfIc, hgIc, h22, h23, h24, ?_⟩
  · have hcases : i = 1 ∨ i = 2 := by omega
    rcases hcases with rfl | rfl <;> exact generateV_ic (by omega) (by omega) rfl
  · have hcases : i = 1 ∨ i = 2 := by omega
    rcases hcases with rfl | rfl <;> exact generateV_ic (by omega) (by omega) rfl
  · rw [h24]; decide

/-- Nine-term initial condition list `[4, 2, 5, 3, 1, 9, 7, 5, 8]` witnessing the sign inversion
on $(b_1 + 1) / 5$ at $(K, b_0, b_1, b_2, b_4, a_f, a_g, m) = (10, 6, 4, 12, 13, 2, 3, 1)$. -/
def vSignCounterIc : List ℤ := [4, 2, 5, 3, 1, 9, 7, 5, 8]

/-- Unfolding identity for `vSignCounterIc`. -/
theorem vSignCounterIc_def : vSignCounterIc = [4, 2, 5, 3, 1, 9, 7, 5, 8] := by rfl

/-- `vSignCounterIc` has length `9`. -/
@[simp, grind =]
theorem length_vSignCounterIc : vSignCounterIc.length = 9 := by decide

/-- Self-contained sign-offset counterexample at $(K, b_0, b_1, b_2, b_4, a_f, a_g, m) =
(10, 6, 4, 12, 13, 2, 3, 1)$ ($c_f = c_g = 1$, $n_0 = 1$): `vSignCounterIc` satisfies all
parameter and initial-condition equations and `vFamilyGIc 10 4 vSignCounterIc = [1]`, so at
$n = 2 > n_0$ the unamended upper bound $g(1) = 1 \le 2 + (4 + 1) / 5 = 3$ holds, yet
`golombF 1 0 1 1 (vFamilyFIc 10 6 vSignCounterIc) (vFamilyGIc 10 4 vSignCounterIc) 2 = none`
because the Golomb parent index $2 - g(1) - c_f = 0$ falls below $1$. -/
theorem counterexample_thm_infv_sign_offset :
    vSignCounterIc.length = (10 - 1 : ℤ).toNat ∧
    ((6 : ℤ) % 5 = 1 ∧ (4 : ℤ) % 5 = 4 ∧
      (12 : ℤ) % 5 = 2 ∧ (7 : ℤ) ≤ 12 ∧ (12 : ℤ) < 10 + 3 ∧
      (13 : ℤ) % 5 = 3 ∧ (8 : ℤ) ≤ 13 ∧ (13 : ℤ) < 10 + 5 ∧
      (2 : ℤ) % 5 = 2 ∧ (3 : ℤ) % 5 = 3 ∧ (0 : ℤ) < 2 + 3 ∧ (1 : ℤ) ≤ 1) ∧
    generateV vSignCounterIc (10 + 5 - 13 : ℤ).toNat = some 2 ∧
    generateV vSignCounterIc (10 + 6 - 12 : ℤ).toNat = some 3 ∧
    (∃ u₁ u₂ : ℤ,
      generateV vSignCounterIc (10 + 3 - 12 : ℤ).toNat = some u₁ ∧
      generateV vSignCounterIc (10 + 8 - 13 : ℤ).toNat = some u₂ ∧ u₁ + u₂ = 5 * 1) ∧
    (∀ i : ℤ, 1 ≤ i → i ≤ 1 →
      generateV vSignCounterIc (10 + 2 - 5 * i).toNat = some (12 - 5 * i)) ∧
    generateV vSignCounterIc (10 - 2 : ℤ).toNat = some (5 * 1) ∧
    (∀ i : ℤ, 1 ≤ i → i ≤ 1 →
      generateV vSignCounterIc (10 + 4 - 5 * i).toNat = some (13 - 5 * i)) ∧
    vFamilyFIc 10 6 vSignCounterIc = [-1] ∧
    vFamilyGIc 10 4 vSignCounterIc = [1] ∧
    golombG 1 0 1 1 (vFamilyFIc 10 6 vSignCounterIc) (vFamilyGIc 10 4 vSignCounterIc) 1 =
      some 1 ∧
    (1 : ℤ) ≤ (2 : ℤ) + (4 + 1 : ℤ) / 5 ∧
    golombF 1 0 1 1 (vFamilyFIc 10 6 vSignCounterIc) (vFamilyGIc 10 4 vSignCounterIc) 2 =
      none := by
  have hlen : vSignCounterIc.length = 9 := rfl
  have hr1 : List.range ((10 - 1 : ℤ) / 5).toNat = [0] := rfl
  have hfIc : vFamilyFIc 10 6 vSignCounterIc = [-1] := by
    rw [vFamilyFIc, hr1]; dsimp [vSignCounterIc, List.getD]; norm_num
  have hgIc : vFamilyGIc 10 4 vSignCounterIc = [1] := by
    rw [vFamilyGIc, hr1]; dsimp [vSignCounterIc, List.getD]; norm_num
  have hg1 : golombG 1 0 1 1 (vFamilyFIc 10 6 vSignCounterIc)
      (vFamilyGIc 10 4 vSignCounterIc) 1 = some 1 := by
    rw [golombG_of_le_length 1 0 1 1 _ _ le_rfl (by simp), hgIc]
    rfl
  have hf2 : golombF 1 0 1 1 (vFamilyFIc 10 6 vSignCounterIc)
      (vFamilyGIc 10 4 vSignCounterIc) 2 = none := by
    cases hf : golombF 1 0 1 1 (vFamilyFIc 10 6 vSignCounterIc)
        (vFamilyGIc 10 4 vSignCounterIc) 2 with
    | none => rfl
    | some q =>
      obtain ⟨_, z₁, _, hg₁, hidx, _⟩ := (golombF_step_iff (by simp)).1 hf
      rw [hg1] at hg₁
      have hz₁ : z₁ = 1 := by exact_mod_cast Option.some.inj hg₁.symm
      omega
  refine ⟨rfl, by omega, generateV_ic (by omega) (by omega) rfl,
    generateV_ic (by omega) (by omega) rfl,
    ⟨4, 1, generateV_ic (by omega) (by omega) rfl, generateV_ic (by omega) (by omega) rfl, rfl⟩,
    fun i hi1 hi2 => ?_, generateV_ic (by omega) (by omega) rfl, fun i hi1 hi2 => ?_,
    hfIc, hgIc, hg1, by omega, hf2⟩
  · obtain rfl : i = 1 := by omega
    exact generateV_ic (by omega) (by omega) rfl
  · obtain rfl : i = 1 := by omega
    exact generateV_ic (by omega) (by omega) rfl

end Papers.arxiv_2002_03396
end
