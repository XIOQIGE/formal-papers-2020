module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ram S. Dubey, Giorgio Laguzzi, "Equitable
   preference relations on infinite utility streams", arXiv:2012.06481 (v1),
   https://arxiv.org/abs/2012.06481. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2012_06481.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Explicit Discounted Social Welfare Functions on Finite Utility Domains

Formalization of Propositions 1 and 2 (`\label{P1}` and `\label{P2}`) of Ram S. Dubey and
Giorgio Laguzzi, *"Equitable preference relations on infinite utility streams"*
(`arXiv:2012.06481v1`), establishing explicit discounted real-valued social welfare functions on
utility domains of cardinalities 5 and 7 together with the sharp `0 ≤ c` repair for Proposition 1.

## Main declarations

- `Papers.«arxiv-2012.06481».prop1N`, `prop1M`, `prop1SWF`: discounted social welfare function for
  five-element utility domains `{a, b, c, d, e}` with `a < b < c < d < e`.
- `Papers.«arxiv-2012.06481».prop1_not_mono_of_c_lt_zero`, `prop1_not_ge_of_c_lt_zero`,
  `prop1_counterexample_neg_c`: counterexamples showing `prop1SWF` fails Monotonicity,
  Generalized Equity, and Weak Pareto when `c < 0`.
- `Papers.«arxiv-2012.06481».prop1SWF_isGESWF`, `prop1SWF_isMonoSWF`,
  `prop1SWF_isWeakParetoSWF`: verification of GE, M, and Weak Pareto under the sharp `0 ≤ c`
  hypothesis.
- `Papers.«arxiv-2012.06481».prop2N`, `prop2M`, `prop2SWF`, `prop2SWF_isGESWF`: discounted social
  welfare function for seven-element utility domains `{a, b, c, d, e, f, g}` satisfying GE.

## Source correspondence

- `GSE-2021-02-02-2021.tex` (`arXiv:2012.06481v1`):
  - Section 4 (lines 661–676) & Appendix (lines 1129–1151): Proposition `\label{P1}`.
  - Section 4 (lines 679–694) & Appendix (lines 1157–1180): Proposition `\label{P2}`.

## Formalization notes

- **Proposition `\label{P1}` (`arXiv:2012.06481v1`, lines 661–676)**: stated for arbitrary
  `a < b < c < d < e` in `ℝ` without `0 ≤ c`. In the Appendix proof (line 1140), the case where
  `N(x) ∪ M(x)` is nonempty while `N(y) ∪ M(y)` is empty is overlooked. Whenever `c < 0`,
  `prop1SWF` fails both Monotonicity (`prop1_not_mono_of_c_lt_zero`) and Generalized Equity
  (`prop1_not_ge_of_c_lt_zero`) for every `a < b < c < d < e`, and on `{-5, -4, -3, -2, -1}`
  fails GE, M, and Weak Pareto (`prop1_counterexample_neg_c`). Adding `0 ≤ c` makes all three
  properties hold (`prop1SWF_isGESWF`, `prop1SWF_isMonoSWF`, `prop1SWF_isWeakParetoSWF`), and
  arbitrary finite domains of cardinality `≤ 5` are handled via strictly monotone embeddings in
  `MonotoneInvariance.lean`.
-/

public section

namespace Papers.arxiv_2012_06481

section GeometricHelpers

private lemma summable_half_pow : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) := by
  have h : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) = fun n ↦ (1 / 2 : ℝ) ^ n * (1 / 2) := by
    ext n; ring
  rw [h]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right (1 / 2)

private lemma summable_third_pow : Summable (fun n : ℕ ↦ (1 / 3 : ℝ) ^ (n + 1)) := by
  have h : (fun n : ℕ ↦ (1 / 3 : ℝ) ^ (n + 1)) = fun n ↦ (1 / 3 : ℝ) ^ n * (1 / 3) := by
    ext n; ring
  rw [h]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right (1 / 3)

private lemma tsum_half_pow : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = 1 := by
  have h : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) = fun n ↦ (1 / 2 : ℝ) ^ n * (1 / 2) := by
    ext n; ring
  rw [h, tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private lemma tsum_inv_two_pow : (∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1)) = 1 := by
  simpa only [one_div] using tsum_half_pow

private lemma summable_ite_half (P : ℕ → Prop) [DecidablePred P] :
    Summable (fun n : ℕ ↦ if P n then (1 / 2 : ℝ) ^ (n + 1) else 0) :=
  Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity)
    (fun n ↦ by split_ifs <;> [exact le_rfl; positivity]) summable_half_pow

private lemma summable_ite_third (P : ℕ → Prop) [DecidablePred P] :
    Summable (fun n : ℕ ↦ if P n then (1 / 3 : ℝ) ^ (n + 1) else 0) :=
  Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity)
    (fun n ↦ by split_ifs <;> [exact le_rfl; positivity]) summable_third_pow

private lemma summable_div_pow_two_of_bdd {Y : Set ℝ} (hbdd : ∃ M : ℝ, ∀ y ∈ Y, |y| ≤ M)
    (x : ℕ → Y) :
    Summable (fun n : ℕ ↦ (x n : ℝ) / (2 : ℝ) ^ (n + 1)) := by
  rcases hbdd with ⟨M, hM⟩
  have hrew : (fun n : ℕ ↦ (x n : ℝ) / (2 : ℝ) ^ (n + 1)) =
      fun n ↦ (x n : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by
    ext n; rw [div_eq_mul_inv, one_div, inv_pow]
  rw [hrew]
  have hnonneg : ∀ n : ℕ, 0 ≤ (x n : ℝ) * (1 / 2 : ℝ) ^ (n + 1) + M * (1 / 2 : ℝ) ^ (n + 1) := by
    intro n
    have hxM := (abs_le.mp (hM (x n).1 (x n).2)).1
    have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
    calc 0 ≤ ((x n : ℝ) + M) * (1 / 2 : ℝ) ^ (n + 1) := by nlinarith
    _ = (x n : ℝ) * (1 / 2 : ℝ) ^ (n + 1) + M * (1 / 2 : ℝ) ^ (n + 1) := by ring
  have hle : ∀ n : ℕ, (x n : ℝ) * (1 / 2 : ℝ) ^ (n + 1) + M * (1 / 2 : ℝ) ^ (n + 1) ≤
      (2 * M) * (1 / 2 : ℝ) ^ (n + 1) := by
    intro n
    have hxM := (abs_le.mp (hM (x n).1 (x n).2)).2
    have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
    calc (x n : ℝ) * (1 / 2 : ℝ) ^ (n + 1) + M * (1 / 2 : ℝ) ^ (n + 1)
        = ((x n : ℝ) + M) * (1 / 2 : ℝ) ^ (n + 1) := by ring
    _ ≤ (2 * M) * (1 / 2 : ℝ) ^ (n + 1) := by nlinarith
  have hsum := Summable.of_nonneg_of_le hnonneg hle (summable_half_pow.mul_left (2 * M))
  simpa using hsum.sub (summable_half_pow.mul_left M)

private lemma neg_half_pow_lt_neg_third_pow (n : ℕ) :
    -((1 / 2 : ℝ) ^ (n + 1)) < -((1 / 3 : ℝ) ^ (n + 1)) := by
  rw [neg_lt_neg_iff]
  exact pow_lt_pow_left₀ (by norm_num) (by positivity) (Nat.succ_ne_zero n)

end GeometricHelpers

section Proposition1

/-- Set of periods where stream `x` takes the lowest utility level `a`. -/
def prop1N (a : ℝ) {Y : Set ℝ} (x : ℕ → Y) : Set ℕ :=
  {n : ℕ | (x n : ℝ) = a}

/-- Set of periods where stream `x` takes the second-lowest utility level `b`. -/
def prop1M (b : ℝ) {Y : Set ℝ} (x : ℕ → Y) : Set ℕ :=
  {n : ℕ | (x n : ℝ) = b}

/-- Discounted social welfare function for five-element utility domains `{a, b, c, d, e}` with
`a < b < c < d < e`. -/
noncomputable def prop1SWF (a b : ℝ) {Y : Set ℝ} (x : ℕ → Y) : ℝ := by
  classical
  exact if (prop1N a x).Nonempty ∨ (prop1M b x).Nonempty then
    -(∑' n : ℕ, if n ∈ prop1N a x then (1 / 2 : ℝ) ^ (n + 1) else 0) -
      (∑' n : ℕ, if n ∈ prop1M b x then (1 / 3 : ℝ) ^ (n + 1) else 0)
  else
    ∑' n : ℕ, (x n : ℝ) / (2 : ℝ) ^ (n + 1)

private noncomputable def prop1Term (a b u : ℝ) (n : ℕ) : ℝ :=
  @ite ℝ (u = a) (Classical.propDecidable _) (-(1 / 2 : ℝ) ^ (n + 1))
    (@ite ℝ (u = b) (Classical.propDecidable _) (-(1 / 3 : ℝ) ^ (n + 1)) 0)

private lemma prop1Term_a (a b : ℝ) (n : ℕ) :
    prop1Term a b a n = -(1 / 2 : ℝ) ^ (n + 1) := by
  rw [prop1Term]
  split_ifs with h1 h2
  · rfl
  · exact absurd rfl h1
  · exact absurd rfl h1

private lemma prop1Term_b {a b : ℝ} (hab : a < b) (n : ℕ) :
    prop1Term a b b n = -(1 / 3 : ℝ) ^ (n + 1) := by
  rw [prop1Term]
  split_ifs with h1 h2
  · exact absurd h1.symm hab.ne
  · rfl
  · exact absurd rfl h2

private lemma prop1Term_of_ne {a b u : ℝ} (ha : u ≠ a) (hb : u ≠ b) (n : ℕ) :
    prop1Term a b u n = 0 := by
  rw [prop1Term]
  split_ifs with h1
  · exact absurd h1 ha
  · rfl

private lemma prop1Term_nonpos (a b u : ℝ) (n : ℕ) : prop1Term a b u n ≤ 0 := by
  rw [prop1Term]
  split_ifs
  · exact neg_nonpos.mpr (by positivity)
  · exact neg_nonpos.mpr (by positivity)
  · exact le_rfl

private lemma prop1Term_eq {a b : ℝ} (hab : a < b) {Y : Set ℝ} (x : ℕ → Y) (n : ℕ) :
    prop1Term a b (x n : ℝ) n =
      -(@ite ℝ ((x n : ℝ) = a) (Classical.propDecidable _) ((1 / 2 : ℝ) ^ (n + 1)) 0) +
        -(@ite ℝ ((x n : ℝ) = b) (Classical.propDecidable _) ((1 / 3 : ℝ) ^ (n + 1)) 0) := by
  rw [prop1Term]
  split_ifs with h1 h2
  · exact absurd (h1.symm.trans h2) hab.ne
  · simp only [neg_zero, add_zero]
  · simp only [neg_zero, zero_add]
  · simp only [neg_zero, add_zero]

private lemma summable_prop1Term {a b : ℝ} (hab : a < b) {Y : Set ℝ} (x : ℕ → Y) :
    Summable (fun n : ℕ ↦ prop1Term a b (x n : ℝ) n) := by
  classical
  simp_rw [prop1Term_eq hab x]
  exact (summable_ite_half _).neg.add (summable_ite_third _).neg

private lemma prop1SWF_of_empty {a b : ℝ} {Y : Set ℝ} {x : ℕ → Y}
    (hx : ¬ ((prop1N a x).Nonempty ∨ (prop1M b x).Nonempty)) :
    prop1SWF a b x = ∑' n : ℕ, (x n : ℝ) / (2 : ℝ) ^ (n + 1) := by
  classical
  simp only [prop1SWF, hx, ↓reduceIte]

private lemma prop1SWF_eq_tsum_term {a b : ℝ} (hab : a < b) {Y : Set ℝ} {x : ℕ → Y}
    (hx : (prop1N a x).Nonempty ∨ (prop1M b x).Nonempty) :
    prop1SWF a b x = ∑' n : ℕ, prop1Term a b (x n : ℝ) n := by
  classical
  have h1 :
      (∑' n : ℕ, if n ∈ prop1N a x then (1 / 2 : ℝ) ^ (n + 1) else 0) =
        ∑' n : ℕ, @ite ℝ ((x n : ℝ) = a) (Classical.propDecidable _)
          ((1 / 2 : ℝ) ^ (n + 1)) 0 := by
    congr 1
  have h2 :
      (∑' n : ℕ, if n ∈ prop1M b x then (1 / 3 : ℝ) ^ (n + 1) else 0) =
        ∑' n : ℕ, @ite ℝ ((x n : ℝ) = b) (Classical.propDecidable _)
          ((1 / 3 : ℝ) ^ (n + 1)) 0 := by
    congr 1
  have hsum :
      -(∑' n : ℕ, if n ∈ prop1N a x then (1 / 2 : ℝ) ^ (n + 1) else 0) -
        (∑' n : ℕ, if n ∈ prop1M b x then (1 / 3 : ℝ) ^ (n + 1) else 0) =
      ∑' n : ℕ, prop1Term a b (x n : ℝ) n := by
    rw [h1, h2]
    simp_rw [prop1Term_eq hab x]
    rw [Summable.tsum_add (summable_ite_half _).neg (summable_ite_third _).neg,
      tsum_neg, tsum_neg]
    ring
  simp only [prop1SWF, hx, ↓reduceIte, hsum]

private lemma prop1SWF_neg_of_nonempty {a b : ℝ} (hab : a < b) {Y : Set ℝ} {x : ℕ → Y}
    (hx : (prop1N a x).Nonempty ∨ (prop1M b x).Nonempty) :
    prop1SWF a b x < 0 := by
  rw [prop1SWF_eq_tsum_term hab hx]
  have hle : ∀ n : ℕ, prop1Term a b (x n : ℝ) n ≤ (0 : ℝ) :=
    fun n ↦ prop1Term_nonpos a b (x n : ℝ) n
  have hlt : ∃ n : ℕ, prop1Term a b (x n : ℝ) n < (0 : ℝ) := by
    rcases hx with ⟨n, hn⟩ | ⟨n, hn⟩
    · change (x n : ℝ) = a at hn
      exact ⟨n, by rw [hn, prop1Term_a]; exact neg_lt_zero.mpr (by positivity)⟩
    · change (x n : ℝ) = b at hn
      exact ⟨n, by rw [hn, prop1Term_b hab]; exact neg_lt_zero.mpr (by positivity)⟩
  rcases hlt with ⟨k₀, hk₀⟩
  simpa only [tsum_zero] using (summable_prop1Term hab x).tsum_lt_tsum hle hk₀ summable_zero

private lemma mem_fiveSet_iff {a b c d e u : ℝ} :
    u ∈ ({a, b, c, d, e} : Set ℝ) ↔ u = a ∨ u = b ∨ u = c ∨ u = d ∨ u = e := by
  simp

private lemma fiveSet_bdd {a b c d e : ℝ} :
    ∃ M : ℝ, ∀ y ∈ ({a, b, c, d, e} : Set ℝ), |y| ≤ M := by
  refine ⟨max |a| (max |b| (max |c| (max |d| |e|))), fun y hy ↦ ?_⟩
  rcases mem_fiveSet_iff.mp hy with rfl | rfl | rfl | rfl | rfl <;> simp

private lemma fiveSet_ge_c_of_not_ab {a b c d e : ℝ} (hcd : c < d) (hde : d < e) {u : ℝ}
    (hu : u ∈ ({a, b, c, d, e} : Set ℝ)) (ha : u ≠ a) (hb : u ≠ b) :
    c ≤ u := by
  rcases mem_fiveSet_iff.mp hu with rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl ha
  · exact absurd rfl hb
  · exact le_rfl
  · exact le_of_lt hcd
  · exact le_of_lt (hcd.trans hde)

private lemma prop1Term_mono {a b c d e : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hde : d < e) {u v : ℝ} (hu : u ∈ ({a, b, c, d, e} : Set ℝ)) (huv : u ≤ v) (n : ℕ) :
    prop1Term a b u n ≤ prop1Term a b v n := by
  by_cases hv_ab : v = a ∨ v = b
  · rcases hv_ab with hva | hvb
    · have hua : u = a := by
        rcases mem_fiveSet_iff.mp hu with h | h | h | h | h <;> first | exact h | linarith
      rw [hua, hva]
    · rcases mem_fiveSet_iff.mp hu with hua | hub | huc | hud | hue
      · rw [hua, hvb, prop1Term_a, prop1Term_b hab]
        exact le_of_lt (neg_half_pow_lt_neg_third_pow n)
      · rw [hub, hvb]
      · linarith
      · linarith
      · linarith
  · push Not at hv_ab
    rw [prop1Term_of_ne hv_ab.1 hv_ab.2]
    exact prop1Term_nonpos a b u n

private lemma prop1Term_lt_of_ab {a b : ℝ} (hab : a < b) {u v : ℝ}
    (hu : u = a ∨ u = b) (huv : u < v) (n : ℕ) :
    prop1Term a b u n < prop1Term a b v n := by
  by_cases hv_ab : v = a ∨ v = b
  · rcases hu with hua | hub <;> rcases hv_ab with hva | hvb
    · linarith
    · rw [hua, hvb, prop1Term_a, prop1Term_b hab]; exact neg_half_pow_lt_neg_third_pow n
    · linarith
    · linarith
  · push Not at hv_ab
    rw [prop1Term_of_ne hv_ab.1 hv_ab.2]
    rcases hu with hua | hub
    · rw [hua, prop1Term_a]; exact neg_lt_zero.mpr (by positivity)
    · rw [hub, prop1Term_b hab]; exact neg_lt_zero.mpr (by positivity)

private lemma prop1Term_ge_quad {a b c d e : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hde : d < e) {u₁ u₂ u₃ u₄ : ℝ} (h1 : u₁ ∈ ({a, b, c, d, e} : Set ℝ))
    (h2 : u₂ ∈ ({a, b, c, d, e} : Set ℝ)) (h3 : u₃ ∈ ({a, b, c, d, e} : Set ℝ))
    (h4 : u₄ ∈ ({a, b, c, d, e} : Set ℝ)) (h12 : u₁ < u₂) (h23 : u₂ < u₃) (h34 : u₃ < u₄)
    (n m : ℕ) :
    (u₁ = a ∨ u₁ = b) ∧ prop1Term a b u₁ n < prop1Term a b u₂ n ∧
      prop1Term a b u₄ m ≤ prop1Term a b u₃ m := by
  have hu1_ab : u₁ = a ∨ u₁ = b := by
    by_contra hnot
    push Not at hnot
    have hcu1 : c ≤ u₁ := fiveSet_ge_c_of_not_ab hcd hde h1 hnot.1 hnot.2
    rcases mem_fiveSet_iff.mp h4 with rfl | rfl | rfl | rfl | rfl <;>
      rcases mem_fiveSet_iff.mp h2 with rfl | rfl | rfl | rfl | rfl <;>
      rcases mem_fiveSet_iff.mp h3 with rfl | rfl | rfl | rfl | rfl <;> linarith
  have hu3_ab : u₃ ≠ a ∧ u₃ ≠ b := by
    constructor
    · rintro rfl
      rcases mem_fiveSet_iff.mp h1 with rfl | rfl | rfl | rfl | rfl <;> linarith
    · rintro rfl
      rcases mem_fiveSet_iff.mp h1 with rfl | rfl | rfl | rfl | rfl <;>
        rcases mem_fiveSet_iff.mp h2 with rfl | rfl | rfl | rfl | rfl <;> linarith
  have hcu3 : c ≤ u₃ := fiveSet_ge_c_of_not_ab hcd hde h3 hu3_ab.1 hu3_ab.2
  have hu3_term : prop1Term a b u₃ m = 0 :=
    prop1Term_of_ne hu3_ab.1 hu3_ab.2 m
  have hu4_term : prop1Term a b u₄ m = 0 :=
    prop1Term_of_ne (by linarith) (by linarith) m
  refine ⟨hu1_ab, prop1Term_lt_of_ab hab hu1_ab h12 n, ?_⟩
  rw [hu3_term, hu4_term]

/-- Sharp necessity of `0 ≤ c` for Monotonicity: whenever `a < b < c < d < e` and `c < 0`,
`prop1SWF a b` fails Monotonicity on `{a, b, c, d, e}`. -/
theorem prop1_not_mono_of_c_lt_zero {a b c d e : ℝ} (hab : a < b) (hbc : b < c) (hc : c < 0) :
    ¬ IsMonoSWF (prop1SWF a b (Y := ({a, b, c, d, e} : Set ℝ))) := by
  classical
  let Y : Set ℝ := {a, b, c, d, e}
  have hbY : b ∈ Y := by simp [Y]
  have hcY : c ∈ Y := by simp [Y]
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (neg_pos.mpr hc) (by norm_num : (1 / 3 : ℝ) < 1)
  have hK1 : (1 / 3 : ℝ) ^ (K + 1) < -c := by
    have hle : (1 / 3 : ℝ) ^ (K + 1) ≤ (1 / 3 : ℝ) ^ K :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ K)
    exact lt_of_le_of_lt hle hK
  let x : ℕ → Y := fun n ↦ if n = K then ⟨b, hbY⟩ else ⟨c, hcY⟩
  let y : ℕ → Y := fun _ ↦ ⟨c, hcY⟩
  intro hmono
  have hle_pt : ∀ n : ℕ, (x n : ℝ) ≤ y n := by
    intro n
    simp only [x, y]
    split_ifs
    · exact le_of_lt hbc
    · exact le_rfl
  have hWx : prop1SWF a b x = -((1 / 3 : ℝ) ^ (K + 1)) := by
    have hne : (prop1N a x).Nonempty ∨ (prop1M b x).Nonempty := Or.inr ⟨K, by simp [prop1M, x]⟩
    rw [prop1SWF_eq_tsum_term hab hne]
    have hterm : (fun n : ℕ ↦ prop1Term a b (x n : ℝ) n) =
        fun n ↦ if n = K then -((1 / 3 : ℝ) ^ (n + 1)) else 0 := by
      ext n
      by_cases hn : n = K
      · subst hn; simp [x, prop1Term_b hab]
      · simp [x, hn, prop1Term_of_ne (hab.trans hbc).ne' hbc.ne']
    rw [hterm, tsum_ite_eq]
  have hWy : prop1SWF a b y = c := by
    have hNy : prop1N a y = ∅ := by
      ext n; simp [prop1N, y, (hab.trans hbc).ne']
    have hMy : prop1M b y = ∅ := by
      ext n; simp [prop1M, y, hbc.ne']
    have hnot : ¬ ((prop1N a y).Nonempty ∨ (prop1M b y).Nonempty) := by
      rw [hNy, hMy]; simp
    rw [prop1SWF_of_empty hnot]
    simp only [y, div_eq_mul_inv, ← inv_pow, tsum_mul_left, tsum_inv_two_pow, mul_one]
  have hWle : prop1SWF a b x ≤ prop1SWF a b y := hmono y x hle_pt
  rw [hWx, hWy] at hWle
  linarith

/-- Sharp necessity of `0 ≤ c` for Generalized Equity: whenever `a < b < c < d < e` and `c < 0`,
`prop1SWF a b` fails Generalized Equity on `{a, b, c, d, e}`. -/
theorem prop1_not_ge_of_c_lt_zero {a b c d e : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hde : d < e) (hc : c < 0) :
    ¬ IsGESWF (prop1SWF a b (Y := ({a, b, c, d, e} : Set ℝ))) := by
  classical
  let Y : Set ℝ := {a, b, c, d, e}
  have haY : a ∈ Y := by simp [Y]
  have hcY : c ∈ Y := by simp [Y]
  have hdY : d ∈ Y := by simp [Y]
  have heY : e ∈ Y := by simp [Y]
  have hdc : 0 < d - c := sub_pos.mpr hcd
  have hc4 : 0 < -c / 4 := by linarith
  obtain ⟨K₀, hK₀⟩ := exists_pow_lt_of_lt_one (div_pos hc4 hdc) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨K₁, hK₁⟩ := exists_pow_lt_of_lt_one hc4 (by norm_num : (1 / 2 : ℝ) < 1)
  let K := max K₀ K₁
  have hpow0 : (d - c) * (1 / 2 : ℝ) ^ (K + 2) < -c / 4 := by
    have hle : (1 / 2 : ℝ) ^ (K + 2) ≤ (1 / 2 : ℝ) ^ K₀ :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (le_trans (le_max_left K₀ K₁) (by omega))
    have hlt : (1 / 2 : ℝ) ^ (K + 2) < (-c / 4) / (d - c) := lt_of_le_of_lt hle hK₀
    have hmul : (d - c) * (1 / 2 : ℝ) ^ (K + 2) < (d - c) * ((-c / 4) / (d - c)) :=
      mul_lt_mul_of_pos_left hlt hdc
    have heq : (d - c) * ((-c / 4) / (d - c)) = -c / 4 := by
      have hne : d - c ≠ 0 := hdc.ne'
      field_simp
    linarith
  have hpow1 : (1 / 2 : ℝ) ^ (K + 1) < -c / 4 := by
    have hle : (1 / 2 : ℝ) ^ (K + 1) ≤ (1 / 2 : ℝ) ^ K₁ :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (le_trans (le_max_right K₀ K₁) (by omega))
    exact lt_of_le_of_lt hle hK₁
  let x : ℕ → Y := fun n ↦ if n = K + 1 then ⟨d, hdY⟩ else ⟨c, hcY⟩
  let y : ℕ → Y := fun n ↦
    if n = K then ⟨a, haY⟩ else if n = K + 1 then ⟨e, heY⟩ else ⟨c, hcY⟩
  have hKne : K ≠ K + 1 := by omega
  have hpair : IsGEPair (Order.PairingFn.swap K (K + 1)) x y := by
    refine ⟨⟨K, by simp⟩, fun i hi ↦ ?_, fun k hk ↦ ?_⟩
    · simp only [Order.PairingFn.dom_swap, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
      rcases hi with rfl | rfl
      · simp only [Order.PairingFn.apply_swap, Equiv.swap_apply_left]
        refine Or.inl ⟨?_, ?_, ?_⟩
        · simp [x, y, hab.trans hbc]
        · simp [x, hcd]
        · simp [x, y, hde]
      · simp only [Order.PairingFn.apply_swap, Equiv.swap_apply_right]
        refine Or.inr ⟨?_, ?_, ?_⟩
        · simp [x, y, hab.trans hbc]
        · simp [x, hcd]
        · simp [x, y, hde]
    · simp only [Order.PairingFn.dom_swap, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hk
      simp [x, y, hk.1, hk.2]
  have hWy : prop1SWF a b y = -((1 / 2 : ℝ) ^ (K + 1)) := by
    have hne : (prop1N a y).Nonempty ∨ (prop1M b y).Nonempty := Or.inl ⟨K, by simp [prop1N, y]⟩
    rw [prop1SWF_eq_tsum_term hab hne]
    have hterm : (fun n : ℕ ↦ prop1Term a b (y n : ℝ) n) =
        fun n ↦ if n = K then -((1 / 2 : ℝ) ^ (n + 1)) else 0 := by
      ext n
      by_cases hnK : n = K
      · subst hnK; simp [y, prop1Term_a]
      · by_cases hnK1 : n = K + 1
        · subst hnK1
          simp [y, prop1Term_of_ne (hab.trans (hbc.trans (hcd.trans hde))).ne'
            (hbc.trans (hcd.trans hde)).ne']
        · simp [y, hnK, hnK1, prop1Term_of_ne (hab.trans hbc).ne' hbc.ne']
    rw [hterm, tsum_ite_eq]
  have hWx : prop1SWF a b x = c + (d - c) * (1 / 2 : ℝ) ^ (K + 2) := by
    have hNx : prop1N a x = ∅ := by
      ext n
      simp only [prop1N, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      by_cases hn : n = K + 1
      · simp [x, hn, (hab.trans (hbc.trans hcd)).ne']
      · simp [x, hn, (hab.trans hbc).ne']
    have hMx : prop1M b x = ∅ := by
      ext n
      simp only [prop1M, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      by_cases hn : n = K + 1
      · simp [x, hn, (hbc.trans hcd).ne']
      · simp [x, hn, hbc.ne']
    have hnot : ¬ ((prop1N a x).Nonempty ∨ (prop1M b x).Nonempty) := by
      rw [hNx, hMx]; simp
    rw [prop1SWF_of_empty hnot]
    have hsplit : (fun n : ℕ ↦ (x n : ℝ) / (2 : ℝ) ^ (n + 1)) =
        fun n ↦ c * (2 : ℝ)⁻¹ ^ (n + 1) +
          (if n = K + 1 then (d - c) * (1 / 2 : ℝ) ^ (K + 2) else 0) := by
      ext n
      by_cases hn : n = K + 1
      · subst hn
        simp only [x, ↓reduceIte, div_eq_mul_inv]
        norm_num [← inv_pow]
        ring
      · simp [x, hn, div_eq_mul_inv, ← inv_pow]
    have hs1 : Summable (fun n : ℕ ↦ c * (2 : ℝ)⁻¹ ^ (n + 1)) := by
      simpa only [one_div] using summable_half_pow.mul_left c
    have hs2 : Summable (fun n : ℕ ↦ if n = K + 1 then (d - c) * (1 / 2 : ℝ) ^ (K + 2) else 0) :=
      (hasSum_single (K + 1) fun n hn ↦ by simp [hn]).summable
    rw [hsplit, Summable.tsum_add hs1 hs2, tsum_mul_left, tsum_inv_two_pow, tsum_ite_eq]
    ring
  intro hGE
  have hlt := (strictPart_swfRel _ x y).mp (hGE x y ⟨Order.PairingFn.swap K (K + 1), hpair⟩)
  rw [hWx, hWy] at hlt
  linarith

/-- Counterexample showing that without `0 ≤ c`, `prop1SWF` on `{-5, -4, -3, -2, -1}` fails
Generalized Equity, Monotonicity, and Weak Pareto. -/
theorem prop1_counterexample_neg_c :
    let Y : Set ℝ := {(-5 : ℝ), -4, -3, -2, -1}
    ¬ IsGESWF (prop1SWF (-5) (-4) (Y := Y)) ∧
      ¬ IsMonoSWF (prop1SWF (-5) (-4) (Y := Y)) ∧
      ¬ IsWeakParetoSWF (prop1SWF (-5) (-4) (Y := Y)) := by
  classical
  let Y : Set ℝ := {(-5 : ℝ), -4, -3, -2, -1}
  have h4Y : (-4 : ℝ) ∈ Y := by simp [Y]
  have h3Y : (-3 : ℝ) ∈ Y := by simp [Y]
  have h2Y : (-2 : ℝ) ∈ Y := by simp [Y]
  have hge : ¬ IsGESWF (prop1SWF (-5) (-4) (Y := Y)) :=
    prop1_not_ge_of_c_lt_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hmono : ¬ IsMonoSWF (prop1SWF (-5) (-4) (Y := Y)) :=
    prop1_not_mono_of_c_lt_zero (by norm_num) (by norm_num) (by norm_num)
  have hwp : ¬ IsWeakParetoSWF (prop1SWF (-5) (-4) (Y := Y)) := by
    intro hWP
    let x : ℕ → Y := fun n ↦ if n = 0 then ⟨-4, h4Y⟩ else ⟨-3, h3Y⟩
    let y : ℕ → Y := fun n ↦ if n = 0 then ⟨-3, h3Y⟩ else ⟨-2, h2Y⟩
    have hxy : ∀ n : ℕ, (x n : ℝ) < y n := by
      intro n
      rcases n with _ | n <;> simp [x, y] <;> norm_num
    have hWx : prop1SWF (-5) (-4) x = -1 / 3 := by
      have hne : (prop1N (-5) x).Nonempty ∨ (prop1M (-4) x).Nonempty :=
        Or.inr ⟨0, by simp [prop1M, x]⟩
      rw [prop1SWF_eq_tsum_term (by norm_num) hne]
      have hterm : (fun n : ℕ ↦ prop1Term (-5) (-4) (x n : ℝ) n) =
          fun n ↦ if n = 0 then -((1 / 3 : ℝ) ^ (n + 1)) else 0 := by
        ext n
        rcases n with _ | n
        · simp [x, prop1Term_b (by norm_num : (-5 : ℝ) < -4)]
        · simp [x, prop1Term_of_ne (by norm_num : (-3 : ℝ) ≠ -5) (by norm_num : (-3 : ℝ) ≠ -4)]
      rw [hterm, tsum_ite_eq]
      norm_num
    have hWy : prop1SWF (-5) (-4) y = -5 / 2 := by
      have hNy : prop1N (-5) y = ∅ := by
        ext n; rcases n with _ | n <;> simp [prop1N, y]
      have hMy : prop1M (-4) y = ∅ := by
        ext n; rcases n with _ | n <;> simp [prop1M, y]
      have hnot : ¬ ((prop1N (-5) y).Nonempty ∨ (prop1M (-4) y).Nonempty) := by
        rw [hNy, hMy]; simp
      rw [prop1SWF_of_empty hnot]
      have hsplit : (fun n : ℕ ↦ (y n : ℝ) / (2 : ℝ) ^ (n + 1)) =
          fun n ↦ (-2 : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1) + (if n = 0 then (-1 / 2 : ℝ) else 0) := by
        ext n
        rcases n with _ | n
        · simp [y]; norm_num
        · simp [y, div_eq_mul_inv, ← inv_pow]
      have hs1 : Summable (fun n : ℕ ↦ (-2 : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1)) := by
        simpa only [one_div] using summable_half_pow.mul_left (-2 : ℝ)
      have hs2 : Summable (fun n : ℕ ↦ if n = 0 then (-1 / 2 : ℝ) else 0) :=
        (hasSum_single 0 fun n hn ↦ by simp [hn]).summable
      rw [hsplit, Summable.tsum_add hs1 hs2, tsum_mul_left, tsum_inv_two_pow, tsum_ite_eq]
      norm_num
    have hlt := (strictPart_swfRel _ y x).mp (hWP y x hxy)
    rw [hWx, hWy] at hlt
    linarith
  exact ⟨hge, hmono, hwp⟩

private lemma prop1SWF_nonneg_of_empty {a b c d e : ℝ} (hcd : c < d) (hde : d < e) (hc : 0 ≤ c)
    {x : ℕ → ({a, b, c, d, e} : Set ℝ)}
    (hx : ¬ ((prop1N a x).Nonempty ∨ (prop1M b x).Nonempty)) :
    0 ≤ prop1SWF a b x := by
  rw [prop1SWF_of_empty hx]
  refine tsum_nonneg fun n ↦ ?_
  have ha : (x n : ℝ) ≠ a := fun hna ↦ hx (Or.inl ⟨n, hna⟩)
  have hb : (x n : ℝ) ≠ b := fun hnb ↦ hx (Or.inr ⟨n, hnb⟩)
  have hcx : c ≤ (x n : ℝ) := fiveSet_ge_c_of_not_ab hcd hde (x n).2 ha hb
  have hx0 : 0 ≤ (x n : ℝ) := hc.trans hcx
  positivity

/-- Repaired Generalized Equity for `prop1SWF` on `{a, b, c, d, e}` with `a < b < c < d < e` and
`0 ≤ c`. -/
theorem prop1SWF_isGESWF {a b c d e : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (hc : 0 ≤ c) :
    IsGESWF (prop1SWF a b (Y := ({a, b, c, d, e} : Set ℝ))) := by
  rintro x y ⟨α, ⟨i₀, hi₀⟩, hpair, houtside⟩
  rw [strictPart_swfRel]
  have hy_nonempty : (prop1N a y).Nonempty ∨ (prop1M b y).Nonempty := by
    let j₀ := α.apply i₀ hi₀
    rcases hpair i₀ hi₀ with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · obtain ⟨hy_ab, _⟩ := prop1Term_ge_quad hab hbc hcd hde (y i₀).2 (x i₀).2 (x j₀).2 (y j₀).2
        h1 h2 h3 0 0
      rcases hy_ab with ha | hb
      · exact Or.inl ⟨i₀, ha⟩
      · exact Or.inr ⟨i₀, hb⟩
    · obtain ⟨hy_ab, _⟩ := prop1Term_ge_quad hab hbc hcd hde (y j₀).2 (x j₀).2 (x i₀).2 (y i₀).2
        h1 h2 h3 0 0
      rcases hy_ab with ha | hb
      · exact Or.inl ⟨j₀, ha⟩
      · exact Or.inr ⟨j₀, hb⟩
  by_cases hx_nonempty : (prop1N a x).Nonempty ∨ (prop1M b x).Nonempty
  · rw [prop1SWF_eq_tsum_term hab hy_nonempty, prop1SWF_eq_tsum_term hab hx_nonempty]
    have hle : ∀ n : ℕ, prop1Term a b (y n : ℝ) n ≤ prop1Term a b (x n : ℝ) n := by
      intro n
      by_cases hn : n ∈ α.Dom
      · let m := α.apply n hn
        rcases hpair n hn with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · exact le_of_lt (prop1Term_ge_quad hab hbc hcd hde (y n).2 (x n).2 (x m).2 (y m).2
            h1 h2 h3 n m).2.1
        · exact (prop1Term_ge_quad hab hbc hcd hde (y m).2 (x m).2 (x n).2 (y n).2
            h1 h2 h3 m n).2.2
      · rw [houtside n hn]
    have hlt_ex : ∃ n : ℕ, prop1Term a b (y n : ℝ) n < prop1Term a b (x n : ℝ) n := by
      let j₀ := α.apply i₀ hi₀
      rcases hpair i₀ hi₀ with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact ⟨i₀, (prop1Term_ge_quad hab hbc hcd hde (y i₀).2 (x i₀).2 (x j₀).2 (y j₀).2
          h1 h2 h3 i₀ j₀).2.1⟩
      · exact ⟨j₀, (prop1Term_ge_quad hab hbc hcd hde (y j₀).2 (x j₀).2 (x i₀).2 (y i₀).2
          h1 h2 h3 j₀ i₀).2.1⟩
    rcases hlt_ex with ⟨k₀, hk₀⟩
    exact (summable_prop1Term hab y).tsum_lt_tsum hle hk₀ (summable_prop1Term hab x)
  · exact (prop1SWF_neg_of_nonempty hab hy_nonempty).trans_le
      (prop1SWF_nonneg_of_empty hcd hde hc hx_nonempty)

/-- Repaired Monotonicity for `prop1SWF` on `{a, b, c, d, e}` with `a < b < c < d < e` and
`0 ≤ c`. -/
theorem prop1SWF_isMonoSWF {a b c d e : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (hc : 0 ≤ c) :
    IsMonoSWF (prop1SWF a b (Y := ({a, b, c, d, e} : Set ℝ))) := by
  intro x y hyx
  change prop1SWF a b y ≤ prop1SWF a b x
  by_cases hx_nonempty : (prop1N a x).Nonempty ∨ (prop1M b x).Nonempty
  · have hy_nonempty : (prop1N a y).Nonempty ∨ (prop1M b y).Nonempty := by
      rcases hx_nonempty with ⟨n, hn⟩ | ⟨n, hn⟩
      · change (x n : ℝ) = a at hn
        have hynx := hyx n
        rw [hn] at hynx
        have ha : (y n : ℝ) = a := by
          rcases mem_fiveSet_iff.mp (y n).2 with h | h | h | h | h <;> first | exact h | linarith
        exact Or.inl ⟨n, ha⟩
      · change (x n : ℝ) = b at hn
        have hynx := hyx n
        rw [hn] at hynx
        rcases mem_fiveSet_iff.mp (y n).2 with h | h | h | h | h
        · exact Or.inl ⟨n, h⟩
        · exact Or.inr ⟨n, h⟩
        · linarith
        · linarith
        · linarith
    rw [prop1SWF_eq_tsum_term hab hy_nonempty, prop1SWF_eq_tsum_term hab hx_nonempty]
    exact (summable_prop1Term hab y).tsum_le_tsum
      (fun n ↦ prop1Term_mono hab hbc hcd hde (y n).2 (hyx n) n)
      (summable_prop1Term hab x)
  · by_cases hy_nonempty : (prop1N a y).Nonempty ∨ (prop1M b y).Nonempty
    · exact le_of_lt ((prop1SWF_neg_of_nonempty hab hy_nonempty).trans_le
        (prop1SWF_nonneg_of_empty hcd hde hc hx_nonempty))
    · rw [prop1SWF_of_empty hy_nonempty, prop1SWF_of_empty hx_nonempty]
      refine (summable_div_pow_two_of_bdd fiveSet_bdd y).tsum_le_tsum (fun n ↦ ?_)
        (summable_div_pow_two_of_bdd fiveSet_bdd x)
      exact div_le_div_of_nonneg_right (hyx n) (by positivity)

/-- Repaired Weak Pareto for `prop1SWF` on `{a, b, c, d, e}` with `a < b < c < d < e` and
`0 ≤ c`. -/
theorem prop1SWF_isWeakParetoSWF {a b c d e : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hde : d < e) (hc : 0 ≤ c) :
    IsWeakParetoSWF (prop1SWF a b (Y := ({a, b, c, d, e} : Set ℝ))) := by
  intro x y hyx
  rw [strictPart_swfRel]
  by_cases hy_nonempty : (prop1N a y).Nonempty ∨ (prop1M b y).Nonempty
  · by_cases hx_nonempty : (prop1N a x).Nonempty ∨ (prop1M b x).Nonempty
    · rw [prop1SWF_eq_tsum_term hab hy_nonempty, prop1SWF_eq_tsum_term hab hx_nonempty]
      have hle : ∀ n : ℕ, prop1Term a b (y n : ℝ) n ≤ prop1Term a b (x n : ℝ) n := fun n ↦
        prop1Term_mono hab hbc hcd hde (y n).2 (le_of_lt (hyx n)) n
      have hlt : ∃ n : ℕ, prop1Term a b (y n : ℝ) n < prop1Term a b (x n : ℝ) n := by
        rcases hy_nonempty with ⟨n, hn⟩ | ⟨n, hn⟩
        · exact ⟨n, prop1Term_lt_of_ab hab (Or.inl hn) (hyx n) n⟩
        · exact ⟨n, prop1Term_lt_of_ab hab (Or.inr hn) (hyx n) n⟩
      rcases hlt with ⟨k₀, hk₀⟩
      exact (summable_prop1Term hab y).tsum_lt_tsum hle hk₀ (summable_prop1Term hab x)
    · exact (prop1SWF_neg_of_nonempty hab hy_nonempty).trans_le
        (prop1SWF_nonneg_of_empty hcd hde hc hx_nonempty)
  · have hx_nonempty : ¬ ((prop1N a x).Nonempty ∨ (prop1M b x).Nonempty) := by
      rintro (⟨n, hn⟩ | ⟨n, hn⟩)
      · change (x n : ℝ) = a at hn
        have hya : (y n : ℝ) ≠ a := fun h ↦ hy_nonempty (Or.inl ⟨n, h⟩)
        have hyb : (y n : ℝ) ≠ b := fun h ↦ hy_nonempty (Or.inr ⟨n, h⟩)
        have hcy : c ≤ (y n : ℝ) := fiveSet_ge_c_of_not_ab hcd hde (y n).2 hya hyb
        have hynx := hyx n
        rw [hn] at hynx
        linarith
      · change (x n : ℝ) = b at hn
        have hya : (y n : ℝ) ≠ a := fun h ↦ hy_nonempty (Or.inl ⟨n, h⟩)
        have hyb : (y n : ℝ) ≠ b := fun h ↦ hy_nonempty (Or.inr ⟨n, h⟩)
        have hcy : c ≤ (y n : ℝ) := fiveSet_ge_c_of_not_ab hcd hde (y n).2 hya hyb
        have hynx := hyx n
        rw [hn] at hynx
        linarith
    rw [prop1SWF_of_empty hy_nonempty, prop1SWF_of_empty hx_nonempty]
    refine (summable_div_pow_two_of_bdd fiveSet_bdd y).tsum_lt_tsum (fun n ↦ ?_) (i := 0) ?_
      (summable_div_pow_two_of_bdd fiveSet_bdd x)
    · exact div_le_div_of_nonneg_right (le_of_lt (hyx n)) (by positivity)
    · exact div_lt_div_of_pos_right (hyx 0) (by positivity)

end Proposition1

section Proposition2

/-- Set of periods where stream `x` takes the extreme utility levels `a` or `g`. -/
def prop2N (a g : ℝ) {Y : Set ℝ} (x : ℕ → Y) : Set ℕ :=
  {n : ℕ | (x n : ℝ) = a ∨ (x n : ℝ) = g}

/-- Set of periods where stream `x` takes the near-extreme utility levels `b` or `f`. -/
def prop2M (b f : ℝ) {Y : Set ℝ} (x : ℕ → Y) : Set ℕ :=
  {n : ℕ | (x n : ℝ) = b ∨ (x n : ℝ) = f}

/-- Discounted social welfare function for seven-element utility domains `{a, b, c, d, e, f, g}`
with `a < b < c < d < e < f < g`. -/
noncomputable def prop2SWF (a b f g : ℝ) {Y : Set ℝ} (x : ℕ → Y) : ℝ := by
  classical
  exact if (prop2N a g x).Nonempty ∨ (prop2M b f x).Nonempty then
    -(∑' n : ℕ, if n ∈ prop2N a g x then (1 / 2 : ℝ) ^ (n + 1) else 0) -
      (∑' n : ℕ, if n ∈ prop2M b f x then (1 / 3 : ℝ) ^ (n + 1) else 0)
  else
    0

private noncomputable def prop2Term (a b f g u : ℝ) (n : ℕ) : ℝ :=
  @ite ℝ (u = a ∨ u = g) (Classical.propDecidable _) (-(1 / 2 : ℝ) ^ (n + 1))
    (@ite ℝ (u = b ∨ u = f) (Classical.propDecidable _) (-(1 / 3 : ℝ) ^ (n + 1)) 0)

private lemma prop2Term_ag {a b f g u : ℝ} (h : u = a ∨ u = g) (n : ℕ) :
    prop2Term a b f g u n = -(1 / 2 : ℝ) ^ (n + 1) := by
  rw [prop2Term]
  split_ifs
  rfl

private lemma prop2Term_bf {a b f g u : ℝ} (hag : u ≠ a ∧ u ≠ g) (hbf : u = b ∨ u = f) (n : ℕ) :
    prop2Term a b f g u n = -(1 / 3 : ℝ) ^ (n + 1) := by
  rw [prop2Term]
  split_ifs with h1
  · exact absurd h1 (not_or.mpr hag)
  · rfl

private lemma prop2Term_zero {a b f g u : ℝ} (hag : u ≠ a ∧ u ≠ g) (hbf : u ≠ b ∧ u ≠ f)
    (n : ℕ) : prop2Term a b f g u n = 0 := by
  rw [prop2Term]
  split_ifs with h1 h2
  · exact absurd h1 (not_or.mpr hag)
  · exact absurd h2 (not_or.mpr hbf)
  · rfl

private lemma prop2Term_eq {a b c d e f g : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hde : d < e) (hef : e < f) (hfg : f < g) {Y : Set ℝ} (x : ℕ → Y) (n : ℕ) :
    prop2Term a b f g (x n : ℝ) n =
      -(@ite ℝ ((x n : ℝ) = a ∨ (x n : ℝ) = g) (Classical.propDecidable _)
        ((1 / 2 : ℝ) ^ (n + 1)) 0) +
        -(@ite ℝ ((x n : ℝ) = b ∨ (x n : ℝ) = f) (Classical.propDecidable _)
          ((1 / 3 : ℝ) ^ (n + 1)) 0) := by
  rw [prop2Term]
  split_ifs with h1 h2
  · rcases h1 with h | h <;> rcases h2 with h' | h' <;> linarith
  · simp only [neg_zero, add_zero]
  · simp only [neg_zero, zero_add]
  · simp only [neg_zero, add_zero]

private lemma summable_prop2Term {a b c d e f g : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hde : d < e) (hef : e < f) (hfg : f < g) {Y : Set ℝ} (x : ℕ → Y) :
    Summable (fun n : ℕ ↦ prop2Term a b f g (x n : ℝ) n) := by
  simp_rw [prop2Term_eq hab hbc hcd hde hef hfg x]
  exact (@summable_ite_half (fun n ↦ (x n : ℝ) = a ∨ (x n : ℝ) = g)
    (fun n ↦ Classical.propDecidable _)).neg.add
    (@summable_ite_third (fun n ↦ (x n : ℝ) = b ∨ (x n : ℝ) = f)
      (fun n ↦ Classical.propDecidable _)).neg

private lemma prop2SWF_eq_tsum_term {a b c d e f g : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hde : d < e) (hef : e < f) (hfg : f < g) {Y : Set ℝ} (x : ℕ → Y) :
    prop2SWF a b f g x = ∑' n : ℕ, prop2Term a b f g (x n : ℝ) n := by
  classical
  have h1 :
      (∑' n : ℕ, if n ∈ prop2N a g x then (1 / 2 : ℝ) ^ (n + 1) else 0) =
        ∑' n : ℕ, @ite ℝ ((x n : ℝ) = a ∨ (x n : ℝ) = g) (Classical.propDecidable _)
          ((1 / 2 : ℝ) ^ (n + 1)) 0 := by
    congr 1
  have h2 :
      (∑' n : ℕ, if n ∈ prop2M b f x then (1 / 3 : ℝ) ^ (n + 1) else 0) =
        ∑' n : ℕ, @ite ℝ ((x n : ℝ) = b ∨ (x n : ℝ) = f) (Classical.propDecidable _)
          ((1 / 3 : ℝ) ^ (n + 1)) 0 := by
    congr 1
  have hsum :
      -(∑' n : ℕ, if n ∈ prop2N a g x then (1 / 2 : ℝ) ^ (n + 1) else 0) -
        (∑' n : ℕ, if n ∈ prop2M b f x then (1 / 3 : ℝ) ^ (n + 1) else 0) =
      ∑' n : ℕ, prop2Term a b f g (x n : ℝ) n := by
    rw [h1, h2]
    simp_rw [prop2Term_eq hab hbc hcd hde hef hfg x]
    rw [Summable.tsum_add
      (@summable_ite_half (fun n ↦ (x n : ℝ) = a ∨ (x n : ℝ) = g)
        (fun n ↦ Classical.propDecidable _)).neg
      (@summable_ite_third (fun n ↦ (x n : ℝ) = b ∨ (x n : ℝ) = f)
        (fun n ↦ Classical.propDecidable _)).neg,
      tsum_neg, tsum_neg]
    ring
  rw [prop2SWF]
  split_ifs with h
  · exact hsum
  · have hzero : (fun n : ℕ ↦ prop2Term a b f g (x n : ℝ) n) = fun _ ↦ 0 := by
      ext n
      rw [prop2Term]
      split_ifs with h1' h2'
      · exact absurd (Or.inl ⟨n, h1'⟩) h
      · exact absurd (Or.inr ⟨n, h2'⟩) h
      · rfl
    rw [hzero, tsum_zero]

private lemma prop2Term_nonpos (a b f g u : ℝ) (n : ℕ) : prop2Term a b f g u n ≤ 0 := by
  rw [prop2Term]
  split_ifs
  · exact neg_nonpos.mpr (by positivity)
  · exact neg_nonpos.mpr (by positivity)
  · exact le_rfl

private lemma prop2Term_ge_quad {a b c d e f g : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hde : d < e) (hef : e < f) (hfg : f < g) {u₁ u₂ u₃ u₄ : ℝ}
    (h1 : u₁ ∈ ({a, b, c, d, e, f, g} : Set ℝ)) (h2 : u₂ ∈ ({a, b, c, d, e, f, g} : Set ℝ))
    (h3 : u₃ ∈ ({a, b, c, d, e, f, g} : Set ℝ)) (h4 : u₄ ∈ ({a, b, c, d, e, f, g} : Set ℝ))
    (h12 : u₁ < u₂) (h23 : u₂ < u₃) (h34 : u₃ < u₄) (n m : ℕ) :
    prop2Term a b f g u₁ n ≤ prop2Term a b f g u₂ n ∧
      prop2Term a b f g u₄ m ≤ prop2Term a b f g u₃ m ∧
      (prop2Term a b f g u₁ n < prop2Term a b f g u₂ n ∨
        prop2Term a b f g u₄ m < prop2Term a b f g u₃ m) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2 h3 h4
  have hu2_bcde : u₂ = b ∨ u₂ = c ∨ u₂ = d ∨ u₂ = e := by
    rcases h2 with h | h | h | h | h | h | h
    · exfalso; rcases h1 with h' | h' | h' | h' | h' | h' | h' <;> linarith
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exfalso; rcases h3 with h' | h' | h' | h' | h' | h' | h' <;>
        rcases h4 with h'' | h'' | h'' | h'' | h'' | h'' | h'' <;> linarith
    · exfalso; rcases h3 with h' | h' | h' | h' | h' | h' | h' <;> linarith
  have hu3_cdef : u₃ = c ∨ u₃ = d ∨ u₃ = e ∨ u₃ = f := by
    rcases h3 with h | h | h | h | h | h | h
    · exfalso; rcases h2 with h' | h' | h' | h' | h' | h' | h' <;> linarith
    · exfalso; rcases h1 with h' | h' | h' | h' | h' | h' | h' <;>
        rcases h2 with h'' | h'' | h'' | h'' | h'' | h'' | h'' <;> linarith
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exfalso; rcases h4 with h' | h' | h' | h' | h' | h' | h' <;> linarith
  have hu1_of_b : u₂ = b → u₁ = a := by
    intro hu2
    rcases h1 with h | h | h | h | h | h | h <;> first | exact h | linarith
  have hu4_of_f : u₃ = f → u₄ = g := by
    intro hu3
    rcases h4 with h | h | h | h | h | h | h <;> first | exact h | linarith
  have ht_zero : ∀ w : ℝ, b < w → w < f → ∀ k : ℕ, prop2Term a b f g w k = 0 :=
    fun w hbw hwf k ↦ prop2Term_zero ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ k
  have hle_left : prop2Term a b f g u₁ n ≤ prop2Term a b f g u₂ n := by
    rcases hu2_bcde with hu2 | hu2 | hu2 | hu2
    · rw [hu2, hu1_of_b hu2, prop2Term_ag (Or.inl rfl),
        prop2Term_bf ⟨by linarith, by linarith⟩ (Or.inl rfl)]
      exact le_of_lt (neg_half_pow_lt_neg_third_pow n)
    · rw [hu2, ht_zero c hbc (hcd.trans (hde.trans hef)) n]; exact prop2Term_nonpos a b f g u₁ n
    · rw [hu2, ht_zero d (hbc.trans hcd) (hde.trans hef) n]; exact prop2Term_nonpos a b f g u₁ n
    · rw [hu2, ht_zero e (hbc.trans (hcd.trans hde)) hef n]; exact prop2Term_nonpos a b f g u₁ n
  have hle_right : prop2Term a b f g u₄ m ≤ prop2Term a b f g u₃ m := by
    rcases hu3_cdef with hu3 | hu3 | hu3 | hu3
    · rw [hu3, ht_zero c hbc (hcd.trans (hde.trans hef)) m]; exact prop2Term_nonpos a b f g u₄ m
    · rw [hu3, ht_zero d (hbc.trans hcd) (hde.trans hef) m]; exact prop2Term_nonpos a b f g u₄ m
    · rw [hu3, ht_zero e (hbc.trans (hcd.trans hde)) hef m]; exact prop2Term_nonpos a b f g u₄ m
    · rw [hu3, hu4_of_f hu3, prop2Term_ag (Or.inr rfl),
        prop2Term_bf ⟨by linarith, by linarith⟩ (Or.inr rfl)]
      exact le_of_lt (neg_half_pow_lt_neg_third_pow m)
  have hstrict : prop2Term a b f g u₁ n < prop2Term a b f g u₂ n ∨
      prop2Term a b f g u₄ m < prop2Term a b f g u₃ m := by
    rcases hu2_bcde with hu2 | hu2 | hu2_de
    · refine Or.inl ?_
      rw [hu2, hu1_of_b hu2, prop2Term_ag (Or.inl rfl),
        prop2Term_bf ⟨by linarith, by linarith⟩ (Or.inl rfl)]
      exact neg_half_pow_lt_neg_third_pow n
    · refine Or.inl ?_
      have hu1_ab : u₁ = a ∨ u₁ = b := by
        rcases h1 with h | h | h | h | h | h | h <;>
          first | exact Or.inl h | exact Or.inr h | linarith
      rw [hu2, ht_zero c hbc (hcd.trans (hde.trans hef)) n]
      rcases hu1_ab with hua | hub
      · rw [hua, prop2Term_ag (Or.inl rfl)]; exact neg_lt_zero.mpr (by positivity)
      · rw [hub, prop2Term_bf ⟨by linarith, by linarith⟩ (Or.inl rfl)]
        exact neg_lt_zero.mpr (by positivity)
    · refine Or.inr ?_
      have hu3_ef : u₃ = e ∨ u₃ = f := by
        rcases hu2_de with hu2 | hu2 <;> rcases hu3_cdef with hu3 | hu3 | hu3 | hu3 <;>
          first | exact Or.inl hu3 | exact Or.inr hu3 | linarith
      rcases hu3_ef with hu3 | hu3
      · have hu4_fg : u₄ = f ∨ u₄ = g := by
          rcases h4 with h | h | h | h | h | h | h <;>
            first | exact Or.inl h | exact Or.inr h | linarith
        rw [hu3, ht_zero e (hbc.trans (hcd.trans hde)) hef m]
        rcases hu4_fg with huf | hug
        · rw [huf, prop2Term_bf ⟨by linarith, by linarith⟩ (Or.inr rfl)]
          exact neg_lt_zero.mpr (by positivity)
        · rw [hug, prop2Term_ag (Or.inr rfl)]; exact neg_lt_zero.mpr (by positivity)
      · rw [hu3, hu4_of_f hu3, prop2Term_ag (Or.inr rfl),
          prop2Term_bf ⟨by linarith, by linarith⟩ (Or.inr rfl)]
        exact neg_half_pow_lt_neg_third_pow m
  exact ⟨hle_left, hle_right, hstrict⟩

/-- `prop2SWF` satisfies Generalized Equity on `{a, b, c, d, e, f, g}` when
`a < b < c < d < e < f < g`. -/
theorem prop2SWF_isGESWF {a b c d e f g : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hde : d < e) (hef : e < f) (hfg : f < g) :
    IsGESWF (prop2SWF a b f g (Y := ({a, b, c, d, e, f, g} : Set ℝ))) := by
  rintro x y ⟨α, ⟨i₀, hi₀⟩, hpair, houtside⟩
  rw [strictPart_swfRel, prop2SWF_eq_tsum_term hab hbc hcd hde hef hfg y,
    prop2SWF_eq_tsum_term hab hbc hcd hde hef hfg x]
  have hle : ∀ n : ℕ, prop2Term a b f g (y n : ℝ) n ≤ prop2Term a b f g (x n : ℝ) n := by
    intro n
    by_cases hn : n ∈ α.Dom
    · let m := α.apply n hn
      rcases hpair n hn with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact (prop2Term_ge_quad hab hbc hcd hde hef hfg (y n).2 (x n).2 (x m).2 (y m).2
          h1 h2 h3 n m).1
      · exact (prop2Term_ge_quad hab hbc hcd hde hef hfg (y m).2 (x m).2 (x n).2 (y n).2
          h1 h2 h3 m n).2.1
    · rw [houtside n hn]
  have hlt_ex : ∃ n : ℕ, prop2Term a b f g (y n : ℝ) n < prop2Term a b f g (x n : ℝ) n := by
    let j₀ := α.apply i₀ hi₀
    rcases hpair i₀ hi₀ with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rcases (prop2Term_ge_quad hab hbc hcd hde hef hfg (y i₀).2 (x i₀).2 (x j₀).2 (y j₀).2
        h1 h2 h3 i₀ j₀).2.2 with hlt | hlt
      · exact ⟨i₀, hlt⟩
      · exact ⟨j₀, hlt⟩
    · rcases (prop2Term_ge_quad hab hbc hcd hde hef hfg (y j₀).2 (x j₀).2 (x i₀).2 (y i₀).2
        h1 h2 h3 j₀ i₀).2.2 with hlt | hlt
      · exact ⟨j₀, hlt⟩
      · exact ⟨i₀, hlt⟩
  rcases hlt_ex with ⟨k₀, hk₀⟩
  exact (summable_prop2Term hab hbc hcd hde hef hfg y).tsum_lt_tsum hle hk₀
    (summable_prop2Term hab hbc hcd hde hef hfg x)

end Proposition2

end Papers.arxiv_2012_06481
