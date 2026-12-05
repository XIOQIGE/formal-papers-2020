module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaomin Li, "Webster Sequences,
   Apportionment Problems, and Just-In-Time Sequencing", arXiv:2006.16237v4,
   https://arxiv.org/abs/2006.16237, DOI: https://doi.org/10.1016/j.dam.2021.09.020. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Data.Nat.Nth
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.NumberTheory.Real.Irrational

import PaperLib.NumberTheory.Equidistribution.MultiDim

/-!
# Foundations for Three-Part Webster Sequence Partitions

This module defines the basic objects, hypotheses, algorithms, counting functions, and concrete
irrationality and $\mathbb{Q}$-linear independence witnesses for three-part partitions of the
positive integers into one exact Webster sequence and two almost Webster sequences.

## Main declarations

- `Papers.arxiv_2006_16237.AbcCondition`: standing irrationality, positivity, unit-sum, and
  ordering hypotheses on density triples $(\alpha, \beta, \gamma)$, with projections and derived
  bounds.
- `Papers.arxiv_2006_16237.websterSeq`, `Papers.arxiv_2006_16237.websterSet`: the Webster
  sequence $a(n) = \lceil (n - 1/2) / \alpha \rceil$ ($n \ge 1$, $0$ at $n = 0$) and its
  positive range.
- `Papers.arxiv_2006_16237.countingFun`: counting function
  $A(n) = \#\{m \in \{1, \dots, n\} : m \in A\}$ with monotonicity, disjoint-union,
  set-difference, and strict-monotone sequence API.
- `Papers.arxiv_2006_16237.IsNatPartition`, `Papers.arxiv_2006_16237.IsNatPartition₃`,
  `Papers.arxiv_2006_16237.IsAlmostWebster`, `Papers.arxiv_2006_16237.QuotaConditionFor`,
  `Papers.arxiv_2006_16237.QuotaCondition`: partition predicates on $\mathbb{N}_{>0}$, almost
  Webster sequences, and the quota condition.
- `Papers.arxiv_2006_16237.shiftFract`, `Papers.arxiv_2006_16237.carryDelta`: shifted
  fractional parts $u_n = \{n\alpha + 1/2\}$ and the carry indicator $\delta(s, t)$.
- `Papers.arxiv_2006_16237.alg1BSeq`, `Papers.arxiv_2006_16237.alg1BSet`,
  `Papers.arxiv_2006_16237.alg1CSet`, `Papers.arxiv_2006_16237.alg1CSeq`: the elementwise
  partition construction (Algorithm 2.3) and strict monotonicity / almost-Webster guarantees.
- `Papers.arxiv_2006_16237.alg2ASet`, `Papers.arxiv_2006_16237.alg2BSet`,
  `Papers.arxiv_2006_16237.alg2CSet`: the membership-test partition construction (Algorithm 2.4)
  and unconditional three-part partition proof for $\alpha < 1/2$.
- `Papers.arxiv_2006_16237.errorCountB`, `Papers.arxiv_2006_16237.errorCountC`: discrepancy
  functions $E_{\widetilde{\beta}}(n)$ and $E_{\widetilde{\gamma}}(n)$ comparing perturbed counts
  to exact Webster counts.
- `Papers.arxiv_2006_16237.linearIndependent_cons_one_scaled_sqrt_two_sqrt_three`,
  `Papers.arxiv_2006_16237.abcCondition_witness`,
  `Papers.arxiv_2006_16237.abcCondition_oneSided_witness`: explicit $\mathbb{Q}$-linear
  independence and parameter-satisfiability witnesses.

## Source correspondence

Formalized from `main.tex` (`arXiv:2006.16237v4`):

- Section 1 / Section 2 (`Notations and Definitions`): `websterSeq`, `websterSet`, `countingFun`,
  `carryDelta`.
- Definition 2.1 (`Almost Webster sequence` and `Quota condition`): `IsAlmostWebster`,
  `QuotaConditionFor`, `QuotaCondition`.
- Section 2 (`Main Results`, Theorem 2.2 setup): `AbcCondition` and derived inequalities
  (`AbcCondition.alpha_lt_half`, `AbcCondition.beta_lt_half`, `AbcCondition.quarter_lt_gamma`,
  `AbcCondition.alpha_add_half_beta_lt_half`, `AbcCondition.half_lt_gamma_add_half_beta`).
- Section 2 (`Main Results`, shifted fractional parts): `shiftFract`,
  `shiftFract_ne_rat_mul_add_int`, `shiftFract_pos_of_irrational`, `shiftFract_mem_Ioo`,
  `shiftFract_ne_alpha`, `shiftFract_ne_half_alpha`, `shiftFract_ne_one_sub_alpha`,
  `shiftFract_ne_two_alpha`, `shiftFract_ne_one_sub_half_alpha`,
  `shiftFract_ne_three_halves_alpha`, `shiftFract_ne_half`, `shiftFract_add_ne_int_div_two`.
- Algorithm 2.3: `alg1BSeq`, `alg1BSet`, `alg1CSet`, `alg1CSeq`.
- Algorithm 2.4: `alg2ASet`, `alg2BSet`, `alg2CSet`, `isNatPartition₃_alg2`.
- Section 5 (`Proof of Proposition 2.6`): `shiftFract` applied to $\gamma$, `errorCountB`,
  `errorCountC`.
-/

public section

namespace Papers.arxiv_2006_16237

/-! ### Standing parameter hypothesis -/

/-- Standing condition on density triples $(\alpha, \beta, \gamma)$: all three are positive
irrationals summing to $1$ with $\beta < 1/2$ and $\alpha < \gamma$. -/
def AbcCondition (α β γ : ℝ) : Prop :=
  Irrational α ∧ Irrational β ∧ Irrational γ ∧
    0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧ β < 1 / 2 ∧ α < γ

/-- Definitional characterization of `AbcCondition`. -/
theorem abcCondition_def (α β γ : ℝ) :
    AbcCondition α β γ ↔
      Irrational α ∧ Irrational β ∧ Irrational γ ∧
        0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧ β < 1 / 2 ∧ α < γ :=
  Iff.rfl

namespace AbcCondition

/-- First density $\alpha$ is irrational. -/
theorem irrational_alpha {α β γ : ℝ} (h : AbcCondition α β γ) : Irrational α := h.1

/-- Second density $\beta$ is irrational. -/
theorem irrational_beta {α β γ : ℝ} (h : AbcCondition α β γ) : Irrational β := h.2.1

/-- Third density $\gamma$ is irrational. -/
theorem irrational_gamma {α β γ : ℝ} (h : AbcCondition α β γ) : Irrational γ := h.2.2.1

/-- First density $\alpha$ is positive. -/
theorem alpha_pos {α β γ : ℝ} (h : AbcCondition α β γ) : 0 < α := h.2.2.2.1

/-- Second density $\beta$ is positive. -/
theorem beta_pos {α β γ : ℝ} (h : AbcCondition α β γ) : 0 < β := h.2.2.2.2.1

/-- Third density $\gamma$ is positive. -/
theorem gamma_pos {α β γ : ℝ} (h : AbcCondition α β γ) : 0 < γ := h.2.2.2.2.2.1

/-- The three densities sum to $1$. -/
theorem sum_eq_one {α β γ : ℝ} (h : AbcCondition α β γ) : α + β + γ = 1 := h.2.2.2.2.2.2.1

/-- Second density $\beta$ is strictly less than $1/2$. -/
theorem beta_lt_half {α β γ : ℝ} (h : AbcCondition α β γ) : β < 1 / 2 := h.2.2.2.2.2.2.2.1

/-- First density $\alpha$ is strictly less than $\gamma$. -/
theorem alpha_lt_gamma {α β γ : ℝ} (h : AbcCondition α β γ) : α < γ := h.2.2.2.2.2.2.2.2

/-- First density $\alpha$ is strictly less than $1/2$. -/
theorem alpha_lt_half {α β γ : ℝ} (h : AbcCondition α β γ) : α < 1 / 2 := by
  linarith [h.sum_eq_one, h.alpha_lt_gamma, h.beta_pos]

/-- Third density $\gamma$ is strictly greater than $1/4$. -/
theorem quarter_lt_gamma {α β γ : ℝ} (h : AbcCondition α β γ) : 1 / 4 < γ := by
  linarith [h.sum_eq_one, h.alpha_lt_gamma, h.beta_lt_half]

/-- Combined bound $\alpha + \beta / 2 < 1 / 2$. -/
theorem alpha_add_half_beta_lt_half {α β γ : ℝ} (h : AbcCondition α β γ) :
    α + β / 2 < 1 / 2 := by linarith [h.sum_eq_one, h.alpha_lt_gamma]

/-- Combined bound $1 / 2 < \gamma + \beta / 2$. -/
theorem half_lt_gamma_add_half_beta {α β γ : ℝ} (h : AbcCondition α β γ) :
    1 / 2 < γ + β / 2 := by linarith [h.sum_eq_one, h.alpha_lt_gamma]

/-- First density $\alpha$ is strictly less than $1$. -/
theorem alpha_lt_one {α β γ : ℝ} (h : AbcCondition α β γ) : α < 1 :=
  h.alpha_lt_half.trans (by norm_num)

/-- Second density $\beta$ is strictly less than $1$. -/
theorem beta_lt_one {α β γ : ℝ} (h : AbcCondition α β γ) : β < 1 :=
  h.beta_lt_half.trans (by norm_num)

/-- Third density $\gamma$ is strictly less than $1$. -/
theorem gamma_lt_one {α β γ : ℝ} (h : AbcCondition α β γ) : γ < 1 := by
  linarith [h.sum_eq_one, h.alpha_pos, h.beta_pos]

/-- Reciprocal bound $1 < \alpha^{-1}$. -/
theorem one_lt_inv_alpha {α β γ : ℝ} (h : AbcCondition α β γ) : 1 < α⁻¹ :=
  (one_lt_inv₀ h.alpha_pos).mpr h.alpha_lt_one

/-- Reciprocal bound $2 < \beta^{-1}$. -/
theorem two_lt_inv_beta {α β γ : ℝ} (h : AbcCondition α β γ) : 2 < β⁻¹ := by
  rw [← one_div, lt_div_iff₀ h.beta_pos]; linarith [h.beta_lt_half]

/-- Identity $\gamma + \beta / 2 = 1 - (\alpha + \beta / 2)$. -/
theorem gamma_add_half_beta_eq_one_sub {α β γ : ℝ} (h : AbcCondition α β γ) :
    γ + β / 2 = 1 - (α + β / 2) := by linarith [h.sum_eq_one]

/-- The sum $\alpha + \beta$ is irrational. -/
theorem irrational_alpha_add_beta {α β γ : ℝ} (h : AbcCondition α β γ) : Irrational (α + β) := by
  rw [show α + β = ((1 : ℚ) : ℝ) - γ by push_cast; linarith [h.sum_eq_one]]
  exact h.irrational_gamma.ratCast_sub 1

end AbcCondition

/-! ### Webster sequences and counting functions -/

/-- The Webster sequence of density $\alpha$, sending $0 \mapsto 0$ and $n \ge 1$ to
$\lceil (n - 1/2) / \alpha \rceil_+$. -/
noncomputable def websterSeq (α : ℝ) (n : ℕ) : ℕ :=
  if n = 0 then 0 else ⌈((n : ℝ) - 1 / 2) / α⌉₊

/-- Definitional unfolding of `websterSeq`. -/
theorem websterSeq_def (α : ℝ) (n : ℕ) :
    websterSeq α n = if n = 0 then 0 else ⌈((n : ℝ) - 1 / 2) / α⌉₊ := by rfl

/-- At index $0$, `websterSeq` evaluates to $0$. -/
@[simp, grind =]
theorem websterSeq_zero (α : ℝ) : websterSeq α 0 = 0 := by simp [websterSeq]

/-- At positive indices $n > 0$, `websterSeq` equals $\lceil (n - 1/2) / \alpha \rceil_+$. -/
theorem websterSeq_of_pos (α : ℝ) {n : ℕ} (hn : 0 < n) :
    websterSeq α n = ⌈((n : ℝ) - 1 / 2) / α⌉₊ := by simp [websterSeq, hn.ne']

/-- For $\alpha > 0$ and $n > 0$, `websterSeq α n` is positive. -/
theorem websterSeq_pos {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 0 < n) :
    0 < websterSeq α n := by
  rw [websterSeq_of_pos α hn, Nat.ceil_pos]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact div_pos (by linarith) hα

/-- For $0 < \alpha < 1/2$ and $n > 0$, `websterSeq α n` is at least $2$. -/
theorem two_le_websterSeq_of_lt_half {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / 2)
    {n : ℕ} (hn : 0 < n) : 2 ≤ websterSeq α n := by
  rw [websterSeq_of_pos α hn]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact Nat.lt_ceil.mpr (by exact_mod_cast (lt_div_iff₀ hα0).mpr (by linarith))

/-- For $0 < \alpha < 1$, `websterSeq α` is strictly increasing on $\mathbb{N}$. -/
theorem websterSeq_strictMono {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    StrictMono (websterSeq α) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa only [websterSeq_zero] using websterSeq_pos hα0 Nat.one_pos
  · rw [websterSeq_of_pos α hn, websterSeq_of_pos α (Nat.succ_pos n)]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hceil := Nat.ceil_lt_add_one (div_nonneg (by linarith : 0 ≤ (n : ℝ) - 1 / 2) hα0.le)
    have hdiff : (((n + 1 : ℕ) : ℝ) - 1 / 2) / α - ((n : ℝ) - 1 / 2) / α = 1 / α := by
      push_cast; ring
    have h1div : (1 : ℝ) < 1 / α := (one_lt_div hα0).mpr hα1
    exact Nat.lt_ceil.mpr (by linarith)

/-- For $0 < \alpha < 1$, `websterSeq α` is injective. -/
theorem websterSeq_injective {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Function.Injective (websterSeq α) :=
  (websterSeq_strictMono hα0 hα1).injective

/-- For irrational $\alpha > 0$ and $n > 0$, $\lceil (n - 1/2) / \alpha \rceil_+ =
\lfloor (n - 1/2) / \alpha \rfloor_+ + 1$. -/
theorem websterSeq_eq_floor_add_one {α : ℝ} (hα : Irrational α) (hα0 : 0 < α)
    {n : ℕ} (hn : 0 < n) : websterSeq α n = ⌊((n : ℝ) - 1 / 2) / α⌋₊ + 1 := by
  rw [websterSeq_of_pos α hn]
  set x : ℝ := ((n : ℝ) - 1 / 2) / α
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hxpos : 0 < x := div_pos (by linarith) hα0
  have hxne : x ≠ (⌊x⌋₊ : ℝ) := by
    intro heq
    have hq : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    have hrat : x = (((n : ℚ) - 1 / 2 : ℚ) : ℝ) / α := by dsimp only [x]; push_cast; ring
    exact (hrat ▸ hα.ratCast_div (by linarith)).ne_nat ⌊x⌋₊ heq
  have h1 : ⌊x⌋₊ < ⌈x⌉₊ :=
    Nat.lt_ceil.mpr (lt_of_le_of_ne (Nat.floor_le hxpos.le) hxne.symm)
  have h2 : ⌈x⌉₊ ≤ ⌊x⌋₊ + 1 :=
    Nat.ceil_le.mpr (by push_cast; exact (Nat.lt_floor_add_one x).le)
  omega

/-- The set of positive-indexed values of the Webster sequence of density $\alpha$. -/
noncomputable def websterSet (α : ℝ) : Set ℕ := websterSeq α '' Set.Ioi 0

/-- Definitional unfolding of `websterSet`. -/
theorem websterSet_def (α : ℝ) : websterSet α = websterSeq α '' Set.Ioi 0 := by rfl

/-- Membership characterization for `websterSet`. -/
theorem mem_websterSet_iff {α : ℝ} {m : ℕ} :
    m ∈ websterSet α ↔ ∃ n : ℕ, 0 < n ∧ websterSeq α n = m := Iff.rfl

/-- Every element of `websterSet α` is positive when $\alpha > 0$. -/
theorem pos_of_mem_websterSet {α : ℝ} (hα : 0 < α) {m : ℕ} (hm : m ∈ websterSet α) :
    0 < m := by obtain ⟨n, hn, rfl⟩ := hm; exact websterSeq_pos hα hn

/-- For $\alpha > 0$, `websterSet α` is a subset of $\mathbb{N}_{>0}$. -/
theorem websterSet_subset_Ioi {α : ℝ} (hα : 0 < α) : websterSet α ⊆ Set.Ioi 0 :=
  fun _ hm ↦ pos_of_mem_websterSet hα hm

/-- Counting function $A(n) = \#\{m \in \{1, \dots, n\} : m \in A\}$ for $A \subseteq \mathbb{N}$.
-/
noncomputable def countingFun (A : Set ℕ) (n : ℕ) : ℕ := by
  classical exact ((Finset.Icc 1 n).filter (· ∈ A)).card

/-- Definitional unfolding of `countingFun`. -/
theorem countingFun_def (A : Set ℕ) (n : ℕ) :
    countingFun A n =
      (@Finset.filter ℕ (· ∈ A) (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 n)).card := by
  rfl

/-- Expresses `countingFun A n` with an explicit `DecidablePred` instance. -/
theorem countingFun_eq_card_filter (A : Set ℕ) (n : ℕ) [DecidablePred (· ∈ A)] :
    countingFun A n = ((Finset.Icc 1 n).filter (· ∈ A)).card := by
  rw [countingFun_def]
  exact Subsingleton.elim (fun _ ↦ Classical.propDecidable _) _ ▸ rfl

/-- At $n = 0$, every counting function evaluates to $0$. -/
@[simp, grind =]
theorem countingFun_zero (A : Set ℕ) : countingFun A 0 = 0 := by
  classical simp [countingFun_eq_card_filter]

/-- Step recurrence for `countingFun` from $n$ to $n + 1$. -/
theorem countingFun_succ (A : Set ℕ) (n : ℕ) [Decidable (n + 1 ∈ A)] :
    countingFun A (n + 1) = countingFun A n + if n + 1 ∈ A then 1 else 0 := by
  classical
  rw [countingFun_eq_card_filter, countingFun_eq_card_filter]
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.filter_insert]
  split_ifs with hmem
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

/-- When $n + 1 \in A$, `countingFun A (n + 1) = countingFun A n + 1`. -/
theorem countingFun_succ_of_mem {A : Set ℕ} {n : ℕ} (hn : n + 1 ∈ A) :
    countingFun A (n + 1) = countingFun A n + 1 := by classical simp [countingFun_succ, hn]

/-- When $n + 1 \notin A$, `countingFun A (n + 1) = countingFun A n`. -/
theorem countingFun_succ_of_notMem {A : Set ℕ} {n : ℕ} (hn : n + 1 ∉ A) :
    countingFun A (n + 1) = countingFun A n := by classical simp [countingFun_succ, hn]

/-- Counting all positive integers up to $n$ yields $n$. -/
@[simp, grind =]
theorem countingFun_Ioi (n : ℕ) : countingFun (Set.Ioi 0) n = n := by
  classical
  have hfilt : (Finset.Icc 1 n).filter (· ∈ Set.Ioi 0) = Finset.Icc 1 n :=
    Finset.filter_true_of_mem fun _ hm ↦ (Finset.mem_Icc.mp hm).1
  rw [countingFun_eq_card_filter, hfilt]
  simp

/-- `countingFun A` is monotone in $n$. -/
@[gcongr]
theorem countingFun_mono (A : Set ℕ) : Monotone (countingFun A) := by
  intro m n hmn; classical
  rw [countingFun_eq_card_filter, countingFun_eq_card_filter]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hmn))

/-- `countingFun A` is monotone under set inclusion in $A$. -/
theorem countingFun_subset_mono {A B : Set ℕ} (hAB : A ⊆ B) (n : ℕ) :
    countingFun A n ≤ countingFun B n := by
  classical
  rw [countingFun_eq_card_filter, countingFun_eq_card_filter]
  exact Finset.card_le_card fun k hk ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1, hAB (Finset.mem_filter.mp hk).2⟩

/-- `countingFun A n` is always at most $n$. -/
theorem countingFun_le (A : Set ℕ) (n : ℕ) : countingFun A n ≤ n := by
  classical rw [countingFun_eq_card_filter]; exact (Finset.card_filter_le _ _).trans (by simp)

/-- Counting function of a disjoint union is the sum of the counting functions. -/
theorem countingFun_disjoint_union {A B : Set ℕ} (hAB : Disjoint A B) (n : ℕ) :
    countingFun (A ∪ B) n = countingFun A n + countingFun B n := by
  classical
  rw [countingFun_eq_card_filter, countingFun_eq_card_filter, countingFun_eq_card_filter]
  have hunion : (Finset.Icc 1 n).filter (· ∈ A ∪ B) =
      (Finset.Icc 1 n).filter (· ∈ A) ∪ (Finset.Icc 1 n).filter (· ∈ B) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_union, Set.mem_union]; tauto
  have hdisj : Disjoint ((Finset.Icc 1 n).filter (· ∈ A)) ((Finset.Icc 1 n).filter (· ∈ B)) :=
    Finset.disjoint_left.mpr fun _ hka hkb ↦
      Set.disjoint_left.mp hAB (Finset.mem_filter.mp hka).2 (Finset.mem_filter.mp hkb).2
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- Counting function of a set difference $A \setminus B$ when $B \subseteq A$. -/
theorem countingFun_sdiff {A B : Set ℕ} (hBA : B ⊆ A) (n : ℕ) :
    countingFun (A \ B) n = countingFun A n - countingFun B n := by
  have hadd := countingFun_disjoint_union (disjoint_sdiff_self_left : Disjoint (A \ B) B) n
  rw [Set.sdiff_union_of_subset hBA] at hadd
  omega

/-- If $s : \mathbb{N} \to \mathbb{N}$ is strictly increasing with $s(0) = 0$ and positive image
$A$, then $A(s(n)) = n$ for all $n \in \mathbb{N}$. -/
theorem countingFun_eq_of_strictMono {s : ℕ → ℕ} {A : Set ℕ} (hs : StrictMono s)
    (hs0 : s 0 = 0) (hsA : s '' Set.Ioi 0 = A) (n : ℕ) : countingFun A (s n) = n := by
  classical
  rw [countingFun_eq_card_filter]
  have hset : (Finset.Icc 1 (s n)).filter (· ∈ A) = (Finset.Icc 1 n).image s := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨_, hxs⟩, hxA⟩
      obtain ⟨k, hk0, rfl⟩ := hsA ▸ hxA
      exact ⟨k, ⟨hk0, hs.le_iff_le.mp hxs⟩, rfl⟩
    · rintro ⟨k, ⟨hk1, hkn⟩, rfl⟩
      have hkpos : 0 < s k := hs0 ▸ hs hk1
      exact ⟨⟨hkpos, hs.monotone hkn⟩, hsA ▸ ⟨k, hk1, rfl⟩⟩
  rw [hset, Finset.card_image_of_injective _ hs.injective]
  simp

/-- Equivalence $s(n) \le m \iff n \le A(m)$ for a strictly increasing enumeration $s$ of
$A \subseteq \mathbb{N}_{>0}$ with $s(0) = 0$. -/
theorem le_countingFun_iff_of_strictMono {s : ℕ → ℕ} {A : Set ℕ} (hs : StrictMono s)
    (hs0 : s 0 = 0) (hsA : s '' Set.Ioi 0 = A) (n m : ℕ) : s n ≤ m ↔ n ≤ countingFun A m := by
  refine ⟨fun hle ↦ (countingFun_eq_of_strictMono hs hs0 hsA n).symm.trans_le
    (countingFun_mono A hle), fun hle ↦ by_contra fun hlt ↦ ?_⟩
  push Not at hlt
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hs0] at hlt
  · classical
    have hsub : (Finset.Icc 1 m).filter (· ∈ A) ⊆ (Finset.Icc 1 (n - 1)).image s := by
      intro x hx
      rw [Finset.mem_filter, Finset.mem_Icc] at hx
      obtain ⟨k, hk0, rfl⟩ := hsA ▸ hx.2
      exact Finset.mem_image.mpr
        ⟨k, Finset.mem_Icc.mpr ⟨hk0, by have := hs.lt_iff_lt.mp (lt_of_le_of_lt hx.1.2 hlt); omega⟩,
          rfl⟩
    have hcard : countingFun A m ≤ n - 1 := by
      rw [countingFun_eq_card_filter]
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    omega

/-- Equivalence $A(m) < n \iff m < s(n)$ for a strictly increasing enumeration $s$ of
$A \subseteq \mathbb{N}_{>0}$ with $s(0) = 0$. -/
theorem countingFun_lt_iff_of_strictMono {s : ℕ → ℕ} {A : Set ℕ} (hs : StrictMono s)
    (hs0 : s 0 = 0) (hsA : s '' Set.Ioi 0 = A) (n m : ℕ) : countingFun A m < n ↔ m < s n := by
  rw [← not_le, ← not_le]
  exact not_congr (le_countingFun_iff_of_strictMono hs hs0 hsA n m).symm

/-- For $A \subseteq \mathbb{N}_{>0}$, $m \in A \iff A(m) = A(m - 1) + 1$. -/
theorem mem_iff_countingFun_eq_succ_of_subset_Ioi {A : Set ℕ} (hA : A ⊆ Set.Ioi 0) (m : ℕ) :
    m ∈ A ↔ countingFun A m = countingFun A (m - 1) + 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨fun h0 ↦ (lt_irrefl 0 (hA h0)).elim, fun h ↦ by simp at h⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    simp only [Nat.succ_sub_succ_eq_sub, tsub_zero]
    refine ⟨countingFun_succ_of_mem, fun h ↦ by_contra fun hnot ↦ ?_⟩
    rw [countingFun_succ_of_notMem hnot] at h; omega

/-- For a strictly increasing enumeration $s$ of $A \subseteq \mathbb{N}_{>0}$ with $s(0) = 0$,
$m \in A \iff A(m) = A(m - 1) + 1$. -/
theorem mem_iff_countingFun_eq_succ_of_strictMono {s : ℕ → ℕ} {A : Set ℕ} (hs : StrictMono s)
    (hs0 : s 0 = 0) (hsA : s '' Set.Ioi 0 = A) (m : ℕ) :
    m ∈ A ↔ countingFun A m = countingFun A (m - 1) + 1 := by
  refine mem_iff_countingFun_eq_succ_of_subset_Ioi ?_ m
  rw [← hsA]; rintro _ ⟨k, hk, rfl⟩; exact hs0 ▸ hs hk

/-- Counting functions of a three-part partition of $\mathbb{N}_{>0}$ sum to $n$. -/
theorem countingFun_Ioi_partition₃ {A B C : Set ℕ} (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) (hU : A ∪ B ∪ C = Set.Ioi 0) (n : ℕ) :
    countingFun A n + countingFun B n + countingFun C n = n := by
  have hdisjAB : Disjoint (A ∪ B) C := Set.disjoint_left.mpr fun _ hx hc ↦
    hx.elim (fun ha ↦ Set.disjoint_left.mp hAC ha hc) (fun hb ↦ Set.disjoint_left.mp hBC hb hc)
  rw [← countingFun_disjoint_union hAB, ← countingFun_disjoint_union hdisjAB, hU, countingFun_Ioi]

/-! ### Partitions, almost Webster sequences, and quota condition -/

/-- A family `S : ι → Set ℕ` partitions $\mathbb{N}_{>0}$ if every part lies in $\mathbb{N}_{>0}$,
distinct parts are disjoint, and their union is $\mathbb{N}_{>0}$. -/
def IsNatPartition (ι : Type*) (S : ι → Set ℕ) : Prop :=
  (∀ i, S i ⊆ Set.Ioi 0) ∧ Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧ ⋃ i, S i = Set.Ioi 0

/-- Definitional characterization of `IsNatPartition`. -/
theorem isNatPartition_def (ι : Type*) (S : ι → Set ℕ) :
    IsNatPartition ι S ↔
      (∀ i, S i ⊆ Set.Ioi 0) ∧ Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
        ⋃ i, S i = Set.Ioi 0 :=
  Iff.rfl

/-- Every part of a `IsNatPartition` is contained in $\mathbb{N}_{>0}$. -/
theorem IsNatPartition.subset_Ioi {ι : Type*} {S : ι → Set ℕ} (h : IsNatPartition ι S)
    (i : ι) : S i ⊆ Set.Ioi 0 := h.1 i

/-- Distinct parts of a `IsNatPartition` are disjoint. -/
theorem IsNatPartition.pairwiseDisjoint {ι : Type*} {S : ι → Set ℕ} (h : IsNatPartition ι S) :
    Pairwise (fun i j ↦ Disjoint (S i) (S j)) := h.2.1

/-- The parts of a `IsNatPartition` cover $\mathbb{N}_{>0}$. -/
theorem IsNatPartition.iUnion_eq {ι : Type*} {S : ι → Set ℕ} (h : IsNatPartition ι S) :
    ⋃ i, S i = Set.Ioi 0 := h.2.2

/-- Three sets `A, B, C : Set ℕ` form a three-part partition of $\mathbb{N}_{>0}$. -/
def IsNatPartition₃ (A B C : Set ℕ) : Prop :=
  A ⊆ Set.Ioi 0 ∧ B ⊆ Set.Ioi 0 ∧ C ⊆ Set.Ioi 0 ∧
    Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ A ∪ B ∪ C = Set.Ioi 0

/-- Definitional characterization of `IsNatPartition₃`. -/
theorem isNatPartition₃_def (A B C : Set ℕ) :
    IsNatPartition₃ A B C ↔
      A ⊆ Set.Ioi 0 ∧ B ⊆ Set.Ioi 0 ∧ C ⊆ Set.Ioi 0 ∧
        Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ A ∪ B ∪ C = Set.Ioi 0 :=
  Iff.rfl

/-- First part of `IsNatPartition₃` lies in $\mathbb{N}_{>0}$. -/
theorem IsNatPartition₃.subset_Ioi_left {A B C : Set ℕ} (h : IsNatPartition₃ A B C) :
    A ⊆ Set.Ioi 0 := h.1

/-- Second part of `IsNatPartition₃` lies in $\mathbb{N}_{>0}$. -/
theorem IsNatPartition₃.subset_Ioi_middle {A B C : Set ℕ} (h : IsNatPartition₃ A B C) :
    B ⊆ Set.Ioi 0 := h.2.1

/-- Third part of `IsNatPartition₃` lies in $\mathbb{N}_{>0}$. -/
theorem IsNatPartition₃.subset_Ioi_right {A B C : Set ℕ} (h : IsNatPartition₃ A B C) :
    C ⊆ Set.Ioi 0 := h.2.2.1

/-- First and second parts of `IsNatPartition₃` are disjoint. -/
theorem IsNatPartition₃.disjoint_left_middle {A B C : Set ℕ} (h : IsNatPartition₃ A B C) :
    Disjoint A B := h.2.2.2.1

/-- First and third parts of `IsNatPartition₃` are disjoint. -/
theorem IsNatPartition₃.disjoint_left_right {A B C : Set ℕ} (h : IsNatPartition₃ A B C) :
    Disjoint A C := h.2.2.2.2.1

/-- Second and third parts of `IsNatPartition₃` are disjoint. -/
theorem IsNatPartition₃.disjoint_middle_right {A B C : Set ℕ} (h : IsNatPartition₃ A B C) :
    Disjoint B C := h.2.2.2.2.2.1

/-- The union of the three parts equals $\mathbb{N}_{>0}$. -/
theorem IsNatPartition₃.union_eq {A B C : Set ℕ} (h : IsNatPartition₃ A B C) :
    A ∪ B ∪ C = Set.Ioi 0 := h.2.2.2.2.2.2

/-- Every positive integer belongs to at least one of the three parts. -/
theorem IsNatPartition₃.mem_or_mem_or_mem_of_pos {A B C : Set ℕ} (h : IsNatPartition₃ A B C)
    {n : ℕ} (hn : 0 < n) : n ∈ A ∨ n ∈ B ∨ n ∈ C := by
  have hmem : n ∈ A ∪ B ∪ C := h.union_eq ▸ hn
  rcases hmem with (hA | hB) | hC
  · exact Or.inl hA
  · exact Or.inr (Or.inl hB)
  · exact Or.inr (Or.inr hC)

/-- For a three-part partition of $\mathbb{N}_{>0}$, the counting functions sum to $n$. -/
theorem IsNatPartition₃.countingFun_add_eq {A B C : Set ℕ} (h : IsNatPartition₃ A B C)
    (n : ℕ) : countingFun A n + countingFun B n + countingFun C n = n :=
  countingFun_Ioi_partition₃ h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2 n

/-- Equivalence between `IsNatPartition₃ A B C` and `IsNatPartition (Fin 3) ![A, B, C]`. -/
theorem isNatPartition₃_iff_fin3 (A B C : Set ℕ) :
    IsNatPartition₃ A B C ↔ IsNatPartition (Fin 3) ![A, B, C] := by
  rw [isNatPartition₃_def, isNatPartition_def]
  have hsub : (∀ i : Fin 3, ![A, B, C] i ⊆ Set.Ioi 0) ↔
      A ⊆ Set.Ioi 0 ∧ B ⊆ Set.Ioi 0 ∧ C ⊆ Set.Ioi 0 :=
    ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨hA, hB, hC⟩ i ↦ by fin_cases i <;> assumption⟩
  have hpair : Pairwise (fun i j : Fin 3 ↦ Disjoint (![A, B, C] i) (![A, B, C] j)) ↔
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C := by
    constructor
    · intro hp; exact ⟨@hp 0 1 (by decide), @hp 0 2 (by decide), @hp 1 2 (by decide)⟩
    · rintro ⟨hAB, hAC, hBC⟩ i j hij
      fin_cases i <;> fin_cases j <;> simp_all [Disjoint.symm]
  have hunion : (⋃ i : Fin 3, ![A, B, C] i) = A ∪ B ∪ C := by
    ext x; simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨i, hi⟩; fin_cases i <;> tauto
    · rintro ((h | h) | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
  rw [hsub, hpair, hunion]
  tauto

/-- A strictly increasing sequence `s : ℕ → ℕ` with `s 0 = 0` is an almost Webster sequence of
density $\alpha$ if $|s(n) - a(n)| \le 1$ for all $n \ge 1$. -/
def IsAlmostWebster (α : ℝ) (s : ℕ → ℕ) : Prop :=
  StrictMono s ∧ s 0 = 0 ∧ ∀ n : ℕ, 1 ≤ n → |(s n : ℤ) - (websterSeq α n : ℤ)| ≤ 1

/-- Definitional characterization of `IsAlmostWebster`. -/
theorem isAlmostWebster_def (α : ℝ) (s : ℕ → ℕ) :
    IsAlmostWebster α s ↔
      StrictMono s ∧ s 0 = 0 ∧ ∀ n : ℕ, 1 ≤ n → |(s n : ℤ) - (websterSeq α n : ℤ)| ≤ 1 :=
  Iff.rfl

/-- An almost Webster sequence is strictly monotone. -/
theorem IsAlmostWebster.strictMono {α : ℝ} {s : ℕ → ℕ} (h : IsAlmostWebster α s) :
    StrictMono s := h.1

/-- An almost Webster sequence satisfies `s 0 = 0`. -/
theorem IsAlmostWebster.zero_eq {α : ℝ} {s : ℕ → ℕ} (h : IsAlmostWebster α s) : s 0 = 0 := h.2.1

/-- An almost Webster sequence differs from the exact Webster sequence by at most $1$ at every
positive index. -/
theorem IsAlmostWebster.abs_sub_le_one {α : ℝ} {s : ℕ → ℕ} (h : IsAlmostWebster α s)
    {n : ℕ} (hn : 1 ≤ n) : |(s n : ℤ) - (websterSeq α n : ℤ)| ≤ 1 := h.2.2 n hn

/-- Every positive-indexed term of an almost Webster sequence is positive. -/
theorem IsAlmostWebster.pos {α : ℝ} {s : ℕ → ℕ} (h : IsAlmostWebster α s)
    {n : ℕ} (hn : 0 < n) : 0 < s n := h.zero_eq ▸ h.strictMono hn

/-- An exact Webster sequence of density $\alpha \in (0, 1)$ is almost Webster. -/
theorem IsAlmostWebster.of_websterSeq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsAlmostWebster α (websterSeq α) :=
  ⟨websterSeq_strictMono hα0 hα1, websterSeq_zero α, fun n _ ↦ by simp⟩

/-- A set $A \subseteq \mathbb{N}$ satisfies the quota condition for density $\alpha$ if
$A(n) \in \{\lfloor n\alpha \rfloor_+, \lceil n\alpha \rceil_+\}$ for all $n \ge 1$. -/
def QuotaConditionFor (α : ℝ) (A : Set ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    countingFun A n = ⌊(n : ℝ) * α⌋₊ ∨ countingFun A n = ⌈(n : ℝ) * α⌉₊

/-- Definitional characterization of `QuotaConditionFor`. -/
theorem quotaConditionFor_def (α : ℝ) (A : Set ℕ) :
    QuotaConditionFor α A ↔
      ∀ n : ℕ, 1 ≤ n →
        countingFun A n = ⌊(n : ℝ) * α⌋₊ ∨ countingFun A n = ⌈(n : ℝ) * α⌉₊ :=
  Iff.rfl

/-- A set $A \subseteq \mathbb{N}$ satisfies the quota condition if it satisfies
`QuotaConditionFor α A` for some $\alpha \in (0, 1)$. -/
def QuotaCondition (A : Set ℕ) : Prop :=
  ∃ α ∈ Set.Ioo (0 : ℝ) 1, QuotaConditionFor α A

/-- Definitional characterization of `QuotaCondition`. -/
theorem quotaCondition_def (A : Set ℕ) :
    QuotaCondition A ↔ ∃ α ∈ Set.Ioo (0 : ℝ) 1, QuotaConditionFor α A := Iff.rfl

/-- `QuotaConditionFor α A` with $\alpha \in (0, 1)$ implies `QuotaCondition A`. -/
theorem QuotaConditionFor.quotaCondition {α : ℝ} {A : Set ℕ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (h : QuotaConditionFor α A) : QuotaCondition A := ⟨α, hα, h⟩

/-! ### Shifted fractional parts and carry function -/

/-- The shifted fractional part $\{n\alpha + 1/2\}$. -/
noncomputable def shiftFract (α : ℝ) (n : ℕ) : ℝ := Int.fract ((n : ℝ) * α + 1 / 2)

/-- Definitional unfolding of `shiftFract`. -/
theorem shiftFract_def (α : ℝ) (n : ℕ) :
    shiftFract α n = Int.fract ((n : ℝ) * α + 1 / 2) := by rfl

/-- At $n = 0$, `shiftFract α 0 = 1 / 2`. -/
@[simp, grind =]
theorem shiftFract_zero (α : ℝ) : shiftFract α 0 = 1 / 2 := by
  rw [shiftFract, Nat.cast_zero, zero_mul, zero_add]
  exact Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩

/-- `shiftFract α n` is nonnegative. -/
theorem shiftFract_nonneg (α : ℝ) (n : ℕ) : 0 ≤ shiftFract α n := Int.fract_nonneg _

/-- `shiftFract α n` is strictly less than $1$. -/
theorem shiftFract_lt_one (α : ℝ) (n : ℕ) : shiftFract α n < 1 := Int.fract_lt_one _

/-- `shiftFract α n` lies in $[0, 1)$. -/
theorem shiftFract_mem_Ico (α : ℝ) (n : ℕ) : shiftFract α n ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨shiftFract_nonneg α n, shiftFract_lt_one α n⟩

/-- For irrational $\alpha$, $\{n\alpha + 1/2\} \neq q\alpha + k$ for all $n \in \mathbb{N}$,
$q \in \mathbb{Q}$, and $k \in \mathbb{Z}$. -/
theorem shiftFract_ne_rat_mul_add_int {α : ℝ} (hα : Irrational α) (n : ℕ) (q : ℚ) (k : ℤ) :
    shiftFract α n ≠ (q : ℝ) * α + (k : ℝ) := by
  intro heq
  rw [shiftFract, Int.fract] at heq
  set m : ℤ := ⌊(n : ℝ) * α + 1 / 2⌋
  have hlin : ((n : ℝ) - (q : ℝ)) * α = (k : ℝ) + (m : ℝ) - 1 / 2 := by linarith
  by_cases hnq : (n : ℚ) - q = 0
  · have hq_eq : (n : ℝ) - (q : ℝ) = 0 := by exact_mod_cast hnq
    rw [hq_eq, zero_mul] at hlin
    have h2 : ((2 * (k + m) : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    have h2int : 2 * (k + m) = 1 := Int.cast_injective h2
    omega
  · have hcast_ne : ((n : ℝ) - (q : ℝ)) ≠ 0 := by
      rw [← Rat.cast_natCast, ← Rat.cast_sub]; exact Rat.cast_ne_zero.mpr hnq
    have hrat : α = ((((k + m : ℚ) - 1 / 2) / ((n : ℚ) - q) : ℚ) : ℝ) := by
      push_cast; rw [eq_div_iff hcast_ne, mul_comm]; exact hlin
    exact hα ⟨((k + m : ℚ) - 1 / 2) / ((n : ℚ) - q), hrat.symm⟩

/-- For irrational $\alpha$, `shiftFract α n` is strictly positive. -/
theorem shiftFract_pos_of_irrational {α : ℝ} (hα : Irrational α) (n : ℕ) :
    0 < shiftFract α n := by
  refine lt_of_le_of_ne (shiftFract_nonneg α n) ?_
  simpa using (shiftFract_ne_rat_mul_add_int hα n 0 0).symm

/-- For irrational $\alpha$, `shiftFract α n` lies in the open unit interval $(0, 1)$. -/
theorem shiftFract_mem_Ioo {α : ℝ} (hα : Irrational α) (n : ℕ) :
    shiftFract α n ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨shiftFract_pos_of_irrational hα n, shiftFract_lt_one α n⟩

/-- For irrational $\alpha$, $\{n\alpha + 1/2\} \neq \alpha$. -/
theorem shiftFract_ne_alpha {α : ℝ} (hα : Irrational α) (n : ℕ) : shiftFract α n ≠ α := by
  simpa using shiftFract_ne_rat_mul_add_int hα n 1 0

/-- For irrational $\alpha$, $\{n\alpha + 1/2\} \neq \alpha / 2$. -/
theorem shiftFract_ne_half_alpha {α : ℝ} (hα : Irrational α) (n : ℕ) :
    shiftFract α n ≠ α / 2 := by
  simpa [div_eq_mul_inv, mul_comm] using shiftFract_ne_rat_mul_add_int hα n (1 / 2) 0

/-- For irrational $\alpha$, $\{n\alpha + 1/2\} \neq 1 - \alpha$. -/
theorem shiftFract_ne_one_sub_alpha {α : ℝ} (hα : Irrational α) (n : ℕ) :
    shiftFract α n ≠ 1 - α := by
  simpa [sub_eq_add_neg, add_comm] using shiftFract_ne_rat_mul_add_int hα n (-1) 1

/-- For irrational $\alpha$, $\{n\alpha + 1/2\} \neq 2\alpha$. -/
theorem shiftFract_ne_two_alpha {α : ℝ} (hα : Irrational α) (n : ℕ) :
    shiftFract α n ≠ 2 * α := by
  simpa using shiftFract_ne_rat_mul_add_int hα n 2 0

/-- For irrational $\alpha$, $\{n\alpha + 1/2\} \neq 1 - \alpha / 2$. -/
theorem shiftFract_ne_one_sub_half_alpha {α : ℝ} (hα : Irrational α) (n : ℕ) :
    shiftFract α n ≠ 1 - α / 2 := by
  have h := shiftFract_ne_rat_mul_add_int hα n (-1 / 2) 1
  convert h using 1; push_cast; ring

/-- For irrational $\alpha$, $\{n\alpha + 1/2\} \neq 3\alpha / 2$. -/
theorem shiftFract_ne_three_halves_alpha {α : ℝ} (hα : Irrational α) (n : ℕ) :
    shiftFract α n ≠ 3 * α / 2 := by
  have h := shiftFract_ne_rat_mul_add_int hα n (3 / 2) 0
  convert h using 1; push_cast; ring

/-- For irrational $\alpha$ and $n > 0$, $\{n\alpha + 1/2\} \neq 1 / 2$. -/
theorem shiftFract_ne_half {α : ℝ} (hα : Irrational α) {n : ℕ} (hn : 0 < n) :
    shiftFract α n ≠ 1 / 2 := by
  intro heq
  rw [shiftFract, Int.fract] at heq
  set m : ℤ := ⌊(n : ℝ) * α + 1 / 2⌋
  have hrat : α = ((m / (n : ℚ) : ℚ) : ℝ) := by
    push_cast; rw [eq_div_iff (Nat.cast_ne_zero.mpr hn.ne'), mul_comm]; linarith
  exact hα ⟨m / (n : ℚ), hrat.symm⟩

/-- For irrational $\alpha + \beta$ and $n > 0$, $u_n + v_n \neq k / 2$ for every
$k \in \mathbb{Z}$. -/
theorem shiftFract_add_ne_int_div_two {α β : ℝ} (hαβ : Irrational (α + β)) {n : ℕ}
    (hn : 0 < n) (k : ℤ) : shiftFract α n + shiftFract β n ≠ (k : ℝ) / 2 := by
  intro heq
  rw [shiftFract, shiftFract, Int.fract, Int.fract] at heq
  set m : ℤ := ⌊(n : ℝ) * α + 1 / 2⌋ + ⌊(n : ℝ) * β + 1 / 2⌋
  have hsum : (n : ℝ) * (α + β) = (k : ℝ) / 2 + (m : ℝ) - 1 := by
    dsimp only [m]; push_cast; linarith
  have hrat : α + β = ((((k : ℚ) / 2 + m - 1) / (n : ℚ) : ℚ) : ℝ) := by
    push_cast; rw [eq_div_iff (Nat.cast_ne_zero.mpr hn.ne'), mul_comm]; exact hsum
  exact hαβ ⟨((k : ℚ) / 2 + m - 1) / (n : ℚ), hrat.symm⟩

/-- For irrational $\alpha + \beta$ and any $n \in \mathbb{N}$, $u_n + v_n \neq 1 / 2$. -/
theorem shiftFract_add_ne_one_half {α β : ℝ} (hαβ : Irrational (α + β)) (n : ℕ) :
    shiftFract α n + shiftFract β n ≠ 1 / 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simpa using shiftFract_add_ne_int_div_two hαβ hn 1

/-- For irrational $\alpha + \beta$ and any $n \in \mathbb{N}$, $u_n + v_n \neq 3 / 2$. -/
theorem shiftFract_add_ne_three_halves {α β : ℝ} (hαβ : Irrational (α + β)) (n : ℕ) :
    shiftFract α n + shiftFract β n ≠ 3 / 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp; norm_num
  · simpa using shiftFract_add_ne_int_div_two hαβ hn 3

/-- The fractional-part carry function $\delta(s, t)$, equal to $1$ if $s + t \ge 1$ and $0$ if
$s + t < 1$. -/
noncomputable def carryDelta (s t : ℝ) : ℤ := if 1 ≤ s + t then 1 else 0

/-- Definitional unfolding of `carryDelta`. -/
theorem carryDelta_def (s t : ℝ) : carryDelta s t = if 1 ≤ s + t then 1 else 0 := by rfl

/-- Characterization of `carryDelta s t = 1`. -/
theorem carryDelta_eq_one_iff {s t : ℝ} : carryDelta s t = 1 ↔ 1 ≤ s + t := by
  rw [carryDelta]; split_ifs with h <;> simp [h]

/-- Characterization of `carryDelta s t = 0`. -/
theorem carryDelta_eq_zero_iff {s t : ℝ} : carryDelta s t = 0 ↔ s + t < 1 := by
  rw [carryDelta]; split_ifs with h
  · exact iff_of_false (by decide) (not_lt.mpr h)
  · exact iff_of_true rfl (not_le.mp h)

/-- `carryDelta` takes only the values $0$ and $1$. -/
theorem carryDelta_zero_or_one (s t : ℝ) : carryDelta s t = 0 ∨ carryDelta s t = 1 := by
  rw [carryDelta]; split_ifs <;> simp

/-- Symmetry of `carryDelta`. -/
theorem carryDelta_comm (s t : ℝ) : carryDelta s t = carryDelta t s := by
  simp only [carryDelta, add_comm]

/-! ### Partition algorithms and error counting functions -/

/-- Second sequence $\widetilde{b}(n)$ produced by the first partition algorithm: at $n = 0$ it is
$0$, and for $n \ge 1$ with $m = b(n)$ it shifts $m$ by $0$, $-1$, or $+1$ according to
$(u_m, v_m)$. -/
noncomputable def alg1BSeq (α β : ℝ) (n : ℕ) : ℕ :=
  if n = 0 then 0
  else
    let m := websterSeq β n
    if shiftFract α m < α then
      if β / 2 < shiftFract β m then m - 1 else m + 1
    else m

/-- Definitional unfolding of `alg1BSeq`. -/
theorem alg1BSeq_def (α β : ℝ) (n : ℕ) :
    alg1BSeq α β n =
      if n = 0 then 0
      else
        let m := websterSeq β n
        if shiftFract α m < α then
          if β / 2 < shiftFract β m then m - 1 else m + 1
        else m := by rfl

/-- At index $0$, `alg1BSeq` evaluates to $0$. -/
@[simp, grind =]
theorem alg1BSeq_zero (α β : ℝ) : alg1BSeq α β 0 = 0 := by simp [alg1BSeq]

/-- At positive indices $n > 0$, `alg1BSeq` reduces to the conditional branch around
`websterSeq β n`. -/
theorem alg1BSeq_of_pos (α β : ℝ) {n : ℕ} (hn : 0 < n) :
    alg1BSeq α β n =
      if shiftFract α (websterSeq β n) < α then
        if β / 2 < shiftFract β (websterSeq β n) then websterSeq β n - 1
        else websterSeq β n + 1
      else websterSeq β n := by simp [alg1BSeq, hn.ne']

/-- Characterization of the unperturbed branch $\widetilde{b}(n) = b(n)$. -/
theorem alg1BSeq_eq_self {α β : ℝ} (hα : Irrational α) (hβ0 : 0 < β)
    {n : ℕ} (hn : 0 < n) :
    alg1BSeq α β n = websterSeq β n ↔ α < shiftFract α (websterSeq β n) := by
  have hmpos : 0 < websterSeq β n := websterSeq_pos hβ0 hn
  have hne : shiftFract α (websterSeq β n) ≠ α := shiftFract_ne_alpha hα _
  rw [alg1BSeq_of_pos α β hn]
  split_ifs with h1 h2
  · exact iff_of_false (by omega) (not_lt_of_gt h1)
  · exact iff_of_false (by omega) (not_lt_of_gt h1)
  · exact iff_of_true rfl (lt_of_le_of_ne (not_lt.mp h1) hne.symm)

/-- Characterization of the downward-shifted branch $\widetilde{b}(n) = b(n) - 1$. -/
theorem alg1BSeq_eq_sub_one {α β : ℝ} (hβ0 : 0 < β) {n : ℕ} (hn : 0 < n) :
    alg1BSeq α β n = websterSeq β n - 1 ↔
      shiftFract α (websterSeq β n) < α ∧ β / 2 < shiftFract β (websterSeq β n) := by
  have hmpos : 0 < websterSeq β n := websterSeq_pos hβ0 hn
  rw [alg1BSeq_of_pos α β hn]
  split_ifs with h1 h2
  · exact iff_of_true rfl ⟨h1, h2⟩
  · exact iff_of_false (by omega) (fun h ↦ h2 h.2)
  · exact iff_of_false (by omega) (fun h ↦ h1 h.1)

/-- Characterization of the upward-shifted branch $\widetilde{b}(n) = b(n) + 1$. -/
theorem alg1BSeq_eq_add_one {α β : ℝ} (hβ : Irrational β) (hβ0 : 0 < β)
    {n : ℕ} (hn : 0 < n) :
    alg1BSeq α β n = websterSeq β n + 1 ↔
      shiftFract α (websterSeq β n) < α ∧ shiftFract β (websterSeq β n) < β / 2 := by
  have hmpos : 0 < websterSeq β n := websterSeq_pos hβ0 hn
  have hne : shiftFract β (websterSeq β n) ≠ β / 2 := shiftFract_ne_half_alpha hβ _
  rw [alg1BSeq_of_pos α β hn]
  split_ifs with h1 h2
  · exact iff_of_false (by omega) (fun h ↦ not_lt_of_gt h2 h.2)
  · exact iff_of_true rfl ⟨h1, lt_of_le_of_ne (not_lt.mp h2) hne⟩
  · exact iff_of_false (by omega) (fun h ↦ h1 h.1)

/-- Every term of `alg1BSeq` differs from `websterSeq β n` by at most $1$. -/
theorem alg1BSeq_abs_sub_le_one (α β : ℝ) (n : ℕ) :
    |(alg1BSeq α β n : ℤ) - (websterSeq β n : ℤ)| ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [alg1BSeq_of_pos α β hn]
    split_ifs with h1 h2
    · rcases Nat.eq_zero_or_pos (websterSeq β n) with hm0 | hmpos
      · simp [hm0]
      · rw [abs_le]; constructor <;> omega
    · rw [abs_le]; constructor <;> omega
    · simp

/-- For $0 < \beta < 1/2$ and $n > 0$, `alg1BSeq α β n` is strictly positive. -/
theorem alg1BSeq_pos {α β : ℝ} (hβ0 : 0 < β) (hβ : β < 1 / 2) {n : ℕ} (hn : 0 < n) :
    0 < alg1BSeq α β n := by
  have hm2 : 2 ≤ websterSeq β n := two_le_websterSeq_of_lt_half hβ0 hβ hn
  rw [alg1BSeq_of_pos α β hn]; split_ifs <;> omega

private lemma shiftFract_websterSeq_eq {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {n : ℕ} (hn : 0 < n) :
    shiftFract β (websterSeq β n) = (websterSeq β n : ℝ) * β + 1 / 2 - (n : ℝ) := by
  set m := websterSeq β n
  have hceil_eq : m = ⌈((n : ℝ) - 1 / 2) / β⌉₊ := websterSeq_of_pos β hn
  have hmpos : 0 < m := websterSeq_pos hβ0 hn
  have hle_m : ((n : ℝ) - 1 / 2) / β ≤ (m : ℝ) := hceil_eq ▸ Nat.le_ceil _
  have hm_lt : (m : ℝ) - 1 < ((n : ℝ) - 1 / 2) / β := by
    have hlt := Nat.lt_ceil.mp (hceil_eq ▸ Nat.sub_lt hmpos Nat.one_pos)
    rw [← hceil_eq, Nat.cast_sub hmpos, Nat.cast_one] at hlt
    exact hlt
  have hlo : (n : ℝ) ≤ (m : ℝ) * β + 1 / 2 := by linarith [(div_le_iff₀ hβ0).mp hle_m]
  have hhi : (m : ℝ) * β + 1 / 2 < (n : ℝ) + 1 := by
    have := (lt_div_iff₀ hβ0).mp hm_lt; nlinarith
  have hfl : ⌊(m : ℝ) * β + 1 / 2⌋ = (n : ℤ) :=
    Int.floor_eq_iff.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  rw [shiftFract, Int.fract, hfl, Int.cast_natCast]

/-- For $0 < \beta < 1/2$, `alg1BSeq α β` is strictly increasing on $\mathbb{N}$. -/
theorem alg1BSeq_strictMono (α : ℝ) {β : ℝ} (hβ0 : 0 < β) (hβ : β < 1 / 2) :
    StrictMono (alg1BSeq α β) := by
  have hβ1 : β < 1 := hβ.trans (by norm_num)
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa only [alg1BSeq_zero] using alg1BSeq_pos hβ0 hβ Nat.one_pos
  · set m := websterSeq β n
    set m' := websterSeq β (n + 1)
    have hm_ceil : m = ⌈((n : ℝ) - 1 / 2) / β⌉₊ := websterSeq_of_pos β hn
    have hm'_ceil : m' = ⌈(((n + 1 : ℕ) : ℝ) - 1 / 2) / β⌉₊ :=
      websterSeq_of_pos β (Nat.succ_pos n)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hgap_real : (m : ℝ) + 1 < (((n + 1 : ℕ) : ℝ) - 1 / 2) / β := by
      have hc : (m : ℝ) < ((n : ℝ) - 1 / 2) / β + 1 :=
        hm_ceil ▸ Nat.ceil_lt_add_one (div_nonneg (by linarith) hβ0.le)
      have h2inv : (2 : ℝ) < 1 / β := (lt_div_iff₀ hβ0).mpr (by linarith)
      have hdiff : (((n + 1 : ℕ) : ℝ) - 1 / 2) / β - ((n : ℝ) - 1 / 2) / β = 1 / β := by
        push_cast; ring
      linarith
    have hm_gap : m + 2 ≤ m' := by
      have hlt : m + 1 < m' := hm'_ceil ▸ Nat.lt_ceil.mpr (by exact_mod_cast hgap_real)
      omega
    have hbn_le : alg1BSeq α β n ≤ m + 1 := by
      have h := abs_le.mp (alg1BSeq_abs_sub_le_one α β n); omega
    have hle_bn1 : m' - 1 ≤ alg1BSeq α β (n + 1) := by
      have h := abs_le.mp (alg1BSeq_abs_sub_le_one α β (n + 1)); omega
    rcases lt_or_eq_of_le hm_gap with hgt | heq
    · omega
    · by_contra hle
      push Not at hle
      have hbn_eq : alg1BSeq α β n = m + 1 := by omega
      have hbn1_eq : alg1BSeq α β (n + 1) = m' - 1 := by omega
      have hm2 : 2 ≤ m := two_le_websterSeq_of_lt_half hβ0 hβ hn
      have hvm : shiftFract β m ≤ β / 2 := by
        rw [alg1BSeq_of_pos α β hn] at hbn_eq
        split_ifs at hbn_eq with h1 h2 <;> [omega; exact not_lt.mp h2; omega]
      have hvm' : β / 2 < shiftFract β m' := by
        have hpos : 0 < n + 1 := Nat.succ_pos n
        have hm'eq : alg1BSeq α β (n + 1) = m' - 1 := hbn1_eq
        dsimp only [m'] at hm'eq ⊢
        rw [alg1BSeq_of_pos α β hpos] at hm'eq
        split_ifs at hm'eq with h1 h2 <;> [exact h2; omega; omega]
      have hv1 : shiftFract β m = (m : ℝ) * β + 1 / 2 - (n : ℝ) :=
        shiftFract_websterSeq_eq hβ0 hβ1 hn
      have hv2 : shiftFract β m' = (m' : ℝ) * β + 1 / 2 - ((n + 1 : ℕ) : ℝ) :=
        shiftFract_websterSeq_eq hβ0 hβ1 (Nat.succ_pos n)
      have hvm'_lt : shiftFract β m' < shiftFract β m := by
        rw [hv1, hv2, ← heq]; push_cast; linarith
      linarith

/-- For $0 < \beta < 1/2$, `alg1BSeq α β` is an almost Webster sequence of density $\beta$. -/
theorem isAlmostWebster_alg1BSeq (α : ℝ) {β : ℝ} (hβ0 : 0 < β) (hβ : β < 1 / 2) :
    IsAlmostWebster β (alg1BSeq α β) :=
  ⟨alg1BSeq_strictMono α hβ0 hβ, alg1BSeq_zero α β, fun n _ ↦ alg1BSeq_abs_sub_le_one α β n⟩

/-- The image of `alg1BSeq α β` on $\mathbb{N}_{>0}$. -/
noncomputable def alg1BSet (α β : ℝ) : Set ℕ := alg1BSeq α β '' Set.Ioi 0

/-- Definitional unfolding of `alg1BSet`. -/
theorem alg1BSet_def (α β : ℝ) : alg1BSet α β = alg1BSeq α β '' Set.Ioi 0 := by rfl

/-- Membership characterization for `alg1BSet`. -/
theorem mem_alg1BSet_iff {α β : ℝ} {m : ℕ} :
    m ∈ alg1BSet α β ↔ ∃ n : ℕ, 0 < n ∧ alg1BSeq α β n = m := Iff.rfl

/-- For $0 < \beta < 1/2$, `alg1BSet α β` is a subset of $\mathbb{N}_{>0}$. -/
theorem alg1BSet_subset_Ioi {α β : ℝ} (hβ0 : 0 < β) (hβ : β < 1 / 2) :
    alg1BSet α β ⊆ Set.Ioi 0 := by rintro _ ⟨n, hn, rfl⟩; exact alg1BSeq_pos hβ0 hβ hn

/-- The complement set $\widetilde{W_\gamma} = \mathbb{N}_{>0} \setminus (W_\alpha \cup
\widetilde{W_\beta})$ in the first partition construction. -/
noncomputable def alg1CSet (α β : ℝ) : Set ℕ := Set.Ioi 0 \ (websterSet α ∪ alg1BSet α β)

/-- Definitional unfolding of `alg1CSet`. -/
theorem alg1CSet_def (α β : ℝ) :
    alg1CSet α β = Set.Ioi 0 \ (websterSet α ∪ alg1BSet α β) := by rfl

/-- Membership characterization for `alg1CSet`. -/
theorem mem_alg1CSet_iff {α β : ℝ} {m : ℕ} :
    m ∈ alg1CSet α β ↔ 0 < m ∧ m ∉ websterSet α ∧ m ∉ alg1BSet α β := by
  simp [alg1CSet, not_or]

/-- `alg1CSet α β` is always a subset of $\mathbb{N}_{>0}$. -/
theorem alg1CSet_subset_Ioi (α β : ℝ) : alg1CSet α β ⊆ Set.Ioi 0 := Set.sdiff_subset

/-- Increasing enumeration of `alg1CSet α β`, sending $0 \mapsto 0$ and $n \ge 1$ to the
$(n - 1)$-th element of `alg1CSet α β`. -/
noncomputable def alg1CSeq (α β : ℝ) (n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.nth (· ∈ alg1CSet α β) (n - 1)

/-- Definitional unfolding of `alg1CSeq`. -/
theorem alg1CSeq_def (α β : ℝ) (n : ℕ) :
    alg1CSeq α β n = if n = 0 then 0 else Nat.nth (· ∈ alg1CSet α β) (n - 1) := by rfl

/-- At index $0$, `alg1CSeq` evaluates to $0$. -/
@[simp, grind =]
theorem alg1CSeq_zero (α β : ℝ) : alg1CSeq α β 0 = 0 := by simp [alg1CSeq]

/-- At positive indices $n > 0$, `alg1CSeq α β n` equals `Nat.nth (· ∈ alg1CSet α β) (n - 1)`. -/
theorem alg1CSeq_of_pos (α β : ℝ) {n : ℕ} (hn : 0 < n) :
    alg1CSeq α β n = Nat.nth (· ∈ alg1CSet α β) (n - 1) := by simp [alg1CSeq, hn.ne']

/-- When `alg1CSet α β` is infinite, `alg1CSeq α β` is strictly increasing. -/
theorem alg1CSeq_strictMono_of_infinite {α β : ℝ} (hinf : (alg1CSet α β).Infinite) :
    StrictMono (alg1CSeq α β) := by
  intro m n hmn
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [alg1CSeq_zero, alg1CSeq_of_pos α β hmn]
    exact alg1CSet_subset_Ioi α β (Nat.nth_mem_of_infinite hinf (n - 1))
  · rw [alg1CSeq_of_pos α β hm, alg1CSeq_of_pos α β (hm.trans hmn)]
    exact Nat.nth_strictMono hinf (by omega)

/-- When `alg1CSet α β` is infinite, every positive-indexed value of `alg1CSeq α β` belongs to
`alg1CSet α β`. -/
theorem alg1CSeq_mem_of_infinite {α β : ℝ} (hinf : (alg1CSet α β).Infinite)
    {n : ℕ} (hn : 0 < n) : alg1CSeq α β n ∈ alg1CSet α β := by
  rw [alg1CSeq_of_pos α β hn]; exact Nat.nth_mem_of_infinite hinf (n - 1)

/-- When `alg1CSet α β` is infinite, the positive image of `alg1CSeq α β` equals `alg1CSet α β`.
-/
theorem alg1CSeq_image_of_infinite {α β : ℝ} (hinf : (alg1CSet α β).Infinite) :
    alg1CSeq α β '' Set.Ioi 0 = alg1CSet α β := by
  ext m
  refine ⟨fun ⟨n, hn, h⟩ ↦ h ▸ alg1CSeq_mem_of_infinite hinf hn, fun hm ↦ ?_⟩
  classical
  refine ⟨Nat.count (· ∈ alg1CSet α β) m + 1, Nat.succ_pos _, ?_⟩
  simpa [alg1CSeq_of_pos α β (Nat.succ_pos _)] using Nat.nth_count hm

/-- First part $\widetilde{W_\alpha}$ defined by the second (membership-test) algorithm. -/
noncomputable def alg2ASet (α : ℝ) : Set ℕ := {n | 0 < n ∧ shiftFract α n < α}

/-- Definitional unfolding of `alg2ASet`. -/
theorem alg2ASet_def (α : ℝ) : alg2ASet α = {n | 0 < n ∧ shiftFract α n < α} := by rfl

/-- Membership characterization for `alg2ASet`. -/
theorem mem_alg2ASet_iff {α : ℝ} {n : ℕ} :
    n ∈ alg2ASet α ↔ 0 < n ∧ shiftFract α n < α := Iff.rfl

/-- `alg2ASet α` is a subset of $\mathbb{N}_{>0}$. -/
theorem alg2ASet_subset_Ioi (α : ℝ) : alg2ASet α ⊆ Set.Ioi 0 := fun _ hn ↦ hn.1

/-- Second part $\widetilde{W_\beta}$ defined by the second (membership-test) algorithm. -/
noncomputable def alg2BSet (α β : ℝ) : Set ℕ :=
  {n | 0 < n ∧
    ((α < shiftFract α n ∧ shiftFract β n < β) ∨
      (1 - α < shiftFract α n ∧ 1 - β / 2 < shiftFract β n) ∨
      (α < shiftFract α n ∧ shiftFract α n < 2 * α ∧
        β < shiftFract β n ∧ shiftFract β n < 3 * β / 2))}

/-- Definitional unfolding of `alg2BSet`. -/
theorem alg2BSet_def (α β : ℝ) :
    alg2BSet α β =
      {n | 0 < n ∧
        ((α < shiftFract α n ∧ shiftFract β n < β) ∨
          (1 - α < shiftFract α n ∧ 1 - β / 2 < shiftFract β n) ∨
          (α < shiftFract α n ∧ shiftFract α n < 2 * α ∧
            β < shiftFract β n ∧ shiftFract β n < 3 * β / 2))} := by rfl

/-- Membership characterization for `alg2BSet`. -/
theorem mem_alg2BSet_iff {α β : ℝ} {n : ℕ} :
    n ∈ alg2BSet α β ↔
      0 < n ∧
        ((α < shiftFract α n ∧ shiftFract β n < β) ∨
          (1 - α < shiftFract α n ∧ 1 - β / 2 < shiftFract β n) ∨
          (α < shiftFract α n ∧ shiftFract α n < 2 * α ∧
            β < shiftFract β n ∧ shiftFract β n < 3 * β / 2)) := Iff.rfl

/-- `alg2BSet α β` is a subset of $\mathbb{N}_{>0}$. -/
theorem alg2BSet_subset_Ioi (α β : ℝ) : alg2BSet α β ⊆ Set.Ioi 0 := fun _ hn ↦ hn.1

/-- Third part $\widetilde{W_\gamma} = \mathbb{N}_{>0} \setminus (\widetilde{W_\alpha} \cup
\widetilde{W_\beta})$ defined by the second algorithm. -/
noncomputable def alg2CSet (α β : ℝ) : Set ℕ := Set.Ioi 0 \ (alg2ASet α ∪ alg2BSet α β)

/-- Definitional unfolding of `alg2CSet`. -/
theorem alg2CSet_def (α β : ℝ) :
    alg2CSet α β = Set.Ioi 0 \ (alg2ASet α ∪ alg2BSet α β) := by rfl

/-- Membership characterization for `alg2CSet`. -/
theorem mem_alg2CSet_iff {α β : ℝ} {n : ℕ} :
    n ∈ alg2CSet α β ↔ 0 < n ∧ n ∉ alg2ASet α ∧ n ∉ alg2BSet α β := by
  simp [alg2CSet, not_or]

/-- `alg2CSet α β` is a subset of $\mathbb{N}_{>0}$. -/
theorem alg2CSet_subset_Ioi (α β : ℝ) : alg2CSet α β ⊆ Set.Ioi 0 := Set.sdiff_subset

/-- For $\alpha < 1/2$, `alg2ASet α` and `alg2BSet α β` are disjoint. -/
theorem disjoint_alg2ASet_alg2BSet {α β : ℝ} (hα : α < 1 / 2) :
    Disjoint (alg2ASet α) (alg2BSet α β) := by
  rw [Set.disjoint_left]
  intro n hnA hnB
  rw [mem_alg2ASet_iff] at hnA
  rw [mem_alg2BSet_iff] at hnB
  rcases hnB.2 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith [hnA.2]

/-- For $\alpha < 1/2$, the three sets produced by the second algorithm partition
$\mathbb{N}_{>0}$. -/
theorem isNatPartition₃_alg2 {α β : ℝ} (hα : α < 1 / 2) :
    IsNatPartition₃ (alg2ASet α) (alg2BSet α β) (alg2CSet α β) := by
  refine ⟨alg2ASet_subset_Ioi α, alg2BSet_subset_Ioi α β, alg2CSet_subset_Ioi α β,
    disjoint_alg2ASet_alg2BSet hα, ?_, ?_, ?_⟩
  · exact Set.disjoint_left.mpr fun _ hA hC ↦ (mem_alg2CSet_iff.mp hC).2.1 hA
  · exact Set.disjoint_left.mpr fun _ hB hC ↦ (mem_alg2CSet_iff.mp hC).2.2 hB
  · exact Set.union_sdiff_cancel (Set.union_subset (alg2ASet_subset_Ioi α)
      (alg2BSet_subset_Ioi α β))

/-- Counting-function discrepancy $E_{\widetilde{\beta}}(n) = \widetilde{W_\beta}(n) - W_\beta(n)$.
-/
noncomputable def errorCountB (α β : ℝ) (n : ℕ) : ℤ :=
  (countingFun (alg1BSet α β) n : ℤ) - (countingFun (websterSet β) n : ℤ)

/-- Definitional unfolding of `errorCountB`. -/
theorem errorCountB_def (α β : ℝ) (n : ℕ) :
    errorCountB α β n =
      (countingFun (alg1BSet α β) n : ℤ) - (countingFun (websterSet β) n : ℤ) := by rfl

/-- At $n = 0$, `errorCountB` evaluates to $0$. -/
@[simp, grind =]
theorem errorCountB_zero (α β : ℝ) : errorCountB α β 0 = 0 := by simp [errorCountB]

/-- Counting-function discrepancy $E_{\widetilde{\gamma}}(n) = \widetilde{W_\gamma}(n) -
W_\gamma(n)$. -/
noncomputable def errorCountC (α β γ : ℝ) (n : ℕ) : ℤ :=
  (countingFun (alg1CSet α β) n : ℤ) - (countingFun (websterSet γ) n : ℤ)

/-- Definitional unfolding of `errorCountC`. -/
theorem errorCountC_def (α β γ : ℝ) (n : ℕ) :
    errorCountC α β γ n =
      (countingFun (alg1CSet α β) n : ℤ) - (countingFun (websterSet γ) n : ℤ) := by rfl

/-- At $n = 0$, `errorCountC` evaluates to $0$. -/
@[simp, grind =]
theorem errorCountC_zero (α β γ : ℝ) : errorCountC α β γ 0 = 0 := by simp [errorCountC]

/-! ### Concrete irrationality and linear independence witnesses -/

private lemma irrational_sqrt_three : Irrational √(3 : ℝ) := by
  simpa using Nat.prime_three.irrational_sqrt

private lemma fin_cons_three_eq {a b c b' c' : ℝ} (hb : b = b') (hc : c = c') :
    (Fin.cons a ![b, c] : Fin 3 → ℝ) = Fin.cons a ![b', c'] := by
  subst hb; subst hc; rfl

/-- Nonzero rational multiples $1, p\sqrt{2}, q\sqrt{3}$ remain linearly independent over
$\mathbb{Q}$. -/
theorem linearIndependent_cons_one_scaled_sqrt_two_sqrt_three {p q : ℚ}
    (hp : p ≠ 0) (hq : q ≠ 0) :
    LinearIndependent ℚ (Fin.cons (1 : ℝ) ![(p : ℝ) * √2, (q : ℝ) * √3]) := by
  let w : Fin 3 → ℚˣ := ![1, Units.mk0 p hp, Units.mk0 q hq]
  have heq : (Fin.cons (1 : ℝ) ![(p : ℝ) * √2, (q : ℝ) * √3] : Fin 3 → ℝ) =
      w • Fin.cons (1 : ℝ) ![√2, √3] := by ext i; fin_cases i <;> simp [w, Rat.smul_def]
  rw [heq]
  exact Real.linearIndependent_cons_one_sqrt_two_sqrt_three.units_smul w

private lemma sqrt_two_bounds : (1.41 : ℝ) < √2 ∧ √2 < 1.42 :=
  ⟨Real.lt_sqrt (by norm_num) |>.mpr (by norm_num),
    Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)⟩

private lemma sqrt_three_bounds : (1.73 : ℝ) < √3 ∧ √3 < 1.74 :=
  ⟨Real.lt_sqrt (by norm_num) |>.mpr (by norm_num),
    Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)⟩

private lemma irrational_one_sub_scaled_sqrt_two_sub_scaled_sqrt_three {p q : ℚ}
    (hp : p ≠ 0) : Irrational (1 - (p : ℝ) * √2 - (q : ℝ) * √3) := by
  intro ⟨r, hr⟩
  have hsum : ∑ i : Fin 3, ![1 - r, -p, -q] i • (Fin.cons (1 : ℝ) ![√2, √3] : Fin 3 → ℝ) i = 0 := by
    rw [Fin.sum_univ_three]
    change (1 - r : ℚ) • (1 : ℝ) + (-p : ℚ) • √2 + (-q : ℚ) • √3 = 0
    simp only [Rat.smul_def, mul_one]; push_cast; linarith
  have hzero := Fintype.linearIndependent_iff.mp
    Real.linearIndependent_cons_one_sqrt_two_sqrt_three ![1 - r, -p, -q] hsum 1
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, neg_eq_zero] at hzero
  exact hp hzero

/-- Concrete witness satisfying `AbcCondition` and $\mathbb{Q}$-linear independence of
$1, \alpha, \beta$. -/
theorem abcCondition_witness :
    AbcCondition (√2 / 8) (√3 / 5) (1 - √2 / 8 - √3 / 5) ∧
      LinearIndependent ℚ (Fin.cons (1 : ℝ) ![√2 / 8, √3 / 5]) := by
  obtain ⟨h2lo, h2hi⟩ := sqrt_two_bounds
  obtain ⟨h3lo, h3hi⟩ := sqrt_three_bounds
  have hirr_c : Irrational (1 - √2 / 8 - √3 / 5) := by
    rw [show 1 - √2 / 8 - √3 / 5 = 1 - ((1 / 8 : ℚ) : ℝ) * √2 - ((1 / 5 : ℚ) : ℝ) * √3 by
      push_cast; ring]
    exact irrational_one_sub_scaled_sqrt_two_sub_scaled_sqrt_three (by norm_num)
  have hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![√2 / 8, √3 / 5]) := by
    rw [fin_cons_three_eq (show √2 / 8 = ((1 / 8 : ℚ) : ℝ) * √2 by push_cast; ring)
      (show √3 / 5 = ((1 / 5 : ℚ) : ℝ) * √3 by push_cast; ring)]
    exact linearIndependent_cons_one_scaled_sqrt_two_sqrt_three (by norm_num) (by norm_num)
  exact ⟨⟨irrational_sqrt_two.div_natCast (by norm_num),
    irrational_sqrt_three.div_natCast (by norm_num), hirr_c, by positivity, by positivity,
    by linarith, by ring, by linarith, by linarith⟩, hli⟩

/-- Concrete witness for the one-sided optimality regime: `AbcCondition α β γ`,
$\mathbb{Q}$-linear independence of $1, \alpha, \beta$, together with $1/3 < \alpha$ and
$\gamma < 1/2$. -/
theorem abcCondition_oneSided_witness :
    AbcCondition (√2 / 4) (√3 / 8) (1 - √2 / 4 - √3 / 8) ∧
      LinearIndependent ℚ (Fin.cons (1 : ℝ) ![√2 / 4, √3 / 8]) ∧
      1 / 3 < √2 / 4 ∧ 1 - √2 / 4 - √3 / 8 < 1 / 2 := by
  obtain ⟨h2lo, h2hi⟩ := sqrt_two_bounds
  obtain ⟨h3lo, h3hi⟩ := sqrt_three_bounds
  have hirr_c : Irrational (1 - √2 / 4 - √3 / 8) := by
    rw [show 1 - √2 / 4 - √3 / 8 = 1 - ((1 / 4 : ℚ) : ℝ) * √2 - ((1 / 8 : ℚ) : ℝ) * √3 by
      push_cast; ring]
    exact irrational_one_sub_scaled_sqrt_two_sub_scaled_sqrt_three (by norm_num)
  have hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![√2 / 4, √3 / 8]) := by
    rw [fin_cons_three_eq (show √2 / 4 = ((1 / 4 : ℚ) : ℝ) * √2 by push_cast; ring)
      (show √3 / 8 = ((1 / 8 : ℚ) : ℝ) * √3 by push_cast; ring)]
    exact linearIndependent_cons_one_scaled_sqrt_two_sqrt_three (by norm_num) (by norm_num)
  exact ⟨⟨irrational_sqrt_two.div_natCast (by norm_num),
    irrational_sqrt_three.div_natCast (by norm_num), hirr_c, by positivity, by positivity,
    by linarith, by ring, by linarith, by linarith⟩, hli, by linarith, by linarith⟩

end Papers.arxiv_2006_16237
