module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude-Alexandre Simonetti, "A new
   mathematical symbol : the termirial", arXiv:2005.00348 (v1),
   https://arxiv.org/abs/2005.00348, DOI: https://doi.org/10.13140/RG.2.2.11756.31363. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Topology.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2005_00348.Basic

import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Papers.arxiv_2005_00348.Identities

/-!
# Termirials: Practical Applications and Formalization Notes

This module formalizes Section III (Practical applications) of Claude-Alexandre Simonetti's paper
*A new mathematical symbol : the termirial* (`arXiv:2005.00348v1`), together with a formal
refutation of the Section III.B limiting Hausdorff-dimension claim ($D \to 2$) and explicit
counterexamples to two typographical discrepancies in the compiled source text, under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2005_00348.card_monotone_fin_eq_iteratedTermirial`: Exact iteration count
  $\#\{x : \mathrm{Fin}\,p \to \mathrm{Fin}\,n \mid \mathrm{Monotone}\,x\} =
  n\overset{(p-1)}{\overset{|}{\scriptstyle{+}}}$ for $p \ge 1$.
- `Papers.arxiv_2005_00348.four_nested_loops_count`: Concrete $4$-nested-loop count
  $100\overset{(3)}{\overset{|}{\scriptstyle{+}}} = \binom{103}{4} = \binom{103}{99} =
  4{,}421{,}275$.
- `Papers.arxiv_2005_00348.iteratedTermirial_isTheta_pow`: Asymptotic complexity
  $n\overset{(p-1)}{\overset{|}{\scriptstyle{+}}} = \Theta(n^p)$ as $n \to \infty$ for fixed
  $p \ge 1$.
- `Papers.arxiv_2005_00348.greySurfaceArea` and
  `Papers.arxiv_2005_00348.prevGreySurfaceArea`: Grey-square surface areas $S_p$ and $S_{p-1}$
  in the pseudo-fractal grid construction.
- `Papers.arxiv_2005_00348.prevGreySurfaceArea_div_greySurfaceArea` and
  `Papers.arxiv_2005_00348.tendsto_prevGreySurfaceArea_div_greySurfaceArea`: Corrected surface
  ratio $S_{p-1}/S_p = 4(p+1)/(p+n) \to 4$ as $p \to \infty$.
- `Papers.arxiv_2005_00348.tendsto_step_similarity_dim_zero`,
  `Papers.arxiv_2005_00348.tendsto_box_dim_zero`,
  `Papers.arxiv_2005_00348.dimH_eq_zero_of_termirial_cover`, and
  `Papers.arxiv_2005_00348.termirial_cover_nonempty_witness`: Formal refutation of the
  Section III.B claim that the limiting Hausdorff dimension is $D = 2$, showing that the
  grey-square count ratio $N_p / N_{p-1} = (p+n)/(p+1) \to 1$, the step-$p$ similarity dimension
  $D_p = \log_2(N_p / N_{p-1}) = 2 - \log_2(S_{p-1}/S_p) \to 0$, the box-counting ratio
  $(\log_2 N_p)/p \to 0$, and the Mathlib Hausdorff dimension `dimH s` vanishes (`0 ≠ 2`).
- `Papers.arxiv_2005_00348.erratum_eq_termirielle11_counterexample` and
  `Papers.arxiv_2005_00348.erratum_surface_ratio_counterexample`: Concrete counterexamples to
  compiled-source typos in Section II.A (Equation `(16)`) and Section III.B.

## Source correspondence

- Section III.A (Computational complexity): `card_monotone_fin_eq_iteratedTermirial`,
  `four_nested_loops_count`, `pow_le_factorial_mul_iteratedTermirial`,
  `iteratedTermirial_le_pow`, `iteratedTermirial_isTheta_pow`.
- Section III.B (Pseudo-fractal aspect): `fractal_grey_squares_four`, `greySurfaceArea`,
  `prevGreySurfaceArea`, `greySurfaceArea_eq_prod`, `prevGreySurfaceArea_eq_prod`,
  `prevGreySurfaceArea_div_greySurfaceArea`,
  `prevGreySurfaceArea_div_greySurfaceArea_normalized`,
  `tendsto_prevGreySurfaceArea_div_greySurfaceArea`, `iteratedTermirial_div_prev`,
  `tendsto_iteratedTermirial_div_prev`, `prevGreySurfaceArea_div_mul_count_ratio`,
  `step_similarity_dim_eq_two_sub_logb`, `tendsto_step_similarity_dim_zero`,
  `tendsto_box_dim_zero`, `dimH_eq_zero_of_termirial_cover`, `termirial_cover_nonempty_witness`.
- Formalization notes (`README.md`, `## Formalization Notes`):
  `erratum_eq_termirielle11_counterexample`, `erratum_surface_ratio_counterexample`.
-/

public section

namespace Papers.arxiv_2005_00348

open scoped Asymptotics ENNReal MeasureTheory NNReal Nat Topology
open Filter

/-! ### Internal Combinatorial Bridge Lemmas -/

private lemma iteratedTermirial_sub_one_eq_nat {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    iteratedTermirial (p - 1 : ℤ) n = iteratedTermirialNat p n := by
  have hcast : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := Nat.cast_sub hp
  have hsub : p - 1 + 1 = p := Nat.sub_add_cancel hp
  rw [← hcast, iteratedTermirial_ofNat, hsub]

/-! ### Section 3.1: Computational Complexity of Intricated Loops -/

private def monotoneFinZeroEquiv (n : ℕ) :
    {x : Fin 1 → Fin n // Monotone x} ≃ Fin n where
  toFun x := x.1 0
  invFun a := ⟨fun _ ↦ a, fun _ _ _ ↦ le_rfl⟩
  left_inv x := by
    ext i
    fin_cases i
    rfl
  right_inv _ := rfl

private def monotoneFinStepEquiv (p n : ℕ) :
    {x : Fin (p + 2) → Fin (n + 1) // Monotone x} ≃
      {x : Fin (p + 2) → Fin n // Monotone x} ⊕
        {x : Fin (p + 1) → Fin (n + 1) // Monotone x} where
  toFun x :=
    if h : x.1 (Fin.last (p + 1)) = Fin.last n then
      Sum.inr ⟨fun i ↦ x.1 i.castSucc, fun i j hij ↦ x.2 (Fin.castSucc_le_castSucc_iff.mpr hij)⟩
    else
      have hlt : ∀ i : Fin (p + 2), (x.1 i).1 < n := by
        intro i
        have hle : x.1 i ≤ x.1 (Fin.last (p + 1)) := x.2 (Fin.le_last i)
        have hne : x.1 (Fin.last (p + 1)) ≠ Fin.last n := h
        have hlastlt : (x.1 (Fin.last (p + 1))).1 < n := by
          have h1 : (x.1 (Fin.last (p + 1))).1 ≤ n := Nat.lt_succ_iff.mp (x.1 (Fin.last (p + 1))).2
          have h2 : (x.1 (Fin.last (p + 1))).1 ≠ n := fun heq ↦ hne (Fin.ext heq)
          omega
        exact lt_of_le_of_lt hle hlastlt
      Sum.inl ⟨fun i ↦ ⟨(x.1 i).1, hlt i⟩, fun i j hij ↦ x.2 hij⟩
  invFun
    | Sum.inl y =>
      ⟨fun i ↦ (y.1 i).castSucc, fun i j hij ↦ Fin.castSucc_le_castSucc_iff.mpr (y.2 hij)⟩
    | Sum.inr z =>
      ⟨Fin.snoc z.1 (Fin.last n), by
        intro i j
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · intro hij
          have hj : j = Fin.last (p + 1) := le_antisymm (Fin.le_last j) hij
          subst hj
          simp
        · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
          · intro _
            simp [Fin.le_last]
          · intro hij
            simp only [Fin.snoc_castSucc]
            exact z.2 (Fin.castSucc_le_castSucc_iff.mp hij)⟩
  left_inv x := by
    dsimp only
    split_ifs with h
    · ext i
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · simp [h]
      · simp
    · ext i
      rfl
  right_inv s := by
    cases s with
    | inl y =>
      have hne : (y.1 (Fin.last (p + 1))).castSucc ≠ Fin.last n := by
        intro heq
        have hval : (y.1 (Fin.last (p + 1))).1 = n := congrArg Fin.val heq
        exact Nat.ne_of_lt (y.1 (Fin.last (p + 1))).2 hval
      simp [hne]
    | inr z =>
      simp only [Fin.snoc_last, ↓reduceDIte, Sum.inr.injEq]
      ext i
      simp

private lemma card_monotone_fin_succ_eq_nat (p n : ℕ) :
    Fintype.card {x : Fin (p + 1) → Fin n // Monotone x} = iteratedTermirialNat (p + 1) n := by
  induction p generalizing n with
  | zero =>
    rw [Fintype.card_congr (monotoneFinZeroEquiv n), Fintype.card_fin,
      iteratedTermirialNat_succ, Finset.sum_congr rfl (fun k _ ↦ iteratedTermirialNat_zero k),
      Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul, mul_one]
  | succ p ihp =>
    induction n with
    | zero =>
      have hemp : IsEmpty {x : Fin (p + 2) → Fin 0 // Monotone x} :=
        ⟨fun x ↦ Fin.elim0 (x.1 0)⟩
      rw [Fintype.card_eq_zero]
      simp
    | succ n ihn =>
      rw [Fintype.card_congr (monotoneFinStepEquiv p n), Fintype.card_sum, ihn, ihp (n + 1),
        iteratedTermirialNat_succ_right (p + 1) n]

/-- The number of non-decreasing sequences $1 \le i_1 \le i_2 \le \dots \le i_p \le n$
executed by $p \ge 1$ intricated loops of upper limit $n$ equals
$n\overset{(p-1)}{\overset{|}{\scriptstyle{+}}}$. -/
theorem card_monotone_fin_eq_iteratedTermirial (p n : ℕ) (hp : 1 ≤ p) :
    Fintype.card {x : Fin p → Fin n // Monotone x} = iteratedTermirial (p - 1 : ℤ) n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  rw [card_monotone_fin_succ_eq_nat, iteratedTermirial_sub_one_eq_nat hp]

/-- Concrete operation count for four intricated loops with $n = 100$:
$100\overset{(4-1)}{\overset{|}{\scriptstyle{+}}} = \binom{100+3}{3+1} = \binom{103}{99} =
4{,}421{,}275$. -/
theorem four_nested_loops_count :
    iteratedTermirial (4 - 1 : ℤ) 100 = (100 + 3).choose (3 + 1) ∧
      (100 + 3).choose (3 + 1) = (103).choose 99 ∧
      (103).choose 99 = 4421275 := by
  have h1 : iteratedTermirial (4 - 1 : ℤ) 100 = (100 + 3).choose (3 + 1) := by
    change iteratedTermirial (3 : ℕ) 100 = (100 + 3).choose (3 + 1)
    rw [iteratedTermirial_ofNat, iteratedTermirialNat_eq_choose]
  refine ⟨h1, ?_, ?_⟩ <;> decide

/-- Lower bound $n^p \le p! \cdot n\overset{(p-1)}{\overset{|}{\scriptstyle{+}}}$ for $p \ge 1$. -/
theorem pow_le_factorial_mul_iteratedTermirial (p n : ℕ) (hp : 1 ≤ p) :
    n ^ p ≤ p ! * iteratedTermirial (p - 1 : ℤ) n := by
  rw [iteratedTermirial_sub_one_eq_nat hp, iteratedTermirialNat_eq_choose,
    ← Nat.ascFactorial_eq_factorial_mul_choose']
  exact Nat.pow_succ_le_ascFactorial n p

/-- Upper bound $n\overset{(p-1)}{\overset{|}{\scriptstyle{+}}} \le n^p$ for $p \ge 1$ and
$n \in \mathbb{N}$. -/
theorem iteratedTermirial_le_pow (p n : ℕ) (hp : 1 ≤ p) :
    iteratedTermirial (p - 1 : ℤ) n ≤ n ^ p := by
  have hfac :
      p ! * iteratedTermirial (p - 1 : ℤ) n ≤ p ! * n ^ p := by
    rw [iteratedTermirial_sub_one_eq_nat hp, iteratedTermirialNat_eq_choose,
      ← Nat.ascFactorial_eq_factorial_mul_choose']
    exact Nat.ascFactorial_le_factorial_mul_pow n p
  exact Nat.le_of_mul_le_mul_left hfac (Nat.factorial_pos p)

/-- Asymptotic complexity of $p \ge 1$ intricated loops:
$n\overset{(p-1)}{\overset{|}{\scriptstyle{+}}} = \Theta(n^p)$ as $n \to \infty$. -/
theorem iteratedTermirial_isTheta_pow (p : ℕ) (hp : 1 ≤ p) :
    (fun n : ℕ ↦ (iteratedTermirial (p - 1 : ℤ) n : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ p) := by
  refine ⟨?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨1, Eventually.of_forall fun n ↦ ?_⟩
    have hle : (iteratedTermirial (p - 1 : ℤ) n : ℝ) ≤ (n : ℝ) ^ p := by
      exact_mod_cast iteratedTermirial_le_pow p n hp
    have hnonneg1 : (0 : ℝ) ≤ (iteratedTermirial (p - 1 : ℤ) n : ℝ) := Nat.cast_nonneg _
    have hnonneg2 : (0 : ℝ) ≤ (n : ℝ) ^ p := by positivity
    rw [Real.norm_of_nonneg hnonneg1, Real.norm_of_nonneg hnonneg2, one_mul]
    exact hle
  · rw [Asymptotics.isBigO_iff]
    refine ⟨(p ! : ℝ), Eventually.of_forall fun n ↦ ?_⟩
    have hle : (n : ℝ) ^ p ≤ (p ! : ℝ) * (iteratedTermirial (p - 1 : ℤ) n : ℝ) := by
      exact_mod_cast pow_le_factorial_mul_iteratedTermirial p n hp
    have hnonneg1 : (0 : ℝ) ≤ (n : ℝ) ^ p := by positivity
    have hnonneg2 : (0 : ℝ) ≤ (iteratedTermirial (p - 1 : ℤ) n : ℝ) := Nat.cast_nonneg _
    rw [Real.norm_of_nonneg hnonneg1, Real.norm_of_nonneg hnonneg2]
    exact hle

/-! ### Section III.B: Pseudo-Fractal Aspect and Limiting Dimension Refutation -/

/-- Grey square counts for $n = 4$ at stages $p = 0, 1, 2$, illustrating the decomposition
$4\overset{(2)}{\overset{|}{\scriptstyle{+}}} = 4\overset{|}{\scriptstyle{+}} +
3\overset{|}{\scriptstyle{+}} + 2\overset{|}{\scriptstyle{+}} + 1\overset{|}{\scriptstyle{+}} =
20$. -/
theorem fractal_grey_squares_four :
    iteratedTermirial 0 4 = 4 ∧
      iteratedTermirial 1 4 = 10 ∧
      iteratedTermirial 2 4 = 20 ∧
      iteratedTermirial 2 4 = termirial 4 + termirial 3 + termirial 2 + termirial 1 := by
  have h0 : iteratedTermirial 0 4 = 4 := by simp
  have h1 : iteratedTermirial 1 4 = 10 := by
    rw [iteratedTermirial_one, termirial_def]
    decide
  have h2 : iteratedTermirial 2 4 = 20 := by
    rw [iteratedTermirial_two, secondTermirial_def, termirial_def]
    decide
  have hsum : termirial 4 + termirial 3 + termirial 2 + termirial 1 = 20 := by
    rw [termirial_def]
    decide
  exact ⟨h0, h1, h2, h2.trans hsum.symm⟩

/-- Total surface area $S_p = a^2 \cdot n\overset{(p)}{\overset{|}{\scriptstyle{+}}}$ of the
grey squares at stage $p$ when each square has side length $a$. -/
def greySurfaceArea (a : ℝ) (n : ℕ) (p : ℤ) : ℝ :=
  a ^ 2 * (iteratedTermirial p n : ℝ)

/-- Definitional unfolding lemma for `greySurfaceArea`. -/
theorem greySurfaceArea_def :
    greySurfaceArea = fun a n p ↦ a ^ 2 * (iteratedTermirial p n : ℝ) := by
  funext a n p
  simp [greySurfaceArea]

/-- Evaluation lemma for `greySurfaceArea`. -/
@[simp]
theorem greySurfaceArea_apply (a : ℝ) (n : ℕ) (p : ℤ) :
    greySurfaceArea a n p = a ^ 2 * (iteratedTermirial p n : ℝ) := by
  simp [greySurfaceArea]

/-- Total surface area
$S_{p-1} = (2a)^2 \cdot n\overset{(p-1)}{\overset{|}{\scriptstyle{+}}}$ of the grey squares at
stage $p - 1$, where each square has doubled side length $2a$. -/
def prevGreySurfaceArea (a : ℝ) (n : ℕ) (p : ℤ) : ℝ :=
  (2 * a) ^ 2 * (iteratedTermirial (p - 1) n : ℝ)

/-- Definitional unfolding lemma for `prevGreySurfaceArea`. -/
theorem prevGreySurfaceArea_def :
    prevGreySurfaceArea = fun a n p ↦ (2 * a) ^ 2 * (iteratedTermirial (p - 1) n : ℝ) := by
  funext a n p
  simp [prevGreySurfaceArea]

/-- Evaluation lemma for `prevGreySurfaceArea`. -/
@[simp]
theorem prevGreySurfaceArea_apply (a : ℝ) (n : ℕ) (p : ℤ) :
    prevGreySurfaceArea a n p = (2 * a) ^ 2 * (iteratedTermirial (p - 1) n : ℝ) := by
  simp [prevGreySurfaceArea]

/-- Product representation $S_p = a^2 \cdot \frac{1}{(p+1)!} \prod_{i=0}^{p} (n + i)$ for
$p \in \mathbb{N}$. -/
theorem greySurfaceArea_eq_prod (a : ℝ) (n p : ℕ) :
    greySurfaceArea a n p =
      a ^ 2 * ((1 / ((p + 1)! : ℝ)) * ∏ i ∈ Finset.range (p + 1), ((n + i : ℕ) : ℝ)) := by
  have hp : -1 ≤ (p : ℤ) := by omega
  have htoNat : ((p : ℤ) + 1).toNat = p + 1 := by omega
  rw [greySurfaceArea_apply, iteratedTermirial_eq_real_prod hp, htoNat]

/-- Corrected product representation
$S_{p-1} = 4a^2 \cdot \frac{1}{p!} \prod_{i=0}^{p-1} (n + i)$ for $p \ge 1$ (correcting the
denominator typo $\frac{1}{(1)!}$ in the compiled source). -/
theorem prevGreySurfaceArea_eq_prod (a : ℝ) (n p : ℕ) (hp : 1 ≤ p) :
    prevGreySurfaceArea a n p =
      4 * a ^ 2 * ((1 / (p ! : ℝ)) * ∏ i ∈ Finset.range p, ((n + i : ℕ) : ℝ)) := by
  have hp' : -1 ≤ ((p : ℤ) - 1) := by omega
  have htoNat : ((p : ℤ) - 1 + 1).toNat = p := by omega
  rw [prevGreySurfaceArea_apply, iteratedTermirial_eq_real_prod hp', htoNat]
  ring

/-- Corrected surface area ratio $\frac{S_{p-1}}{S_p} = 4 \cdot \frac{p + 1}{p + n}$ for
$a \neq 0$, $n \ge 1$, and $p \ge 1$. -/
theorem prevGreySurfaceArea_div_greySurfaceArea {a : ℝ} (ha : a ≠ 0) {n p : ℕ}
    (hn : 1 ≤ n) (hp : 1 ≤ p) :
    prevGreySurfaceArea a n p / greySurfaceArea a n p =
      4 * (((p : ℝ) + 1) / ((p : ℝ) + (n : ℝ))) := by
  rw [prevGreySurfaceArea_eq_prod a n p hp, greySurfaceArea_eq_prod a n p,
    Finset.prod_range_succ, Nat.factorial_succ]
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have hfac : ((p ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  have hp1 : ((p + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hnp : ((n + p : ℕ) : ℝ) ≠ 0 := by positivity
  have hprod : ∏ i ∈ Finset.range p, ((n + i : ℕ) : ℝ) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    positivity
  push_cast
  field_simp
  ring

/-- Normalized surface area ratio
$\frac{S_{p-1}}{S_p} = 4 \cdot \frac{1 + 1/p}{1 + n/p}$ for $a \neq 0$, $n \ge 1$, and
$p \ge 1$. -/
theorem prevGreySurfaceArea_div_greySurfaceArea_normalized {a : ℝ} (ha : a ≠ 0) {n p : ℕ}
    (hn : 1 ≤ n) (hp : 1 ≤ p) :
    prevGreySurfaceArea a n p / greySurfaceArea a n p =
      4 * ((1 + 1 / (p : ℝ)) / (1 + (n : ℝ) / (p : ℝ))) := by
  rw [prevGreySurfaceArea_div_greySurfaceArea ha hn hp]
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hpn : (p : ℝ) + (n : ℝ) ≠ 0 := by positivity
  have h1np : 1 + (n : ℝ) / (p : ℝ) ≠ 0 := by positivity
  field_simp

/-- Asymptotic limit of the grey-square surface area ratio:
$\lim_{p \to \infty} \frac{S_{p-1}}{S_p} = 4$ for every $a \neq 0$ and $n \ge 1$. -/
theorem tendsto_prevGreySurfaceArea_div_greySurfaceArea {a : ℝ} (ha : a ≠ 0) {n : ℕ}
    (hn : 1 ≤ n) :
    Filter.Tendsto (fun p : ℕ ↦ prevGreySurfaceArea a n p / greySurfaceArea a n p)
      Filter.atTop (nhds 4) := by
  have hev :
      (fun p : ℕ ↦ prevGreySurfaceArea a n p / greySurfaceArea a n p) =ᶠ[Filter.atTop]
        (fun p : ℕ ↦ 4 * ((1 + 1 / (p : ℝ)) / (1 + (n : ℝ) / (p : ℝ)))) := by
    refine Eventually.mono (eventually_ge_atTop 1) fun p hp ↦ ?_
    exact prevGreySurfaceArea_div_greySurfaceArea_normalized ha hn hp
  refine Tendsto.congr' hev.symm ?_
  have h1p : Tendsto (fun p : ℕ ↦ (1 : ℝ) / (p : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hnp : Tendsto (fun p : ℕ ↦ (n : ℝ) / (p : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hnum : Tendsto (fun p : ℕ ↦ (1 : ℝ) + 1 / (p : ℝ)) atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add h1p
  have hden : Tendsto (fun p : ℕ ↦ (1 : ℝ) + (n : ℝ) / (p : ℝ)) atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add hnp
  have hquot :
      Tendsto (fun p : ℕ ↦ ((1 : ℝ) + 1 / (p : ℝ)) / ((1 : ℝ) + (n : ℝ) / (p : ℝ)))
        atTop (nhds ((1 + 0) / (1 + 0))) :=
    hnum.div hden (by norm_num)
  have hmul :
      Tendsto (fun p : ℕ ↦ (4 : ℝ) * (((1 : ℝ) + 1 / (p : ℝ)) / ((1 : ℝ) + (n : ℝ) / (p : ℝ))))
        atTop (nhds (4 * ((1 + 0) / (1 + 0)))) :=
    hquot.const_mul 4
  simpa using hmul

private lemma iteratedTermirial_pos_of_one_le {n : ℕ} (hn : 1 ≤ n) {p : ℤ} (hp : -1 ≤ p) :
    0 < iteratedTermirial p n := by
  rw [iteratedTermirial_eq_choose hp]
  exact Nat.choose_pos (by omega)

/-- Ratio of consecutive grey-square counts
$N_p / N_{p-1} = n\overset{(p)}{\overset{|}{\scriptstyle{+}}} /
n\overset{(p-1)}{\overset{|}{\scriptstyle{+}}} = (p + n)/(p + 1)$ for $n \ge 1$ and $p \ge 1$. -/
theorem iteratedTermirial_div_prev {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    (iteratedTermirial (p : ℤ) n : ℝ) / (iteratedTermirial ((p : ℤ) - 1) n : ℝ) =
      ((p : ℝ) + (n : ℝ)) / ((p : ℝ) + 1) := by
  have hp1 : -1 ≤ (p : ℤ) - 1 := by omega
  have habs := succ_mul_iteratedTermirial_succ hp1 n
  have htoNat : ((p : ℤ) - 1 + 1).toNat = p := by omega
  have hsub : (p : ℤ) - 1 + 1 = (p : ℤ) := by omega
  rw [htoNat, hsub] at habs
  have hcast :
      (((p + 1) * iteratedTermirial (p : ℤ) n : ℕ) : ℝ) =
        (((n + p) * iteratedTermirial ((p : ℤ) - 1) n : ℕ) : ℝ) :=
    congrArg Nat.cast habs
  have hprev_pos : (0 : ℝ) < (iteratedTermirial ((p : ℤ) - 1) n : ℝ) :=
    Nat.cast_pos.mpr (iteratedTermirial_pos_of_one_le hn hp1)
  have hp1_ne : (p : ℝ) + 1 ≠ 0 := by positivity
  push_cast at hcast
  rw [div_eq_div_iff hprev_pos.ne' hp1_ne]
  linarith

/-- Asymptotic limit of the grey-square count ratio:
$\lim_{p \to \infty} N_p / N_{p-1} = 1$ for every $n \ge 1$. -/
theorem tendsto_iteratedTermirial_div_prev {n : ℕ} (hn : 1 ≤ n) :
    Filter.Tendsto
      (fun p : ℕ ↦
        (iteratedTermirial (p : ℤ) n : ℝ) / (iteratedTermirial ((p : ℤ) - 1) n : ℝ))
      Filter.atTop (nhds 1) := by
  have hev :
      (fun p : ℕ ↦
          (iteratedTermirial (p : ℤ) n : ℝ) / (iteratedTermirial ((p : ℤ) - 1) n : ℝ)) =ᶠ[atTop]
        (fun p : ℕ ↦ (1 + (n : ℝ) / (p : ℝ)) / (1 + 1 / (p : ℝ))) := by
    refine Eventually.mono (eventually_ge_atTop 1) fun p hp ↦ ?_
    dsimp only
    rw [iteratedTermirial_div_prev hn hp]
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
    have h1p : 1 + (1 : ℝ) / (p : ℝ) ≠ 0 := by positivity
    field_simp
  refine Tendsto.congr' hev.symm ?_
  have h1p : Tendsto (fun p : ℕ ↦ (1 : ℝ) / (p : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hnp : Tendsto (fun p : ℕ ↦ (n : ℝ) / (p : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hnum : Tendsto (fun p : ℕ ↦ (1 : ℝ) + (n : ℝ) / (p : ℝ)) atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add hnp
  have hden : Tendsto (fun p : ℕ ↦ (1 : ℝ) + 1 / (p : ℝ)) atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add h1p
  have hquot :
      Tendsto (fun p : ℕ ↦ (1 + (n : ℝ) / (p : ℝ)) / (1 + 1 / (p : ℝ)))
        atTop (nhds ((1 + 0) / (1 + 0))) :=
    hnum.div hden (by norm_num)
  simpa using hquot

/-- Conservation identity relating the surface-area ratio and the grey-square count ratio:
$(S_{p-1} / S_p) \cdot (N_p / N_{p-1}) = 4$ for every $a \neq 0$, $n \ge 1$, and $p \ge 1$. -/
theorem prevGreySurfaceArea_div_mul_count_ratio {a : ℝ} (ha : a ≠ 0) {n p : ℕ}
    (hn : 1 ≤ n) (hp : 1 ≤ p) :
    (prevGreySurfaceArea a n p / greySurfaceArea a n p) *
      ((iteratedTermirial (p : ℤ) n : ℝ) / (iteratedTermirial ((p : ℤ) - 1) n : ℝ)) = 4 := by
  have hp1 : -1 ≤ (p : ℤ) - 1 := by omega
  have hprev_pos : (0 : ℝ) < (iteratedTermirial ((p : ℤ) - 1) n : ℝ) :=
    Nat.cast_pos.mpr (iteratedTermirial_pos_of_one_le hn hp1)
  have hcur_pos : (0 : ℝ) < (iteratedTermirial (p : ℤ) n : ℝ) :=
    Nat.cast_pos.mpr (iteratedTermirial_pos_of_one_le hn (by omega))
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  rw [prevGreySurfaceArea_apply, greySurfaceArea_apply]
  field_simp [ha2, hprev_pos.ne', hcur_pos.ne']
  ring

/-- Exact relation between step-$p$ similarity dimension $D_p = \log_2(N_p / N_{p-1})$ and
the grey-square surface-area ratio $S_{p-1} / S_p$:
$D_p = 2 - \log_2(S_{p-1} / S_p)$ and $S_{p-1} / S_p = 2^{2 - D_p}$ (rather than $2^{D_p}$). -/
theorem step_similarity_dim_eq_two_sub_logb {a : ℝ} (ha : a ≠ 0) {n p : ℕ}
    (hn : 1 ≤ n) (hp : 1 ≤ p) :
    Real.logb 2 ((iteratedTermirial (p : ℤ) n : ℝ) / (iteratedTermirial ((p : ℤ) - 1) n : ℝ)) =
      2 - Real.logb 2 (prevGreySurfaceArea a n p / greySurfaceArea a n p) ∧
    prevGreySurfaceArea a n p / greySurfaceArea a n p =
      (2 : ℝ) ^ (2 - Real.logb 2
        ((iteratedTermirial (p : ℤ) n : ℝ) / (iteratedTermirial ((p : ℤ) - 1) n : ℝ))) := by
  have hS_pos : 0 < prevGreySurfaceArea a n p / greySurfaceArea a n p := by
    rw [prevGreySurfaceArea_div_greySurfaceArea ha hn hp]
    positivity
  have hN_pos :
      0 < (iteratedTermirial (p : ℤ) n : ℝ) / (iteratedTermirial ((p : ℤ) - 1) n : ℝ) := by
    rw [iteratedTermirial_div_prev hn hp]
    positivity
  have hprod := prevGreySurfaceArea_div_mul_count_ratio ha hn hp
  have hlog :
      Real.logb 2 (prevGreySurfaceArea a n p / greySurfaceArea a n p) +
        Real.logb 2 ((iteratedTermirial (p : ℤ) n : ℝ) / (iteratedTermirial ((p : ℤ) - 1) n : ℝ)) =
        2 := by
    rw [← Real.logb_mul hS_pos.ne' hN_pos.ne', hprod]
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, Real.logb_rpow (by norm_num) (by norm_num)]
  have hD :
      Real.logb 2 ((iteratedTermirial (p : ℤ) n : ℝ) / (iteratedTermirial ((p : ℤ) - 1) n : ℝ)) =
        2 - Real.logb 2 (prevGreySurfaceArea a n p / greySurfaceArea a n p) := by
    linarith
  refine ⟨hD, ?_⟩
  have hexp :
      2 - Real.logb 2
          ((iteratedTermirial (p : ℤ) n : ℝ) / (iteratedTermirial ((p : ℤ) - 1) n : ℝ)) =
        Real.logb 2 (prevGreySurfaceArea a n p / greySurfaceArea a n p) := by
    linarith
  rw [hexp, Real.rpow_logb (by norm_num) (by norm_num) hS_pos]

/-- Refutation of the Section III.B limiting-dimension claim $D \to 2$: for every $a \neq 0$ and
$n \ge 1$, the step-$p$ similarity dimension
$D_p = \log_2(N_p / N_{p-1}) = 2 - \log_2(S_{p-1} / S_p)$ converges to $0$ (and not to $2$)
as $p \to \infty$. -/
theorem tendsto_step_similarity_dim_zero {a : ℝ} (ha : a ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    Filter.Tendsto
      (fun p : ℕ ↦
        Real.logb 2
          ((iteratedTermirial (p : ℤ) n : ℝ) / (iteratedTermirial ((p : ℤ) - 1) n : ℝ)))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun p : ℕ ↦ 2 - Real.logb 2 (prevGreySurfaceArea a n p / greySurfaceArea a n p))
      Filter.atTop (nhds 0) ∧
    ¬ Filter.Tendsto
      (fun p : ℕ ↦
        Real.logb 2
          ((iteratedTermirial (p : ℤ) n : ℝ) / (iteratedTermirial ((p : ℤ) - 1) n : ℝ)))
      Filter.atTop (nhds 2) := by
  have h1 :
      Tendsto
        (fun p : ℕ ↦
          Real.logb 2
            ((iteratedTermirial (p : ℤ) n : ℝ) / (iteratedTermirial ((p : ℤ) - 1) n : ℝ)))
        atTop (nhds 0) := by
    have hcont : ContinuousAt (Real.logb 2) 1 :=
      (Real.continuousAt_log one_ne_zero).div_const (Real.log 2)
    have hcomp :
        Tendsto
          (fun p : ℕ ↦
            Real.logb 2
              ((iteratedTermirial (p : ℤ) n : ℝ) / (iteratedTermirial ((p : ℤ) - 1) n : ℝ)))
          atTop (nhds (Real.logb 2 1)) :=
      hcont.tendsto.comp (tendsto_iteratedTermirial_div_prev hn)
    rwa [Real.logb_one] at hcomp
  have h2 :
      Tendsto
        (fun p : ℕ ↦ 2 - Real.logb 2 (prevGreySurfaceArea a n p / greySurfaceArea a n p))
        atTop (nhds 0) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ 2 - Real.logb 2 x) 4 :=
      continuousAt_const.sub ((Real.continuousAt_log (by norm_num : (4 : ℝ) ≠ 0)).div_const _)
    have hcomp := hcont.tendsto.comp (tendsto_prevGreySurfaceArea_div_greySurfaceArea ha hn)
    have hval : 2 - Real.logb 2 4 = 0 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h4, Real.logb_rpow (by norm_num) (by norm_num)]
      norm_num
    rwa [hval] at hcomp
  refine ⟨h1, h2, fun hfalse ↦ ?_⟩
  have h02 : (0 : ℝ) = 2 := tendsto_nhds_unique h1 hfalse
  norm_num at h02

/-- Vanishing box-counting dimension for the Section III.B construction: because the grey-square
count $N_p = n\overset{(p)}{\overset{|}{\scriptstyle{+}}} = \binom{n+p}{n-1}$ grows polynomially in
$p$ while the inverse side length $2^p$ grows exponentially,
$\lim_{p \to \infty} \frac{\log_2 N_p}{p} = 0$ (and not $2$) for every $n \ge 1$. -/
theorem tendsto_box_dim_zero {n : ℕ} (hn : 1 ≤ n) :
    Filter.Tendsto
      (fun p : ℕ ↦ Real.logb 2 (iteratedTermirial (p : ℤ) n : ℝ) / (p : ℝ))
      Filter.atTop (nhds 0) ∧
    ¬ Filter.Tendsto
      (fun p : ℕ ↦ Real.logb 2 (iteratedTermirial (p : ℤ) n : ℝ) / (p : ℝ))
      Filter.atTop (nhds 2) := by
  have hlog_div :
      Tendsto (fun p : ℕ ↦ Real.log ((n + p : ℕ) : ℝ) / (p : ℝ)) atTop (nhds 0) := by
    have hshift : Tendsto (fun p : ℕ ↦ ((n + p : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp
        ((tendsto_add_atTop_nat n).congr fun p ↦ Nat.add_comm p n)
    have hlog_self :
        Tendsto (fun p : ℕ ↦ Real.log ((n + p : ℕ) : ℝ) / ((n + p : ℕ) : ℝ)) atTop (nhds 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hshift
    have hrat : Tendsto (fun p : ℕ ↦ ((n + p : ℕ) : ℝ) / (p : ℝ)) atTop (nhds 1) := by
      have hev :
          (fun p : ℕ ↦ ((n + p : ℕ) : ℝ) / (p : ℝ)) =ᶠ[atTop]
            (fun p : ℕ ↦ (n : ℝ) / (p : ℝ) + 1) := by
        refine Eventually.mono (eventually_ge_atTop 1) fun p hp ↦ ?_
        have hp0 : (p : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp
      refine Tendsto.congr' hev.symm ?_
      have hnp : Tendsto (fun p : ℕ ↦ (n : ℝ) / (p : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using hnp.add tendsto_const_nhds
    have hprod := hlog_self.mul hrat
    have hev :
        (fun p : ℕ ↦
            (Real.log ((n + p : ℕ) : ℝ) / ((n + p : ℕ) : ℝ)) *
              (((n + p : ℕ) : ℝ) / (p : ℝ))) =ᶠ[atTop]
          (fun p : ℕ ↦ Real.log ((n + p : ℕ) : ℝ) / (p : ℝ)) := by
      refine Eventually.mono (eventually_ge_atTop 1) fun p hp ↦ ?_
      have hnp0 : ((n + p : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hnp0]
    simpa using Tendsto.congr' hev hprod
  have hupper :
      Tendsto
        (fun p : ℕ ↦ (((n - 1 : ℕ) : ℝ) / Real.log 2) * (Real.log ((n + p : ℕ) : ℝ) / (p : ℝ)))
        atTop (nhds 0) := by
    simpa using hlog_div.const_mul (((n - 1 : ℕ) : ℝ) / Real.log 2)
  have hlim :
      Tendsto (fun p : ℕ ↦ Real.logb 2 (iteratedTermirial (p : ℤ) n : ℝ) / (p : ℝ))
        atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · refine Eventually.mono (eventually_ge_atTop 1) fun p hp ↦ ?_
      have hge1 : (1 : ℝ) ≤ (iteratedTermirial (p : ℤ) n : ℝ) := by
        exact_mod_cast iteratedTermirial_pos_of_one_le hn (by omega : -1 ≤ (p : ℤ))
      have hlog_nn : 0 ≤ Real.logb 2 (iteratedTermirial (p : ℤ) n : ℝ) :=
        Real.logb_nonneg (by norm_num) hge1
      exact div_nonneg hlog_nn (Nat.cast_nonneg p)
    · refine Eventually.mono (eventually_ge_atTop 1) fun p hp ↦ ?_
      have hpos : (0 : ℝ) < (iteratedTermirial (p : ℤ) n : ℝ) :=
        Nat.cast_pos.mpr (iteratedTermirial_pos_of_one_le hn (by omega : -1 ≤ (p : ℤ)))
      have hle_pow : (iteratedTermirial (p : ℤ) n : ℝ) ≤ ((n + p : ℕ) : ℝ) ^ (n - 1) := by
        have hch : iteratedTermirial (p : ℤ) n = (n + p).choose (n - 1) := by
          have h := iteratedTermirial_eq_choose_sub_one (by omega : -1 ≤ (p : ℤ)) hn
          have htoNat : ((n : ℤ) + (p : ℤ)).toNat = n + p := by omega
          rwa [htoNat] at h
        rw [hch]
        calc
          (((n + p).choose (n - 1) : ℕ) : ℝ) ≤ ((n + p : ℕ) : ℝ) ^ (n - 1) / ((n - 1)! : ℝ) :=
            Nat.choose_le_pow_div (n - 1) (n + p)
          _ ≤ ((n + p : ℕ) : ℝ) ^ (n - 1) := by
            have hfac1 : (1 : ℝ) ≤ ((n - 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos (n - 1)
            exact div_le_self (by positivity) hfac1
      have hlog_le :
          Real.logb 2 (iteratedTermirial (p : ℤ) n : ℝ) ≤
            ((n - 1 : ℕ) : ℝ) * Real.logb 2 ((n + p : ℕ) : ℝ) := by
        calc
          Real.logb 2 (iteratedTermirial (p : ℤ) n : ℝ) ≤
              Real.logb 2 (((n + p : ℕ) : ℝ) ^ (n - 1)) :=
            Real.logb_le_logb_of_le (by norm_num) hpos hle_pow
          _ = ((n - 1 : ℕ) : ℝ) * Real.logb 2 ((n + p : ℕ) : ℝ) := Real.logb_pow 2 _ (n - 1)
      have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
      calc
        Real.logb 2 (iteratedTermirial (p : ℤ) n : ℝ) / (p : ℝ) ≤
            (((n - 1 : ℕ) : ℝ) * Real.logb 2 ((n + p : ℕ) : ℝ)) / (p : ℝ) :=
          div_le_div_of_nonneg_right hlog_le hp_pos.le
        _ = (((n - 1 : ℕ) : ℝ) / Real.log 2) * (Real.log ((n + p : ℕ) : ℝ) / (p : ℝ)) := by
          rw [Real.logb]
          ring
  refine ⟨hlim, fun hfalse ↦ ?_⟩
  have h02 : (0 : ℝ) = 2 := tendsto_nhds_unique hlim hfalse
  norm_num at h02

/-- Vanishing Hausdorff dimension for any subset covered at stage $p$ by
$N_p = n\overset{(p)}{\overset{|}{\scriptstyle{+}}}$ sets of diameter at most $C \cdot 2^{-p}$:
every such set has Mathlib Hausdorff dimension $\dim_H(s) = 0$ (and in particular
$\dim_H(s) \neq 2$), refuting the Section III.B claim that the limiting Hausdorff dimension is
$D = 2$. -/
theorem dimH_eq_zero_of_termirial_cover {X : Type*} [EMetricSpace X] {s : Set X}
    {n : ℕ} (hn : 1 ≤ n) (C : ℝ≥0)
    (t : ∀ p : ℕ, Fin (iteratedTermirial (p : ℤ) n) → Set X)
    (ht : ∀ᶠ p in Filter.atTop, ∀ i, Metric.ediam (t p i) ≤ (C : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ p)
    (hst : ∀ᶠ p in Filter.atTop, s ⊆ ⋃ i, t p i) :
    dimH s = 0 ∧ dimH s ≠ 2 := by
  borelize X
  have hmeas_zero : ∀ d : ℝ≥0, 0 < d → μH[(d : ℝ)] s = 0 := by
    intro d hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := hd
    let r : ℕ → ℝ≥0∞ := fun p ↦ (C : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ p
    have hr_real : Tendsto (fun p : ℕ ↦ (C : ℝ) * (2⁻¹ : ℝ) ^ p) atTop (nhds 0) := by
      have h2 : Tendsto (fun p : ℕ ↦ (2⁻¹ : ℝ) ^ p) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using h2.const_mul (C : ℝ)
    have hr : Tendsto r atTop (nhds 0) := by
      have hof := ENNReal.tendsto_ofReal hr_real
      have heq : (fun p : ℕ ↦ ENNReal.ofReal ((C : ℝ) * (2⁻¹ : ℝ) ^ p)) = r := by
        funext p
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg C), ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
        have hinv : ENNReal.ofReal (2⁻¹ : ℝ) = (2⁻¹ : ℝ≥0∞) := by
          rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
        rw [hinv]
      rwa [heq, ENNReal.ofReal_zero] at hof
    have hle_liminf :=
      MeasureTheory.Measure.hausdorffMeasure_le_liminf_sum (d : ℝ) s r hr t ht hst
    let u : ℕ → ℝ≥0∞ := fun p ↦ (iteratedTermirial (p : ℤ) n : ℝ≥0∞) * (r p) ^ (d : ℝ)
    have hu_real :
        Tendsto
          (fun p : ℕ ↦ (iteratedTermirial (p : ℤ) n : ℝ) * ((C : ℝ) * (2⁻¹ : ℝ) ^ p) ^ (d : ℝ))
          atTop (nhds 0) := by
      have hdecay_lt : (2⁻¹ : ℝ) ^ (d : ℝ) < 1 :=
        Real.rpow_lt_one (by norm_num) (by norm_num) hd_pos
      have hpoly_exp :
          Tendsto (fun p : ℕ ↦ (p : ℝ) ^ (n - 1) * ((2⁻¹ : ℝ) ^ (d : ℝ)) ^ p) atTop (nhds 0) :=
        tendsto_pow_const_mul_const_pow_of_lt_one (n - 1) (by positivity) hdecay_lt
      have hupper :
          Tendsto
            (fun p : ℕ ↦
              ((2 : ℝ) ^ (n - 1) * (C : ℝ) ^ (d : ℝ)) *
                ((p : ℝ) ^ (n - 1) * ((2⁻¹ : ℝ) ^ (d : ℝ)) ^ p))
            atTop (nhds 0) := by
        simpa using hpoly_exp.const_mul ((2 : ℝ) ^ (n - 1) * (C : ℝ) ^ (d : ℝ))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
      · exact Eventually.of_forall fun p ↦ by positivity
      · refine Eventually.mono (eventually_ge_atTop n) fun p hp ↦ ?_
        have hch : iteratedTermirial (p : ℤ) n = (n + p).choose (n - 1) := by
          have h := iteratedTermirial_eq_choose_sub_one (by omega : -1 ≤ (p : ℤ)) hn
          have htoNat : ((n : ℤ) + (p : ℤ)).toNat = n + p := by omega
          rwa [htoNat] at h
        have hN_le : (iteratedTermirial (p : ℤ) n : ℝ) ≤ (2 : ℝ) ^ (n - 1) * (p : ℝ) ^ (n - 1) := by
          rw [hch]
          calc
            (((n + p).choose (n - 1) : ℕ) : ℝ) ≤ ((n + p : ℕ) : ℝ) ^ (n - 1) / ((n - 1)! : ℝ) :=
              Nat.choose_le_pow_div (n - 1) (n + p)
            _ ≤ ((n + p : ℕ) : ℝ) ^ (n - 1) := by
              have hfac1 : (1 : ℝ) ≤ ((n - 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos (n - 1)
              exact div_le_self (by positivity) hfac1
            _ ≤ (2 * (p : ℝ)) ^ (n - 1) := by
              gcongr
              have hnp : (n : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
              push_cast
              linarith
            _ = (2 : ℝ) ^ (n - 1) * (p : ℝ) ^ (n - 1) := mul_pow 2 (p : ℝ) (n - 1)
        have hrpow_eq :
            ((C : ℝ) * (2⁻¹ : ℝ) ^ p) ^ (d : ℝ) =
              (C : ℝ) ^ (d : ℝ) * ((2⁻¹ : ℝ) ^ (d : ℝ)) ^ p := by
          rw [Real.mul_rpow (NNReal.coe_nonneg C) (by positivity),
            ← Real.rpow_natCast (2⁻¹ : ℝ) p, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹),
            mul_comm (p : ℝ) (d : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹),
            Real.rpow_natCast]
        rw [hrpow_eq]
        calc
          (iteratedTermirial (p : ℤ) n : ℝ) * ((C : ℝ) ^ (d : ℝ) * ((2⁻¹ : ℝ) ^ (d : ℝ)) ^ p) ≤
              ((2 : ℝ) ^ (n - 1) * (p : ℝ) ^ (n - 1)) *
                ((C : ℝ) ^ (d : ℝ) * ((2⁻¹ : ℝ) ^ (d : ℝ)) ^ p) := by
            gcongr
          _ = ((2 : ℝ) ^ (n - 1) * (C : ℝ) ^ (d : ℝ)) *
                ((p : ℝ) ^ (n - 1) * ((2⁻¹ : ℝ) ^ (d : ℝ)) ^ p) := by
            ring
    have hu : Tendsto u atTop (nhds 0) := by
      have hof := ENNReal.tendsto_ofReal hu_real
      have heq :
          (fun p : ℕ ↦
              ENNReal.ofReal
                ((iteratedTermirial (p : ℤ) n : ℝ) * ((C : ℝ) * (2⁻¹ : ℝ) ^ p) ^ (d : ℝ))) = u := by
        funext p
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hd_pos.le,
          ENNReal.ofReal_mul (NNReal.coe_nonneg C), ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
        have hinv : ENNReal.ofReal (2⁻¹ : ℝ) = (2⁻¹ : ℝ≥0∞) := by
          rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
        rw [hinv]
      rwa [heq, ENNReal.ofReal_zero] at hof
    have hsum_le : ∀ᶠ p in atTop, ∑ i, Metric.ediam (t p i) ^ (d : ℝ) ≤ u p := by
      refine ht.mono fun p hp ↦ ?_
      calc
        ∑ i : Fin (iteratedTermirial (p : ℤ) n), Metric.ediam (t p i) ^ (d : ℝ) ≤
            ∑ _i : Fin (iteratedTermirial (p : ℤ) n), (r p) ^ (d : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ ENNReal.rpow_le_rpow (hp i) hd_pos.le
        _ = u p := by
          simp [u]
    have hliminf_le :
        Filter.liminf (fun p ↦ ∑ i, Metric.ediam (t p i) ^ (d : ℝ)) atTop ≤ 0 := by
      calc
        Filter.liminf (fun p ↦ ∑ i, Metric.ediam (t p i) ^ (d : ℝ)) atTop ≤
            Filter.liminf u atTop :=
          Filter.liminf_le_liminf hsum_le
        _ = 0 := hu.liminf_eq
    exact le_antisymm (hle_liminf.trans hliminf_le) bot_le
  have hdim : dimH s = 0 := by
    refine le_antisymm (dimH_le fun d' hd' ↦ ?_) bot_le
    by_contra hnot
    have hd'_pos : 0 < d' := pos_iff_ne_zero.mpr fun h0 ↦ hnot (by simp [h0])
    have hzero := hmeas_zero d' hd'_pos
    rw [hzero] at hd'
    exact ENNReal.zero_ne_top hd'
  exact ⟨hdim, by rw [hdim]; norm_num⟩

/-- Concrete non-vacuity witness for `dimH_eq_zero_of_termirial_cover` at the paper's $n = 4$
(Figure 3): there exists an infinite planar subset $s \subseteq \mathbb{R} \times \mathbb{R}$
covered at every stage $p$ by $4\overset{(p)}{\overset{|}{\scriptstyle{+}}}$ closed squares of
diameter at most $2 \cdot 2^{-p}$, and therefore satisfying $\dim_H(s) = 0 \neq 2$. -/
theorem termirial_cover_nonempty_witness :
    ∃ s : Set (ℝ × ℝ),
      s.Infinite ∧
        (∃ t : ∀ p : ℕ, Fin (iteratedTermirial (p : ℤ) 4) → Set (ℝ × ℝ),
          (∀ p i, Metric.ediam (t p i) ≤ (2 : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ p) ∧
          (∀ p, s ⊆ ⋃ i, t p i)) ∧
        dimH s = 0 ∧ dimH s ≠ 2 := by
  let s : Set (ℝ × ℝ) := Set.range (fun k : ℕ ↦ (((2 : ℝ)⁻¹ ^ k), (0 : ℝ))) ∪ {(0, 0)}
  have hinf : s.Infinite := by
    have hinj : Function.Injective (fun k : ℕ ↦ (((2 : ℝ)⁻¹ ^ k), (0 : ℝ))) := by
      have hanti : StrictAnti (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) :=
        pow_right_strictAnti₀ (by norm_num) (by norm_num)
      intro j k hjk
      exact hanti.injective (congrArg Prod.fst hjk)
    exact (Set.infinite_range_of_injective hinj).mono Set.subset_union_left
  have hcard : ∀ p : ℕ, p + 1 < iteratedTermirial (p : ℤ) 4 := by
    intro p
    rw [iteratedTermirial_ofNat_eq_choose]
    have h4 : (4 + p).choose (p + 1) = (p + 4).choose 3 := by
      rw [Nat.add_comm 4 p, ← Nat.choose_symm (by omega : p + 1 ≤ p + 4)]
      congr 1
      omega
    rw [h4]
    have h6 : 6 * (p + 4).choose 3 = (p + 4) * (p + 3) * (p + 2) := by
      have h := secondTermirial_eq_choose_three (p + 2)
      have hmul := six_mul_secondTermirial (p + 2)
      have hp4 : p + 2 + 2 = p + 4 := by omega
      rw [hp4] at h
      rw [← h, hmul]
      ring
    have h12 : 12 ≤ (p + 4) * (p + 3) := by nlinarith
    have hgt : 6 * (p + 1) < (p + 4) * (p + 3) * (p + 2) := by nlinarith
    omega
  let t : ∀ p : ℕ, Fin (iteratedTermirial (p : ℤ) 4) → Set (ℝ × ℝ) := fun p i ↦
    if i.1 = 0 then Metric.closedBall ((0 : ℝ), (0 : ℝ)) ((2 : ℝ)⁻¹ ^ p)
    else if i.1 ≤ p then Metric.closedBall (((2 : ℝ)⁻¹ ^ (i.1 - 1)), (0 : ℝ)) ((2 : ℝ)⁻¹ ^ p)
    else ∅
  have hdiam : ∀ p i, Metric.ediam (t p i) ≤ (2 : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ p := by
    intro p i
    have hball : ∀ c : ℝ × ℝ,
        Metric.ediam (Metric.closedBall c ((2 : ℝ)⁻¹ ^ p)) ≤ (2 : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ p := by
      intro c
      have hdist : ∀ x ∈ Metric.closedBall c ((2 : ℝ)⁻¹ ^ p),
          ∀ y ∈ Metric.closedBall c ((2 : ℝ)⁻¹ ^ p), dist x y ≤ 2 * (2 : ℝ)⁻¹ ^ p := by
        intro x hx y hy
        rw [Metric.mem_closedBall] at hx hy
        calc
          dist x y ≤ dist x c + dist c y := dist_triangle x c y
          _ = dist x c + dist y c := by rw [dist_comm c y]
          _ ≤ (2 : ℝ)⁻¹ ^ p + (2 : ℝ)⁻¹ ^ p := add_le_add hx hy
          _ = 2 * (2 : ℝ)⁻¹ ^ p := by ring
      calc
        Metric.ediam (Metric.closedBall c ((2 : ℝ)⁻¹ ^ p)) ≤
            ENNReal.ofReal (2 * (2 : ℝ)⁻¹ ^ p) :=
          Metric.ediam_le_of_forall_dist_le hdist
        _ = (2 : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ p := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
            ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2⁻¹),
            ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    dsimp only [t]
    split_ifs
    · exact hball _
    · exact hball _
    · simp
  have hcov : ∀ p, s ⊆ ⋃ i, t p i := by
    intro p x hx
    rw [Set.mem_iUnion]
    rcases hx with ⟨k, rfl⟩ | rfl
    · by_cases hk : k < p
      · refine ⟨⟨k + 1, lt_of_le_of_lt (by omega) (hcard p)⟩, ?_⟩
        have h1 : ¬ (k + 1 = 0) := by omega
        have h2 : k + 1 ≤ p := by omega
        simp only [t, h1, h2, ↓reduceIte, Nat.add_sub_cancel, Metric.mem_closedBall, dist_self]
        positivity
      · refine ⟨⟨0, lt_of_le_of_lt (Nat.zero_le _) (hcard p)⟩, ?_⟩
        simp only [t, ↓reduceIte, Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, sub_zero,
          abs_zero]
        have hnn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k := by positivity
        rw [abs_of_nonneg hnn, max_eq_left hnn]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    · refine ⟨⟨0, lt_of_le_of_lt (Nat.zero_le _) (hcard p)⟩, ?_⟩
      simp only [t, ↓reduceIte, Metric.mem_closedBall, dist_self]
      positivity
  have hdim :=
    dimH_eq_zero_of_termirial_cover (n := 4) (by norm_num) (2 : ℝ≥0) t
      (Eventually.of_forall hdiam) (Eventually.of_forall hcov)
  exact ⟨s, hinf, ⟨t, hdiam, hcov⟩, hdim⟩

/-! ### Formalization Note Counterexamples -/

/-- Counterexample at $n = 1, p = 1$ to Equation `(16)` in Section II.A, where the product upper
index was printed as $p$ instead of $p - 1$: the left-hand side evaluates to $2$ whereas the
right-hand side evaluates to $1$. -/
theorem erratum_eq_termirielle11_counterexample :
    (∑ k ∈ Finset.Icc 1 1,
        (1 / ((1 : ℕ)! : ℚ)) * ∏ i ∈ Finset.range (1 + 1), ((k + i : ℕ) : ℚ)) ≠
      (1 / ((1 + 1)! : ℚ)) * ∏ i ∈ Finset.range (1 + 1), ((1 + i : ℕ) : ℚ) := by
  norm_num [Finset.prod_range_succ]

/-- Counterexample at $a = 1, n = 2, p = 1$ to the compiled Section III.B surface-area ratio
display $4 \cdot \frac{p+n}{p+1}$ (which inverted the fraction): $S_0 / S_1 = 8/3 \neq 6$. -/
theorem erratum_surface_ratio_counterexample :
    prevGreySurfaceArea 1 2 1 / greySurfaceArea 1 2 1 = 8 / 3 ∧
      (4 : ℝ) * (((1 : ℝ) + 2) / ((1 : ℝ) + 1)) = 6 ∧
      prevGreySurfaceArea 1 2 1 / greySurfaceArea 1 2 1 ≠
        (4 : ℝ) * (((1 : ℝ) + 2) / ((1 : ℝ) + 1)) := by
  have hratio : prevGreySurfaceArea 1 2 1 / greySurfaceArea 1 2 1 = 8 / 3 := by
    change prevGreySurfaceArea 1 2 (1 : ℕ) / greySurfaceArea 1 2 (1 : ℕ) = 8 / 3
    rw [prevGreySurfaceArea_div_greySurfaceArea (by norm_num) (by omega) (by omega)]
    norm_num
  have hprinted : (4 : ℝ) * (((1 : ℝ) + 2) / ((1 : ℝ) + 1)) = 6 := by norm_num
  refine ⟨hratio, hprinted, ?_⟩
  rw [hratio, hprinted]
  norm_num

end Papers.arxiv_2005_00348

end
