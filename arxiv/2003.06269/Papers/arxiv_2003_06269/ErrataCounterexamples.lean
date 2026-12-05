module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Steinicke, Markus Penz, Bine
   Penz, "On a combinatorial problem in the Secret Santa ritual", arXiv:2003.06269 (v1),
   https://arxiv.org/abs/2003.06269. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2003_06269.Basic
public import Papers.arxiv_2003_06269.CycleTypesAndPartitions
public import Papers.arxiv_2003_06269.RecursionAndEgf
public import Papers.arxiv_2003_06269.BonaAndExactPairs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples and Repairs for Discrepancies in `arXiv:2003.06269v1`

This module formalizes concrete counterexamples on canonical carriers together with exact
repaired formulas for the four mathematical discrepancies in `arXiv:2003.06269v1`, verified under
standard Lean axioms:

1. **Restricted-partition summand count (Eq. (6), Section III.A)**: the paper writes
   $\sum_{k=2}^{\lfloor N/2 \rfloor} p_{k-1}(N - 2k) + 1$, replacing the $k = 1$ summand
   $p_0(N - 2)$ by $+1$ even though $p_0(N - 2) = 0$ for all $N \ge 3$. At $N = 3$ and $N = 4$,
   this evaluates to $1$ and $2$ instead of the true counts $0$ and $1$.
2. **Unbound inner index in double-sum formula (Eq. (18), Section III.B)**: the paper drops
   $\sum_{j=0}^k$ in the second sum, leaving $j$ free; at $(N, j) = (2, 0)$ (and $(3, 1)$), the
   resulting expression gives $0 \ne 1$ (and $2 \ne 0$).
3. **Factorial denominator in Bóna's theorem and logarithm Taylor series (Eq. (19),
   Section III.C)**: the paper writes $\sum_{k \in M} x^k / k!$ instead of $\sum_{k \in M} x^k / k$
   in Theorem 4.34 and $-\log(1 - x) = \sum_{k=1}^\infty x^k / k!$ instead of
   $\sum_{k=1}^\infty x^k / k$. For $M = \{3\}$ and $N = 3$, the factorial-denominator formula
   yields $1$ instead of $2$ permutations; at $x = 1/2$, the factorial series sums to
   $e^{1/2} - 1 < \log 2 = -\log(1 - 1/2)$.
4. **Exponent placement in the MGF upper bound (Section IV)**: the paper evaluates
   $3 \sum_{k=0}^\infty \frac{e^{sk} \cdot e \cdot e^{1/2}}{2^k k!}$ as $3 e^{e^{s/2} + 3/2}$
   instead of $3 e^{\frac{1}{2} e^s + \frac{3}{2}}$; at $s = 2$, $3 e^{e^{2/2} + 3/2} <
   3 e^{e^2 / 2 + 3/2}$.

## Source correspondence

- `arXiv:2003.06269v1`, Section III.A (Eq. (6)), Section III.B (Eq. (18)), Section III.C
  (Eq. (19)), and Section IV (exponential moment bound).
-/

public section

namespace Papers.arxiv_2003_06269

open Equiv Equiv.Perm Finset PowerSeries

/-! ### Erratum 1: Summand Count Formula in Section III.A -/

section ErratumSummandCount

/-- The paper's claimed summand-count expression
$\sum_{k=2}^{\lfloor N/2 \rfloor} p_{k-1}(N - 2k) + 1$ for Eq. (6) (`arXiv:2003.06269v1`,
Section III.A). -/
def paperSummandCountFormula (N : ℕ) : ℕ :=
  (∑ k ∈ Finset.Icc 2 (N / 2), (partitionsAtMostParts (N - 2 * k) (k - 1)).card) + 1

theorem paperSummandCountFormula_def (N : ℕ) :
    paperSummandCountFormula N =
      (∑ k ∈ Finset.Icc 2 (N / 2), (partitionsAtMostParts (N - 2 * k) (k - 1)).card) + 1 := by
  unfold paperSummandCountFormula; rfl

private lemma card_partitionsAtMostParts_zero_one :
    (partitionsAtMostParts 0 1).card = 1 := by
  have huniv : partitionsAtMostParts 0 1 = Finset.univ := by
    ext p
    rw [mem_partitionsAtMostParts_iff]
    simp [Subsingleton.elim p default]
  rw [huniv, Finset.card_univ, Fintype.card_unique]

/-- For every $N \ge 3$, `paperSummandCountFormula N` exceeds the exact number of cycle-type
tuples contributing to $|P_N|$ by $1$, because the $k = 1$ summand $p_0(N - 2)$ vanishes for
$N \ge 3$ rather than equaling $1$. -/
theorem erratum_summand_count_overcounts_of_three_le {N : ℕ} (hN : 3 ≤ N) :
    paperSummandCountFormula N =
      ((cycleTypeTuples N).filter IsTwoCycleDerangementTuple).card + 1 := by
  rw [paperSummandCountFormula_def,
    card_twoCycleDerangementTuples_eq_sum_partitionsAtMostParts_from_two hN]

/-- Concrete counterexample at $N = 3$: `paperSummandCountFormula 3 = 1`, whereas no cycle-type
tuple in $T_3$ satisfies $a_1 = 0$ and $a_2 \ge 1$. -/
theorem erratum_summand_count_counterexample_three :
    paperSummandCountFormula 3 = 1 ∧
      ((cycleTypeTuples 3).filter IsTwoCycleDerangementTuple).card = 0 ∧
      paperSummandCountFormula 3 ≠
        ((cycleTypeTuples 3).filter IsTwoCycleDerangementTuple).card := by
  have htrue : ((cycleTypeTuples 3).filter IsTwoCycleDerangementTuple).card = 0 := by
    rw [card_twoCycleDerangementTuples_eq_sum_partitionsAtMostParts_from_two (by decide : 3 ≤ 3)]
    simp
  have hpaper : paperSummandCountFormula 3 = 1 := by
    rw [erratum_summand_count_overcounts_of_three_le (by decide : 3 ≤ 3), htrue]
  exact ⟨hpaper, htrue, by omega⟩

/-- Concrete counterexample at $N = 4$: `paperSummandCountFormula 4 = 2`, whereas only one
cycle-type tuple $(0, 2, 0, 0) \in T_4$ satisfies $a_1 = 0$ and $a_2 \ge 1$. -/
theorem erratum_summand_count_counterexample_four :
    paperSummandCountFormula 4 = 2 ∧
      ((cycleTypeTuples 4).filter IsTwoCycleDerangementTuple).card = 1 ∧
      paperSummandCountFormula 4 ≠
        ((cycleTypeTuples 4).filter IsTwoCycleDerangementTuple).card := by
  have htrue : ((cycleTypeTuples 4).filter IsTwoCycleDerangementTuple).card = 1 := by
    rw [card_twoCycleDerangementTuples_eq_sum_partitionsAtMostParts_from_two (by decide : 3 ≤ 4)]
    have hIcc : Finset.Icc 2 (4 / 2) = {2} := by decide
    rw [hIcc, Finset.sum_singleton]
    exact card_partitionsAtMostParts_zero_one
  have hpaper : paperSummandCountFormula 4 = 2 := by
    rw [erratum_summand_count_overcounts_of_three_le (by decide : 3 ≤ 4), htrue]
  exact ⟨hpaper, htrue, by omega⟩

end ErratumSummandCount

/-! ### Erratum 2: Omitted Inner Summation in Eq. (18) (Section III.B) -/

section ErratumRecFour

/-- The paper's Eq. (18) right-hand side with the inner sum $\sum_{j=0}^k$ omitted,
leaving $j$ as an unbound parameter (`arXiv:2003.06269v1`, Section III.B). -/
def paperRecFourUnboundRHS (N j : ℕ) : ℚ :=
  (N.factorial : ℚ) * (∑ k ∈ Finset.range (N + 1), (-1 : ℚ) ^ k / (k.factorial : ℚ)) -
    (N.factorial : ℚ) *
      (∑ k ∈ Finset.range (N + 1),
        if Even j then
          (-1 : ℚ) ^ (k - j) * (-1 : ℚ) ^ (j / 2) /
            (((k - j).factorial : ℚ) * ((j / 2).factorial : ℚ) * (2 : ℚ) ^ (j / 2))
        else 0)

theorem paperRecFourUnboundRHS_def (N j : ℕ) :
    paperRecFourUnboundRHS N j =
      (N.factorial : ℚ) * (∑ k ∈ Finset.range (N + 1), (-1 : ℚ) ^ k / (k.factorial : ℚ)) -
        (N.factorial : ℚ) *
          (∑ k ∈ Finset.range (N + 1),
            if Even j then
              (-1 : ℚ) ^ (k - j) * (-1 : ℚ) ^ (j / 2) /
                (((k - j).factorial : ℚ) * ((j / 2).factorial : ℚ) * (2 : ℚ) ^ (j / 2))
            else 0) := by
  unfold paperRecFourUnboundRHS; rfl

/-- Concrete counterexamples to Eq. (18) with unbound $j$: at $(N, j) = (2, 0)$, the
unsummed expression evaluates to $0 \ne 1 = |P_2|$; at $(N, j) = (3, 1)$, it evaluates to
$2 \ne 0 = |P_3|$. Restoring $\sum_{j=0}^k$ yields `card_twoCycleDerangements_eq_double_sum`. -/
theorem erratum_rec4_unbound_j_counterexample :
    (paperRecFourUnboundRHS 2 0 = 0 ∧
      ((twoCycleDerangements 2).card : ℚ) = 1 ∧
      paperRecFourUnboundRHS 2 0 ≠ ((twoCycleDerangements 2).card : ℚ)) ∧
    (paperRecFourUnboundRHS 3 1 = 2 ∧
      ((twoCycleDerangements 3).card : ℚ) = 0 ∧
      paperRecFourUnboundRHS 3 1 ≠ ((twoCycleDerangements 3).card : ℚ)) := by
  have h20 : paperRecFourUnboundRHS 2 0 = 0 := by
    rw [paperRecFourUnboundRHS_def]
    simp [Finset.sum_range_succ]
  have h2true : ((twoCycleDerangements 2).card : ℚ) = 1 := by
    rw [card_twoCycleDerangements_two, Nat.cast_one]
  have h31 : paperRecFourUnboundRHS 3 1 = 2 := by
    rw [paperRecFourUnboundRHS_def]
    simp [Finset.sum_range_succ]
    norm_num
  have h3true : ((twoCycleDerangements 3).card : ℚ) = 0 := by
    rw [card_twoCycleDerangements_three, Nat.cast_zero]
  exact ⟨⟨h20, h2true, by norm_num [h20, h2true]⟩, ⟨h31, h3true, by norm_num [h31, h3true]⟩⟩

end ErratumRecFour

/-! ### Erratum 3: Factorial Denominator in Eq. (19) and $-\log(1 - x)$ -/

section ErratumBonaAndLog

/-- The paper's misstated cycle-length exponential generating series $\sum_{k \in M} x^k / k!$
with $k!$ instead of $k$ in the denominator (`arXiv:2003.06269v1`, Section III.C,
Eq. (19)). -/
noncomputable def paperBonaFactorialEgf (M : Set ℕ) : PowerSeries ℚ :=
  PowerSeries.egf fun k ↦ @ite _ (k ∈ M ∧ 0 < k) (Classical.propDecidable _) (1 : ℚ) 0

theorem paperBonaFactorialEgf_def (M : Set ℕ) :
    paperBonaFactorialEgf M =
      PowerSeries.egf fun k ↦ @ite _ (k ∈ M ∧ 0 < k) (Classical.propDecidable _) (1 : ℚ) 0 := by
  unfold paperBonaFactorialEgf; rfl

private lemma finpartition_fin_three_eq_indiscrete_or_card_lt_three
    (P : Finpartition (Finset.univ : Finset (Fin 3))) :
    P = Finpartition.indiscrete (by decide : (Finset.univ : Finset (Fin 3)) ≠ ⊥) ∨
      ∀ B ∈ P.parts, B.card < 3 := by
  by_cases huniv : (Finset.univ : Finset (Fin 3)) ∈ P.parts
  · left
    refine Finpartition.ext (Finset.ext fun B ↦ ?_)
    rw [Finpartition.indiscrete_parts, Finset.mem_singleton]
    constructor
    · intro hB
      by_contra hne
      have hdisj := P.disjoint hB huniv hne
      have hemp : B = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦
        Finset.disjoint_left.mp hdisj hx (Finset.mem_univ x)
      exact (P.nonempty_of_mem_parts hB).ne_empty hemp
    · rintro rfl
      exact huniv
  · right
    intro B hB
    have hssub : B ⊂ (Finset.univ : Finset (Fin 3)) :=
      ⟨P.le hB, fun hsub ↦ huniv (Finset.Subset.antisymm (P.le hB) hsub ▸ hB)⟩
    simpa using Finset.card_lt_card hssub

private lemma finpartition_parts_nonempty_fin_three
    (P : Finpartition (Finset.univ : Finset (Fin 3))) :
    P.parts.Nonempty :=
  ⟨P.part 0, P.part_mem.2 (Finset.mem_univ 0)⟩

/-- Concrete counterexample to the $1/k!$ denominator in Eq. (19): for $M = \{3\}$
and $N = 3$, there are $2$ permutations on `Fin 3` whose cycle lengths lie in $\{3\}$ (the two
$3$-cycles), whereas $3! \cdot [x^3] \exp(\sum_{k \in \{3\}} x^k / k!) = 1$. -/
theorem erratum_bona_factorial_denom_counterexample :
    (permsWithCycleLengthsIn {3} 3).card = 2 ∧
      (3 : ℕ).factorial *
        PowerSeries.coeff 3 ((PowerSeries.exp ℚ).subst (paperBonaFactorialEgf {3})) = 1 ∧
      ((permsWithCycleLengthsIn {3} 3).card : ℚ) ≠
        (3 : ℕ).factorial *
          PowerSeries.coeff 3 ((PowerSeries.exp ℚ).subst (paperBonaFactorialEgf {3})) := by
  have hexp : PowerSeries.exp ℚ = PowerSeries.egf (fun _ ↦ (1 : ℚ)) :=
    PowerSeries.ext fun n ↦ by simp
  let Ptop : Finpartition (Finset.univ : Finset (Fin 3)) :=
    Finpartition.indiscrete (by decide : (Finset.univ : Finset (Fin 3)) ≠ ⊥)
  have htop_parts : Ptop.parts = {Finset.univ} := Finpartition.indiscrete_parts _
  have hpaper :
      (3 : ℕ).factorial *
        PowerSeries.coeff 3 ((PowerSeries.exp ℚ).subst (paperBonaFactorialEgf {3})) = 1 := by
    rw [hexp, paperBonaFactorialEgf_def,
      PowerSeries.factorial_mul_coeff_egf_subst_egf (fun _ ↦ (1 : ℚ)) (by simp) 3]
    rw [Finset.sum_eq_single Ptop]
    · rw [htop_parts]
      simp
    · intro P _ hPne
      rcases finpartition_fin_three_eq_indiscrete_or_card_lt_three P with rfl | hlt
      · exact absurd rfl hPne
      · obtain ⟨B₀, hB₀⟩ := finpartition_parts_nonempty_fin_three P
        have hB₀_lt : B₀.card < 3 := hlt B₀ hB₀
        have hzero :
            (@ite _ (B₀.card ∈ ({3} : Set ℕ) ∧ 0 < B₀.card)
              (Classical.propDecidable _) (1 : ℚ) 0) = 0 := by
          refine ite_eq_right fun h ↦ ?_
          simp only [Set.mem_singleton_iff] at h
          omega
        rw [one_mul]
        exact Finset.prod_eq_zero hB₀ hzero
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  have htrue_q : ((permsWithCycleLengthsIn {3} 3).card : ℚ) = 2 := by
    have h1 := congrArg (PowerSeries.coeff 3) (egf_card_permsWithCycleLengthsIn {3} (by simp))
    rw [PowerSeries.coeff_egf, Algebra.algebraMap_self, RingHom.id_apply] at h1
    have h2 : ((permsWithCycleLengthsIn {3} 3).card : ℚ) =
        (3 : ℕ).factorial *
          PowerSeries.coeff 3 ((PowerSeries.exp ℚ).subst (bonaCycleLengthEgf {3})) := by
      have h3f : ((3 : ℕ).factorial : ℚ) ≠ 0 := by norm_num
      rw [← h1]
      field_simp
    rw [h2, hexp, bonaCycleLengthEgf_def,
      PowerSeries.factorial_mul_coeff_egf_subst_egf (fun _ ↦ (1 : ℚ)) (by simp) 3]
    rw [Finset.sum_eq_single Ptop]
    · rw [htop_parts]
      simp
    · intro P _ hPne
      rcases finpartition_fin_three_eq_indiscrete_or_card_lt_three P with rfl | hlt
      · exact absurd rfl hPne
      · obtain ⟨B₀, hB₀⟩ := finpartition_parts_nonempty_fin_three P
        have hB₀_lt : B₀.card < 3 := hlt B₀ hB₀
        have hzero :
            (@ite _ (B₀.card ∈ ({3} : Set ℕ) ∧ 0 < B₀.card)
              (Classical.propDecidable _) (((B₀.card - 1).factorial : ℚ)) 0) = 0 := by
          refine ite_eq_right fun h ↦ ?_
          simp only [Set.mem_singleton_iff] at h
          omega
        rw [one_mul]
        exact Finset.prod_eq_zero hB₀ hzero
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  have htrue : (permsWithCycleLengthsIn {3} 3).card = 2 := by
    exact_mod_cast htrue_q
  have hne : ((permsWithCycleLengthsIn {3} 3).card : ℚ) ≠
      (3 : ℕ).factorial *
        PowerSeries.coeff 3 ((PowerSeries.exp ℚ).subst (paperBonaFactorialEgf {3})) := by
    rw [htrue_q, hpaper]
    norm_num
  exact ⟨htrue, hpaper, hne⟩

/-- Concrete counterexample at $x = 1/2$ to the paper's claim
$-\log(1 - x) = \sum_{k=1}^\infty x^k / k!$: the factorial series sums to $e^{1/2} - 1 < 0.65$,
whereas $-\log(1 - 1/2) = \log 2 > 0.693$. -/
theorem erratum_log_series_factorial_counterexample :
    (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) = Real.exp (1 / 2) - 1 ∧
      -Real.log (1 - 1 / 2) = Real.log 2 ∧
      Real.exp (1 / 2) - 1 < Real.log 2 ∧
      (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) ≠ -Real.log (1 - 1 / 2) := by
  have hexp_all :
      HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n / (n.factorial : ℝ)) (Real.exp (1 / 2)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (1 / 2 : ℝ)
  have hexp_shift :
      HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ))
        (Real.exp (1 / 2) - 1) := by
    rw [hasSum_nat_add_iff (f := fun n : ℕ ↦ (1 / 2 : ℝ) ^ n / (n.factorial : ℝ)) 1]
    simpa using hexp_all
  have htsum :
      (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) = Real.exp (1 / 2) - 1 :=
    hexp_shift.tsum_eq
  have hlog : -Real.log (1 - 1 / 2) = Real.log 2 := by
    have hhalf : (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ := by norm_num
    rw [hhalf, Real.log_inv, neg_neg]
  have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]
    norm_num
  have hexp_lt : Real.exp (1 / 2) < 1.65 := by
    have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hnonneg : 0 ≤ Real.exp (1 / 2) := Real.exp_nonneg _
    nlinarith
  have hlog_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlt : Real.exp (1 / 2) - 1 < Real.log 2 := by linarith
  exact ⟨htsum, hlog, hlt, by linarith⟩

end ErratumBonaAndLog

/-! ### Erratum 4: Exponent Placement in the Section IV MGF Upper Bound -/

section ErratumMgfExponent

/-- Exact value of the infinite series preceding the closed-form bound in Section IV:
$3 \sum_{k=0}^\infty \frac{e^{sk} \cdot e \cdot e^{1/2}}{2^k k!} =
3 \exp\bigl(\frac{1}{2} e^s + \frac{3}{2}\bigr)$ for every $s \in \mathbb{R}$. -/
theorem mgf_preceding_series_eq (s : ℝ) :
    (3 : ℝ) *
        (∑' k : ℕ,
          (Real.exp (s * (k : ℝ)) * Real.exp 1 * Real.exp (1 / 2)) /
            ((2 : ℝ) ^ k * (k.factorial : ℝ))) =
      3 * Real.exp (Real.exp s / 2 + 3 / 2) := by
  have hterm : ∀ k : ℕ,
      (Real.exp (s * (k : ℝ)) * Real.exp 1 * Real.exp (1 / 2)) /
          ((2 : ℝ) ^ k * (k.factorial : ℝ)) =
        Real.exp (3 / 2) * ((Real.exp s / 2) ^ k / (k.factorial : ℝ)) := by
    intro k
    have hexp_mul : Real.exp (s * (k : ℝ)) = (Real.exp s) ^ k := by
      rw [mul_comm, Real.exp_nat_mul]
    have hexp_const : Real.exp 1 * Real.exp (1 / 2) = Real.exp (3 / 2) := by
      rw [← Real.exp_add]
      norm_num
    rw [hexp_mul, mul_assoc, hexp_const, div_pow]
    ring
  simp_rw [hterm, tsum_mul_left]
  have hsum :
      (∑' k : ℕ, (Real.exp s / 2) ^ k / (k.factorial : ℝ)) = Real.exp (Real.exp s / 2) := by
    simpa only [← Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp (Real.exp s / 2)).tsum_eq
  rw [hsum]
  have hexp_add :
      Real.exp (3 / 2) * Real.exp (Real.exp s / 2) = Real.exp (Real.exp s / 2 + 3 / 2) := by
    rw [← Real.exp_add, add_comm]
  rw [hexp_add]

/-- Concrete counterexample at $s = 2$: the paper's printed bound
$3 \exp(e^{2/2} + 3/2) = 3 \exp(e + 3/2)$ is strictly smaller than the true value
$3 \exp(e^2 / 2 + 3/2)$ of its preceding sum, because $2 < e$ implies $e < e^2 / 2$. -/
theorem erratum_mgf_exponent_counterexample :
    3 * Real.exp (Real.exp (2 / 2 : ℝ) + 3 / 2) < 3 * Real.exp (Real.exp 2 / 2 + 3 / 2) ∧
      3 * Real.exp (Real.exp (2 / 2 : ℝ) + 3 / 2) ≠
        3 * Real.exp (Real.exp 2 / 2 + 3 / 2) := by
  have he2 : 2 < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have harg : Real.exp (2 / 2 : ℝ) + 3 / 2 < Real.exp 2 / 2 + 3 / 2 := by
    have hdiv : (2 / 2 : ℝ) = 1 := by norm_num
    rw [hdiv, hsq]
    nlinarith
  have hlt :
      3 * Real.exp (Real.exp (2 / 2 : ℝ) + 3 / 2) < 3 * Real.exp (Real.exp 2 / 2 + 3 / 2) :=
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr harg) (by norm_num)
  exact ⟨hlt, ne_of_lt hlt⟩

end ErratumMgfExponent

end Papers.arxiv_2003_06269
