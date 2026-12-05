module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Melvyn B. Nathanson, "Convergent series of integers with missing digits", arXiv:2010.06719v2,
https://arxiv.org/abs/2010.06719v2, DOI: https://doi.org/10.1007/s11139-021-00444-5. Original paper
copyright (c) 2020 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.ProductMeasure

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Lower-Tail Chernoff Inequality for Independent Bernoulli Sums

This module formalizes Chernoff's lower-tail inequality and its intermediate Appendix steps from
Melvyn B. Nathanson, *Convergent series of integers with missing digits* (`arXiv:2010.06719v2`),
reusing `PaperLib.Probability.Concentration.MultiplicativeChernoff` and
`TauCeti.Probability.Distributions.Bernoulli.Basic`.

## Main declarations

- **Appendix intermediate lemmas**:
  - `Papers.arxiv_2010_06719.markov_exp_neg_tail_le`: exponential Markov bound
    `P.real {ω | X ω ≤ a} ≤ Real.exp (s * a) * mgf X P (-s)` for `0 ≤ s`.
  - `Papers.arxiv_2010_06719.bernoulli_mgf_eq` and
    `Papers.arxiv_2010_06719.bernoulli_mgf_le_exp`: exact MGF `1 + (Real.exp (-s) - 1) * p` and
    Poissonian upper bound for `Ber((1 : ℝ), 0, ⟨p, hp⟩)`.
  - `Papers.arxiv_2010_06719.chernoff_appendix_log_ineq`: strict logarithmic inequality
    `-δ - (1 - δ) * Real.log (1 - δ) < -(δ ^ 2 / 2)` for `0 < δ < 1`.
- **Bernoulli-sum lower-tail Chernoff inequalities**:
  - `Papers.arxiv_2010_06719.chernoff_bernoulli_lower_le`: non-strict lower-tail Chernoff
    inequality for independent Bernoulli sums across all `δ ≥ 0` and all `∑ i, p i ≥ 0`.
  - `Papers.arxiv_2010_06719.chernoff_bernoulli_lower_lt_of_pos`: strict lower-tail Chernoff
    inequality when `0 < ∑ i, p i` and `0 < δ < 1`.
  - `Papers.arxiv_2010_06719.chernoff_bernoulli_lower_zero`: zero-hit lower-tail bound
    `P.real {ω | ∑ i, X i ω ≤ 0} ≤ Real.exp (-(∑ i, p i))`.
  - `Papers.arxiv_2010_06719.measureReal_eq_zero_of_mem_zero_one` and
    `Papers.arxiv_2010_06719.hasLaw_bernoulliMeasure_of_mem_zero_one`: helpers identifying
    `{0, 1}`-valued random variables with `Ber((1 : ℝ), 0, ⟨p, hp⟩)`.
- **Boundary counterexample and positive-mean witness**:
  - `Papers.arxiv_2010_06719.not_chernoff_bernoulli_lower_lt` and
    `Papers.arxiv_2010_06719.not_forall_chernoff_bernoulli_lower_lt`: explicit disproof of the
    unguarded strict inequality at `p _ = 0` on `Measure.pi fun _ : Fin 2 ↦ Ber((1 : ℝ), 0, 0)`.
  - `Papers.arxiv_2010_06719.exists_nontrivial_chernoff_bernoulli_witness`: concrete positive-mean
    witness on `Fin 2 → ℝ` with `p _ = 1 / 2` and `δ = 1 / 2` achieving tail probability `1 / 4`.

## Source correspondence

- `arXiv:2010.06719v2` (`main.tex`):
  - Section 2, Theorem 3 (Chernoff, lines 206–226):
    `Papers.arxiv_2010_06719.chernoff_bernoulli_lower_le`,
    `Papers.arxiv_2010_06719.chernoff_bernoulli_lower_lt_of_pos`,
    `Papers.arxiv_2010_06719.chernoff_bernoulli_lower_zero`,
    `Papers.arxiv_2010_06719.not_chernoff_bernoulli_lower_lt`,
    `Papers.arxiv_2010_06719.not_forall_chernoff_bernoulli_lower_lt`,
    `Papers.arxiv_2010_06719.exists_nontrivial_chernoff_bernoulli_witness`.
  - Appendix: Proof of Chernoff's inequality (lines 435–517):
    - Exponential Markov inequality (Equations (12)–(13), lines 437–456):
      `Papers.arxiv_2010_06719.markov_exp_neg_tail_le`.
    - Bernoulli MGF evaluation and bound (lines 458–465):
      `Papers.arxiv_2010_06719.bernoulli_mgf_eq`, `Papers.arxiv_2010_06719.bernoulli_mgf_le_exp`.
    - Logarithmic inequality (Equation (14), lines 488–499):
      `Papers.arxiv_2010_06719.chernoff_appendix_log_ineq`.
  - Section 2 indicator Bernoulli law bridge (lines 290–308):
    `Papers.arxiv_2010_06719.measureReal_eq_zero_of_mem_zero_one`,
    `Papers.arxiv_2010_06719.hasLaw_bernoulliMeasure_of_mem_zero_one`.

## Formalization Notes

- In `arXiv:2010.06719v2` (Section 2, Theorem 3, lines 206–224), the strict inequality
  `Pr(X ≤ (1 - δ) μ) < exp (-μ δ ^ 2 / 2)` is stated for all $p_0, \ldots, p_{m-1} \in [0, 1]$
  and $0 < \delta < 1$. When all $p_i = 0$ (so $\mu = 0$), both sides equal $1$ and the strict
  inequality fails (`Papers.arxiv_2010_06719.not_chernoff_bernoulli_lower_lt`,
  `Papers.arxiv_2010_06719.not_forall_chernoff_bernoulli_lower_lt`). The strict inequality holds
  whenever $\mu > 0$ (`Papers.arxiv_2010_06719.chernoff_bernoulli_lower_lt_of_pos`), and the
  non-strict inequality holds for all $\mu \ge 0$
  (`Papers.arxiv_2010_06719.chernoff_bernoulli_lower_le`). See `README.md`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ProbabilityTheory unitInterval

namespace Papers.arxiv_2010_06719

/-! ### Appendix intermediate lemmas -/

section AppendixLemmas

/-- **Exponential Markov lower-tail bound**: for any finite measure `P`, nonnegative tilt `0 ≤ s`,
and `X : Ω → ℝ` such that `ω ↦ exp (-s * X ω)` is `P`-integrable,
`P.real {ω | X ω ≤ a} ≤ exp (s * a) * mgf X P (-s)`. -/
theorem markov_exp_neg_tail_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} {a s : ℝ} (hs : 0 ≤ s)
    (h_int : Integrable (fun ω ↦ Real.exp (-s * X ω)) P) :
    P.real {ω | X ω ≤ a} ≤ Real.exp (s * a) * mgf X P (-s) := by
  have h := measure_le_le_exp_mul_mgf a (neg_nonpos.mpr hs) h_int
  rwa [neg_neg] at h

/-- **Bernoulli moment-generating function**: if `X` has law `Ber((1 : ℝ), 0, ⟨p, hp⟩)` under `P`,
then `mgf X P (-s) = 1 + (exp (-s) - 1) * p` for every `s : ℝ`. -/
theorem bernoulli_mgf_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℝ}
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hX : HasLaw X Ber((1 : ℝ), 0, ⟨p, hp⟩) P) (s : ℝ) :
    mgf X P (-s) = 1 + (Real.exp (-s) - 1) * p := by
  have hmap : mgf X P (-s) = mgf id Ber((1 : ℝ), 0, ⟨p, hp⟩) (-s) := by
    rw [← hX.map_eq]
    exact (congrFun (mgf_id_map hX.aemeasurable) (-s)).symm
  rw [hmap, TauCeti.Probability.mgf_id_bernoulliMeasure]
  change 1 - p + p * Real.exp (-s) = 1 + (Real.exp (-s) - 1) * p
  ring

/-- **Bernoulli exponential MGF bound**: if `X` has law `Ber((1 : ℝ), 0, ⟨p, hp⟩)` under `P`,
then `mgf X P (-s) ≤ exp ((exp (-s) - 1) * p)` for every `s : ℝ`. -/
theorem bernoulli_mgf_le_exp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℝ}
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hX : HasLaw X Ber((1 : ℝ), 0, ⟨p, hp⟩) P) (s : ℝ) :
    mgf X P (-s) ≤ Real.exp ((Real.exp (-s) - 1) * p) := by
  rw [bernoulli_mgf_eq hp hX s]
  linarith [Real.add_one_le_exp ((Real.exp (-s) - 1) * p)]

/-- **Appendix logarithmic rate inequality**: for all `0 < δ` and `δ < 1`,
`-δ - (1 - δ) * log (1 - δ) < -(δ ^ 2 / 2)`. -/
theorem chernoff_appendix_log_ineq {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    -δ - (1 - δ) * Real.log (1 - δ) < -(δ ^ 2 / 2) := by
  have h := sq_div_two_lt_bennettRate_neg hδ0 hδ1
  rw [bennettRate_def (-δ), ← sub_eq_add_neg] at h
  linarith

end AppendixLemmas

/-! ### Bernoulli-sum lower-tail Chernoff inequalities -/

section BernoulliLowerTail

private lemma ae_mem_Icc_of_hasLaw_bernoulli {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℝ} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hX : HasLaw X Ber((1 : ℝ), 0, ⟨p, hp⟩) P) :
    ∀ᵐ ω ∂P, X ω ∈ Set.Icc (0 : ℝ) 1 := by
  have hm : Measurable (fun x : ℝ ↦ x ∈ Set.Icc (0 : ℝ) 1) :=
    measurableSet_setOfPred.mp isClosed_Icc.measurableSet
  rw [hX.ae_iff hm, ae_iff]
  exact bernoulliMeasure_apply_of_notMem_of_notMem ⟨p, hp⟩
    isClosed_Icc.measurableSet.compl (by simp) (by simp)

private lemma sum_integral_eq_of_hasLaw_bernoulli {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → Ω → ℝ} {p : ι → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, ⟨p i, hp i⟩) P) :
    ∑ i : ι, P[X i] = ∑ i : ι, p i := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hX i)

/-- **Non-strict lower-tail Chernoff inequality for independent Bernoulli sums**: for mutually
independent Bernoulli variables `X i` with success probabilities `p i ∈ [0, 1]` and any `0 ≤ δ`,
`P.real {ω | ∑ i, X i ω ≤ (1 - δ) * ∑ i, p i} ≤ exp (-(∑ i, p i) * δ ^ 2 / 2)`. -/
theorem chernoff_bernoulli_lower_le {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ι → Ω → ℝ} {p : ι → ℝ} {δ : ℝ} (h_indep : iIndepFun X P)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, ⟨p i, hp i⟩) P) (hδ : 0 ≤ δ) :
    P.real {ω | ∑ i, X i ω ≤ (1 - δ) * ∑ i, p i} ≤
      Real.exp (-(∑ i, p i) * δ ^ 2 / 2) := by
  have hbound := h_indep.measureReal_sum_le_one_sub_mul_le_exp (s := Finset.univ)
    (fun i _ ↦ (hX i).aemeasurable)
    (fun i _ ↦ ae_mem_Icc_of_hasLaw_bernoulli (hp i) (hX i)) hδ
  rwa [sum_integral_eq_of_hasLaw_bernoulli hp hX] at hbound

/-- **Strict lower-tail Chernoff inequality for positive-mean independent Bernoulli sums**: for
mutually independent Bernoulli variables `X i` with `p i ∈ [0, 1]`, positive total expectation
`0 < ∑ i, p i`, and `0 < δ < 1`,
`P.real {ω | ∑ i, X i ω ≤ (1 - δ) * ∑ i, p i} < exp (-(∑ i, p i) * δ ^ 2 / 2)`. -/
theorem chernoff_bernoulli_lower_lt_of_pos {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ι → Ω → ℝ} {p : ι → ℝ} {δ : ℝ} (h_indep : iIndepFun X P)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, ⟨p i, hp i⟩) P) (hμ : 0 < ∑ i, p i)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    P.real {ω | ∑ i, X i ω ≤ (1 - δ) * ∑ i, p i} <
      Real.exp (-(∑ i, p i) * δ ^ 2 / 2) := by
  have hbound := h_indep.measureReal_sum_le_one_sub_mul_le_exp_bennettRate (s := Finset.univ)
    (fun i _ ↦ (hX i).aemeasurable)
    (fun i _ ↦ ae_mem_Icc_of_hasLaw_bernoulli (hp i) (hX i)) hδ0.le hδ1
  rw [sum_integral_eq_of_hasLaw_bernoulli hp hX] at hbound
  exact hbound.trans_lt (exp_neg_mul_bennettRate_neg_lt_exp_neg_mul_sq_div_two hμ hδ0 hδ1)

/-- **Zero-hit lower-tail Chernoff bound for independent Bernoulli sums**: for mutually independent
Bernoulli variables `X i` with `p i ∈ [0, 1]`,
`P.real {ω | ∑ i, X i ω ≤ 0} ≤ exp (-(∑ i, p i))`. -/
theorem chernoff_bernoulli_lower_zero {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ι → Ω → ℝ} {p : ι → ℝ} (h_indep : iIndepFun X P)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, ⟨p i, hp i⟩) P) :
    P.real {ω | ∑ i, X i ω ≤ 0} ≤ Real.exp (-(∑ i, p i)) := by
  have hbound := h_indep.measureReal_sum_le_zero_le_exp_neg (s := Finset.univ)
    (fun i _ ↦ (hX i).aemeasurable)
    (fun i _ ↦ ae_mem_Icc_of_hasLaw_bernoulli (hp i) (hX i))
  rwa [sum_integral_eq_of_hasLaw_bernoulli hp hX] at hbound

/-- For a `{0, 1}`-valued measurable random variable `X` on a probability space with
`P.real {ω | X ω = 1} = p`, the complementary event satisfies `P.real {ω | X ω = 0} = 1 - p`. -/
theorem measureReal_eq_zero_of_mem_zero_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {p : ℝ} (hXm : Measurable X)
    (h01 : ∀ ω, X ω = 0 ∨ X ω = 1) (hP1 : P.real {ω | X ω = 1} = p) :
    P.real {ω | X ω = 0} = 1 - p := by
  have hcompl : {ω | X ω = 0} = {ω | X ω = 1}ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
    rcases h01 ω with h | h <;> simp [h]
  have hs : MeasurableSet {ω | X ω = 1} := hXm (measurableSet_singleton 1)
  rw [hcompl, measureReal_compl hs, probReal_univ, hP1]

/-- Any `{0, 1}`-valued measurable random variable `X` on a probability space with
`P.real {ω | X ω = 1} = p` has law `Ber((1 : ℝ), 0, ⟨p, hp⟩)`. -/
theorem hasLaw_bernoulliMeasure_of_mem_zero_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {p : ℝ} (hXm : Measurable X)
    (h01 : ∀ ω, X ω = 0 ∨ X ω = 1) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hP1 : P.real {ω | X ω = 1} = p) :
    HasLaw X Ber((1 : ℝ), 0, ⟨p, hp⟩) P := by
  have hind : X = {ω | X ω = 1}.indicator (1 : Ω → ℝ) := by
    ext ω
    rcases h01 ω with h | h <;> simp [h]
  have hs : NullMeasurableSet {ω | X ω = 1} P :=
    (hXm (measurableSet_singleton 1)).nullMeasurableSet
  have hlaw := hasLaw_indicator_one_bernoulliMeasure (M := ℝ) hs
  have hp_eq : (⟨P.real {ω | X ω = 1}, by simp⟩ : unitInterval) = ⟨p, hp⟩ := Subtype.ext hP1
  rwa [← hind, hp_eq] at hlaw

end BernoulliLowerTail

/-! ### Boundary counterexample and positive-mean witness -/

section CounterexampleAndWitness

private lemma measureReal_eq_one_of_hasLaw_bernoulli_real {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℝ} {p : unitInterval} (hX : HasLaw X Ber((1 : ℝ), 0, p) P) :
    P.real {ω | X ω = 1} = (p : ℝ) := by
  rw [hX.measureReal_eq (p := fun x : ℝ ↦ x = 1) (measurableSet_singleton 1)]
  change Ber((1 : ℝ), 0, p).real ({1} : Set ℝ) = (p : ℝ)
  exact bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton 1) rfl (by simp)

private lemma measureReal_eq_zero_of_hasLaw_bernoulli_real {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℝ} {p : unitInterval} (hX : HasLaw X Ber((1 : ℝ), 0, p) P) :
    P.real {ω | X ω = 0} = 1 - (p : ℝ) := by
  rw [hX.measureReal_eq (p := fun x : ℝ ↦ x = 0) (measurableSet_singleton 0)]
  change Ber((1 : ℝ), 0, p).real ({0} : Set ℝ) = 1 - (p : ℝ)
  exact bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton 0) (by simp) rfl

/-- **Zero-mean counterexample to the unguarded strict lower-tail Chernoff inequality**: on
`Fin 2 → ℝ` equipped with `Measure.pi fun _ ↦ Ber((1 : ℝ), 0, 0)`, coordinate projections
`X i ω := ω i`, `p _ := 0`, and `δ := 1 / 2` satisfy every Bernoulli independence and parameter
hypothesis while `P.real {ω | ∑ i, X i ω ≤ (1 - δ) * ∑ i, p i} = 1` and
`exp (-(∑ i, p i) * δ ^ 2 / 2) = 1`, falsifying the strict `<` inequality. -/
theorem not_chernoff_bernoulli_lower_lt :
    let P : Measure (Fin 2 → ℝ) :=
      Measure.pi fun _ : Fin 2 ↦ Ber((1 : ℝ), 0, (0 : unitInterval))
    let X : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
    let p : Fin 2 → ℝ := fun _ ↦ 0
    let δ : ℝ := 1 / 2
    IsProbabilityMeasure P ∧
      iIndepFun X P ∧
      (∃ hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1,
        ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, ⟨p i, hp i⟩) P) ∧
      (∀ i, P.real {ω | X i ω = 1} = p i) ∧
      (∀ i, P.real {ω | X i ω = 0} = 1 - p i) ∧
      0 < δ ∧ δ < 1 ∧
      ¬ (P.real {ω | ∑ i, X i ω ≤ (1 - δ) * ∑ i, p i} <
        Real.exp (-(∑ i, p i) * δ ^ 2 / 2)) := by
  intro P X p δ
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have h_indep : iIndepFun X P := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hp : ∀ i : Fin 2, p i ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨le_rfl, zero_le_one⟩
  have hX : ∀ i : Fin 2, HasLaw (X i) Ber((1 : ℝ), 0, ⟨p i, hp i⟩) P := fun i ↦ by
    have h0 : (⟨p i, hp i⟩ : unitInterval) = 0 := Subtype.ext rfl
    rw [h0]
    exact (measurePreserving_eval (fun _ : Fin 2 ↦ Ber((1 : ℝ), 0, (0 : unitInterval))) i).hasLaw
  have hP1 : ∀ i : Fin 2, P.real {ω | X i ω = 1} = p i := fun i ↦ by
    simpa [p] using measureReal_eq_one_of_hasLaw_bernoulli_real (hX i)
  have hP0 : ∀ i : Fin 2, P.real {ω | X i ω = 0} = 1 - p i := fun i ↦ by
    simpa [p] using measureReal_eq_zero_of_hasLaw_bernoulli_real (hX i)
  have hp_sum : ∑ i : Fin 2, p i = 0 := by simp [p]
  have hae_zero : ∀ i : Fin 2, ∀ᵐ ω ∂P, X i ω = 0 := fun i ↦ by
    have hdirac : Ber((1 : ℝ), 0, ⟨p i, hp i⟩) = Measure.dirac (0 : ℝ) := by
      have h0 : (⟨p i, hp i⟩ : unitInterval) = 0 := Subtype.ext rfl
      rw [h0, bernoulliMeasure_zero]
    exact (hdirac ▸ hX i).ae_eq_of_dirac
  have hae_sum : ∀ᵐ ω ∂P, ∑ i : Fin 2, X i ω ≤ (1 - δ) * ∑ i : Fin 2, p i := by
    filter_upwards [ae_all_iff.mpr hae_zero] with ω hω
    simp [hp_sum, hω]
  have htail : P.real {ω | ∑ i : Fin 2, X i ω ≤ (1 - δ) * ∑ i : Fin 2, p i} = 1 := by
    have hcongr : {ω : Fin 2 → ℝ | ∑ i : Fin 2, X i ω ≤ (1 - δ) * ∑ i : Fin 2, p i} =ᵐ[P]
        (Set.univ : Set (Fin 2 → ℝ)) := by
      filter_upwards [hae_sum] with ω hω
      exact ⟨fun _ ↦ Set.mem_univ ω, fun _ ↦ hω⟩
    rw [measureReal_congr hcongr, probReal_univ]
  refine ⟨hP_prob, h_indep, ⟨hp, hX⟩, hP1, hP0, by norm_num [δ], by norm_num [δ], ?_⟩
  rw [htail, hp_sum]
  norm_num

/-- **Universal disproof of the unguarded strict lower-tail Chernoff inequality**: the strict bound
`P.real {ω | ∑ i, X i ω ≤ (1 - δ) * ∑ i, p i} < exp (-(∑ i, p i) * δ ^ 2 / 2)` cannot hold
without requiring `0 < ∑ i, p i`. -/
theorem not_forall_chernoff_bernoulli_lower_lt :
    ¬ (∀ {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] (P : Measure Ω)
        [IsProbabilityMeasure P] (X : ι → Ω → ℝ) (p : ι → ℝ)
        (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (δ : ℝ),
        iIndepFun X P →
        (∀ i, HasLaw (X i) Ber((1 : ℝ), 0, ⟨p i, hp i⟩) P) →
        (∀ i, P.real {ω | X i ω = 1} = p i) →
        (∀ i, P.real {ω | X i ω = 0} = 1 - p i) →
        0 < δ → δ < 1 →
        P.real {ω | ∑ i, X i ω ≤ (1 - δ) * ∑ i, p i} <
          Real.exp (-(∑ i, p i) * δ ^ 2 / 2)) := by
  intro h_all
  rcases not_chernoff_bernoulli_lower_lt with
    ⟨hP_prob, h_indep, ⟨hp, hX⟩, hP1, hP0, hδ0, hδ1, hnot⟩
  exact hnot (h_all _ _ _ hp _ h_indep hX hP1 hP0 hδ0 hδ1)

/-- **Positive-mean non-vacuity witness on `Fin 2 → ℝ`**: for two fair independent Bernoulli
coordinates (`p _ = 1 / 2`) on `Measure.pi` and `δ = 1 / 2`, the lower-tail event has strictly
positive probability `1 / 4` and satisfies the strict Chernoff bound
`1 / 4 < exp (-1 / 8)`. -/
theorem exists_nontrivial_chernoff_bernoulli_witness :
    ∃ (P : Measure (Fin 2 → ℝ)) (X : Fin 2 → (Fin 2 → ℝ) → ℝ)
      (p : Fin 2 → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (δ : ℝ),
      Nontrivial (Fin 2 → ℝ) ∧
      IsProbabilityMeasure P ∧
      iIndepFun X P ∧
      (∀ i, HasLaw (X i) Ber((1 : ℝ), 0, ⟨p i, hp i⟩) P) ∧
      (∀ i, P.real {ω | X i ω = 1} = p i) ∧
      (∀ i, P.real {ω | X i ω = 0} = 1 - p i) ∧
      (∀ i, p i = 1 / 2) ∧
      δ = 1 / 2 ∧
      0 < ∑ i, p i ∧
      0 < δ ∧ δ < 1 ∧
      P.real {ω | ∑ i, X i ω ≤ (1 - δ) * ∑ i, p i} = 1 / 4 ∧
      0 < P.real {ω | ∑ i, X i ω ≤ (1 - δ) * ∑ i, p i} ∧
      P.real {ω | ∑ i, X i ω ≤ (1 - δ) * ∑ i, p i} <
        Real.exp (-(∑ i, p i) * δ ^ 2 / 2) := by
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ Ber((1 : ℝ), 0, q)
  let X : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
  let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hp : ∀ i : Fin 2, p i ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
  let δ : ℝ := 1 / 2
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have h_indep : iIndepFun X P := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hX : ∀ i : Fin 2, HasLaw (X i) Ber((1 : ℝ), 0, ⟨p i, hp i⟩) P := fun i ↦ by
    have hq : (⟨p i, hp i⟩ : unitInterval) = q := Subtype.ext rfl
    rw [hq]
    exact (measurePreserving_eval (fun _ : Fin 2 ↦ Ber((1 : ℝ), 0, q)) i).hasLaw
  have hP1 : ∀ i : Fin 2, P.real {ω | X i ω = 1} = p i := fun i ↦ by
    simpa [p, q] using measureReal_eq_one_of_hasLaw_bernoulli_real (hX i)
  have hP0 : ∀ i : Fin 2, P.real {ω | X i ω = 0} = 1 - p i := fun i ↦ by
    simpa [p, q] using measureReal_eq_zero_of_hasLaw_bernoulli_real (hX i)
  have hp_sum : ∑ i : Fin 2, p i = 1 := by simp [p]
  have hμ : 0 < ∑ i : Fin 2, p i := by linarith
  have hδ0 : 0 < δ := by norm_num [δ]
  have hδ1 : δ < 1 := by norm_num [δ]
  have hae01 : ∀ i : Fin 2, ∀ᵐ ω ∂P, X i ω = 0 ∨ X i ω = 1 := fun i ↦ by
    have hm : Measurable (fun x : ℝ ↦ x = 0 ∨ x = 1) := by
      have hset : {x : ℝ | x = 0 ∨ x = 1} = ({0} : Set ℝ) ∪ ({1} : Set ℝ) := by
        ext x; simp [or_comm]
      exact measurableSet_setOfPred.mp <|
        hset ▸ (measurableSet_singleton 0).union (measurableSet_singleton 1)
    rw [(hX i).ae_iff hm, ae_iff]
    exact bernoulliMeasure_apply_of_notMem_of_notMem ⟨p i, hp i⟩
      (measurableSet_setOfPred.2 hm).compl (by simp) (by simp)
  have htail_eq : P.real {ω | ∑ i : Fin 2, X i ω ≤ (1 - δ) * ∑ i : Fin 2, p i} = 1 / 4 := by
    have hcongr : {ω : Fin 2 → ℝ | ∑ i : Fin 2, X i ω ≤ (1 - δ) * ∑ i : Fin 2, p i} =ᵐ[P]
        ({fun _ : Fin 2 ↦ (0 : ℝ)} : Set (Fin 2 → ℝ)) := by
      filter_upwards [ae_all_iff.mpr hae01] with ω hω
      simp only [Set.mem_singleton_iff, hp_sum, mul_one, Fin.sum_univ_two]
      constructor
      · intro hsum
        have h00 : ω 0 = 0 ∧ ω 1 = 0 := by
          rcases hω 0 with h0 | h0 <;> rcases hω 1 with h1 | h1
          · exact ⟨h0, h1⟩
          · exact absurd hsum (by simp only [X, δ, h0, h1]; norm_num)
          · exact absurd hsum (by simp only [X, δ, h0, h1]; norm_num)
          · exact absurd hsum (by simp only [X, δ, h0, h1]; norm_num)
        ext i
        fin_cases i
        · exact h00.1
        · exact h00.2
      · intro hzero
        subst hzero
        norm_num [X, δ]
    have hq0 : Ber((1 : ℝ), 0, q).real ({0} : Set ℝ) = 1 / 2 := by
      rw [bernoulliMeasure_real_apply_of_notMem_of_mem q (measurableSet_singleton 0) (by simp) rfl]
      norm_num [q]
    rw [measureReal_congr hcongr, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    simp_rw [← measureReal_def, hq0]
    norm_num
  have hlt := chernoff_bernoulli_lower_lt_of_pos h_indep hp hX hμ hδ0 hδ1
  refine ⟨P, X, p, hp, δ, inferInstance, hP_prob, h_indep, hX, hP1, hP0,
    fun _ ↦ rfl, rfl, hμ, hδ0, hδ1, htail_eq, ?_, hlt⟩
  rw [htail_eq]
  norm_num

end CounterexampleAndWitness

end Papers.arxiv_2010_06719
