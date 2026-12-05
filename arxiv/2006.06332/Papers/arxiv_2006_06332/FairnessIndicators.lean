module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borja Rodríguez-Gálvez, Ragnar Thobaben,
   Mikael Skoglund, "A Variational Approach to Privacy and Fairness", arXiv:2006.06332,
   https://arxiv.org/abs/2006.06332. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_06332.Formulations
public import PaperLib.InformationTheory.KullbackLeibler.VariationalBoundsExt
public import TauCeti.Probability.Process.EmpiricalMeasure
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInfo
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Group Fairness, Utility Indicators, and Equalized-Odds Variant

Formalizes Appendix F (`main.tex:710–795`, `arXiv:2006.06332`) of Rodríguez-Gálvez, Thobaben,
and Skoglund: empirical laws, Definitions 1–4, Remarks 3–5, and the equalized-odds optimization
variant.

## Main declarations
* `datasetLaw`, `dataX`, `dataS`, `dataT`, `stratumLawS`, `stratumLawST`: empirical/stratum laws.
* `classifierAccuracy`, `discriminationGap`, `errorGap`, `equalizedOddsGap`: indicators, bounds,
  accuracy parity, `Fin 2` trade-off witness, and `IndepFun`/`CondIndepFun` equivalences.
* `mutualInfoRV_eq_zero_iff_indepFun_symm`, `condMutualInfoRV_eq_zero_iff_condIndepFun_symm`,
  `mutualInfoRV_comp_classifier_le`, `condMutualInfoRV_comp_classifier_le`: Remark 3.
* `toReal_mutualInfoRV_eq_add_interactionInfoRV`, `interactionInfoRV_nonneg_iff_prod_le_add`,
  `exists_bool_channel_zero_dp_pos_eo`: Remarks 4–5 and XOR negative-interaction witness.
* `IsEOFeasible`, `IsEOMinimizer`, `eoLagrangian`, `eoChannelLagrangian`,
  `eoObjective_eq_cfbObjective_sub_interactionInfoRV`, `eoObjective_eq_sub_interactionInfoRV_sub`:
  equalized-odds optimization variant and links to CFB.

## Source correspondence (`main.tex`, `arXiv:2006.06332`, 2021-09-06 revision)
* Appendix F (L710–795): Notation (L715); Definitions 1–4 and Eq. (13) (L719–753);
  Remark 3 (L755–769); Remark 4 (L771–775); Remark 5 (L777–786); equalized-odds variant
  (L788–795).

## Formalization notes
* Remark 5 (`main.tex:784`) prints $0 \le I(S; Y; T)$ as $I(S; Y) + I(S; X) \ge I(S; (X, Y))$
  rather than $I(S; Y) + I(S; T) \ge I(S; (T, Y))$ (see `Papers.arxiv_2006_06332.Errata` and
  `README.md`, Formalization Note 2; sharp equivalence in
  `interactionInfoRV_nonneg_iff_prod_le_add`).
-/

public section
noncomputable section

open PaperLib.InformationTheory InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace Papers.arxiv_2006_06332

/-! ### Empirical distribution and stratum conditional measures -/

section EmpiricalDataset
variable {𝒳 ι : Type*}

/-- Input projection $X$ on `𝒳 × Bool × Bool`. -/
def dataX (q : 𝒳 × Bool × Bool) : 𝒳 := q.1
/-- Sensitive attribute projection $S$ (`false` = 0, `true` = 1) on `𝒳 × Bool × Bool`. -/
def dataS (q : 𝒳 × Bool × Bool) : Bool := q.2.1
/-- Target task projection $T$ (`false` = 0, `true` = 1) on `𝒳 × Bool × Bool`. -/
def dataT (q : 𝒳 × Bool × Bool) : Bool := q.2.2

@[simp] theorem dataX_apply (q : 𝒳 × Bool × Bool) : dataX q = q.1 := by rfl
@[simp] theorem dataS_apply (q : 𝒳 × Bool × Bool) : dataS q = q.2.1 := by rfl
@[simp] theorem dataT_apply (q : 𝒳 × Bool × Bool) : dataT q = q.2.2 := by rfl

section
variable [MeasurableSpace 𝒳]
/-- Measurability of `dataX`. -/
theorem measurable_dataX : Measurable (dataX : 𝒳 × Bool × Bool → 𝒳) := measurable_fst
/-- Measurability of `dataS`. -/
theorem measurable_dataS : Measurable (dataS : 𝒳 × Bool × Bool → Bool) := measurable_snd.fst
/-- Measurability of `dataT`. -/
theorem measurable_dataT : Measurable (dataT : 𝒳 × Bool × Bool → Bool) := measurable_snd.snd
end

section
variable [MeasurableSpace 𝒳] [Fintype ι] [Nonempty ι]

/-- Empirical distribution $\hat{P}$ on a finite nonempty dataset (`main.tex:715`). -/
def datasetLaw (D : ι → 𝒳 × Bool × Bool) : Measure (𝒳 × Bool × Bool) :=
  (TauCeti.Probability.empiricalMeasureOfFintype D : Measure (𝒳 × Bool × Bool))
/-- Definitional unfolding of `datasetLaw`. -/
theorem datasetLaw_def (D : ι → 𝒳 × Bool × Bool) : datasetLaw D =
    (TauCeti.Probability.empiricalMeasureOfFintype D : Measure (𝒳 × Bool × Bool)) := by rfl
scoped instance instIsProbabilityMeasureDatasetLaw (D : ι → 𝒳 × Bool × Bool) :
    IsProbabilityMeasure (datasetLaw D) := by rw [datasetLaw_def]; infer_instance

/-- Stratum conditional distribution $\hat{P}_{S=\sigma}$ (`main.tex:715`). -/
def stratumLawS (D : ι → 𝒳 × Bool × Bool) (σ : Bool) : Measure (𝒳 × Bool × Bool) :=
  (datasetLaw D)[| dataS ⁻¹' {σ}]
/-- Definitional unfolding of `stratumLawS`. -/
theorem stratumLawS_def (D : ι → 𝒳 × Bool × Bool) (σ : Bool) :
    stratumLawS D σ = (datasetLaw D)[| dataS ⁻¹' {σ}] := by rfl
/-- When $S = \sigma$ has positive mass, `stratumLawS D σ` is a probability measure. -/
theorem isProbabilityMeasure_stratumLawS (D : ι → 𝒳 × Bool × Bool) {σ : Bool}
    (hσ : 0 < datasetLaw D (dataS ⁻¹' {σ})) : IsProbabilityMeasure (stratumLawS D σ) := by
  rw [stratumLawS_def]; exact cond_isProbabilityMeasure hσ.ne'

/-- Joint stratum conditional distribution $\hat{P}_{(S=\sigma, T=\tau)}$ (`main.tex:715`). -/
def stratumLawST (D : ι → 𝒳 × Bool × Bool) (σ τ : Bool) : Measure (𝒳 × Bool × Bool) :=
  (datasetLaw D)[| {q | dataS q = σ ∧ dataT q = τ}]
/-- Definitional unfolding of `stratumLawST`. -/
theorem stratumLawST_def (D : ι → 𝒳 × Bool × Bool) (σ τ : Bool) :
    stratumLawST D σ τ = (datasetLaw D)[| {q | dataS q = σ ∧ dataT q = τ}] := by rfl
/-- When $(S, T) = (\sigma, \tau)$ has positive mass, `stratumLawST D σ τ` is a probability
measure. -/
theorem isProbabilityMeasure_stratumLawST (D : ι → 𝒳 × Bool × Bool) {σ τ : Bool}
    (hστ : 0 < datasetLaw D {q | dataS q = σ ∧ dataT q = τ}) :
    IsProbabilityMeasure (stratumLawST D σ τ) := by
  rw [stratumLawST_def]; exact cond_isProbabilityMeasure hστ.ne'

end
end EmpiricalDataset

/-! ### Group fairness and utility indicators (Definitions 1–4) -/

section Indicators

private lemma cond_ne_top {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (s t : Set Ω) :
    μ[t | s] ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one

private lemma cond_toReal_le_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (s t : Set Ω) :
    (μ[t | s]).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (prob_le_one : μ[t | s] ≤ 1))

private lemma abs_sub_le_one_of_unit {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : |a - b| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩

private lemma bool_set_cases (s : Set Bool) :
    s = ∅ ∨ s = {false} ∨ s = {true} ∨ s = Set.univ := by
  by_cases h0 : false ∈ s <;> by_cases h1 : true ∈ s
  · right; right; right; exact Set.eq_univ_iff_forall.mpr fun b ↦ by cases b <;> simp [h0, h1]
  · right; left; ext b; cases b <;> simp [h0, h1]
  · right; right; left; ext b; cases b <;> simp [h0, h1]
  · left; ext b; cases b <;> simp [h0, h1]

private lemma measurableSet_stratumS {𝒳 : Type*} [MeasurableSpace 𝒳] (σ : Bool) :
    MeasurableSet (dataS ⁻¹' {σ} : Set (𝒳 × Bool × Bool)) :=
  measurable_dataS (measurableSet_singleton σ)

private lemma measurableSet_stratumST {𝒳 : Type*} [MeasurableSpace 𝒳] (σ τ : Bool) :
    MeasurableSet ({q : 𝒳 × Bool × Bool | dataS q = σ ∧ dataT q = τ}) :=
  (measurable_dataS (measurableSet_singleton σ)).inter
    (measurable_dataT (measurableSet_singleton τ))

private lemma measureReal_split_bool {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (A : Set Ω) {f : Ω → Bool} (hf : Measurable f) (hA : MeasurableSet A) :
    P.real A = P.real {q | f q = false ∧ q ∈ A} + P.real {q | f q = true ∧ q ∈ A} := by
  have hdisj : Disjoint {q | f q = false ∧ q ∈ A} {q | f q = true ∧ q ∈ A} := by
    rw [Set.disjoint_left]; intro q h0 h1; simp_all
  have hunion : {q | f q = false ∧ q ∈ A} ∪ {q | f q = true ∧ q ∈ A} = A := by
    ext q; cases hq : f q <;> simp [hq]
  conv_lhs => rw [← hunion]
  exact measureReal_union hdisj ((hf (measurableSet_singleton true)).inter hA)
    (measure_ne_top P _) (measure_ne_top P _)

variable {𝒳 ι : Type*} [MeasurableSpace 𝒳] [Fintype ι] [Nonempty ι]

/-- **Definition 1** (`main.tex:719-724`): $\mathrm{Accuracy}(w, D) = \hat{P}(w(X) = T)$. -/
def classifierAccuracy (w : 𝒳 → Bool) (D : ι → 𝒳 × Bool × Bool) : ℝ :=
  (datasetLaw D).real {q | w (dataX q) = dataT q}
/-- Definitional unfolding of `classifierAccuracy`. -/
theorem classifierAccuracy_def (w : 𝒳 → Bool) (D : ι → 𝒳 × Bool × Bool) :
    classifierAccuracy w D = (datasetLaw D).real {q | w (dataX q) = dataT q} := by rfl
/-- Classifier accuracy is nonnegative. -/
theorem classifierAccuracy_nonneg (w : 𝒳 → Bool) (D : ι → 𝒳 × Bool × Bool) :
    0 ≤ classifierAccuracy w D := ENNReal.toReal_nonneg
/-- Classifier accuracy is at most `1`. -/
theorem classifierAccuracy_le_one (w : 𝒳 → Bool) (D : ι → 𝒳 × Bool × Bool) :
    classifierAccuracy w D ≤ 1 := by
  rw [classifierAccuracy_def, Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (prob_le_one :
    datasetLaw D {q | w (dataX q) = dataT q} ≤ 1))

/-- Exact finite-cardinality formula for classifier accuracy. -/
theorem classifierAccuracy_eq_card {w : 𝒳 → Bool} (hw : Measurable w)
    (D : ι → 𝒳 × Bool × Bool) :
    classifierAccuracy w D = (Fintype.card ι : ℝ)⁻¹ *
      ((Finset.univ.filter fun i ↦ w (D i).1 = (D i).2.2).card : ℝ) := by
  classical
  let s : Set (𝒳 × Bool × Bool) := {q | w (dataX q) = dataT q}
  have hs : MeasurableSet s := ((hw.comp measurable_dataX).prodMk measurable_dataT)
    (MeasurableSet.of_discrete (s := {p : Bool × Bool | p.1 = p.2}))
  rw [classifierAccuracy_def, Measure.real, datasetLaw_def,
    TauCeti.Probability.empiricalMeasureOfFintype_apply hs, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_sum (fun i _ ↦ by
      by_cases hi : D i ∈ s <;> simp [hi]), Finset.card_filter, Nat.cast_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : w (D i).1 = (D i).2.2 <;> simp [s, hi]

/-- A measurable classifier attains accuracy `1` iff it is correct on every sample in $D$. -/
theorem classifierAccuracy_eq_one_iff {w : 𝒳 → Bool} (hw : Measurable w)
    (D : ι → 𝒳 × Bool × Bool) : classifierAccuracy w D = 1 ↔ ∀ i, w (D i).1 = (D i).2.2 := by
  classical
  rw [classifierAccuracy_eq_card hw D]
  have hne : (Fintype.card ι : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  let f := Finset.univ.filter fun i ↦ w (D i).1 = (D i).2.2
  change (Fintype.card ι : ℝ)⁻¹ * (f.card : ℝ) = 1 ↔ ∀ i, w (D i).1 = (D i).2.2
  have hcard : f.card = Fintype.card ι ↔ f = Finset.univ :=
    ⟨fun h ↦ Finset.eq_univ_of_card f (by simpa using h), fun h ↦ by simp [h]⟩
  rw [inv_mul_eq_one₀ hne, Nat.cast_inj, eq_comm, hcard, Finset.eq_univ_iff_forall]; simp [f]

/-- **Definition 2** (`main.tex:728-734`): discrimination (demographic parity) gap
$|\hat{P}_{S=0}(w(X) = 1) - \hat{P}_{S=1}(w(X) = 1)|$. -/
def discriminationGap (w : 𝒳 → Bool) (D : ι → 𝒳 × Bool × Bool) : ℝ :=
  |((datasetLaw D)[{q | w (dataX q) = true} | dataS ⁻¹' {false}]).toReal -
    ((datasetLaw D)[{q | w (dataX q) = true} | dataS ⁻¹' {true}]).toReal|
/-- Definitional unfolding of `discriminationGap`. -/
theorem discriminationGap_def (w : 𝒳 → Bool) (D : ι → 𝒳 × Bool × Bool) :
    discriminationGap w D =
      |((datasetLaw D)[{q | w (dataX q) = true} | dataS ⁻¹' {false}]).toReal -
        ((datasetLaw D)[{q | w (dataX q) = true} | dataS ⁻¹' {true}]).toReal| := by rfl
/-- Discrimination gap is nonnegative. -/
theorem discriminationGap_nonneg (w : 𝒳 → Bool) (D : ι → 𝒳 × Bool × Bool) :
    0 ≤ discriminationGap w D := abs_nonneg _
/-- Discrimination gap is at most `1`. -/
theorem discriminationGap_le_one (w : 𝒳 → Bool) (D : ι → 𝒳 × Bool × Bool) :
    discriminationGap w D ≤ 1 := by
  rw [discriminationGap_def]
  exact abs_sub_le_one_of_unit ENNReal.toReal_nonneg (cond_toReal_le_one _ _ _)
    ENNReal.toReal_nonneg (cond_toReal_le_one _ _ _)
/-- Zero discrimination gap iff conditional positive rates for $S = 0$ and $S = 1$ agree. -/
theorem discriminationGap_eq_zero_iff (w : 𝒳 → Bool) (D : ι → 𝒳 × Bool × Bool) :
    discriminationGap w D = 0 ↔
      (datasetLaw D)[{q | w (dataX q) = true} | dataS ⁻¹' {false}] =
        (datasetLaw D)[{q | w (dataX q) = true} | dataS ⁻¹' {true}] := by
  rw [discriminationGap_def, abs_eq_zero, sub_eq_zero]
  exact ENNReal.toReal_eq_toReal_iff' (cond_ne_top _ _ _) (cond_ne_top _ _ _)

/-- **Demographic parity equivalence** (`main.tex:726`): when both sensitive strata have positive
mass, $\mathrm{Discrimination}(w, D) = 0 \iff w(X) \perp_{\hat{P}} S$. -/
theorem discriminationGap_eq_zero_iff_indepFun {w : 𝒳 → Bool} (hw : Measurable w)
    (D : ι → 𝒳 × Bool × Bool) (hS : ∀ σ : Bool, 0 < datasetLaw D (dataS ⁻¹' {σ})) :
    discriminationGap w D = 0 ↔ (fun q ↦ w (dataX q)) ⟂ᵢ[datasetLaw D] dataS := by
  let P := datasetLaw D; let W : 𝒳 × Bool × Bool → Bool := fun q ↦ w (dataX q)
  let E : Set (𝒳 × Bool × Bool) := {q | W q = true}
  have hA₀ := measurableSet_stratumS (𝒳 := 𝒳) false
  have hE : MeasurableSet E := (hw.comp measurable_dataX) (measurableSet_singleton true)
  have hcompl : (dataS ⁻¹' {true} : Set (𝒳 × Bool × Bool)) = (dataS ⁻¹' {false})ᶜ := by
    ext q; cases dataS q <;> simp
  rw [discriminationGap_eq_zero_iff]
  change P[E | dataS ⁻¹' {false}] = P[E | dataS ⁻¹' {true}] ↔ W ⟂ᵢ[P] dataS
  constructor
  · intro heq
    have hlaw : P[E | dataS ⁻¹' {false}] * P (dataS ⁻¹' {false}) +
        P[E | dataS ⁻¹' {true}] * P (dataS ⁻¹' {true}) = P E := by
      rw [hcompl]; exact cond_add_cond_compl_eq hA₀ P
    have hsum : P (dataS ⁻¹' {false}) + P (dataS ⁻¹' {true}) = 1 := by
      rw [hcompl, measure_add_measure_compl hA₀, measure_univ]
    rw [← heq, ← mul_add, hsum, mul_one] at hlaw
    have h_true : ∀ σ : Bool, P (E ∩ dataS ⁻¹' {σ}) = P E * P (dataS ⁻¹' {σ}) := fun σ ↦ by
      rw [Set.inter_comm, ← cond_mul_eq_inter (measurableSet_stratumS σ) E P]
      cases σ <;> [rw [hlaw]; rw [← heq, hlaw]]
    have h_false : ∀ σ : Bool, P (Eᶜ ∩ dataS ⁻¹' {σ}) = P Eᶜ * P (dataS ⁻¹' {σ}) := fun σ ↦ by
      have hsplit : P (Eᶜ ∩ dataS ⁻¹' {σ}) + P (E ∩ dataS ⁻¹' {σ}) = P (dataS ⁻¹' {σ}) := by
        rw [add_comm, Set.inter_comm E _, Set.inter_comm Eᶜ _]
        exact measure_inter_add_sdiff (dataS ⁻¹' {σ}) hE
      have hprod : P Eᶜ * P (dataS ⁻¹' {σ}) + P E * P (dataS ⁻¹' {σ}) = P (dataS ⁻¹' {σ}) := by
        rw [← add_mul, add_comm (P Eᶜ), measure_add_measure_compl hE, measure_univ, one_mul]
      rw [← hprod, h_true σ] at hsplit
      exact (ENNReal.add_left_inj (ENNReal.mul_ne_top (measure_ne_top P _)
        (measure_ne_top P _))).mp hsplit
    rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t _ _
    have hW_false : W ⁻¹' {false} = Eᶜ := by ext q; cases hq : W q <;> simp [E, hq]
    rcases bool_set_cases s with rfl | rfl | rfl | rfl <;>
      rcases bool_set_cases t with rfl | rfl | rfl | rfl <;>
      (try simp only [Set.preimage_empty, Set.empty_inter, Set.inter_empty, measure_empty,
        zero_mul, mul_zero, Set.preimage_univ, Set.inter_univ, Set.univ_inter, measure_univ,
        mul_one, one_mul])
    · rw [hW_false]; exact h_false false
    · rw [hW_false]; exact h_false true
    · exact h_true false
    · exact h_true true
  · intro hind
    have hcond : ∀ σ : Bool, P[E | dataS ⁻¹' {σ}] = P E := fun σ ↦ by
      have hmul : P (dataS ⁻¹' {σ} ∩ E) = P E * P (dataS ⁻¹' {σ}) := by
        rw [Set.inter_comm]; exact hind.measure_inter_preimage_eq_mul {true} {σ}
          (measurableSet_singleton true) (measurableSet_singleton σ)
      rw [cond_apply (measurableSet_stratumS σ), hmul, mul_comm (P E), ← mul_assoc,
        ENNReal.inv_mul_cancel (hS σ).ne' (measure_ne_top P _), one_mul]
    exact (hcond false).trans (hcond true).symm

/-- **Definition 3** (`main.tex:736-742`): error gap
$|\hat{P}_{S=0}(w(X) \ne T) - \hat{P}_{S=1}(w(X) \ne T)|$. -/
def errorGap (w : 𝒳 → Bool) (D : ι → 𝒳 × Bool × Bool) : ℝ :=
  |((datasetLaw D)[{q | w (dataX q) ≠ dataT q} | dataS ⁻¹' {false}]).toReal -
    ((datasetLaw D)[{q | w (dataX q) ≠ dataT q} | dataS ⁻¹' {true}]).toReal|
/-- Definitional unfolding of `errorGap`. -/
theorem errorGap_def (w : 𝒳 → Bool) (D : ι → 𝒳 × Bool × Bool) :
    errorGap w D =
      |((datasetLaw D)[{q | w (dataX q) ≠ dataT q} | dataS ⁻¹' {false}]).toReal -
        ((datasetLaw D)[{q | w (dataX q) ≠ dataT q} | dataS ⁻¹' {true}]).toReal| := by rfl
/-- Error gap is nonnegative. -/
theorem errorGap_nonneg (w : 𝒳 → Bool) (D : ι → 𝒳 × Bool × Bool) : 0 ≤ errorGap w D :=
  abs_nonneg _
/-- Error gap is at most `1`. -/
theorem errorGap_le_one (w : 𝒳 → Bool) (D : ι → 𝒳 × Bool × Bool) : errorGap w D ≤ 1 := by
  rw [errorGap_def]
  exact abs_sub_le_one_of_unit ENNReal.toReal_nonneg (cond_toReal_le_one _ _ _)
    ENNReal.toReal_nonneg (cond_toReal_le_one _ _ _)

/-- A measurable classifier making zero errors on $D$ has zero error gap. -/
theorem errorGap_eq_zero_of_forall_eq {w : 𝒳 → Bool} (hw : Measurable w)
    (D : ι → 𝒳 × Bool × Bool) (h : ∀ i, w (D i).1 = (D i).2.2) : errorGap w D = 0 := by
  let errSet : Set (𝒳 × Bool × Bool) := {q | w (dataX q) ≠ dataT q}
  have herr : MeasurableSet errSet := (((hw.comp measurable_dataX).prodMk measurable_dataT)
    (MeasurableSet.of_discrete (s := {p : Bool × Bool | p.1 = p.2}))).compl
  have hzero : datasetLaw D errSet = 0 := by
    rw [datasetLaw_def, TauCeti.Probability.empiricalMeasureOfFintype_apply herr,
      Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (by simp [errSet, h i]) _, mul_zero]
  have hcond : ∀ σ : Bool, (datasetLaw D)[errSet | dataS ⁻¹' {σ}] = 0 := fun σ ↦ by
    rw [cond_apply (measurableSet_stratumS σ), measure_mono_null Set.inter_subset_right hzero,
      mul_zero]
  rw [errorGap_def]; change |((datasetLaw D)[errSet | dataS ⁻¹' {false}]).toReal -
      ((datasetLaw D)[errSet | dataS ⁻¹' {true}]).toReal| = 0
  rw [hcond false, hcond true, ENNReal.toReal_zero, sub_self, abs_zero]

/-- **Perfect classifier accuracy parity** (`main.tex:726`): $\mathrm{Accuracy}(w, D) = 1 \implies
\mathrm{Error\ gap}(w, D) = 0$. -/
theorem errorGap_eq_zero_of_classifierAccuracy_eq_one {w : 𝒳 → Bool} (hw : Measurable w)
    (D : ι → 𝒳 × Bool × Bool) (hacc : classifierAccuracy w D = 1) : errorGap w D = 0 :=
  errorGap_eq_zero_of_forall_eq hw D ((classifierAccuracy_eq_one_iff hw D).mp hacc)

/-- **Demographic parity vs. utility trade-off witness** (`main.tex:726`): on $D = ((0, 0, 0),
(1, 1, 1))$ with both sensitive strata non-empty, $w = \mathrm{id}$ attains
$\mathrm{Accuracy} = 1$ and $\mathrm{Error\ gap} = 0$, yet $\mathrm{Discrimination} = 1 > 0$. -/
theorem exists_perfect_classifier_positive_discriminationGap :
    ∃ (D : Fin 2 → Bool × Bool × Bool) (w : Bool → Bool),
      Measurable w ∧ (∀ σ : Bool, 0 < datasetLaw D (dataS ⁻¹' {σ})) ∧
      classifierAccuracy w D = 1 ∧ errorGap w D = 0 ∧
      discriminationGap w D = 1 ∧ 0 < discriminationGap w D := by
  classical
  let D : Fin 2 → Bool × Bool × Bool :=
    fun i ↦ if i = 0 then (false, false, false) else (true, true, true)
  let w : Bool → Bool := id
  have hw : Measurable w := measurable_id
  have hperfect : ∀ i, w (D i).1 = (D i).2.2 := fun i ↦ by fin_cases i <;> rfl
  have hP_eval : ∀ s : Set (Bool × Bool × Bool), MeasurableSet s →
      datasetLaw D s = (2 : ℝ≥0∞)⁻¹ *
        ((if (false, false, false) ∈ s then (1 : ℝ≥0∞) else 0) +
          (if (true, true, true) ∈ s then (1 : ℝ≥0∞) else 0)) := fun s hs ↦ by
    rw [datasetLaw_def, TauCeti.Probability.empiricalMeasureOfFintype_apply hs,
      Fintype.card_fin, Fin.sum_univ_two]
    simp only [D, Fin.isValue, ↓reduceIte, Fin.reduceEq, Set.indicator_apply, Pi.one_apply,
      Nat.cast_ofNat]
  have hS_pos : ∀ σ : Bool, 0 < datasetLaw D (dataS ⁻¹' {σ}) := fun σ ↦ by
    rw [hP_eval _ (measurableSet_stratumS σ)]
    cases σ <;> norm_num
  have hE : MeasurableSet {q : Bool × Bool × Bool | w (dataX q) = true} :=
    (hw.comp measurable_dataX) (measurableSet_singleton true)
  have hcond0 : (datasetLaw D)[{q | w (dataX q) = true} | dataS ⁻¹' {false}] = 0 := by
    rw [cond_apply (measurableSet_stratumS false),
      hP_eval _ ((measurableSet_stratumS false).inter hE)]; norm_num [w]
  have hcond1 : (datasetLaw D)[{q | w (dataX q) = true} | dataS ⁻¹' {true}] = 1 := by
    rw [cond_apply (measurableSet_stratumS true), hP_eval _ (measurableSet_stratumS true),
      hP_eval _ ((measurableSet_stratumS true).inter hE)]
    norm_num [w]; exact ENNReal.mul_inv_cancel (by simp) (by simp)
  have hdisc : discriminationGap w D = 1 := by
    rw [discriminationGap_def, hcond0, hcond1, ENNReal.toReal_zero, ENNReal.toReal_one,
      zero_sub, abs_neg, abs_one]
  exact ⟨D, w, hw, hS_pos, (classifierAccuracy_eq_one_iff hw D).mpr hperfect,
    errorGap_eq_zero_of_forall_eq hw D hperfect, hdisc, by linarith⟩

/-- **Definition 4** (`main.tex:746-753`): equalized odds gap
$\max_{\tau \in \{0, 1\}} |\hat{P}_{(S=0, T=\tau)}(w(X) = 1) -
\hat{P}_{(S=1, T=\tau)}(w(X) = 1)|$. -/
def equalizedOddsGap (w : 𝒳 → Bool) (D : ι → 𝒳 × Bool × Bool) : ℝ := max
  |((datasetLaw D)[{q | w (dataX q) = true} | {q | dataS q = false ∧ dataT q = false}]).toReal -
    ((datasetLaw D)[{q | w (dataX q) = true} | {q | dataS q = true ∧ dataT q = false}]).toReal|
  |((datasetLaw D)[{q | w (dataX q) = true} | {q | dataS q = false ∧ dataT q = true}]).toReal -
    ((datasetLaw D)[{q | w (dataX q) = true} | {q | dataS q = true ∧ dataT q = true}]).toReal|
/-- Definitional unfolding of `equalizedOddsGap`. -/
theorem equalizedOddsGap_def (w : 𝒳 → Bool) (D : ι → 𝒳 × Bool × Bool) : equalizedOddsGap w D = max
    |((datasetLaw D)[{q | w (dataX q) = true} | {q | dataS q = false ∧ dataT q = false}]).toReal -
      ((datasetLaw D)[{q | w (dataX q) = true} | {q | dataS q = true ∧ dataT q = false}]).toReal|
    |((datasetLaw D)[{q | w (dataX q) = true} | {q | dataS q = false ∧ dataT q = true}]).toReal -
      ((datasetLaw D)[{q | w (dataX q) = true} |
        {q | dataS q = true ∧ dataT q = true}]).toReal| := by rfl
/-- Equalized odds gap is nonnegative. -/
theorem equalizedOddsGap_nonneg (w : 𝒳 → Bool) (D : ι → 𝒳 × Bool × Bool) :
    0 ≤ equalizedOddsGap w D := le_max_of_le_left (abs_nonneg _)
/-- Equalized odds gap is at most `1`. -/
theorem equalizedOddsGap_le_one (w : 𝒳 → Bool) (D : ι → 𝒳 × Bool × Bool) :
    equalizedOddsGap w D ≤ 1 := by
  rw [equalizedOddsGap_def]
  exact max_le (abs_sub_le_one_of_unit ENNReal.toReal_nonneg (cond_toReal_le_one _ _ _)
    ENNReal.toReal_nonneg (cond_toReal_le_one _ _ _)) (abs_sub_le_one_of_unit ENNReal.toReal_nonneg
      (cond_toReal_le_one _ _ _) ENNReal.toReal_nonneg (cond_toReal_le_one _ _ _))

/-- Zero equalized odds gap iff for both $\tau$, stratum positive rates agree. -/
theorem equalizedOddsGap_eq_zero_iff (w : 𝒳 → Bool) (D : ι → 𝒳 × Bool × Bool) :
    equalizedOddsGap w D = 0 ↔ ∀ τ : Bool,
      (datasetLaw D)[{q | w (dataX q) = true} | {q | dataS q = false ∧ dataT q = τ}] =
        (datasetLaw D)[{q | w (dataX q) = true} | {q | dataS q = true ∧ dataT q = τ}] := by
  rw [equalizedOddsGap_def]
  have hmax : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (max a b = 0 ↔ a = 0 ∧ b = 0) := fun a b ha hb ↦
    ⟨fun h ↦ ⟨le_antisymm ((le_max_left a b).trans_eq h) ha,
      le_antisymm ((le_max_right a b).trans_eq h) hb⟩, fun ⟨ha0, hb0⟩ ↦ by simp [ha0, hb0]⟩
  rw [hmax _ _ (abs_nonneg _) (abs_nonneg _), abs_eq_zero, abs_eq_zero, sub_eq_zero, sub_eq_zero,
    ENNReal.toReal_eq_toReal_iff' (cond_ne_top _ _ _) (cond_ne_top _ _ _),
    ENNReal.toReal_eq_toReal_iff' (cond_ne_top _ _ _) (cond_ne_top _ _ _), Bool.forall_bool]

private lemma condIndep_bool_singleton_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {W S T : Ω → Bool}
    (hW : Measurable W) (hS : Measurable S) (hT : Measurable T)
    (hT_pos : ∀ τ : Bool, 0 < P.map T {τ}) (τ b σ : Bool) :
    (P.map fun q ↦ (T q, W q, S q)) {(τ, b, σ)} =
      ((Kernel.id ×ₖ (condDistrib W T P ×ₖ condDistrib S T P)) ∘ₘ P.map T) {(τ, b, σ)} ↔
    P.real {q | W q = b ∧ S q = σ ∧ T q = τ} * P.real (T ⁻¹' {τ}) =
      P.real {q | T q = τ ∧ W q = b} * P.real {q | T q = τ ∧ S q = σ} := by
  let K := Kernel.id ×ₖ (condDistrib W T P ×ₖ condDistrib S T P)
  have hT_ne0 : P (T ⁻¹' {τ}) ≠ 0 := by
    simpa [Measure.map_apply hT (measurableSet_singleton τ)] using (hT_pos τ).ne'
  have hT_top : P (T ⁻¹' {τ}) ≠ ∞ := measure_ne_top P _
  have hK : ∀ τ' : Bool, K τ' {(τ, b, σ)} = ({τ} : Set Bool).indicator
      (fun _ ↦ condDistrib W T P τ {b} * condDistrib S T P τ {σ}) τ' := fun τ' ↦ by
    rw [show ({(τ, b, σ)} : Set (Bool × Bool × Bool)) = {τ} ×ˢ ({b} ×ˢ {σ}) from by
      ext ⟨x, y, z⟩; simp, Kernel.prod_apply_prod, Kernel.prod_apply_prod, Kernel.id_apply,
      Measure.dirac_apply' _ (measurableSet_singleton τ)]
    by_cases hτ : τ' = τ
    · subst hτ; simp
    · simp [hτ]
  have hrhs : (K ∘ₘ P.map T) {(τ, b, σ)} = (P (T ⁻¹' {τ}))⁻¹ *
      (P {q | T q = τ ∧ W q = b} * P {q | T q = τ ∧ S q = σ}) := by
    rw [Measure.bind_apply (measurableSet_singleton (τ, b, σ)) K.aemeasurable]; simp_rw [hK]
    rw [lintegral_indicator (measurableSet_singleton τ), lintegral_singleton,
      Measure.map_apply hT (measurableSet_singleton τ),
      condDistrib_apply_of_ne_zero hT hW τ (hT_pos τ).ne' {b},
      condDistrib_apply_of_ne_zero hT hS τ (hT_pos τ).ne' {σ},
      Measure.map_apply hT (measurableSet_singleton τ), Measure.map_apply (hT.prodMk hW)
        ((measurableSet_singleton τ).prod (measurableSet_singleton b)), Measure.map_apply
        (hT.prodMk hS) ((measurableSet_singleton τ).prod (measurableSet_singleton σ)),
      show (fun q ↦ (T q, W q)) ⁻¹' ({τ} ×ˢ {b}) = {q | T q = τ ∧ W q = b} from by ext q; simp,
      show (fun q ↦ (T q, S q)) ⁻¹' ({τ} ×ˢ {σ}) = {q | T q = τ ∧ S q = σ} from by ext q; simp,
      show ∀ u v c : ℝ≥0∞, (c⁻¹ * u) * (c⁻¹ * v) * c = (c⁻¹ * c) * (c⁻¹ * (u * v)) from fun _ _ _ ↦
        by ring, ENNReal.inv_mul_cancel hT_ne0 hT_top, one_mul]
  rw [hrhs, Measure.map_apply (hT.prodMk (hW.prodMk hS)) (measurableSet_singleton (τ, b, σ)),
    show (fun q ↦ (T q, W q, S q)) ⁻¹' {(τ, b, σ)} = {q | W q = b ∧ S q = σ ∧ T q = τ} from by
      ext q; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, Prod.mk.injEq]
      tauto,
    show P {q | W q = b ∧ S q = σ ∧ T q = τ} = (P (T ⁻¹' {τ}))⁻¹ *
        (P {q | T q = τ ∧ W q = b} * P {q | T q = τ ∧ S q = σ}) ↔
      P {q | W q = b ∧ S q = σ ∧ T q = τ} * P (T ⁻¹' {τ}) =
        P {q | T q = τ ∧ W q = b} * P {q | T q = τ ∧ S q = σ} from
      ⟨fun h ↦ by rw [h, mul_comm _ (P (T ⁻¹' {τ})), ← mul_assoc,
          ENNReal.mul_inv_cancel hT_ne0 hT_top, one_mul],
        fun h ↦ by rw [← h, mul_left_comm, ENNReal.inv_mul_cancel hT_ne0 hT_top, mul_one]⟩,
    ← ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (measure_ne_top P _) (measure_ne_top P _))
      (ENNReal.mul_ne_top (measure_ne_top P _) (measure_ne_top P _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul]; rfl

/-- **Equalized odds equivalence** (`main.tex:744`): on a standard Borel input space with all
four joint strata positive, $\mathrm{Equalized\ odds\ gap}(w, D) = 0 \iff
w(X) \perp_{\hat{P}} S \mid T$. -/
theorem equalizedOddsGap_eq_zero_iff_condIndepFun [StandardBorelSpace 𝒳]
    {w : 𝒳 → Bool} (hw : Measurable w) (D : ι → 𝒳 × Bool × Bool)
    (hST : ∀ σ τ : Bool, 0 < datasetLaw D {q | dataS q = σ ∧ dataT q = τ}) :
    equalizedOddsGap w D = 0 ↔
      (fun q ↦ w (dataX q)) ⟂ᵢ[dataT, measurable_dataT; datasetLaw D] dataS := by
  let P := datasetLaw D; let W : 𝒳 × Bool × Bool → Bool := fun q ↦ w (dataX q)
  have hW : Measurable W := hw.comp measurable_dataX
  have hS : Measurable (dataS : 𝒳 × Bool × Bool → Bool) := measurable_dataS
  have hT : Measurable (dataT : 𝒳 × Bool × Bool → Bool) := measurable_dataT
  rw [condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib hW hS hT,
    Measure.ext_iff_singleton]
  have hT_pos : ∀ τ : Bool, 0 < P.map dataT {τ} := fun τ ↦ by
    rw [Measure.map_apply hT (measurableSet_singleton τ)]
    exact lt_of_lt_of_le (hST false τ) (measure_mono fun q hq ↦ hq.2)
  have hsingle := fun τ b σ ↦ condIndep_bool_singleton_iff hW hS hT hT_pos τ b σ
  let a : Bool → Bool → ℝ := fun σ τ ↦ P.real {q | dataS q = σ ∧ dataT q = τ}
  let x : Bool → Bool → Bool → ℝ := fun b σ τ ↦ P.real {q | W q = b ∧ dataS q = σ ∧ dataT q = τ}
  have ha_pos : ∀ σ τ, 0 < a σ τ := fun σ τ ↦ ENNReal.toReal_pos (hST σ τ).ne' (measure_ne_top P _)
  have hT_split : ∀ τ, P.real (dataT ⁻¹' {τ}) = a false τ + a true τ := fun τ ↦
    measureReal_split_bool P (dataT ⁻¹' {τ}) hS (hT (measurableSet_singleton τ))
  have hW_split : ∀ b τ, P.real {q | dataT q = τ ∧ W q = b} = x b false τ + x b true τ :=
    fun b τ ↦ by
    rw [measureReal_split_bool P {q | dataT q = τ ∧ W q = b} hS
      ((hT (measurableSet_singleton τ)).inter (hW (measurableSet_singleton b)))]
    congr 1 <;> [congr 1; congr 1] <;> ext q <;> simp only [Set.mem_ofPred_eq] <;> tauto
  have hS_eq : ∀ σ τ, P.real {q | dataT q = τ ∧ dataS q = σ} = a σ τ := fun σ τ ↦ by
    congr 1; ext q; simp [Set.mem_ofPred_eq, and_comm]
  have hW_sum : ∀ σ τ, x false σ τ + x true σ τ = a σ τ := fun σ τ ↦ by
    dsimp only [a, x]
    rw [measureReal_split_bool P {q | dataS q = σ ∧ dataT q = τ} hW (measurableSet_stratumST σ τ)]
    rfl
  have hgap : ∀ σ τ, (P[{q | W q = true} | {q | dataS q = σ ∧ dataT q = τ}]).toReal =
      x true σ τ / a σ τ := fun σ τ ↦ by
    rw [cond_apply (measurableSet_stratumST σ τ), ENNReal.toReal_mul, ENNReal.toReal_inv,
      div_eq_inv_mul, show {q | dataS q = σ ∧ dataT q = τ} ∩ {q | W q = true} =
        {q | W q = true ∧ dataS q = σ ∧ dataT q = τ} from by
          ext q; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto]; rfl
  rw [equalizedOddsGap_eq_zero_iff, show
      (∀ τ : Bool, P[{q | W q = true} | {q | dataS q = false ∧ dataT q = τ}] =
        P[{q | W q = true} | {q | dataS q = true ∧ dataT q = τ}]) ↔
      ∀ τ : Bool, x true false τ * a true τ = x true true τ * a false τ from forall_congr' fun τ ↦
        by rw [← ENNReal.toReal_eq_toReal_iff' (cond_ne_top _ _ _) (cond_ne_top _ _ _),
          hgap false τ, hgap true τ, div_eq_div_iff (ha_pos false τ).ne' (ha_pos true τ).ne']]
  constructor
  · intro h ⟨τ, b, σ⟩
    rw [hsingle τ b σ, hT_split τ, hW_split b τ, hS_eq σ τ]
    change x b σ τ * (a false τ + a true τ) = (x b false τ + x b true τ) * a σ τ
    have hτ := h τ
    have hf0 : x false false τ = a false τ - x true false τ := by linarith [hW_sum false τ]
    have hf1 : x false true τ = a true τ - x true true τ := by linarith [hW_sum true τ]
    cases b <;> cases σ <;> [rw [hf0, hf1]; rw [hf0, hf1]; skip; skip] <;> ring_nf <;> linarith [hτ]
  · intro h τ
    have h0 := (hsingle τ true false).mp (h (τ, true, false))
    rw [hT_split τ, hW_split true τ, hS_eq false τ] at h0
    change x true false τ * (a false τ + a true τ) =
      (x true false τ + x true true τ) * a false τ at h0
    linarith

end Indicators

/-! ### Remark 3: Fair representations and information-theoretic data processing -/

section Remark3
variable {𝒮 𝒯 𝒳 𝒴 Ω : Type*} [MeasurableSpace 𝒮] [MeasurableSpace 𝒯] [MeasurableSpace 𝒳]
  [MeasurableSpace 𝒴] [MeasurableSpace Ω]

/-- **Remark 3(1) equivalence** (`main.tex:760-762`): $I_P(S; Y) = 0 \iff Y \perp_P S$. -/
theorem mutualInfoRV_eq_zero_iff_indepFun_symm {S : Ω → 𝒮} {Y : Ω → 𝒴} {P : Measure Ω}
    [IsProbabilityMeasure P] (hS : AEMeasurable S P) (hY : AEMeasurable Y P) :
    mutualInfoRV S Y P = 0 ↔ Y ⟂ᵢ[P] S := by
  rw [mutualInfoRV_eq_zero_iff_indepFun hS hY]; exact ⟨IndepFun.symm, IndepFun.symm⟩

/-- **Remark 3(1) post-processing** (`main.tex:760-762`): $Y \perp_P S \implies
w_{\mathrm{dec}}(Y) \perp_P S$. -/
theorem indepFun_comp_classifier {S : Ω → 𝒮} {Y : Ω → 𝒴} {P : Measure Ω} {wDec : 𝒴 → 𝒯}
    (hwDec : Measurable wDec) (hind : Y ⟂ᵢ[P] S) : (wDec ∘ Y) ⟂ᵢ[P] S :=
  hind.comp hwDec measurable_id

/-- **Remark 3(1) full chain** (`main.tex:760-762`): $I_P(S; w_{\mathrm{enc}}(X)) = 0 \implies
w(X) \perp_P S$. -/
theorem indepFun_classifier_of_mutualInfoRV_eq_zero {S : Ω → 𝒮} {X : Ω → 𝒳} {P : Measure Ω}
    [IsProbabilityMeasure P] (hS : AEMeasurable S P) (hX : AEMeasurable X P)
    {wEnc : 𝒳 → 𝒴} {wDec : 𝒴 → 𝒯} (hwEnc : Measurable wEnc) (hwDec : Measurable wDec)
    (h0 : mutualInfoRV S (wEnc ∘ X) P = 0) : ((wDec ∘ wEnc) ∘ X) ⟂ᵢ[P] S :=
  ((mutualInfoRV_eq_zero_iff_indepFun_symm hS (hwEnc.comp_aemeasurable hX)).mp h0).comp
    hwDec measurable_id

/-- **Remark 3(1) data processing**: $I_P(S; w_{\mathrm{dec}}(Y)) \le I_P(S; Y)$. -/
theorem mutualInfoRV_comp_classifier_le {S : Ω → 𝒮} {Y : Ω → 𝒴} {P : Measure Ω}
    [IsProbabilityMeasure P] (hS : AEMeasurable S P) (hY : AEMeasurable Y P) {wDec : 𝒴 → 𝒯}
    (hwDec : Measurable wDec) : mutualInfoRV S (wDec ∘ Y) P ≤ mutualInfoRV S Y P :=
  mutualInfoRV_comp_le hS hY measurable_id hwDec

/-- **Remark 3(1) dataset corollary**: $I_{\hat{P}}(S; w_{\mathrm{enc}}(X)) = 0 \implies
\mathrm{Discrimination}(w, D) = 0$. -/
theorem discriminationGap_eq_zero_of_mutualInfoRV_eq_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    (D : ι → 𝒳 × Bool × Bool) (hS : ∀ σ : Bool, 0 < datasetLaw D (dataS ⁻¹' {σ}))
    {wEnc : 𝒳 → 𝒴} {wDec : 𝒴 → Bool} (hwEnc : Measurable wEnc) (hwDec : Measurable wDec)
    (h0 : mutualInfoRV dataS (wEnc ∘ dataX) (datasetLaw D) = 0) :
    discriminationGap (wDec ∘ wEnc) D = 0 :=
  (discriminationGap_eq_zero_iff_indepFun (hwDec.comp hwEnc) D hS).mpr
    (indepFun_classifier_of_mutualInfoRV_eq_zero measurable_dataS.aemeasurable
      measurable_dataX.aemeasurable hwEnc hwDec h0)

/-- **Remark 3(2) post-processing** (`main.tex:763-766`): $Y \perp_P S \mid T \implies
w_{\mathrm{dec}}(Y) \perp_P S \mid T$. -/
theorem condIndepFun_comp_classifier [StandardBorelSpace Ω] {S : Ω → 𝒮} {Y : Ω → 𝒴} {T : Ω → 𝒯}
    {P : Measure Ω} [IsFiniteMeasure P] (hT : Measurable T) {wDec : 𝒴 → 𝒯}
    (hwDec : Measurable wDec) (hcind : Y ⟂ᵢ[T, hT; P] S) : (wDec ∘ Y) ⟂ᵢ[T, hT; P] S :=
  hcind.comp hwDec measurable_id

section
variable [StandardBorelSpace 𝒮] [Nonempty 𝒮] [StandardBorelSpace 𝒴] [Nonempty 𝒴]

/-- **Remark 3(2) equivalence** (`main.tex:763-766`):
$I_P(S; Y \mid T) = 0 \iff Y \perp_P S \mid T$. -/
theorem condMutualInfoRV_eq_zero_iff_condIndepFun_symm [StandardBorelSpace Ω]
    {S : Ω → 𝒮} {Y : Ω → 𝒴} {T : Ω → 𝒯} {P : Measure Ω} [IsFiniteMeasure P]
    (hS : Measurable S) (hY : Measurable Y) (hT : Measurable T) :
    condMutualInfoRV S Y T P = 0 ↔ Y ⟂ᵢ[T, hT; P] S := by
  rw [condMutualInfoRV_eq_zero_iff_condIndepFun hS hY hT]
  exact ⟨CondIndepFun.symm, CondIndepFun.symm⟩

/-- **Remark 3(2) full chain** (`main.tex:763-766`): $I_P(S; w_{\mathrm{enc}}(X) \mid T) = 0
\implies w(X) \perp_P S \mid T$. -/
theorem condIndepFun_classifier_of_condMutualInfoRV_eq_zero [StandardBorelSpace Ω]
    {S : Ω → 𝒮} {X : Ω → 𝒳} {T : Ω → 𝒯} {P : Measure Ω} [IsFiniteMeasure P]
    (hS : Measurable S) (hX : Measurable X) (hT : Measurable T) {wEnc : 𝒳 → 𝒴} {wDec : 𝒴 → 𝒯}
    (hwEnc : Measurable wEnc) (hwDec : Measurable wDec)
    (h0 : condMutualInfoRV S (wEnc ∘ X) T P = 0) : ((wDec ∘ wEnc) ∘ X) ⟂ᵢ[T, hT; P] S :=
  ((condMutualInfoRV_eq_zero_iff_condIndepFun_symm hS (hwEnc.comp hX) hT).mp h0).comp
    hwDec measurable_id

/-- **Remark 3(2) conditional data processing**:
$I_P(S; w_{\mathrm{dec}}(Y) \mid T) \le I_P(S; Y \mid T)$. -/
theorem condMutualInfoRV_comp_classifier_le [StandardBorelSpace 𝒯] [Nonempty 𝒯]
    {S : Ω → 𝒮} {Y : Ω → 𝒴} {T : Ω → 𝒯} {P : Measure Ω} [IsFiniteMeasure P]
    (hS : AEMeasurable S P) (hY : AEMeasurable Y P) (hT : AEMeasurable T P) {wDec : 𝒴 → 𝒯}
    (hwDec : Measurable wDec) : condMutualInfoRV S (wDec ∘ Y) T P ≤ condMutualInfoRV S Y T P :=
  condMutualInfoRV_comp_right_le hS hY hT (hwDec.comp measurable_fst)

end

/-- **Remark 3(2) dataset corollary**: $I_{\hat{P}}(S; w_{\mathrm{enc}}(X) \mid T) = 0 \implies
\mathrm{Equalized\ odds\ gap}(w, D) = 0$. -/
theorem equalizedOddsGap_eq_zero_of_condMutualInfoRV_eq_zero [StandardBorelSpace 𝒳]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴] {ι : Type*} [Fintype ι] [Nonempty ι]
    (D : ι → 𝒳 × Bool × Bool)
    (hST : ∀ σ τ : Bool, 0 < datasetLaw D {q | dataS q = σ ∧ dataT q = τ})
    {wEnc : 𝒳 → 𝒴} {wDec : 𝒴 → Bool} (hwEnc : Measurable wEnc) (hwDec : Measurable wDec)
    (h0 : condMutualInfoRV dataS (wEnc ∘ dataX) dataT (datasetLaw D) = 0) :
    equalizedOddsGap (wDec ∘ wEnc) D = 0 :=
  (equalizedOddsGap_eq_zero_iff_condIndepFun (hwDec.comp hwEnc) D hST).mpr
    (condIndepFun_classifier_of_condMutualInfoRV_eq_zero measurable_dataS measurable_dataX
      measurable_dataT hwEnc hwDec h0)

end Remark3

/-! ### Remarks 4 and 5: Demographic parity vs. equalized odds and interaction information -/

section Remarks4And5

private lemma uniformBoolProd_map_equiv (e : Bool × Bool ≃ Bool × Bool) :
    (uniformBoolMeasure.prod uniformBoolMeasure).map e =
      uniformBoolMeasure.prod uniformBoolMeasure := by
  refine Measure.ext_iff_singleton.mpr fun p ↦ ?_
  have hm : ∀ q : Bool × Bool, (uniformBoolMeasure.prod uniformBoolMeasure) {q} = 4⁻¹ :=
    fun ⟨a, b⟩ ↦ by rw [← Set.singleton_prod_singleton, Measure.prod_prod,
      uniformBoolMeasure_singleton, uniformBoolMeasure_singleton,
      ← ENNReal.mul_inv (by simp) (by simp)]; norm_num
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton p),
    show (e : Bool × Bool → Bool × Bool) ⁻¹' {p} = {e.symm p} from by
      ext q; simp [Equiv.eq_symm_apply], hm (e.symm p), hm p]

section
variable {𝒮 𝒯 𝒳 𝒴 Ω : Type*} [MeasurableSpace 𝒮] [MeasurableSpace 𝒯] [MeasurableSpace 𝒳]
  [StandardBorelSpace 𝒳] [Nonempty 𝒳] [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
  [MeasurableSpace Ω]

/-- **Remark 4 (CPF monotonicity in leakage)**: at fixed $I(X; Y \mid S)$, smaller CPF
Lagrangian means smaller $I(S; Y)$. -/
theorem cpfLagrangian_le_iff_mutualInfoRV_le_of_eq {S : Ω → 𝒮} {X : Ω → 𝒳} {Y₁ Y₂ : Ω → 𝒴}
    {P : Measure Ω} [IsFiniteMeasure P] (lam : ℝ)
    (heq : (condMutualInfoRV X Y₁ S P).toReal = (condMutualInfoRV X Y₂ S P).toReal) :
    cpfLagrangian S X Y₁ P lam ≤ cpfLagrangian S X Y₂ P lam ↔
      (mutualInfoRV S Y₁ P).toReal ≤ (mutualInfoRV S Y₂ P).toReal := by
  rw [cpfLagrangian_def, cpfLagrangian_def, heq, sub_le_sub_iff_right]

/-- **Remark 4 (CFB monotonicity in leakage)**: at fixed $I(T; Y \mid S)$ and
$I(X; Y \mid S, T)$, smaller CFB Lagrangian means smaller $I(S; Y)$. -/
theorem cfbLagrangian_le_iff_of_eq [StandardBorelSpace 𝒯] [Nonempty 𝒯]
    {S : Ω → 𝒮} {T : Ω → 𝒯} {X : Ω → 𝒳} {Y₁ Y₂ : Ω → 𝒴} {P : Measure Ω} [IsFiniteMeasure P]
    (lam : ℝ) (hT : (condMutualInfoRV T Y₁ S P).toReal = (condMutualInfoRV T Y₂ S P).toReal)
    (hX : (condMutualInfoRV X Y₁ (fun ω ↦ (S ω, T ω)) P).toReal =
      (condMutualInfoRV X Y₂ (fun ω ↦ (S ω, T ω)) P).toReal) :
    cfbLagrangian S T X Y₁ P lam ≤ cfbLagrangian S T X Y₂ P lam ↔
      (mutualInfoRV S Y₁ P).toReal ≤ (mutualInfoRV S Y₂ P).toReal := by
  rw [cfbLagrangian_def, cfbLagrangian_def, hT, hX, sub_le_sub_iff_right, add_le_add_iff_right]

end

section InteractionRemarks
variable {𝒮 𝒯 𝒳 𝒴 Ω : Type*}
  [MeasurableSpace 𝒮] [StandardBorelSpace 𝒮] [Nonempty 𝒮] [MeasurableSpace 𝒯] [MeasurableSpace 𝒳]
  [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴] [MeasurableSpace Ω]

/-- **Remark 5 interaction-information identity** (`main.tex:782`):
$I_P(S; Y) = I_P(S; Y \mid T) + I_P(S; Y; T)$. -/
theorem toReal_mutualInfoRV_eq_add_interactionInfoRV (S : Ω → 𝒮) (Y : Ω → 𝒴) (T : Ω → 𝒯)
    (P : Measure Ω) [IsFiniteMeasure P] : (mutualInfoRV S Y P).toReal =
      (condMutualInfoRV S Y T P).toReal + interactionInfoRV S Y T P :=
  toReal_mutualInfoRV_eq_toReal_condMutualInfoRV_add_interactionInfoRV S Y T P

/-- **Remark 5 equalized-odds upper bound** (`main.tex:784`): when $I_P(S; Y; T) \ge 0$ under
finiteness, $I_P(S; Y \mid T) \le I_P(S; Y)$. -/
theorem condMutualInfoRV_le_mutualInfoRV_of_interactionInfoRV_nonneg
    (S : Ω → 𝒮) (Y : Ω → 𝒴) (T : Ω → 𝒯) (P : Measure Ω) [IsFiniteMeasure P]
    (hSY : mutualInfoRV S Y P ≠ ∞) (hSYT : condMutualInfoRV S Y T P ≠ ∞)
    (hnonneg : 0 ≤ interactionInfoRV S Y T P) : condMutualInfoRV S Y T P ≤ mutualInfoRV S Y P :=
  (interactionInfoRV_nonneg_iff S Y T P hSY hSYT).mp hnonneg

/-- **Remark 5 vanishing implication**: under $0 \le I_P(S; Y; T)$ and $I_P(S; Y \mid T) < \infty$,
$I_P(S; Y) = 0 \implies I_P(S; Y \mid T) = 0$. -/
theorem condMutualInfoRV_eq_zero_of_mutualInfoRV_eq_zero_of_interactionInfoRV_nonneg
    (S : Ω → 𝒮) (Y : Ω → 𝒴) (T : Ω → 𝒯) (P : Measure Ω) [IsFiniteMeasure P]
    (hSYT : condMutualInfoRV S Y T P ≠ ∞) (hnonneg : 0 ≤ interactionInfoRV S Y T P)
    (h0 : mutualInfoRV S Y P = 0) : condMutualInfoRV S Y T P = 0 := by
  have hle := condMutualInfoRV_le_mutualInfoRV_of_interactionInfoRV_nonneg S Y T P
    (by simp [h0]) hSYT hnonneg
  rw [h0] at hle; exact le_antisymm hle bot_le

/-- **Remark 5 dataset corollary**: on a non-degenerate dataset with $0 \le I_{\hat{P}}(S; Y; T)$,
$I_{\hat{P}}(S; w_{\mathrm{enc}}(X)) = 0 \implies \mathrm{Equalized\ odds\ gap}(w, D) = 0$. -/
theorem equalizedOddsGap_eq_zero_of_mutualInfoRV_eq_zero_of_interactionInfoRV_nonneg
    [StandardBorelSpace 𝒳] {ι : Type*} [Fintype ι] [Nonempty ι] (D : ι → 𝒳 × Bool × Bool)
    (hST : ∀ σ τ : Bool, 0 < datasetLaw D {q | dataS q = σ ∧ dataT q = τ})
    {wEnc : 𝒳 → 𝒴} {wDec : 𝒴 → Bool} (hwEnc : Measurable wEnc) (hwDec : Measurable wDec)
    (hSYT : condMutualInfoRV dataS (wEnc ∘ dataX) dataT (datasetLaw D) ≠ ∞)
    (hnonneg : 0 ≤ interactionInfoRV dataS (wEnc ∘ dataX) dataT (datasetLaw D))
    (h0 : mutualInfoRV dataS (wEnc ∘ dataX) (datasetLaw D) = 0) :
    equalizedOddsGap (wDec ∘ wEnc) D = 0 :=
  equalizedOddsGap_eq_zero_of_condMutualInfoRV_eq_zero D hST hwEnc hwDec
    (condMutualInfoRV_eq_zero_of_mutualInfoRV_eq_zero_of_interactionInfoRV_nonneg dataS
      (wEnc ∘ dataX) dataT (datasetLaw D) hSYT hnonneg h0)

/-- **Remark 5 corrected redundancy equivalence** (`main.tex:784` corrected): under finite
$I_P(S; (T, Y))$, $0 \le I_P(S; Y; T) \iff I_P(S; (T, Y)) \le I_P(S; Y) + I_P(S; T)$. -/
theorem interactionInfoRV_nonneg_iff_prod_le_add {S : Ω → 𝒮} {Y : Ω → 𝒴} {T : Ω → 𝒯}
    {P : Measure Ω} [IsProbabilityMeasure P] (hS : AEMeasurable S P) (hY : AEMeasurable Y P)
    (hT : AEMeasurable T P) (hfin : mutualInfoRV S (fun ω ↦ (T ω, Y ω)) P ≠ ∞) :
    0 ≤ interactionInfoRV S Y T P ↔
      (mutualInfoRV S (fun ω ↦ (T ω, Y ω)) P).toReal ≤
        (mutualInfoRV S Y P).toReal + (mutualInfoRV S T P).toReal := by
  have hswap : mutualInfoRV S (fun ω ↦ (Y ω, T ω)) P =
      mutualInfoRV S (fun ω ↦ (T ω, Y ω)) P := le_antisymm
    (mutualInfoRV_comp_le hS (hT.prodMk hY) measurable_id measurable_swap)
    (mutualInfoRV_comp_le hS (hY.prodMk hT) measurable_id measurable_swap)
  rw [interactionInfoRV_eq_add_sub_prod hS hY hT (hswap ▸ hfin), hswap, sub_nonneg]

end InteractionRemarks

/-- **Remark 5 negative interaction witness** (`main.tex:782`): for $S, T \sim
\mathrm{Unif}(\mathrm{Bool})$ independent, $X = (S, T)$, and $Y = S \oplus T$, the Markov
channel attains $I(S; Y) = 0$ and $\mathcal{L}_{\mathrm{CFB}}(\kappa, 0) = 0$, yet
$I(S; Y \mid T) = \log 2 > 0$ and $I(S; Y; T) = -\log 2 < 0$. -/
theorem exists_bool_channel_zero_dp_pos_eo :
    ∃ (μ : Measure ((Bool × Bool) × (Bool × Bool))) (_ : IsProbabilityMeasure μ)
      (κ : Kernel (Bool × Bool) Bool) (_ : IsMarkovKernel κ),
      let P := sourceChannelLaw μ κ
      condMutualInfoRV (fun q ↦ (cfbS q, cfbT q)) cfbY cfbX P = 0 ∧
      mutualInfoRV cfbS cfbY P = 0 ∧
      condMutualInfoRV cfbS cfbY cfbT P = ENNReal.ofReal (Real.log 2) ∧
      0 < condMutualInfoRV cfbS cfbY cfbT P ∧
      interactionInfoRV cfbS cfbY cfbT P = -Real.log 2 ∧
      interactionInfoRV cfbS cfbY cfbT P < 0 ∧ cfbChannelLagrangian μ κ 0 = 0 := by
  let μ₀ := uniformBoolMeasure.prod uniformBoolMeasure
  let μ := μ₀.map fun p : Bool × Bool ↦ (p, p)
  have hμ_prob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  let f : Bool × Bool → Bool := fun x ↦ xor x.1 x.2
  let κ : Kernel (Bool × Bool) Bool := Kernel.deterministic f Measurable.of_discrete
  let P := sourceChannelLaw μ κ
  have hP_eq : P = μ₀.map fun p ↦ ((p, p), f p) := by
    change μ ⊗ₘ (κ.comap Prod.snd measurable_snd) = _
    have hc : κ.comap (Prod.snd : (Bool × Bool) × (Bool × Bool) → Bool × Bool) measurable_snd =
        Kernel.deterministic (f ∘ Prod.snd) Measurable.of_discrete := by ext x s _; rfl
    rw [hc, Measure.compProd_deterministic]; dsimp only [μ]
    rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]; rfl
  let eL : Bool × Bool ≃ Bool × Bool := ⟨fun p ↦ (p.1, xor p.1 p.2),
    fun p ↦ (p.1, xor p.1 p.2), fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> rfl,
    fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> rfl⟩
  let eR : Bool × Bool ≃ Bool × Bool := ⟨fun p ↦ (xor p.1 p.2, p.2),
    fun p ↦ (xor p.1 p.2, p.2), fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> rfl,
    fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> rfl⟩
  have hSY : mutualInfoRV cfbS cfbY P = 0 := by
    rw [mutualInfoRV_def, show P.map (fun q ↦ (cfbS q, cfbY q)) = μ₀ from by
      rw [hP_eq, Measure.map_map (measurable_cfbS.prodMk measurable_cfbY) Measurable.of_discrete]
      exact uniformBoolProd_map_equiv eL, mutualInfo_prod]
  have hST : mutualInfoRV cfbS cfbT P = 0 := by
    rw [mutualInfoRV_def, show P.map (fun q ↦ (cfbS q, cfbT q)) = μ₀ from by
      rw [hP_eq, Measure.map_map (measurable_cfbS.prodMk measurable_cfbT) Measurable.of_discrete]
      exact Measure.map_id, mutualInfo_prod]
  have hSYT_sing : ∀ q : Bool × (Bool × Bool),
      (P.map fun ω ↦ (cfbS ω, (cfbY ω, cfbT ω))) {q} =
        if q.2.1 = xor q.1 q.2.2 then (4 : ℝ≥0∞)⁻¹ else 0 := fun ⟨s, y, t⟩ ↦ by
    have hpre : ((fun ω ↦ (cfbS ω, (cfbY ω, cfbT ω))) ∘ fun p : Bool × Bool ↦ ((p, p), f p)) ⁻¹'
        {(s, (y, t))} = if y = xor s t then {(s, t)} else ∅ := by
      ext ⟨a, b⟩; cases a <;> cases b <;> cases s <;> cases y <;> cases t <;> simp [f]
    rw [hP_eq, Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton (s, (y, t))), hpre]
    split_ifs with h
    · rw [← Set.singleton_prod_singleton, Measure.prod_prod, uniformBoolMeasure_singleton,
        uniformBoolMeasure_singleton, ← ENNReal.mul_inv (by simp) (by simp)]; norm_num
    · rw [measure_empty]
  have hfst : (P.map fun ω ↦ (cfbS ω, (cfbY ω, cfbT ω))).fst = uniformBoolMeasure := by
    rw [Measure.fst_map_prodMk measurable_cfbS (measurable_cfbY.prodMk measurable_cfbT), hP_eq,
      Measure.map_map measurable_cfbS Measurable.of_discrete]
    change μ₀.map Prod.fst = uniformBoolMeasure; rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hsnd : (P.map fun ω ↦ (cfbS ω, (cfbY ω, cfbT ω))).snd = μ₀ := by
    rw [Measure.snd_map_prodMk measurable_cfbS (measurable_cfbY.prodMk measurable_cfbT), hP_eq,
      Measure.map_map (measurable_cfbY.prodMk measurable_cfbT) Measurable.of_discrete]
    exact uniformBoolProd_map_equiv eR
  have hprod_sing : ∀ q : Bool × (Bool × Bool),
      ((P.map fun ω ↦ (cfbS ω, (cfbY ω, cfbT ω))).fst.prod
        (P.map fun ω ↦ (cfbS ω, (cfbY ω, cfbT ω))).snd) {q} = (8 : ℝ≥0∞)⁻¹ := fun ⟨s, y, t⟩ ↦ by
    rw [hfst, hsnd, ← Set.singleton_prod_singleton, Measure.prod_prod,
      ← Set.singleton_prod_singleton, Measure.prod_prod, uniformBoolMeasure_singleton,
      uniformBoolMeasure_singleton, uniformBoolMeasure_singleton,
      ← ENNReal.mul_inv (by simp) (by simp), ← ENNReal.mul_inv (by simp) (by simp)]; norm_num
  have hSYT : condMutualInfoRV cfbS cfbY cfbT P = ENNReal.ofReal (Real.log 2) := by
    have hS_YT : mutualInfoRV cfbS (fun ω ↦ (cfbY ω, cfbT ω)) P = ENNReal.ofReal (Real.log 2) := by
      rw [mutualInfoRV_def, mutualInfo_def,
        TauCeti.klDiv_eq_ofReal_sum_log_singleton (fun q ↦ by rw [hprod_sing q]; simp)]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, Measure.real, hSYT_sing, hprod_sing,
        measure_univ, ENNReal.toReal_one, add_sub_cancel_right]; norm_num; ring_nf
    have hchain := mutualInfoRV_prod_right_eq_add (P := P)
      measurable_cfbS.aemeasurable measurable_cfbY.aemeasurable measurable_cfbT.aemeasurable
    rw [hS_YT, hST, zero_add] at hchain; exact hchain.symm
  have hinter : interactionInfoRV cfbS cfbY cfbT P = -Real.log 2 := by
    rw [interactionInfoRV_def, hSY, hSYT, ENNReal.toReal_zero,
      ENNReal.toReal_ofReal (Real.log_nonneg one_le_two), zero_sub]
  have hdetXST : condMutualInfoRV cfbX cfbY cfbST P = 0 := by
    have hae : (cfbX : (((Bool × Bool) × (Bool × Bool)) × Bool) → Bool × Bool) =ᵐ[P] cfbST := by
      change ∀ᵐ ω ∂P, cfbX ω = cfbST ω
      rw [hP_eq, ae_map_iff Measurable.of_discrete.aemeasurable MeasurableSet.of_discrete]
      exact ae_of_all _ fun _ ↦ rfl
    have hmap_triple : P.map (fun ω ↦ (cfbST ω, cfbX ω, cfbY ω)) =
        P.map (fun ω ↦ (cfbST ω, cfbST ω, cfbY ω)) :=
      Measure.map_congr (hae.mono fun ω h ↦ by dsimp only; rw [h])
    rw [condMutualInfoRV_eq_zero_iff_condIndepFun measurable_cfbX measurable_cfbY measurable_cfbST,
      condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib
        measurable_cfbX measurable_cfbY measurable_cfbST, hmap_triple, condDistrib_congr_left hae,
      ← condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib
        measurable_cfbST measurable_cfbY measurable_cfbST]
    exact condIndepFun_self_left measurable_cfbY measurable_cfbST
  have hlag0 : cfbChannelLagrangian μ κ 0 = 0 := by
    rw [cfbChannelLagrangian_def, cfbLagrangian_def, hSY, ENNReal.toReal_zero, zero_mul, sub_zero,
      zero_add]
    change (condMutualInfoRV cfbX cfbY cfbST P).toReal = 0; rw [hdetXST, ENNReal.toReal_zero]
  exact ⟨μ, hμ_prob, κ, inferInstance, condMutualInfoRV_sourceChannelLaw_eq_zero μ κ measurable_id,
    hSY, hSYT, by rw [hSYT, ENNReal.ofReal_pos]; exact Real.log_pos one_lt_two,
    hinter, by rw [hinter, neg_lt_zero]; exact Real.log_pos one_lt_two, hlag0⟩

end Remarks4And5

/-! ### Equalized-odds constrained optimization variant -/

section EqualizedOddsVariant
variable {𝒮 𝒯 𝒳 𝒴 Ω : Type*}
  [MeasurableSpace 𝒮] [MeasurableSpace 𝒯] [StandardBorelSpace 𝒯] [Nonempty 𝒯]
  [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]

/-- Feasibility predicate for the **equalized-odds constrained optimization variant**
(`main.tex:790-792`): $I(T; Y \mid S) \ge r$. -/
def IsEOFeasible (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsFiniteMeasure μ] (r : ℝ) (κ : Kernel 𝒳 𝒴)
    [IsMarkovKernel κ] : Prop :=
  ENNReal.ofReal r ≤ condMutualInfoRV cfbT cfbY cfbS (sourceChannelLaw μ κ)
/-- Definitional unfolding of `IsEOFeasible`. -/
theorem isEOFeasible_def (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsFiniteMeasure μ] (r : ℝ)
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] : IsEOFeasible μ r κ ↔
      ENNReal.ofReal r ≤ condMutualInfoRV cfbT cfbY cfbS (sourceChannelLaw μ κ) := by rfl
/-- Equalized-odds feasibility coincides with CFB feasibility (`IsCFBFeasible`). -/
theorem isEOFeasible_iff_isCFBFeasible (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsFiniteMeasure μ] (r : ℝ)
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] : IsEOFeasible μ r κ ↔ IsCFBFeasible μ r κ := by
  rw [isEOFeasible_def, isCFBFeasible_def]
/-- Real-valued equivalence for `IsEOFeasible` when $I(T; Y \mid S) < \infty$. -/
theorem isEOFeasible_iff_toReal {μ : Measure ((𝒮 × 𝒯) × 𝒳)} [IsFiniteMeasure μ] {r : ℝ}
    {κ : Kernel 𝒳 𝒴} [IsMarkovKernel κ]
    (hfin : condMutualInfoRV cfbT cfbY cfbS (sourceChannelLaw μ κ) ≠ ∞) :
    IsEOFeasible μ r κ ↔ r ≤ (condMutualInfoRV cfbT cfbY cfbS (sourceChannelLaw μ κ)).toReal := by
  rw [isEOFeasible_def, ENNReal.ofReal_le_iff_le_toReal hfin]

section EOMinimizerAndLagrangian
variable [StandardBorelSpace 𝒮] [Nonempty 𝒮] [StandardBorelSpace 𝒳] [Nonempty 𝒳]

/-- Optimality predicate for the **equalized-odds constrained optimization variant**
(`main.tex:790-792`): `κ` is feasible and minimizes $I(S; Y \mid T) + I(X; Y \mid S, T)$. -/
def IsEOMinimizer (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsFiniteMeasure μ] (r : ℝ) (κ : Kernel 𝒳 𝒴)
    [IsMarkovKernel κ] : Prop := IsEOFeasible μ r κ ∧
  ∀ (κ' : Kernel 𝒳 𝒴) [IsMarkovKernel κ'], IsEOFeasible μ r κ' →
    condMutualInfoRV cfbS cfbY cfbT (sourceChannelLaw μ κ) +
        condMutualInfoRV cfbX cfbY cfbST (sourceChannelLaw μ κ) ≤
      condMutualInfoRV cfbS cfbY cfbT (sourceChannelLaw μ κ') +
        condMutualInfoRV cfbX cfbY cfbST (sourceChannelLaw μ κ')
/-- Definitional unfolding of `IsEOMinimizer`. -/
theorem isEOMinimizer_def (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsFiniteMeasure μ] (r : ℝ)
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] : IsEOMinimizer μ r κ ↔ IsEOFeasible μ r κ ∧
      ∀ (κ' : Kernel 𝒳 𝒴) [IsMarkovKernel κ'], IsEOFeasible μ r κ' →
        condMutualInfoRV cfbS cfbY cfbT (sourceChannelLaw μ κ) +
            condMutualInfoRV cfbX cfbY cfbST (sourceChannelLaw μ κ) ≤
          condMutualInfoRV cfbS cfbY cfbT (sourceChannelLaw μ κ') +
            condMutualInfoRV cfbX cfbY cfbST (sourceChannelLaw μ κ') := by rfl

section EOLagrangians
variable [MeasurableSpace Ω]

omit [StandardBorelSpace 𝒯] [Nonempty 𝒯] in
/-- Exact link between the EO objective and the CFB objective (`main.tex:790-794`):
$I(S; Y \mid T) + I(X; Y \mid S, T) = (I(S; Y) + I(X; Y \mid S, T)) - I(S; Y; T)$. -/
theorem eoObjective_eq_cfbObjective_sub_interactionInfoRV
    (S : Ω → 𝒮) (T : Ω → 𝒯) (X : Ω → 𝒳) (Y : Ω → 𝒴) (P : Measure Ω) [IsFiniteMeasure P] :
    (condMutualInfoRV S Y T P).toReal + (condMutualInfoRV X Y (fun ω ↦ (S ω, T ω)) P).toReal =
      ((mutualInfoRV S Y P).toReal + (condMutualInfoRV X Y (fun ω ↦ (S ω, T ω)) P).toReal) -
        interactionInfoRV S Y T P := by
  rw [interactionInfoRV_def]; ring

/-- The **equalized-odds Lagrangian** (`main.tex:790-792`):
$\mathcal{L}_{\mathrm{EO}}(P_{Y|X}, \lambda) = I(S; Y \mid T) + I(X; Y \mid S, T) - \lambda
I(T; Y \mid S)$. -/
def eoLagrangian (S : Ω → 𝒮) (T : Ω → 𝒯) (X : Ω → 𝒳) (Y : Ω → 𝒴) (P : Measure Ω)
    [IsFiniteMeasure P] (lam : ℝ) : ℝ :=
  (condMutualInfoRV S Y T P).toReal + (condMutualInfoRV X Y (fun ω ↦ (S ω, T ω)) P).toReal -
    lam * (condMutualInfoRV T Y S P).toReal
/-- Definitional unfolding of `eoLagrangian`. -/
theorem eoLagrangian_def (S : Ω → 𝒮) (T : Ω → 𝒯) (X : Ω → 𝒳) (Y : Ω → 𝒴) (P : Measure Ω)
    [IsFiniteMeasure P] (lam : ℝ) : eoLagrangian S T X Y P lam =
      (condMutualInfoRV S Y T P).toReal + (condMutualInfoRV X Y (fun ω ↦ (S ω, T ω)) P).toReal -
        lam * (condMutualInfoRV T Y S P).toReal := by rfl

/-- Channel specialization of `eoLagrangian` via `sourceChannelLaw μ κ`. -/
def eoChannelLagrangian (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsFiniteMeasure μ] (κ : Kernel 𝒳 𝒴)
    [IsFiniteKernel κ] (lam : ℝ) : ℝ :=
  eoLagrangian cfbS cfbT cfbX cfbY (sourceChannelLaw μ κ) lam
/-- Definitional unfolding of `eoChannelLagrangian`. -/
theorem eoChannelLagrangian_def (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsFiniteMeasure μ] (κ : Kernel 𝒳 𝒴)
    [IsFiniteKernel κ] (lam : ℝ) : eoChannelLagrangian μ κ lam =
      eoLagrangian cfbS cfbT cfbX cfbY (sourceChannelLaw μ κ) lam := by rfl

/-- Exact link between `eoLagrangian` and `cfbLagrangian`:
$\mathcal{L}_{\mathrm{EO}}(P_{Y|X}, \lambda) = \mathcal{L}_{\mathrm{CFB}}(P_{Y|X}, \lambda) -
I(S; Y; T)$. -/
theorem eoLagrangian_eq_cfbLagrangian_sub_interactionInfoRV
    (S : Ω → 𝒮) (T : Ω → 𝒯) (X : Ω → 𝒳) (Y : Ω → 𝒴) (P : Measure Ω) [IsFiniteMeasure P]
    (lam : ℝ) : eoLagrangian S T X Y P lam =
      cfbLagrangian S T X Y P lam - interactionInfoRV S Y T P := by
  rw [eoLagrangian_def, cfbLagrangian_def, interactionInfoRV_def]; ring

/-- Channel identity linking `eoChannelLagrangian` and `cfbChannelLagrangian`. -/
theorem eoChannelLagrangian_eq_cfbChannelLagrangian_sub
    (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsFiniteMeasure μ] (κ : Kernel 𝒳 𝒴) [IsFiniteKernel κ]
    (lam : ℝ) : eoChannelLagrangian μ κ lam =
      cfbChannelLagrangian μ κ lam - interactionInfoRV cfbS cfbY cfbT (sourceChannelLaw μ κ) := by
  rw [eoChannelLagrangian_def, cfbChannelLagrangian_def]
  exact eoLagrangian_eq_cfbLagrangian_sub_interactionInfoRV cfbS cfbT cfbX cfbY
    (sourceChannelLaw μ κ) lam

/-- Under $(S, T) \leftrightarrow X \to Y$ and finite $I_P(X; Y)$, the EO objective equals
$I(X; Y) - I(S; Y; T) - I(T; Y \mid S)$. -/
theorem eoObjective_eq_sub_interactionInfoRV_sub
    {S : Ω → 𝒮} {T : Ω → 𝒯} {X : Ω → 𝒳} {Y : Ω → 𝒴} {P : Measure Ω} [IsProbabilityMeasure P]
    (hS : AEMeasurable S P) (hT : AEMeasurable T P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hmarkov : condMutualInfoRV (fun ω ↦ (S ω, T ω)) Y X P = 0) (hfin : mutualInfoRV X Y P ≠ ∞) :
    (condMutualInfoRV S Y T P).toReal + (condMutualInfoRV X Y (fun ω ↦ (S ω, T ω)) P).toReal =
      (mutualInfoRV X Y P).toReal - interactionInfoRV S Y T P -
        (condMutualInfoRV T Y S P).toReal := by
  have hdiag := toReal_mutualInfoRV_eq_add_condMutualInfoRV_cfb_of_markov hS hT hX hY hmarkov hfin
  rw [interactionInfoRV_def]; linarith

/-- Under $(S, T) \leftrightarrow X \to Y$ and finite $I_P(X; Y)$,
$\mathcal{L}_{\mathrm{EO}}(P_{Y|X}, \lambda) = \mathcal{J}_{\mathrm{CFB}}(P_{Y|X}, \lambda + 1) -
I(S; Y; T)$. -/
theorem eoLagrangian_eq_cfbAltLagrangian_sub_interactionInfoRV
    {S : Ω → 𝒮} {T : Ω → 𝒯} {X : Ω → 𝒳} {Y : Ω → 𝒴} {P : Measure Ω} [IsProbabilityMeasure P]
    (hS : AEMeasurable S P) (hT : AEMeasurable T P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hmarkov : condMutualInfoRV (fun ω ↦ (S ω, T ω)) Y X P = 0)
    (hfin : mutualInfoRV X Y P ≠ ∞) (lam : ℝ) : eoLagrangian S T X Y P lam =
      cfbAltLagrangian S T X Y P (lam + 1) - interactionInfoRV S Y T P := by
  rw [eoLagrangian_eq_cfbLagrangian_sub_interactionInfoRV,
    cfbLagrangian_eq_cfbAltLagrangian hS hT hX hY hmarkov hfin lam]

/-- Channel specialization of `eoLagrangian_eq_cfbAltLagrangian_sub_interactionInfoRV`. -/
theorem eoChannelLagrangian_eq_cfbAltChannelLagrangian_sub
    (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsProbabilityMeasure μ] (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ]
    (hfin : mutualInfoRV cfbX cfbY (sourceChannelLaw μ κ) ≠ ∞) (lam : ℝ) :
    eoChannelLagrangian μ κ lam = cfbAltChannelLagrangian μ κ (lam + 1) -
      interactionInfoRV cfbS cfbY cfbT (sourceChannelLaw μ κ) := by
  rw [eoChannelLagrangian_def, cfbAltChannelLagrangian_def]
  exact eoLagrangian_eq_cfbAltLagrangian_sub_interactionInfoRV measurable_cfbS.aemeasurable
    measurable_cfbT.aemeasurable measurable_cfbX.aemeasurable measurable_cfbY.aemeasurable
    (condMutualInfoRV_sourceChannelLaw_eq_zero μ κ measurable_id) hfin lam

end EOLagrangians
end EOMinimizerAndLagrangian
end EqualizedOddsVariant

end Papers.arxiv_2006_06332
end
