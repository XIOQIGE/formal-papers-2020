module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Linglong Yuan, "Kingman's model with random mutation probabilities: convergence and
condensation I", arXiv:2001.07033 (2020-01-20), https://arxiv.org/abs/2001.07033. Original
paper copyright (c) 2020 Linglong Yuan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Measure.Sum
public import Papers.arxiv_2001_07033.BackwardSequence

import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Ext

/-!
# Series Expansion of Finite Backward Sequences and Top-Atom Weights (`Proposition 1`)

This module formalizes Section 4.4.1 of Linglong Yuan, *Kingman's model with
random mutation probabilities: convergence and condensation I* (`arXiv:2001.07033`), establishing
the backward series decomposition `Eq. (25)`–`Eq. (26)`, monotone componentwise TV
convergence of the mutant-originated series `Eq. (28)`, and the properties `Eq. (27)`–
`Eq. (33)` of the quenched top-atom weight `G_{j,h}` (`Proposition 1`).

## Main declarations

- `Papers.arxiv_2001_07033.backwardMutantMeasure`: finite-horizon mutant-originated series in
  `Eq. (26)`.
- `Papers.arxiv_2001_07033.quenchedMutantMeasure`: limiting mutant-originated series in
  `Eq. (27)`.
- `Papers.arxiv_2001_07033.quenchedMass`: quenched top-atom weight `G_{j,h}` in
  `Proposition 1`.
- `Papers.arxiv_2001_07033.backwardSeq_expansion_dirac`: backward expansion `Eq. (26)`.
- `Papers.arxiv_2001_07033.backwardMutantPart_tendsto_tv`: monotone TV convergence `Eq. (28)`.
- `Papers.arxiv_2001_07033.backwardTopCoeff_antitone`,
  `Papers.arxiv_2001_07033.backwardTopCoeff_tendsto`,
  `Papers.arxiv_2001_07033.quenchedLimit_expansion`,
  `Papers.arxiv_2001_07033.quenchedMass_eq_one_sub`,
  `Papers.arxiv_2001_07033.quenchedMass_eq_singleton`,
  `Papers.arxiv_2001_07033.quenchedMomentProd_antitone`,
  `Papers.arxiv_2001_07033.quenchedMomentProd_tendsto`,
  `Papers.arxiv_2001_07033.quenchedMass_step`,
  `Papers.arxiv_2001_07033.quenchedMass_pos_iff_zero_pos`,
  `Papers.arxiv_2001_07033.measurable_quenchedMass`: `Proposition 1`.

## Source correspondence

- Section 4.4.1 (`Eq. (25)`, `Eq. (26)`, `Proposition 1`):
  `backwardSeq_expansion_dirac`, `quenchedMass`, `quenchedLimit_expansion`,
  `backwardMutantPart_tendsto_tv`, `backwardTopCoeff_antitone`, `backwardTopCoeff_tendsto`,
  `quenchedMass_eq_one_sub`, `quenchedMass_eq_singleton`, `quenchedMomentProd_antitone`,
  `quenchedMomentProd_tendsto`, `quenchedMass_step`, `quenchedMass_pos_iff_zero_pos`,
  `measurable_quenchedMass`.

-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology unitInterval
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2001_07033

private lemma ne_zero_of_supSupport_le {Q : FitnessLaw} {h : Fitness}
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) : h ≠ 0 :=
  fun hh0 ↦ hQ0 ((supSupport_eq_zero_iff Q).mp (le_antisymm (hh0 ▸ hQh) bot_le))

private lemma diracLaw_ne_zero {h : Fitness} (hh0 : h ≠ 0) : diracLaw h ≠ diracLaw 0 :=
  fun heq ↦ hh0 (by have := congrArg supSupport heq; simpa using this)

private lemma shift_lt_one {b : ℕ → Fitness} (hb : ∀ m, b (m + 1) < 1) (j m : ℕ) :
    (fun r ↦ b (r + j)) (m + 1) < 1 := by
  dsimp only; rw [Nat.add_right_comm]; exact hb (m + j)

private lemma measure_Iic_eq_one_of_supSupport_le {u : FitnessLaw} {h : Fitness}
    (hu : supSupport u ≤ h) : (u : Measure Fitness) (Set.Iic h) = 1 := by
  have hall := measure_add_measure_compl (s := Set.Iic h) measurableSet_Iic
    (μ := (u : Measure Fitness))
  rwa [Set.compl_Iic, supSupport_le_iff.mp hu, add_zero, measure_univ] at hall

private lemma integrable_coe_of_isFiniteMeasure (μ : Measure Fitness) [IsFiniteMeasure μ] :
    Integrable (fun x : Fitness ↦ (x : ℝ)) μ :=
  continuous_coe_fitness.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-! ### Series expansion of `backwardSeq` and `Proposition 1` (`Eq. (25)`–
`Eq. (33)`) -/

/-- Mutant-originated component in the `n`-step backward expansion `Eq. (26)`. -/
def backwardMutantMeasure (b : ℕ → Fitness) (Q : FitnessLaw) (h : Fitness) (n : ℕ) :
    Measure Fitness :=
  ∑ j ∈ Finset.range n,
    ((∏ l ∈ Finset.Icc 1 j,
      ENNReal.ofReal ((1 - (b l : ℝ)) /
        meanFitness (backwardSeq b Q (diracLaw h) n l))) *
      ENNReal.ofReal ((b (j + 1) : ℝ) * moment j Q)) •
    (powerTiltedLaw j Q : Measure Fitness)

lemma backwardMutantMeasure_def (b : ℕ → Fitness) (Q : FitnessLaw) (h : Fitness) (n : ℕ) :
    backwardMutantMeasure b Q h n =
      ∑ j ∈ Finset.range n,
        ((∏ l ∈ Finset.Icc 1 j,
          ENNReal.ofReal ((1 - (b l : ℝ)) /
            meanFitness (backwardSeq b Q (diracLaw h) n l))) *
          ENNReal.ofReal ((b (j + 1) : ℝ) * moment j Q)) •
        (powerTiltedLaw j Q : Measure Fitness) := rfl

/-- Limiting mutant-originated series component in `Proposition 1` (`Eq. (27)`). -/
def quenchedMutantMeasure (b : ℕ → Fitness) (Q : FitnessLaw) (h : Fitness) :
    Measure Fitness :=
  Measure.sum fun j : ℕ ↦
    ((∏ l ∈ Finset.Icc 1 j,
      ENNReal.ofReal ((1 - (b l : ℝ)) / meanFitness (quenchedLimit b Q h l))) *
      ENNReal.ofReal ((b (j + 1) : ℝ) * moment j Q)) •
    (powerTiltedLaw j Q : Measure Fitness)

lemma quenchedMutantMeasure_def (b : ℕ → Fitness) (Q : FitnessLaw) (h : Fitness) :
    quenchedMutantMeasure b Q h =
      Measure.sum fun j : ℕ ↦
        ((∏ l ∈ Finset.Icc 1 j,
          ENNReal.ofReal ((1 - (b l : ℝ)) / meanFitness (quenchedLimit b Q h l))) *
          ENNReal.ofReal ((b (j + 1) : ℝ) * moment j Q)) •
        (powerTiltedLaw j Q : Measure Fitness) := rfl

/-- Top-atom weight `G_{j,h}` in `Proposition 1` (`Eq. (30)`, `Eq. (33)`). -/
def quenchedMass (b : ℕ → Fitness) (Q : FitnessLaw) (h : Fitness) (j : ℕ) : ℝ :=
  1 - (quenchedMutantMeasure (fun m ↦ b (m + j)) Q h Set.univ).toReal

lemma quenchedMass_def (b : ℕ → Fitness) (Q : FitnessLaw) (h : Fitness) (j : ℕ) :
    quenchedMass b Q h j =
      1 - (quenchedMutantMeasure (fun m ↦ b (m + j)) Q h Set.univ).toReal := rfl

lemma quenchedMass_shift (b : ℕ → Fitness) (Q : FitnessLaw) (h : Fitness) (j : ℕ) :
    quenchedMass b Q h j = quenchedMass (fun m ↦ b (m + j)) Q h 0 := rfl

private lemma measure_finsetSum_apply {ι : Type*} (s : Finset ι) (μ : ι → Measure Fitness)
    (A : Set Fitness) : (∑ j ∈ s, μ j) A = ∑ j ∈ s, μ j A := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma measure_finsetSum_le_measureSum (s : Finset ℕ) (μ : ℕ → Measure Fitness) :
    ∑ j ∈ s, μ j ≤ Measure.sum μ :=
  Measure.le_iff.mpr fun A _ ↦ by
    rw [measure_finsetSum_apply, Measure.sum_apply_of_countable]; exact sum_le_tsum s

private lemma backwardSeq_expansion_general (b : ℕ → Fitness) (Q Pterm : FitnessLaw)
    (hQ0 : Q ≠ diracLaw 0) (hP : Pterm ≠ diracLaw 0) (hb : ∀ m, b (m + 1) < 1) (n : ℕ) :
    (backwardSeq b Q Pterm n 0 : Measure Fitness) =
      (∏ l ∈ Finset.Icc 1 n,
        ENNReal.ofReal ((1 - (b l : ℝ)) / meanFitness (backwardSeq b Q Pterm n l))) •
        ((Pterm : Measure Fitness).withDensity fun x ↦ ENNReal.ofReal ((x : ℝ) ^ n)) +
      ∑ j ∈ Finset.range n,
        ((∏ l ∈ Finset.Icc 1 j,
          ENNReal.ofReal ((1 - (b l : ℝ)) / meanFitness (backwardSeq b Q Pterm n l))) *
          ENNReal.ofReal ((b (j + 1) : ℝ) * moment j Q)) •
        (powerTiltedLaw j Q : Measure Fitness) := by
  let b_rev : ℕ → Fitness := fun k ↦ if 1 ≤ k ∧ k ≤ n then b (n + 1 - k) else 0
  have hb_rev : ∀ k, b_rev k < 1 := fun k ↦ by
    dsimp only [b_rev]; split_ifs with hk
    · have hidx : n + 1 - k = (n - k) + 1 := by omega
      rw [hidx]; exact hb (n - k)
    · exact zero_lt_one
  have hrev_eq : ∀ k ≤ n, forwardSeq b_rev Q Pterm k = backwardSeq b Q Pterm n (n - k) := by
    intro k hk; rw [backwardSeq_eq_forwardSeq_rev b Q Pterm n k hk]
    induction k with
    | zero => simp [forwardSeq_zero]
    | succ k ih =>
        rw [forwardSeq_succ, forwardSeq_succ, ih (by omega)]; congr 2; dsimp only [b_rev]
        exact ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨by omega, hk⟩ hnot
  have h0_eq : forwardSeq b_rev Q Pterm n = backwardSeq b Q Pterm n 0 := by
    have h := hrev_eq n le_rfl; rwa [Nat.sub_self] at h
  rw [← h0_eq, forwardSeq_expansion b_rev Q Pterm hQ0 hP hb_rev n]
  congr 1
  · congr 1
    refine Finset.prod_bij (fun r _ ↦ n - r)
      (fun r hr ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hr; omega, by omega⟩)
      (fun r₁ hr₁ r₂ hr₂ heq ↦ by
        have := Finset.mem_range.mp hr₁; have := Finset.mem_range.mp hr₂; omega)
      (fun l hl ↦ ⟨n - l, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hl; omega),
        by have := Finset.mem_Icc.mp hl; omega⟩)
      (fun r hr ↦ ?_)
    have hr_lt := Finset.mem_range.mp hr
    have hb_eq : b_rev (r + 1) = b (n - r) := by
      dsimp only [b_rev]
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨by omega, by omega⟩ hnot]; congr 1; omega
    rw [hb_eq, hrev_eq r hr_lt.le]
  · refine Finset.sum_bij (fun i _ ↦ n - i)
      (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega))
      (fun i₁ hi₁ i₂ hi₂ heq ↦ by
        have := Finset.mem_Icc.mp hi₁; have := Finset.mem_Icc.mp hi₂; omega)
      (fun j hj ↦ ⟨n - j, Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hj; omega, by omega⟩,
        by have := Finset.mem_range.mp hj; omega⟩)
      (fun i hi ↦ ?_)
    have hi_mem := Finset.mem_Icc.mp hi
    have hb_eq : b_rev i = b (n - i + 1) := by
      dsimp only [b_rev]; rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hi_mem hnot]; congr 1; omega
    rw [hb_eq]; congr 2
    refine Finset.prod_bij (fun r _ ↦ n - r)
      (fun r hr ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_Ico.mp hr; omega,
        by have := Finset.mem_Ico.mp hr; omega⟩)
      (fun r₁ hr₁ r₂ hr₂ heq ↦ by
        have := Finset.mem_Ico.mp hr₁; have := Finset.mem_Ico.mp hr₂; omega)
      (fun l hl ↦ ⟨n - l, Finset.mem_Ico.mpr ⟨by have := Finset.mem_Icc.mp hl; omega,
        by have := Finset.mem_Icc.mp hl; omega⟩, by have := Finset.mem_Icc.mp hl; omega⟩)
      (fun r hr ↦ ?_)
    have hr_mem := Finset.mem_Ico.mp hr
    have hb_eq' : b_rev (r + 1) = b (n - r) := by
      dsimp only [b_rev]
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨by omega, by omega⟩ hnot]; congr 1; omega
    rw [hb_eq', hrev_eq r hr_mem.2.le]

/-- Backward expansion `Eq. (25)` / `Eq. (26)` for `P_0^n` with `P_n^n = δ_h`. -/
theorem backwardSeq_expansion_dirac (b : ℕ → Fitness) (Q : FitnessLaw) (h : Fitness)
    (hQ0 : Q ≠ diracLaw 0) (hh0 : h ≠ 0) (hb : ∀ m, b (m + 1) < 1) (n : ℕ) :
    (backwardSeq b Q (diracLaw h) n 0 : Measure Fitness) =
      (∏ l ∈ Finset.Icc 1 n,
        ENNReal.ofReal ((h : ℝ) * (1 - (b l : ℝ)) /
          meanFitness (backwardSeq b Q (diracLaw h) n l))) • Measure.dirac h +
        backwardMutantMeasure b Q h n := by
  classical
  have hh_law := diracLaw_ne_zero hh0
  rw [backwardSeq_expansion_general b Q (diracLaw h) hQ0 hh_law hb n]; congr 1
  have hm_pow : Measurable (fun x : Fitness ↦ ENNReal.ofReal ((x : ℝ) ^ n)) :=
    ENNReal.measurable_ofReal.comp (continuous_pow_fitness n).measurable
  have hwd_dirac : ((diracLaw h : Measure Fitness).withDensity
      fun x ↦ ENNReal.ofReal ((x : ℝ) ^ n)) = ENNReal.ofReal ((h : ℝ) ^ n) • Measure.dirac h := by
    ext s hs; rw [withDensity_apply _ hs, _root_.smul_apply, smul_eq_mul, coe_diracLaw,
      setLIntegral_dirac' hm_pow hs]
    by_cases hh : h ∈ s <;> simp [hh]
  rw [hwd_dirac, smul_smul]; congr 1
  have hpow_prod : ENNReal.ofReal ((h : ℝ) ^ n) = ∏ l ∈ Finset.Icc 1 n, ENNReal.ofReal (h : ℝ) := by
    rw [ENNReal.ofReal_pow h.2.1 n, Finset.prod_const, Nat.card_Icc]; congr 1
  rw [hpow_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  have hmean_pos := meanFitness_backwardSeq_pos b Q (diracLaw h) hQ0 hh_law (n := n) (j := l)
    (fun m _ ↦ hb m)
  rw [← ENNReal.ofReal_mul (div_nonneg (unitInterval.one_sub_nonneg _) hmean_pos.le), mul_comm,
    mul_div_assoc']

private def backwardMutantWeight (b : ℕ → Fitness) (Q : FitnessLaw) (h : Fitness)
    (n j : ℕ) : ℝ :=
  (∏ l ∈ Finset.Icc 1 j,
    ((1 - (b l : ℝ)) / meanFitness (backwardSeq b Q (diracLaw h) n l))) *
    ((b (j + 1) : ℝ) * moment j Q)

/-- Limiting mutant weight `W_j = m_j(Q) \beta_{j+1} \prod_{l=1}^j (1 - \beta_l) /
m(\mathcal{I}_{l,h})` in `\mathcal{I}_{0,h}` (`Proposition 1`). -/
def quenchedMutantWeight (b : ℕ → Fitness) (Q : FitnessLaw) (h : Fitness) (j : ℕ) : ℝ :=
  (∏ l ∈ Finset.Icc 1 j,
    ((1 - (b l : ℝ)) / meanFitness (quenchedLimit b Q h l))) *
    ((b (j + 1) : ℝ) * moment j Q)

lemma quenchedMutantWeight_def (b : ℕ → Fitness) (Q : FitnessLaw) (h : Fitness) (j : ℕ) :
    quenchedMutantWeight b Q h j =
      (∏ l ∈ Finset.Icc 1 j,
        ((1 - (b l : ℝ)) / meanFitness (quenchedLimit b Q h l))) *
        ((b (j + 1) : ℝ) * moment j Q) := rfl

private lemma backwardMutantWeight_props (b : ℕ → Fitness) (Q : FitnessLaw) (h : Fitness)
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (hb : ∀ m, b (m + 1) < 1) (j : ℕ) :
    0 ≤ quenchedMutantWeight b Q h j ∧
      (∀ {n₁ n₂}, j < n₁ → n₁ ≤ n₂ →
        0 ≤ backwardMutantWeight b Q h n₁ j ∧
          backwardMutantWeight b Q h n₁ j ≤ backwardMutantWeight b Q h n₂ j) ∧
      (∀ {n}, j < n → backwardMutantWeight b Q h n j ≤ quenchedMutantWeight b Q h j) ∧
      Tendsto (fun n ↦ backwardMutantWeight b Q h n j)
        atTop (𝓝 (quenchedMutantWeight b Q h j)) := by
  have hh0 := diracLaw_ne_zero (ne_zero_of_supSupport_le hQ0 hQh)
  have hm_lim_pos := meanFitness_quenchedLimit_pos b Q h hQ0 hQh hb
  have hm_seq_pos : ∀ n l, 0 < meanFitness (backwardSeq b Q (diracLaw h) n l) :=
    fun n l ↦ meanFitness_backwardSeq_pos b Q (diracLaw h) hQ0 hh0 (fun m _ ↦ hb m)
  have hfac_nn_lim : ∀ l, 0 ≤ (1 - (b l : ℝ)) / meanFitness (quenchedLimit b Q h l) :=
    fun l ↦ div_nonneg (unitInterval.one_sub_nonneg _) (hm_lim_pos l).le
  have hfac_nn_seq : ∀ n l,
      0 ≤ (1 - (b l : ℝ)) / meanFitness (backwardSeq b Q (diracLaw h) n l) :=
    fun n l ↦ div_nonneg (unitInterval.one_sub_nonneg _) (hm_seq_pos n l).le
  have htail_nn : 0 ≤ (b (j + 1) : ℝ) * moment j Q :=
    mul_nonneg (unitInterval.nonneg _) (moment_nonneg j Q)
  refine ⟨mul_nonneg (Finset.prod_nonneg fun l _ ↦ hfac_nn_lim l) htail_nn, ?_, ?_, ?_⟩
  · intro n₁ n₂ hjn₁ hn₁₂
    refine ⟨mul_nonneg (Finset.prod_nonneg fun l _ ↦ hfac_nn_seq n₁ l) htail_nn,
      mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun l _ ↦ hfac_nn_seq n₁ l) fun l hl ↦
        div_le_div_of_nonneg_left (unitInterval.one_sub_nonneg _) (hm_seq_pos n₂ l)
          (meanFitness_backwardSeq_antitone b Q h hQ0 hQh hb
            ((Finset.mem_Icc.mp hl).2.trans hjn₁.le) hn₁₂)) htail_nn⟩
  · intro n hjn
    exact mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun l _ ↦ hfac_nn_seq n l) fun l hl ↦
      div_le_div_of_nonneg_left (unitInterval.one_sub_nonneg _) (hm_lim_pos l)
        (meanFitness_quenchedLimit_le_backwardSeq b Q h hQ0 hQh hb
          ((Finset.mem_Icc.mp hl).2.trans hjn.le))) htail_nn
  · exact (tendsto_finsetProd _ fun l _ ↦ tendsto_const_nhds.div
      (meanFitness_backwardSeq_tendsto b Q h hQ0 hQh hb l) (hm_lim_pos l).ne').mul
      tendsto_const_nhds

private lemma backwardMutantMeasure_eq_weight (b : ℕ → Fitness) (Q : FitnessLaw) (h : Fitness)
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (hb : ∀ m, b (m + 1) < 1) (n : ℕ) :
    backwardMutantMeasure b Q h n = ∑ j ∈ Finset.range n,
      ENNReal.ofReal (backwardMutantWeight b Q h n j) • (powerTiltedLaw j Q : Measure Fitness) := by
  have hh0 := diracLaw_ne_zero (ne_zero_of_supSupport_le hQ0 hQh)
  unfold backwardMutantMeasure backwardMutantWeight
  refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
  have hnn : ∀ l, 0 ≤ (1 - (b l : ℝ)) / meanFitness (backwardSeq b Q (diracLaw h) n l) := fun l ↦
    div_nonneg (unitInterval.one_sub_nonneg _)
      (meanFitness_backwardSeq_pos b Q (diracLaw h) hQ0 hh0 (fun m _ ↦ hb m)).le
  rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun l _ ↦ hnn l),
    ENNReal.ofReal_prod_of_nonneg fun l _ ↦ hnn l]

private lemma quenchedMutantMeasure_eq_weight (b : ℕ → Fitness) (Q : FitnessLaw) (h : Fitness)
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (hb : ∀ m, b (m + 1) < 1) :
    quenchedMutantMeasure b Q h = Measure.sum fun j : ℕ ↦
      ENNReal.ofReal (quenchedMutantWeight b Q h j) • (powerTiltedLaw j Q : Measure Fitness) := by
  unfold quenchedMutantMeasure quenchedMutantWeight
  congr 1 with j; congr 1
  have hnn : ∀ l, 0 ≤ (1 - (b l : ℝ)) / meanFitness (quenchedLimit b Q h l) := fun l ↦
    div_nonneg (unitInterval.one_sub_nonneg _)
      (meanFitness_quenchedLimit_pos b Q h hQ0 hQh hb l).le
  rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun l _ ↦ hnn l),
    ENNReal.ofReal_prod_of_nonneg fun l _ ↦ hnn l]

/-- Convergence `Eq. (28)` in `Proposition 1`: `backwardMutantMeasure` increases in `n`
and converges in total variation to `quenchedMutantMeasure`. -/
theorem backwardMutantPart_tendsto_tv (b : ℕ → Fitness) (Q : FitnessLaw) (h : Fitness)
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (hb : ∀ m, b (m + 1) < 1) :
    Monotone (backwardMutantMeasure b Q h) ∧
      (∀ n, backwardMutantMeasure b Q h n ≤ quenchedMutantMeasure b Q h) ∧
      quenchedMutantMeasure b Q h Set.univ ≤ 1 ∧
      Tendsto (fun n ↦ tvDist (backwardMutantMeasure b Q h n) (quenchedMutantMeasure b Q h))
        atTop (𝓝 0) := by
  have hh0_ne := ne_zero_of_supSupport_le hQ0 hQh
  have hmono : Monotone (backwardMutantMeasure b Q h) := monotone_nat_of_le_succ fun n ↦ by
    rw [backwardMutantMeasure_eq_weight b Q h hQ0 hQh hb n,
      backwardMutantMeasure_eq_weight b Q h hQ0 hQh hb (n + 1), Finset.sum_range_succ]
    refine Measure.le_iff.mpr fun A _ ↦ ?_
    rw [measure_finsetSum_apply, _root_.add_apply, measure_finsetSum_apply]
    refine (Finset.sum_le_sum fun j hj ↦ ?_).trans le_self_add
    have hw := (backwardMutantWeight_props b Q h hQ0 hQh hb j).2.1
      (Finset.mem_range.mp hj) (Nat.le_succ n)
    rw [_root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hw.2) _
  have hle_inf : ∀ n, backwardMutantMeasure b Q h n ≤ quenchedMutantMeasure b Q h := fun n ↦ by
    rw [backwardMutantMeasure_eq_weight b Q h hQ0 hQh hb n,
      quenchedMutantMeasure_eq_weight b Q h hQ0 hQh hb]
    refine (Measure.le_iff.mpr fun A _ ↦ ?_).trans
      (measure_finsetSum_le_measureSum (Finset.range n) _)
    rw [measure_finsetSum_apply, measure_finsetSum_apply]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [_root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      ((backwardMutantWeight_props b Q h hQ0 hQh hb j).2.2.1 (Finset.mem_range.mp hj))) _
  have huniv_n_le1 : ∀ n, backwardMutantMeasure b Q h n Set.univ ≤ 1 := fun n ↦ by
    have hexp := congrArg (fun μ : Measure Fitness ↦ μ Set.univ)
      (backwardSeq_expansion_dirac b Q h hQ0 hh0_ne hb n)
    simp only [measure_univ, _root_.add_apply] at hexp; exact hexp ▸ le_add_self
  have huniv_n_eq : ∀ n, backwardMutantMeasure b Q h n Set.univ =
      ∑ j ∈ Finset.range n, ENNReal.ofReal (backwardMutantWeight b Q h n j) := fun n ↦ by
    rw [backwardMutantMeasure_eq_weight b Q h hQ0 hQh hb n, measure_finsetSum_apply]; simp
  have huniv_inf_eq : quenchedMutantMeasure b Q h Set.univ =
      ∑' j : ℕ, ENNReal.ofReal (quenchedMutantWeight b Q h j) := by
    rw [quenchedMutantMeasure_eq_weight b Q h hQ0 hQh hb, Measure.sum_apply_of_countable]; simp
  have hsup_univ : (⨆ n : ℕ, backwardMutantMeasure b Q h n Set.univ) =
      quenchedMutantMeasure b Q h Set.univ := by
    refine le_antisymm (iSup_le fun n ↦ hle_inf n Set.univ) ?_
    rw [huniv_inf_eq, ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun K ↦ le_of_tendsto_of_tendsto
      (tendsto_finsetSum _ fun j _ ↦ ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (backwardMutantWeight_props b Q h hQ0 hQh hb j).2.2.2) tendsto_const_nhds ?_
    filter_upwards [eventually_ge_atTop K] with n hn
    exact (Finset.sum_le_sum_of_subset (Finset.range_mono hn)).trans
      ((huniv_n_eq n).symm.trans_le (le_iSup (fun m ↦ backwardMutantMeasure b Q h m Set.univ) n))
  have huniv_inf_le1 : quenchedMutantMeasure b Q h Set.univ ≤ 1 := by
    rw [← hsup_univ]; exact iSup_le huniv_n_le1
  have hfin_inf : IsFiniteMeasure (quenchedMutantMeasure b Q h) :=
    ⟨huniv_inf_le1.trans_lt ENNReal.one_lt_top⟩
  have htend_univ : Tendsto (fun n ↦ backwardMutantMeasure b Q h n Set.univ)
      atTop (𝓝 (quenchedMutantMeasure b Q h Set.univ)) := by
    rw [← hsup_univ]; exact tendsto_atTop_iSup fun _ _ hmn ↦ hmono hmn Set.univ
  have htend_tv : Tendsto
      (fun n ↦ tvDist (backwardMutantMeasure b Q h n) (quenchedMutantMeasure b Q h))
      atTop (𝓝 0) := by
    have hreal : ∀ n, tvDist (backwardMutantMeasure b Q h n) (quenchedMutantMeasure b Q h) =
        (quenchedMutantMeasure b Q h Set.univ).toReal -
          (backwardMutantMeasure b Q h n Set.univ).toReal := fun n ↦ by
      have hfin_n : IsFiniteMeasure (backwardMutantMeasure b Q h n) :=
        ⟨(hle_inf n Set.univ).trans_lt hfin_inf.measure_univ_lt_top⟩
      rw [tvDist, etvDist_of_le (hle_inf n),
        ENNReal.toReal_sub_of_le (hle_inf n Set.univ) hfin_inf.measure_univ_lt_top.ne]
    simp_rw [hreal]
    simpa only [sub_self, Function.comp_def] using
      (tendsto_const_nhds (x := (quenchedMutantMeasure b Q h Set.univ).toReal)).sub
        ((ENNReal.tendsto_toReal hfin_inf.measure_univ_lt_top.ne).comp htend_univ)
  exact ⟨hmono, hle_inf, huniv_inf_le1, htend_tv⟩

theorem summable_quenchedMutantWeight (b : ℕ → Fitness) (Q : FitnessLaw) (h : Fitness)
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (hb : ∀ m, b (m + 1) < 1) :
    Summable (quenchedMutantWeight b Q h) ∧
      (quenchedMutantMeasure b Q h Set.univ).toReal = ∑' j : ℕ, quenchedMutantWeight b Q h j := by
  have hpart := backwardMutantPart_tendsto_tv b Q h hQ0 hQh hb
  have hw_nn : ∀ j, 0 ≤ quenchedMutantWeight b Q h j :=
    fun j ↦ (backwardMutantWeight_props b Q h hQ0 hQh hb j).1
  have huniv_eq : quenchedMutantMeasure b Q h Set.univ =
      ∑' j : ℕ, ENNReal.ofReal (quenchedMutantWeight b Q h j) := by
    rw [quenchedMutantMeasure_eq_weight b Q h hQ0 hQh hb, Measure.sum_apply_of_countable]; simp
  have htsum_ne : (∑' j : ℕ, ENNReal.ofReal (quenchedMutantWeight b Q h j)) ≠ ⊤ := by
    rw [← huniv_eq]; exact (hpart.2.2.1.trans_lt ENNReal.one_lt_top).ne
  have hsumm : Summable (quenchedMutantWeight b Q h) := by
    refine summable_of_sum_range_le (c := (quenchedMutantMeasure b Q h Set.univ).toReal)
      hw_nn fun N ↦ ?_
    have hr := ENNReal.toReal_mono htsum_ne
      (sum_le_tsum (Finset.range N) (f := fun j ↦ ENNReal.ofReal (quenchedMutantWeight b Q h j)))
    rwa [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hw_nn j),
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ ↦ hw_nn j), ← huniv_eq] at hr
  refine ⟨hsumm, ?_⟩
  rw [huniv_eq, ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)]
  congr 1 with j; exact ENNReal.toReal_ofReal (hw_nn j)

private lemma backwardTopCoeff_eq_one_sub (b : ℕ → Fitness) (Q : FitnessLaw) (h : Fitness)
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (hb : ∀ m, b (m + 1) < 1) (n : ℕ) :
    (∏ l ∈ Finset.Icc 1 n,
      ((h : ℝ) * (1 - (b l : ℝ)) / meanFitness (backwardSeq b Q (diracLaw h) n l))) =
      1 - (backwardMutantMeasure b Q h n Set.univ).toReal := by
  have hh0_ne := ne_zero_of_supSupport_le hQ0 hQh
  have hh0_law := diracLaw_ne_zero hh0_ne
  have hfac_nn : ∀ l, 0 ≤ (h : ℝ) * (1 - (b l : ℝ)) /
      meanFitness (backwardSeq b Q (diracLaw h) n l) := fun l ↦
    div_nonneg (mul_nonneg h.2.1 (unitInterval.one_sub_nonneg _))
      (meanFitness_backwardSeq_pos b Q (diracLaw h) hQ0 hh0_law (fun m _ ↦ hb m)).le
  have hexp := congrArg (fun μ : Measure Fitness ↦ (μ Set.univ).toReal)
    (backwardSeq_expansion_dirac b Q h hQ0 hh0_ne hb n)
  simp only [measure_univ, ENNReal.toReal_one, _root_.add_apply, _root_.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
    Pi.one_apply, smul_eq_mul, mul_one] at hexp
  have hpart := backwardMutantPart_tendsto_tv b Q h hQ0 hQh hb
  have hfin_m : backwardMutantMeasure b Q h n Set.univ ≠ ⊤ :=
    ((hpart.2.1 n Set.univ).trans_lt (hpart.2.2.1.trans_lt ENNReal.one_lt_top)).ne
  rw [← ENNReal.ofReal_prod_of_nonneg (fun l _ ↦ hfac_nn l),
    ENNReal.toReal_add ENNReal.ofReal_ne_top hfin_m,
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun l _ ↦ hfac_nn l)] at hexp
  linarith

/-- Assertion `Eq. (29)` (monotonicity) in `Proposition 1`. -/
theorem backwardTopCoeff_antitone (b : ℕ → Fitness) (Q : FitnessLaw) (h : Fitness)
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (hb : ∀ m, b (m + 1) < 1) :
    Antitone (fun n ↦ ∏ l ∈ Finset.Icc 1 n,
      ((h : ℝ) * (1 - (b l : ℝ)) / meanFitness (backwardSeq b Q (diracLaw h) n l))) := by
  intro n₁ n₂ hn
  dsimp only
  rw [backwardTopCoeff_eq_one_sub b Q h hQ0 hQh hb n₁,
    backwardTopCoeff_eq_one_sub b Q h hQ0 hQh hb n₂]
  have hpart := backwardMutantPart_tendsto_tv b Q h hQ0 hQh hb
  have hle := ENNReal.toReal_mono
    ((hpart.2.1 n₂ Set.univ).trans_lt (hpart.2.2.1.trans_lt ENNReal.one_lt_top)).ne
    (hpart.1 hn Set.univ)
  linarith

/-- Assertion `Eq. (29)` (convergence) in `Proposition 1`. -/
theorem backwardTopCoeff_tendsto (b : ℕ → Fitness) (Q : FitnessLaw) (h : Fitness)
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (hb : ∀ m, b (m + 1) < 1) :
    Tendsto (fun n ↦ ∏ l ∈ Finset.Icc 1 n,
      ((h : ℝ) * (1 - (b l : ℝ)) / meanFitness (backwardSeq b Q (diracLaw h) n l)))
      atTop (𝓝 (quenchedMass b Q h 0)) := by
  simp_rw [backwardTopCoeff_eq_one_sub b Q h hQ0 hQh hb]
  have hpart := backwardMutantPart_tendsto_tv b Q h hQ0 hQh hb
  have hfin_inf : quenchedMutantMeasure b Q h Set.univ ≠ ⊤ :=
    (hpart.2.2.1.trans_lt ENNReal.one_lt_top).ne
  have ht_real : Tendsto (fun n ↦ (backwardMutantMeasure b Q h n Set.univ).toReal)
      atTop (𝓝 (quenchedMutantMeasure b Q h Set.univ).toReal) := by
    have heq : ∀ n, (backwardMutantMeasure b Q h n Set.univ).toReal =
        (quenchedMutantMeasure b Q h Set.univ).toReal -
          tvDist (backwardMutantMeasure b Q h n) (quenchedMutantMeasure b Q h) := fun n ↦ by
      have hfin_n : IsFiniteMeasure (backwardMutantMeasure b Q h n) :=
        ⟨(hpart.2.1 n Set.univ).trans_lt (hpart.2.2.1.trans_lt ENNReal.one_lt_top)⟩
      rw [tvDist, etvDist_of_le (hpart.2.1 n),
        ENNReal.toReal_sub_of_le (hpart.2.1 n Set.univ) hfin_inf]; ring
    simp_rw [heq]
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (quenchedMutantMeasure b Q h Set.univ).toReal)).sub hpart.2.2.2
  have hb0 : (fun m ↦ b (m + 0)) = b := by ext m; simp
  unfold quenchedMass; rw [hb0]; exact tendsto_const_nhds.sub ht_real

/-- Equation `Eq. (27)` in `Proposition 1`: canonical decomposition of `\mathcal{G}_0`
into the top atom `G_0 δ_h` and the mutant series. -/
theorem quenchedLimit_expansion (b : ℕ → Fitness) (Q : FitnessLaw) (h : Fitness)
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (hb : ∀ m, b (m + 1) < 1) :
    (quenchedLimit b Q h 0 : Measure Fitness) =
      ENNReal.ofReal (quenchedMass b Q h 0) • Measure.dirac h + quenchedMutantMeasure b Q h := by
  have hh0_ne := ne_zero_of_supSupport_le hQ0 hQh
  have hh0_law := diracLaw_ne_zero hh0_ne
  have hpart := backwardMutantPart_tendsto_tv b Q h hQ0 hQh hb
  have hfin_inf : IsFiniteMeasure (quenchedMutantMeasure b Q h) :=
    ⟨hpart.2.2.1.trans_lt ENNReal.one_lt_top⟩
  let μ_inf : Measure Fitness :=
    ENNReal.ofReal (quenchedMass b Q h 0) • Measure.dirac h + quenchedMutantMeasure b Q h
  have hfin_dirac : IsFiniteMeasure (ENNReal.ofReal (quenchedMass b Q h 0) • Measure.dirac h) :=
    ⟨by simp [ENNReal.ofReal_lt_top]⟩
  have hfin_μ : IsFiniteMeasure μ_inf :=
    ⟨by simp [μ_inf, ENNReal.add_lt_top, ENNReal.ofReal_lt_top, hfin_inf.measure_univ_lt_top]⟩
  have ht_top := backwardTopCoeff_tendsto b Q h hQ0 hQh hb
  have hanti := backwardTopCoeff_antitone b Q h hQ0 hQh hb
  have hG0_nn : 0 ≤ quenchedMass b Q h 0 := by
    have hb0 : (fun m ↦ b (m + 0)) = b := by ext m; simp
    unfold quenchedMass; rw [hb0]
    have hle1 := ENNReal.toReal_mono ENNReal.one_ne_top hpart.2.2.1
    simp only [ENNReal.toReal_one] at hle1; linarith
  have ht_mu : Tendsto
      (fun n ↦ tvDist (backwardSeq b Q (diracLaw h) n 0 : Measure Fitness) μ_inf) atTop (𝓝 0) := by
    let c_n : ℕ → ℝ := fun n ↦ ∏ l ∈ Finset.Icc 1 n,
      ((h : ℝ) * (1 - (b l : ℝ)) / meanFitness (backwardSeq b Q (diracLaw h) n l))
    have hle_n : ∀ n, tvDist (backwardSeq b Q (diracLaw h) n 0 : Measure Fitness) μ_inf ≤
        |c_n n - quenchedMass b Q h 0| +
          tvDist (backwardMutantMeasure b Q h n) (quenchedMutantMeasure b Q h) := by
      intro n
      have hfin_n1 : IsFiniteMeasure (ENNReal.ofReal (c_n n) • Measure.dirac h) :=
        ⟨by simp [ENNReal.ofReal_lt_top]⟩
      have hfin_n2 : IsFiniteMeasure (backwardMutantMeasure b Q h n) :=
        ⟨(hpart.2.1 n Set.univ).trans_lt hfin_inf.measure_univ_lt_top⟩
      have hge : quenchedMass b Q h 0 ≤ c_n n :=
        le_of_tendsto ht_top ((eventually_ge_atTop n).mono fun _ hnm ↦ hanti hnm)
      have hfac_nn : ∀ l, 0 ≤ (h : ℝ) * (1 - (b l : ℝ)) /
          meanFitness (backwardSeq b Q (diracLaw h) n l) := fun l ↦
        div_nonneg (mul_nonneg h.2.1 (unitInterval.one_sub_nonneg _))
          (meanFitness_backwardSeq_pos b Q (diracLaw h) hQ0 hh0_law (fun m _ ↦ hb m)).le
      have hprod_ofReal : (∏ l ∈ Finset.Icc 1 n,
          ENNReal.ofReal ((h : ℝ) * (1 - (b l : ℝ)) /
            meanFitness (backwardSeq b Q (diracLaw h) n l))) = ENNReal.ofReal (c_n n) :=
        (ENNReal.ofReal_prod_of_nonneg fun l _ ↦ hfac_nn l).symm
      have hetv : etvDist (backwardSeq b Q (diracLaw h) n 0 : Measure Fitness) μ_inf ≤
          ENNReal.ofReal |c_n n - quenchedMass b Q h 0| +
            etvDist (backwardMutantMeasure b Q h n) (quenchedMutantMeasure b Q h) := by
        rw [backwardSeq_expansion_dirac b Q h hQ0 hh0_ne hb n, hprod_ofReal]
        refine etvDist_le_of_forall_le_add ?_ ?_
        · intro A _; rw [_root_.add_apply, _root_.add_apply, _root_.smul_apply,
            _root_.smul_apply, smul_eq_mul, smul_eq_mul]
          have h1 : ENNReal.ofReal (c_n n) * Measure.dirac h A ≤
              ENNReal.ofReal (quenchedMass b Q h 0) * Measure.dirac h A +
                ENNReal.ofReal |c_n n - quenchedMass b Q h 0| := by
            by_cases hhA : h ∈ A
            · simp [hhA, abs_of_nonneg (sub_nonneg.mpr hge),
                ← ENNReal.ofReal_add hG0_nn (sub_nonneg.mpr hge)]
            · simp [hhA]
          exact (add_le_add h1 (hpart.2.1 n A)).trans_eq (by ac_rfl)
        · intro A _; rw [_root_.add_apply, _root_.add_apply, _root_.smul_apply,
            _root_.smul_apply, smul_eq_mul, smul_eq_mul]
          have h1 : ENNReal.ofReal (quenchedMass b Q h 0) * Measure.dirac h A ≤
              ENNReal.ofReal (c_n n) * Measure.dirac h A := by
            by_cases hhA : h ∈ A
            · simp [hhA, ENNReal.ofReal_le_ofReal hge]
            · simp [hhA]
          have h2 : quenchedMutantMeasure b Q h A ≤ backwardMutantMeasure b Q h n A +
              etvDist (backwardMutantMeasure b Q h n) (quenchedMutantMeasure b Q h) :=
            tsub_le_iff_left.mp (by
              rw [etvDist_eq_iSup_sub_add_iSup_sub]
              exact le_add_left (le_iSup₂_of_le A ‹_› le_rfl))
          exact (add_le_add h1 h2).trans_eq (by ac_rfl)
      have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨ENNReal.ofReal_ne_top, etvDist_ne_top _ _⟩) hetv
      rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (etvDist_ne_top _ _),
        ENNReal.toReal_ofReal (abs_nonneg _)] at hreal
      exact hreal
    have ht_zero : Tendsto (fun n ↦ |c_n n - quenchedMass b Q h 0| +
        tvDist (backwardMutantMeasure b Q h n) (quenchedMutantMeasure b Q h)) atTop (𝓝 0) := by
      simpa [c_n] using (tendsto_iff_norm_sub_tendsto_zero.mp ht_top).add hpart.2.2.2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_zero
      (fun _ ↦ tvDist_nonneg) hle_n
  have ht_G := quenchedLimit_tendsto_tv b Q h hQ0 hQh hb 0
  have htv0 : tvDist (quenchedLimit b Q h 0 : Measure Fitness) μ_inf = 0 := by
    refine le_antisymm ?_ tvDist_nonneg
    refine le_of_tendsto_of_tendsto tendsto_const_nhds (by simpa using ht_G.add ht_mu) ?_
    filter_upwards with n
    calc tvDist (quenchedLimit b Q h 0 : Measure Fitness) μ_inf
        ≤ tvDist (quenchedLimit b Q h 0 : Measure Fitness)
            (backwardSeq b Q (diracLaw h) n 0 : Measure Fitness) +
          tvDist (backwardSeq b Q (diracLaw h) n 0 : Measure Fitness) μ_inf :=
          tvDist_triangle _ _ _
      _ = tvDist (backwardSeq b Q (diracLaw h) n 0 : Measure Fitness)
            (quenchedLimit b Q h 0 : Measure Fitness) +
          tvDist (backwardSeq b Q (diracLaw h) n 0 : Measure Fitness) μ_inf := by rw [tvDist_comm]
  exact tvDist_eq_zero_iff.mp htv0

/-- Assertion `Eq. (30)` in `Proposition 1`: explicit series formula and `[0, 1]`
bounds for `G_{0,h}`. -/
theorem quenchedMass_eq_one_sub (b : ℕ → Fitness) (Q : FitnessLaw) (h : Fitness)
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (hb : ∀ m, b (m + 1) < 1) :
    quenchedMass b Q h 0 =
      1 - ∑' j : ℕ,
        ((∏ l ∈ Finset.Icc 1 j,
          ((1 - (b l : ℝ)) / meanFitness (quenchedLimit b Q h l))) *
          ((b (j + 1) : ℝ) * moment j Q)) ∧
      quenchedMass b Q h 0 ∈ Set.Icc (0 : ℝ) 1 := by
  have hpart := backwardMutantPart_tendsto_tv b Q h hQ0 hQh hb
  have hsum_real := (summable_quenchedMutantWeight b Q h hQ0 hQh hb).2
  have hb0 : (fun m ↦ b (m + 0)) = b := by ext m; simp
  have hG0 : quenchedMass b Q h 0 = 1 - ∑' j : ℕ, quenchedMutantWeight b Q h j := by
    unfold quenchedMass; rw [hb0, hsum_real]
  have hle1 : (quenchedMutantMeasure b Q h Set.univ).toReal ≤ 1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hpart.2.2.1
  have hnn : 0 ≤ (quenchedMutantMeasure b Q h Set.univ).toReal := ENNReal.toReal_nonneg
  refine ⟨hG0, ?_, ?_⟩
  · linarith [hG0]
  · linarith [hG0]

/-- Assertion `Eq. (31)` in `Proposition 1`: when `Q({h}) = 0`, `G_{0,h}` equals
`\mathcal{G}_{0,h}({h})`. -/
theorem quenchedMass_eq_singleton (b : ℕ → Fitness) (Q : FitnessLaw) (h : Fitness)
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (hb : ∀ m, b (m + 1) < 1)
    (hQ_atom : (Q : Measure Fitness) {h} = 0) :
    quenchedMass b Q h 0 = (quenchedLimit b Q h 0 : Measure Fitness).real {h} := by
  have hh0_ne := ne_zero_of_supSupport_le hQ0 hQh
  have hmut_h : quenchedMutantMeasure b Q h {h} = 0 := by
    rw [quenchedMutantMeasure_eq_weight b Q h hQ0 hQh hb, Measure.sum_apply_of_countable,
      tsum_eq_zero_iff]
    intro j
    rw [_root_.smul_apply, smul_eq_mul]
    have hp_h : (powerTiltedLaw j Q : Measure Fitness) {h} = 0 := by
      by_cases hm0 : moment j Q = 0
      · have hp0 : powerTiltedLaw j Q = diracLaw 0 := by
          rw [powerTiltedLaw_def]
          exact dite_eq_left hm0
        rw [hp0, coe_diracLaw, Measure.dirac_apply' _ (measurableSet_singleton h),
          Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hh0_ne.symm)]
      · have hm_pos : 0 < moment j Q := lt_of_le_of_ne (moment_nonneg j Q) (Ne.symm hm0)
        rw [coe_powerTiltedLaw_of_pos hm_pos,
          Measure.weighted_apply _ _ (measurableSet_singleton h),
          setLIntegral_measure_zero {h} _ hQ_atom, mul_zero]
    rw [hp_h, mul_zero]
  have hexp := congrArg (fun μ : Measure Fitness ↦ (μ {h}).toReal)
    (quenchedLimit_expansion b Q h hQ0 hQh hb)
  simp only [_root_.add_apply, _root_.smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton h),
    Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one,
    hmut_h, add_zero] at hexp
  rw [ENNReal.toReal_ofReal (quenchedMass_eq_one_sub b Q h hQ0 hQh hb).2.1] at hexp
  exact hexp.symm

private lemma quenchedMomentProd_eq_one_sub (b : ℕ → Fitness) (Q : FitnessLaw) (h : Fitness)
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (hb : ∀ m, b (m + 1) < 1) (n : ℕ) :
    (∫ x : Fitness, ((x : ℝ) / (h : ℝ)) ^ n ∂(quenchedLimit b Q h n : Measure Fitness)) *
        (∏ l ∈ Finset.Icc 1 n,
          ((h : ℝ) * (1 - (b l : ℝ)) / meanFitness (quenchedLimit b Q h l))) =
      1 - ∑ j ∈ Finset.range n, quenchedMutantWeight b Q h j := by
  have hh_pos : (0 : ℝ) < h :=
    unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr (ne_zero_of_supSupport_le hQ0 hQh))
  have hm_pos_n : quenchedLimit b Q h n ≠ diracLaw 0 :=
    (meanFitness_pos_iff _).mp (meanFitness_quenchedLimit_pos b Q h hQ0 hQh hb n)
  have hback_aux : ∀ d l,
      backwardSeq b Q (quenchedLimit b Q h (l + d)) (l + d) l = quenchedLimit b Q h l := by
    intro d; induction d with
    | zero => intro l; simp
    | succ d ih =>
        intro l
        rw [backwardSeq_of_lt b Q (quenchedLimit b Q h (l + (d + 1))) (by omega)]
        have hidx : l + (d + 1) = l + 1 + d := by omega
        rw [hidx, ih (l + 1), ← quenchedLimit_step b Q h hQ0 hQh hb l]
  have hback_eq : ∀ l ≤ n,
      backwardSeq b Q (quenchedLimit b Q h n) n l = quenchedLimit b Q h l := by
    intro l hln; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hln; exact hback_aux d l
  have hfac_nn : ∀ l, 0 ≤ (1 - (b l : ℝ)) / meanFitness (quenchedLimit b Q h l) := fun l ↦
    div_nonneg (unitInterval.one_sub_nonneg _)
      (meanFitness_quenchedLimit_pos b Q h hQ0 hQh hb l).le
  have hiter : (quenchedLimit b Q h 0 : Measure Fitness) =
      (∏ l ∈ Finset.Icc 1 n,
        ENNReal.ofReal ((1 - (b l : ℝ)) / meanFitness (quenchedLimit b Q h l))) •
          ((quenchedLimit b Q h n : Measure Fitness).withDensity
            fun x ↦ ENNReal.ofReal ((x : ℝ) ^ n)) +
        ∑ j ∈ Finset.range n,
          ENNReal.ofReal (quenchedMutantWeight b Q h j) •
            (powerTiltedLaw j Q : Measure Fitness) := by
    rw [← hback_eq 0 (Nat.zero_le n),
      backwardSeq_expansion_general b Q (quenchedLimit b Q h n) hQ0 hm_pos_n hb n]
    congr 1
    · congr 1; exact Finset.prod_congr rfl fun l hl ↦ by rw [hback_eq l (Finset.mem_Icc.mp hl).2]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      unfold quenchedMutantWeight
      rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun l _ ↦ hfac_nn l),
        ENNReal.ofReal_prod_of_nonneg fun l _ ↦ hfac_nn l]
      congr 2; exact Finset.prod_congr rfl fun l hl ↦ by
        rw [hback_eq l ((Finset.mem_Icc.mp hl).2.trans (Finset.mem_range.mp hj).le)]
  have hw_nn : ∀ j, 0 ≤ quenchedMutantWeight b Q h j :=
    fun j ↦ (backwardMutantWeight_props b Q h hQ0 hQh hb j).1
  have hexp := congrArg (fun μ : Measure Fitness ↦ (μ Set.univ).toReal) hiter
  simp only [measure_univ, ENNReal.toReal_one, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul, measure_finsetSum_apply, mul_one] at hexp
  have hwd_univ : ((quenchedLimit b Q h n : Measure Fitness).withDensity
      fun x ↦ ENNReal.ofReal ((x : ℝ) ^ n)) Set.univ =
      ENNReal.ofReal (∫ x : Fitness, (x : ℝ) ^ n ∂(quenchedLimit b Q h n : Measure Fitness)) := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_pow_fitness n _)
        (Eventually.of_forall fun x ↦ pow_nonneg x.2.1 _)]
  rw [hwd_univ, ← ENNReal.ofReal_prod_of_nonneg (fun l _ ↦ hfac_nn l),
    ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hw_nn j),
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun l _ ↦ hfac_nn l),
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg (Finset.prod_nonneg fun l _ ↦ hfac_nn l)
      (integral_nonneg fun x ↦ pow_nonneg x.2.1 _)),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ ↦ hw_nn j)] at hexp
  have hpow_h : (∏ l ∈ Finset.Icc 1 n,
      ((h : ℝ) * (1 - (b l : ℝ)) / meanFitness (quenchedLimit b Q h l))) =
      (h : ℝ) ^ n * (∏ l ∈ Finset.Icc 1 n,
        ((1 - (b l : ℝ)) / meanFitness (quenchedLimit b Q h l))) := by
    calc (∏ l ∈ Finset.Icc 1 n,
          ((h : ℝ) * (1 - (b l : ℝ)) / meanFitness (quenchedLimit b Q h l)))
        = ∏ l ∈ Finset.Icc 1 n,
            ((h : ℝ) * ((1 - (b l : ℝ)) / meanFitness (quenchedLimit b Q h l))) :=
          Finset.prod_congr rfl fun l _ ↦ mul_div_assoc _ _ _
      _ = (∏ _ ∈ Finset.Icc 1 n, (h : ℝ)) *
            (∏ l ∈ Finset.Icc 1 n,
              ((1 - (b l : ℝ)) / meanFitness (quenchedLimit b Q h l))) :=
          Finset.prod_mul_distrib
      _ = _ := by rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
  have hint_div :
      ∫ x : Fitness, ((x : ℝ) / (h : ℝ)) ^ n ∂(quenchedLimit b Q h n : Measure Fitness) =
      ((h : ℝ) ^ n)⁻¹ * ∫ x : Fitness, (x : ℝ) ^ n ∂(quenchedLimit b Q h n : Measure Fitness) := by
    have hfn : (fun x : Fitness ↦ ((x : ℝ) / (h : ℝ)) ^ n) =
        fun x : Fitness ↦ ((h : ℝ) ^ n)⁻¹ * (x : ℝ) ^ n := by ext x; rw [div_pow, div_eq_inv_mul]
    rw [hfn, integral_const_mul]
  have hcancel :
      (∫ x : Fitness, ((x : ℝ) / (h : ℝ)) ^ n ∂(quenchedLimit b Q h n : Measure Fitness)) *
        (∏ l ∈ Finset.Icc 1 n,
          ((h : ℝ) * (1 - (b l : ℝ)) / meanFitness (quenchedLimit b Q h l))) =
      (∏ l ∈ Finset.Icc 1 n,
        ((1 - (b l : ℝ)) / meanFitness (quenchedLimit b Q h l))) *
        ∫ x : Fitness, (x : ℝ) ^ n ∂(quenchedLimit b Q h n : Measure Fitness) := by
    rw [hint_div, hpow_h, ← mul_assoc, mul_comm (((h : ℝ) ^ n)⁻¹ * _) ((h : ℝ) ^ n),
      ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hh_pos.ne'), one_mul, mul_comm]
  linarith

/-- Assertion `Eq. (32)` (monotonicity) in `Proposition 1`. -/
theorem quenchedMomentProd_antitone (b : ℕ → Fitness) (Q : FitnessLaw) (h : Fitness)
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (hb : ∀ m, b (m + 1) < 1) :
    Antitone (fun n ↦
      (∫ x : Fitness, ((x : ℝ) / (h : ℝ)) ^ n ∂(quenchedLimit b Q h n : Measure Fitness)) *
        ∏ l ∈ Finset.Icc 1 n,
          ((h : ℝ) * (1 - (b l : ℝ)) / meanFitness (quenchedLimit b Q h l))) := by
  intro n₁ n₂ hn
  dsimp only
  rw [quenchedMomentProd_eq_one_sub b Q h hQ0 hQh hb n₁,
    quenchedMomentProd_eq_one_sub b Q h hQ0 hQh hb n₂]
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
    fun j _ _ ↦ (backwardMutantWeight_props b Q h hQ0 hQh hb j).1
  linarith

/-- Assertion `Eq. (32)` (convergence) in `Proposition 1`. -/
theorem quenchedMomentProd_tendsto (b : ℕ → Fitness) (Q : FitnessLaw) (h : Fitness)
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (hb : ∀ m, b (m + 1) < 1) :
    Tendsto (fun n ↦
      (∫ x : Fitness, ((x : ℝ) / (h : ℝ)) ^ n ∂(quenchedLimit b Q h n : Measure Fitness)) *
        ∏ l ∈ Finset.Icc 1 n,
          ((h : ℝ) * (1 - (b l : ℝ)) / meanFitness (quenchedLimit b Q h l)))
      atTop (𝓝 (quenchedMass b Q h 0)) := by
  simp_rw [quenchedMomentProd_eq_one_sub b Q h hQ0 hQh hb]
  rw [(quenchedMass_eq_one_sub b Q h hQ0 hQh hb).1]
  exact tendsto_const_nhds.sub
    (summable_quenchedMutantWeight b Q h hQ0 hQh hb).1.hasSum.tendsto_sum_nat

/-- Equation `Eq. (33)` in `Proposition 1`: one-step recursion
`G_{j,h} = G_{j+1,h} \frac{h(1 - b_{j+1})}{\int y \mathcal{G}_{j+1,h}(dy)}`. -/
theorem quenchedMass_step (b : ℕ → Fitness) (Q : FitnessLaw) (h : Fitness)
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (hb : ∀ m, b (m + 1) < 1) (j : ℕ) :
    quenchedMass b Q h j =
      quenchedMass b Q h (j + 1) *
        ((h : ℝ) * (1 - (b (j + 1) : ℝ)) / meanFitness (quenchedLimit b Q h (j + 1))) := by
  have h0_case : ∀ (b' : ℕ → Fitness), (∀ m, b' (m + 1) < 1) →
      quenchedMass b' Q h 0 =
        quenchedMass (fun m ↦ b' (m + 1)) Q h 0 *
          ((h : ℝ) * (1 - (b' 1 : ℝ)) / meanFitness (quenchedLimit b' Q h 1)) := by
    intro b' hb'
    let b1 : ℕ → Fitness := fun m ↦ b' (m + 1)
    have hb1 : ∀ m, b1 (m + 1) < 1 := shift_lt_one hb' 1
    have hm1_pos := meanFitness_quenchedLimit_pos b' Q h hQ0 hQh hb' 1
    have hfin1 : IsFiniteMeasure (quenchedMutantMeasure b1 Q h) :=
      ⟨(backwardMutantPart_tendsto_tv b1 Q h hQ0 hQh hb1).2.2.1.trans_lt ENNReal.one_lt_top⟩
    have hmean1 : meanFitness (quenchedLimit b' Q h 1) =
        quenchedMass b1 Q h 0 * (h : ℝ) +
          ∫ x : Fitness, (x : ℝ) ∂(quenchedMutantMeasure b1 Q h) := by
      have : IsFiniteMeasure (ENNReal.ofReal (quenchedMass b1 Q h 0) • Measure.dirac h) :=
        ⟨by simp [ENNReal.ofReal_lt_top]⟩
      rw [quenchedLimit_shift b' Q h 1, meanFitness_def,
        quenchedLimit_expansion b1 Q h hQ0 hQh hb1,
        integral_add_measure (integrable_coe_of_isFiniteMeasure _)
          (integrable_coe_of_isFiniteMeasure _),
        integral_smul_measure, smul_eq_mul,
        ENNReal.toReal_ofReal (quenchedMass_eq_one_sub b1 Q h hQ0 hQh hb1).2.1,
        integral_dirac' _ h continuous_coe_fitness.stronglyMeasurable]
    have hmut1_int : ∫ x : Fitness, (x : ℝ) ∂(quenchedMutantMeasure b1 Q h) =
        ∑' r : ℕ, ((∏ l ∈ Finset.Icc 1 r,
          ((1 - (b1 l : ℝ)) / meanFitness (quenchedLimit b1 Q h l))) *
          ((b1 (r + 1) : ℝ) * moment (r + 1) Q)) := by
      have hw1_nn : ∀ r, 0 ≤ quenchedMutantWeight b1 Q h r :=
        fun r ↦ (backwardMutantWeight_props b1 Q h hQ0 hQh hb1 r).1
      obtain ⟨hsumm1, hsum_univ⟩ := summable_quenchedMutantWeight b1 Q h hQ0 hQh hb1
      let μ_N : ℕ → Measure Fitness := fun N ↦ ∑ r ∈ Finset.range N,
        ENNReal.ofReal (quenchedMutantWeight b1 Q h r) • (powerTiltedLaw r Q : Measure Fitness)
      have hpartial : ∀ N, μ_N N ≤ quenchedMutantMeasure b1 Q h := fun N ↦ by
        dsimp only [μ_N]; rw [quenchedMutantMeasure_eq_weight b1 Q h hQ0 hQh hb1]
        exact measure_finsetSum_le_measureSum _ _
      have hint_part : ∀ N : ℕ, (∫ x : Fitness, (x : ℝ) ∂(μ_N N)) =
          ∑ r ∈ Finset.range N,
            ((∏ l ∈ Finset.Icc 1 r,
              ((1 - (b1 l : ℝ)) / meanFitness (quenchedLimit b1 Q h l))) *
              ((b1 (r + 1) : ℝ) * moment (r + 1) Q)) := by
        intro N; induction N with
        | zero => simp [μ_N]
        | succ N ihN =>
            have : IsFiniteMeasure (μ_N N) :=
              ⟨((hpartial N) Set.univ).trans_lt hfin1.measure_univ_lt_top⟩
            have : IsFiniteMeasure (ENNReal.ofReal (quenchedMutantWeight b1 Q h N) •
                (powerTiltedLaw N Q : Measure Fitness)) := ⟨by simp [ENNReal.ofReal_lt_top]⟩
            have hstep_m : μ_N (N + 1) = μ_N N +
                ENNReal.ofReal (quenchedMutantWeight b1 Q h N) •
                  (powerTiltedLaw N Q : Measure Fitness) := Finset.sum_range_succ _ N
            rw [hstep_m, Finset.sum_range_succ,
              integral_add_measure (integrable_coe_of_isFiniteMeasure _)
                (integrable_coe_of_isFiniteMeasure _),
              ihN, integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (hw1_nn N)]
            congr 1; unfold quenchedMutantWeight
            have hmom :
                moment N Q * ∫ x : Fitness, (x : ℝ) ∂(powerTiltedLaw N Q : Measure Fitness) =
                moment (N + 1) Q := by
              rcases Nat.eq_zero_or_pos N with rfl | hN
              · simp [meanFitness_def]
              · have hmN : 0 < moment N Q := (moment_pos_iff N hN Q).mpr hQ0
                rw [integral_powerTiltedLaw hmN]
                simp only [smul_eq_mul, ← pow_succ]
                rw [← moment_def, mul_inv_cancel_left₀ hmN.ne']
            calc ((∏ l ∈ Finset.Icc 1 N,
                    ((1 - (b1 l : ℝ)) / meanFitness (quenchedLimit b1 Q h l))) *
                    ((b1 (N + 1) : ℝ) * moment N Q)) *
                  ∫ x : Fitness, (x : ℝ) ∂(powerTiltedLaw N Q : Measure Fitness)
                = (∏ l ∈ Finset.Icc 1 N,
                    ((1 - (b1 l : ℝ)) / meanFitness (quenchedLimit b1 Q h l))) *
                    ((b1 (N + 1) : ℝ) *
                      (moment N Q *
                        ∫ x : Fitness, (x : ℝ) ∂(powerTiltedLaw N Q : Measure Fitness))) := by ring
              _ = _ := by rw [hmom]
      have hsumm_next : Summable (fun r : ℕ ↦
          (∏ l ∈ Finset.Icc 1 r,
            ((1 - (b1 l : ℝ)) / meanFitness (quenchedLimit b1 Q h l))) *
            ((b1 (r + 1) : ℝ) * moment (r + 1) Q)) :=
        Summable.of_nonneg_of_le (fun r ↦ mul_nonneg (Finset.prod_nonneg fun l _ ↦
            div_nonneg (unitInterval.one_sub_nonneg _)
              (meanFitness_quenchedLimit_pos b1 Q h hQ0 hQh hb1 l).le)
          (mul_nonneg (unitInterval.nonneg _) (moment_nonneg (r + 1) Q))) (fun r ↦
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (moment_antitone Q (Nat.le_succ r))
                (unitInterval.nonneg _))
              (Finset.prod_nonneg fun l _ ↦ div_nonneg (unitInterval.one_sub_nonneg _)
                (meanFitness_quenchedLimit_pos b1 Q h hQ0 hQh hb1 l).le)) hsumm1
      have hμN_univ : ∀ N, μ_N N Set.univ =
          ENNReal.ofReal (∑ r ∈ Finset.range N, quenchedMutantWeight b1 Q h r) := by
        intro N; induction N with
        | zero => simp [μ_N]
        | succ N ihN =>
            simp only [μ_N, Finset.sum_range_succ, _root_.add_apply, _root_.smul_apply,
              measure_univ, smul_eq_mul, mul_one] at ihN ⊢
            rw [ihN, ← ENNReal.ofReal_add (Finset.sum_nonneg fun r _ ↦ hw1_nn r) (hw1_nn N)]
      have htend_part : Tendsto
          (fun N ↦ (quenchedMutantMeasure b1 Q h - μ_N N).real Set.univ) atTop (𝓝 0) := by
        have hreal : ∀ N, (quenchedMutantMeasure b1 Q h - μ_N N).real Set.univ =
            (quenchedMutantMeasure b1 Q h Set.univ).toReal -
              ∑ r ∈ Finset.range N, quenchedMutantWeight b1 Q h r := fun N ↦ by
          have hfinN : IsFiniteMeasure (μ_N N) :=
            ⟨((hpartial N) Set.univ).trans_lt hfin1.measure_univ_lt_top⟩
          rw [Measure.real, Measure.sub_apply MeasurableSet.univ (hpartial N),
            ENNReal.toReal_sub_of_le ((hpartial N) Set.univ) hfin1.measure_univ_lt_top.ne,
            hμN_univ N, ENNReal.toReal_ofReal (Finset.sum_nonneg fun r _ ↦ hw1_nn r)]
        simp_rw [hreal, hsum_univ]
        simpa only [sub_self] using
          (tendsto_const_nhds (x := ∑' r : ℕ, quenchedMutantWeight b1 Q h r)).sub
            hsumm1.hasSum.tendsto_sum_nat
      have hint_tend : Tendsto (fun N ↦ ∫ x : Fitness, (x : ℝ) ∂(μ_N N))
          atTop (𝓝 (∫ x : Fitness, (x : ℝ) ∂(quenchedMutantMeasure b1 Q h))) := by
        have hbound : ∀ N, |(∫ x : Fitness, (x : ℝ) ∂(μ_N N)) -
            ∫ x : Fitness, (x : ℝ) ∂(quenchedMutantMeasure b1 Q h)| ≤
            (quenchedMutantMeasure b1 Q h - μ_N N).real Set.univ := fun N ↦ by
          have hfinN : IsFiniteMeasure (μ_N N) :=
            ⟨((hpartial N) Set.univ).trans_lt hfin1.measure_univ_lt_top⟩
          have hsub_nn : IsFiniteMeasure (quenchedMutantMeasure b1 Q h - μ_N N) :=
            ⟨lt_of_le_of_lt (Measure.sub_le Set.univ) hfin1.measure_univ_lt_top⟩
          have ha := integral_add_measure (μ := quenchedMutantMeasure b1 Q h - μ_N N)
            (ν := μ_N N) (integrable_coe_of_isFiniteMeasure _)
            (integrable_coe_of_isFiniteMeasure _)
          rw [Measure.sub_add_cancel_of_le (hpartial N)] at ha
          have hle1 : ∫ x : Fitness, (x : ℝ) ∂(quenchedMutantMeasure b1 Q h - μ_N N) ≤
              (quenchedMutantMeasure b1 Q h - μ_N N).real Set.univ := by
            calc ∫ x : Fitness, (x : ℝ) ∂(quenchedMutantMeasure b1 Q h - μ_N N)
                ≤ ∫ _ : Fitness, (1 : ℝ) ∂(quenchedMutantMeasure b1 Q h - μ_N N) :=
                  integral_mono (integrable_coe_of_isFiniteMeasure _) (integrable_const 1)
                    fun x ↦ x.2.2
              _ = (quenchedMutantMeasure b1 Q h - μ_N N).real Set.univ := by simp [Measure.real]
          have hnn_int : 0 ≤ ∫ x : Fitness, (x : ℝ) ∂(quenchedMutantMeasure b1 Q h - μ_N N) :=
            integral_nonneg fun x ↦ x.2.1
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
        rw [tendsto_iff_norm_sub_tendsto_zero]
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_part
          (fun _ ↦ norm_nonneg _) fun N ↦ by simpa only [Real.norm_eq_abs] using hbound N
      simp_rw [hint_part] at hint_tend
      exact tendsto_nhds_unique hint_tend hsumm_next.hasSum.tendsto_sum_nat
    have htsum0 : (∑' k : ℕ, quenchedMutantWeight b' Q h k) =
        (b' 1 : ℝ) + ((1 - (b' 1 : ℝ)) / meanFitness (quenchedLimit b' Q h 1)) *
          ∑' r : ℕ, ((∏ l ∈ Finset.Icc 1 r,
            ((1 - (b1 l : ℝ)) / meanFitness (quenchedLimit b1 Q h l))) *
            ((b1 (r + 1) : ℝ) * moment (r + 1) Q)) := by
      rw [(summable_quenchedMutantWeight b' Q h hQ0 hQh hb').1.tsum_eq_zero_add, ← tsum_mul_left]
      congr 1
      · simp [quenchedMutantWeight]
      · congr 1 with r; unfold quenchedMutantWeight
        have hIcc : Finset.Icc 1 (r + 1) = insert 1 (Finset.Icc 2 (r + 1)) := by
          ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.prod_insert (by simp)]
        have hprod_shift :
            (∏ l ∈ Finset.Icc 2 (r + 1),
              ((1 - (b' l : ℝ)) / meanFitness (quenchedLimit b' Q h l))) =
            ∏ l ∈ Finset.Icc 1 r,
              ((1 - (b1 l : ℝ)) / meanFitness (quenchedLimit b1 Q h l)) := by
          refine Finset.prod_bij (fun l _ ↦ l - 1)
            (fun l hl ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hl; omega,
              by have := Finset.mem_Icc.mp hl; omega⟩)
            (fun l₁ hl₁ l₂ hl₂ heq ↦ by
              have := Finset.mem_Icc.mp hl₁; have := Finset.mem_Icc.mp hl₂; omega)
            (fun l' hl' ↦ ⟨l' + 1, Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hl'; omega,
              by have := Finset.mem_Icc.mp hl'; omega⟩, by omega⟩)
            (fun l hl ↦ ?_)
          have hl2 : 2 ≤ l := (Finset.mem_Icc.mp hl).1
          rw [quenchedLimit_shift b' Q h l, quenchedLimit_shift b1 Q h (l - 1)]
          congr 2
          · congr 1; dsimp only [b1]; congr 1; omega
          · congr 3; funext m; dsimp only [b1]; congr 1; omega
        have hb_idx : b' (r + 1 + 1) = b1 (r + 1) := rfl
        rw [hprod_shift, hb_idx]; ring
    rw [(quenchedMass_eq_one_sub b' Q h hQ0 hQh hb').1]
    change 1 - ∑' k : ℕ, quenchedMutantWeight b' Q h k = _
    rw [htsum0, ← hmut1_int]
    have hmul_eq : ((1 - (b' 1 : ℝ)) / meanFitness (quenchedLimit b' Q h 1)) *
        (∫ x : Fitness, (x : ℝ) ∂(quenchedMutantMeasure b1 Q h)) =
        (1 - (b' 1 : ℝ)) - quenchedMass b1 Q h 0 *
          ((h : ℝ) * (1 - (b' 1 : ℝ)) / meanFitness (quenchedLimit b' Q h 1)) := by
      rw [hmean1] at hm1_pos ⊢; have hm_ne := hm1_pos.ne'; field_simp [hm_ne]; ring
    linarith
  let bj : ℕ → Fitness := fun m ↦ b (m + j)
  have hshift_j1 : (fun m ↦ bj (m + 1)) = fun m ↦ b (m + (j + 1)) :=
    funext fun m ↦ by dsimp only [bj]; congr 1; omega
  have hlim_j1 : quenchedLimit bj Q h 1 = quenchedLimit b Q h (j + 1) := by
    rw [quenchedLimit_shift b Q h (j + 1), quenchedLimit_shift bj Q h 1, hshift_j1]
  have hbj1 : bj 1 = b (j + 1) := by simp [bj, Nat.add_comm]
  rw [quenchedMass_shift b Q h j, quenchedMass_shift b Q h (j + 1),
    h0_case bj (shift_lt_one hb j), hshift_j1, hlim_j1, hbj1]

/-- Either `G_{j,h}` are all zero or all strictly positive (`Proposition 1`). -/
theorem quenchedMass_pos_iff_zero_pos (b : ℕ → Fitness) (Q : FitnessLaw) (h : Fitness)
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (hb : ∀ m, b (m + 1) < 1) (j : ℕ) :
    0 < quenchedMass b Q h j ↔ 0 < quenchedMass b Q h 0 := by
  have hh_pos : (0 : ℝ) < h :=
    unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr (ne_zero_of_supSupport_le hQ0 hQh))
  have hstep_iff : ∀ k, 0 < quenchedMass b Q h k ↔ 0 < quenchedMass b Q h (k + 1) := fun k ↦ by
    rw [quenchedMass_step b Q h hQ0 hQh hb k]
    exact mul_pos_iff_of_pos_right (div_pos (mul_pos hh_pos
      (sub_pos.mpr (unitInterval.coe_lt_one.mpr (hb k))))
      (meanFitness_quenchedLimit_pos b Q h hQ0 hQh hb (k + 1)))
  induction j with
  | zero => exact Iff.rfl
  | succ j ih => exact (hstep_iff j).symm.trans ih

private def quenchedMassTerm (Q : FitnessLaw) (h : Fitness) (k : ℕ) (b : ℕ → Fitness) : ℝ≥0∞ :=
  (∏ l ∈ Finset.Icc 1 k,
    ENNReal.ofReal ((1 - (b l : ℝ)) / meanFitness (quenchedLimit b Q h l))) *
    ENNReal.ofReal ((b (k + 1) : ℝ) * moment k Q)

private lemma measurable_quenchedMassTerm (Q : FitnessLaw) (h : Fitness) (k : ℕ) :
    Measurable (quenchedMassTerm Q h k) :=
  (Finset.measurable_prod _ fun l _ ↦ ENNReal.measurable_ofReal.comp
    ((measurable_const.sub (measurable_coe_fitness.comp (measurable_pi_apply l))).div
      (measurable_meanFitness.comp (measurable_quenchedLimit Q h l)))).mul
    (ENNReal.measurable_ofReal.comp
      ((measurable_coe_fitness.comp (measurable_pi_apply (k + 1))).mul measurable_const))

private lemma quenchedMass_zero_eq_sub_tsum (Q : FitnessLaw) (h : Fitness) (b : ℕ → Fitness) :
    quenchedMass b Q h 0 = 1 - (∑' k : ℕ, quenchedMassTerm Q h k b).toReal := by
  unfold quenchedMass quenchedMutantMeasure quenchedMassTerm
  have hsub : (fun m ↦ b (m + 0)) = b := funext fun _ ↦ rfl
  rw [hsub, Measure.sum_apply_of_countable]
  congr 2
  exact tsum_congr fun k ↦ by
    rw [_root_.smul_apply, smul_eq_mul, measure_univ, mul_one]

private lemma measurable_quenchedMass_zero (Q : FitnessLaw) (h : Fitness) :
    Measurable (fun b : ℕ → Fitness ↦ quenchedMass b Q h 0) := by
  rw [show (fun b : ℕ → Fitness ↦ quenchedMass b Q h 0) =
    fun b ↦ 1 - (∑' k : ℕ, quenchedMassTerm Q h k b).toReal from
    funext (quenchedMass_zero_eq_sub_tsum Q h)]
  have htsum_meas : Measurable (fun b : ℕ → Fitness ↦ ∑' k : ℕ, quenchedMassTerm Q h k b) := by
    have heq : (fun b : ℕ → Fitness ↦ ∑' k : ℕ, quenchedMassTerm Q h k b) =
        fun b ↦ ⨆ N : ℕ, ∑ k ∈ Finset.range N, quenchedMassTerm Q h k b :=
      funext fun b ↦ ENNReal.tsum_eq_iSup_nat
    rw [heq]
    exact .iSup fun N ↦ Finset.measurable_sum _ fun k _ ↦ measurable_quenchedMassTerm Q h k
  exact measurable_const.sub (ENNReal.measurable_toReal.comp htsum_meas)

private lemma measurable_shift_fitness (j : ℕ) :
    Measurable (fun b : ℕ → Fitness ↦ fun m : ℕ ↦ b (m + j)) :=
  Measurable.of_eval fun m ↦ measurable_pi_apply (m + j)

/-- Measurability of `b ↦ G_{j,h}(b)` (`Proposition 1`). -/
theorem measurable_quenchedMass (Q : FitnessLaw) (h : Fitness) (j : ℕ) :
    Measurable (fun b : ℕ → Fitness ↦ quenchedMass b Q h j) := by
  have heq : (fun b : ℕ → Fitness ↦ quenchedMass b Q h j) =
      (fun b : ℕ → Fitness ↦ quenchedMass b Q h 0) ∘
        (fun b : ℕ → Fitness ↦ fun m : ℕ ↦ b (m + j)) :=
    funext fun b ↦ quenchedMass_shift b Q h j
  rw [heq]
  exact (measurable_quenchedMass_zero Q h).comp (measurable_shift_fitness j)


end Papers.arxiv_2001_07033
