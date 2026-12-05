module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Tzamos, Emmanouil-Vasileios
   Vlatakis-Gkaragkounis, Ilias Zadik, "Optimal Private Median Estimation under Minimal
   Distributional Assumptions", arXiv:2011.06202v1, https://arxiv.org/abs/2011.06202. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2011_06202.Defs
public import Papers.arxiv_2011_06202.ExtensionMechanism

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Closed-Form `TypicalHamming`, Anchor Partition, and Measurability (`arXiv:2011.06202v1`)

Formalizes the closed-form characterization and greedy realization of the `TypicalHamming(X, ξ)`
distance to `repTypicalSet`, the `O(n^2)` anchor-point partition establishing piecewise constancy,
the exact finite anchor-point formula for `unnormalizedExponent`, and joint measurability of the
explicit extended mechanism `explicitExtendedMech` proving `IsPureDPAlg`.

## Main declarations

- `Papers.arxiv_2011_06202.typicalHammingNeedRight`,
  `Papers.arxiv_2011_06202.typicalHammingNeedLeft`,
  `Papers.arxiv_2011_06202.typicalHamming`,
  `Papers.arxiv_2011_06202.typicalHammingGreedyOutput`,
  `Papers.arxiv_2011_06202.typicalHamming_isMin`: closed-form right/left modification counts,
  polynomial-time greedy construction, optimality, and `sInf` characterization.
- `Papers.arxiv_2011_06202.anchorPointList`,
  `Papers.arxiv_2011_06202.anchorPointSet`,
  `Papers.arxiv_2011_06202.anchorPointSet_card_le`,
  `Papers.arxiv_2011_06202.anchorPointSet_card_le_three_sq`,
  `Papers.arxiv_2011_06202.typicalHamming_eq_on_anchorFree_interval`: explicit `O(n^2)` anchor
  points and piecewise constancy on anchor-free open intervals.
- `Papers.arxiv_2011_06202.typicalHammingRightLim`,
  `Papers.arxiv_2011_06202.typicalHammingLeftLim`,
  `Papers.arxiv_2011_06202.AnchorIdx`,
  `Papers.arxiv_2011_06202.anchorVal`,
  `Papers.arxiv_2011_06202.anchorCandExponent`,
  `Papers.arxiv_2011_06202.unnormalizedExponent_eq_anchorInf`: exact finite anchor-index
  minimum formula for `unnormalizedExponent`.
- `Papers.arxiv_2011_06202.measurable_unnormalizedExponent`,
  `Papers.arxiv_2011_06202.measurable_unnormalizedDensity`,
  `Papers.arxiv_2011_06202.measurable_extendedNormConst`,
  `Papers.arxiv_2011_06202.measurable_explicitExtendedMech`,
  `Papers.arxiv_2011_06202.isRandomizedAlg_explicitExtendedMech`,
  `Papers.arxiv_2011_06202.isPureDPAlg_explicitExtendedMech`: joint measurability, Markov
  kernel admissibility, and pure `ε`-differential privacy of `explicitExtendedMech`.

## Source correspondence

Formalized from `arXiv:2011.06202v1`:
- `Lemma 4.1` and `Lemma 4.6` (`MainAlgorithm.tex:56-63, 232-240`): `typicalHamming`,
  `typicalHamming_isMin`.
- `Claim 4.7` and `Algorithm 3` (`MainAlgorithm.tex:249-373`): `typicalHammingNeedRight`,
  `typicalHammingNeedLeft`, `typicalHammingGreedyOutput`, `typicalHamming_isMin`.
- `Claim 4.8` and `Algorithm 4` (`MainAlgorithm.tex:377-448`): `anchorPointList`,
  `anchorPointSet`, `anchorPointSet_card_le`, `anchorPointSet_card_le_three_sq`,
  `typicalHamming_eq_on_anchorFree_interval`.
- `Definition 4.10`, `Definition 4.11`, and endpoint reduction (`MainAlgorithm.tex:46-49, 516-558`):
  `typicalHammingRightLim`, `typicalHammingLeftLim`, `unnormalizedExponent_eq_anchorInf`,
  `measurable_explicitExtendedMech`, `isPureDPAlg_explicitExtendedMech`.

## Formalization notes

Uses the repaired rank-based `repTypicalSet` and cap `L * r * n / (2 * C)` from `Defs.lean`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2011_06202

/-! ### Closed-Form `TypicalHamming` and Greedy Witness (`Claim 4.7`) -/

section GreedyTypicalHamming

/-- Minimum number of right-side coordinate modifications (decreasing elements `> ξ` to `ξ`)
needed to satisfy the median and upper rank-spacing constraints of `repTypicalSet` at `ξ`. -/
noncomputable def typicalHammingNeedRight (L C r : ℝ) (n : ℕ) (X : Fin n → ℝ) (ξ : ℝ) : ℕ :=
  let K := Nat.floor (L * (n : ℝ) * r / (2 * C))
  let ℓ := (n - 1) / 2
  Finset.sup (Finset.range (K + 1)) fun κ ↦
    (ℓ + κ + 1) - (Finset.univ.filter fun i : Fin n ↦
      X i ≤ ξ + (κ : ℝ) * C / (L * (n : ℝ))).card

/-- Unfolding formula for `typicalHammingNeedRight`. -/
lemma typicalHammingNeedRight_def (L C r : ℝ) (n : ℕ) (X : Fin n → ℝ) (ξ : ℝ) :
    typicalHammingNeedRight L C r n X ξ =
      Finset.sup (Finset.range (Nat.floor (L * (n : ℝ) * r / (2 * C)) + 1)) fun κ ↦
        ((n - 1) / 2 + κ + 1) - (Finset.univ.filter fun i : Fin n ↦
          X i ≤ ξ + (κ : ℝ) * C / (L * (n : ℝ))).card := by
  rw [typicalHammingNeedRight]

/-- Minimum number of left-side coordinate modifications (increasing elements `< ξ` to `ξ`)
needed to satisfy the median and lower rank-spacing constraints of `repTypicalSet` at `ξ`. -/
noncomputable def typicalHammingNeedLeft (L C r : ℝ) (n : ℕ) (X : Fin n → ℝ) (ξ : ℝ) : ℕ :=
  let K := Nat.floor (L * (n : ℝ) * r / (2 * C))
  let ℓ := (n - 1) / 2
  Finset.sup (Finset.range (K + 1)) fun κ ↦
    (n - ℓ + κ) - (Finset.univ.filter fun i : Fin n ↦
      ξ - (κ : ℝ) * C / (L * (n : ℝ)) ≤ X i).card

/-- Unfolding formula for `typicalHammingNeedLeft`. -/
lemma typicalHammingNeedLeft_def (L C r : ℝ) (n : ℕ) (X : Fin n → ℝ) (ξ : ℝ) :
    typicalHammingNeedLeft L C r n X ξ =
      Finset.sup (Finset.range (Nat.floor (L * (n : ℝ) * r / (2 * C)) + 1)) fun κ ↦
        (n - (n - 1) / 2 + κ) - (Finset.univ.filter fun i : Fin n ↦
          ξ - (κ : ℝ) * C / (L * (n : ℝ)) ≤ X i).card := by
  rw [typicalHammingNeedLeft]

/-- Closed-form minimum Hamming distance from `X` to `repTypicalSet` with median fixed at `ξ`. -/
noncomputable def typicalHamming (L _R r C : ℝ) (n : ℕ) (X : Fin n → ℝ) (ξ : ℝ) : ℕ :=
  typicalHammingNeedRight L C r n X ξ + typicalHammingNeedLeft L C r n X ξ

/-- Unfolding formula for `typicalHamming`. -/
lemma typicalHamming_def (L _R r C : ℝ) (n : ℕ) (X : Fin n → ℝ) (ξ : ℝ) :
    typicalHamming L _R r C n X ξ =
      typicalHammingNeedRight L C r n X ξ + typicalHammingNeedLeft L C r n X ξ := by
  rw [typicalHamming]

/-- Explicit greedy witness realizing `typicalHamming L R r C n X ξ`: sorts `X` via
`π := Tuple.sort X`, sets the `typicalHammingNeedLeft` smallest coordinates and
`typicalHammingNeedRight` largest coordinates to `ξ`, and leaves the remaining coordinates
unchanged. -/
noncomputable def typicalHammingGreedyOutput (L _R r C : ℝ) (n : ℕ) (X : Fin n → ℝ)
    (ξ : ℝ) : Fin n → ℝ :=
  let π := Tuple.sort X
  let a := typicalHammingNeedRight L C r n X ξ
  let b := typicalHammingNeedLeft L C r n X ξ
  fun i ↦ let j := π.symm i; if j.1 < b ∨ n - a ≤ j.1 then ξ else X i

/-- Unfolding formula for `typicalHammingGreedyOutput`. -/
lemma typicalHammingGreedyOutput_def (L _R r C : ℝ) (n : ℕ) (X : Fin n → ℝ) (ξ : ℝ) :
    typicalHammingGreedyOutput L _R r C n X ξ =
      fun i ↦
        let j := (Tuple.sort X).symm i
        if j.1 < typicalHammingNeedLeft L C r n X ξ ∨
            n - typicalHammingNeedRight L C r n X ξ ≤ j.1 then
          ξ
        else X i := by
  rw [typicalHammingGreedyOutput]

private lemma two_mul_floor_lt_of_params {L r C : ℝ} {n : ℕ} [NeZero n]
    (hLr : L * r ≤ 1 / 2) (hC : 1 / 2 < C) :
    2 * Nat.floor (L * (n : ℝ) * r / (2 * C)) < n := by
  have hn_pos : 0 < n := NeZero.pos n
  by_cases hnonpos : L * (n : ℝ) * r / (2 * C) ≤ 0
  · rw [Nat.floor_of_nonpos hnonpos]
    omega
  · rw [not_le] at hnonpos
    have hnR_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hnum : L * (n : ℝ) * r ≤ (1 / 2) * (n : ℝ) := by
      calc L * (n : ℝ) * r = (L * r) * (n : ℝ) := by ring
        _ ≤ (1 / 2) * (n : ℝ) := mul_le_mul_of_nonneg_right hLr hnR_pos.le
    have hdiv1 : L * (n : ℝ) * r / (2 * C) ≤ ((1 / 2) * (n : ℝ)) / (2 * C) :=
      div_le_div_of_nonneg_right hnum (by linarith)
    have hdiv2 : ((1 / 2) * (n : ℝ)) / (2 * C) < ((1 / 2) * (n : ℝ)) / 1 :=
      div_lt_div_of_pos_left (by positivity) zero_lt_one (by linarith)
    have hfloor : (Nat.floor (L * (n : ℝ) * r / (2 * C)) : ℝ) ≤ L * (n : ℝ) * r / (2 * C) :=
      Nat.floor_le hnonpos.le
    have hltR : ((2 * Nat.floor (L * (n : ℝ) * r / (2 * C)) : ℕ) : ℝ) < (n : ℝ) := by
      push_cast; linarith
    exact_mod_cast hltR

private lemma le_orderStatistic_iff_card_le {n : ℕ} (j : Fin n) (Y : Fin n → ℝ) (t : ℝ) :
    t ≤ TauCeti.orderStatistic j Y ↔
      n - j.1 ≤ (Finset.univ.filter fun i : Fin n ↦ t ≤ Y i).card := by
  have hpart : (Finset.univ.filter fun i : Fin n ↦ Y i < t).card +
      (Finset.univ.filter fun i : Fin n ↦ t ≤ Y i).card = n := by
    have hcomp : (Finset.univ.filter fun i : Fin n ↦ t ≤ Y i) =
        (Finset.univ.filter fun i : Fin n ↦ Y i < t)ᶜ := by
      ext i; simp [not_lt]
    rw [hcomp, Finset.card_compl, Fintype.card_fin]
    have hle : (Finset.univ.filter fun i : Fin n ↦ Y i < t).card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _
    omega
  rw [← not_lt, TauCeti.orderStatistic_lt_iff, not_lt]
  omega

private lemma repTypicalSet_and_leftMedian_iff_counts {L R r C : ℝ} {n : ℕ} [NeZero n]
    (hLr : L * r ≤ 1 / 2) (hC : 1 / 2 < C) {ξ : ℝ} (hξ : ξ ∈ Set.Icc (-R - r / 2) (R + r / 2))
    (Y : Fin n → ℝ) :
    (Y ∈ repTypicalSet L R r C n ∧ leftMedian Y = ξ) ↔
      ∀ κ ≤ Nat.floor (L * (n : ℝ) * r / (2 * C)),
        (n - 1) / 2 + κ + 1 ≤
            (Finset.univ.filter fun i : Fin n ↦
              Y i ≤ ξ + (κ : ℝ) * C / (L * (n : ℝ))).card ∧
          n - (n - 1) / 2 + κ ≤
            (Finset.univ.filter fun i : Fin n ↦
              ξ - (κ : ℝ) * C / (L * (n : ℝ)) ≤ Y i).card := by
  let K := Nat.floor (L * (n : ℝ) * r / (2 * C))
  let ℓ := (n - 1) / 2
  have hn_pos : 0 < n := NeZero.pos n
  have h2K_lt : 2 * K < n := two_mul_floor_lt_of_params hLr hC
  have hℓ : ℓ < n := Nat.div_lt_of_lt_mul (by omega)
  constructor
  · rintro ⟨hY, rfl⟩ κ hκ
    have hℓκ_lt : ℓ + κ < n := by omega
    have hκ_le_ℓ : κ ≤ ℓ := by omega
    by_cases hκ0 : κ = 0
    · subst hκ0
      simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, sub_zero]
      have hle : (n - 1) / 2 < (Finset.univ.filter fun i : Fin n ↦ Y i ≤ leftMedian Y).card :=
        (leftMedian_le_iff Y (leftMedian Y)).mp le_rfl
      have hge : leftMedian Y ≤ TauCeti.orderStatistic ⟨ℓ, hℓ⟩ Y := by
        rw [leftMedian_def]
      rw [le_orderStatistic_iff_card_le] at hge
      exact ⟨hle, hge⟩
    · have hκ1 : 1 ≤ κ := Nat.pos_of_ne_zero hκ0
      have hκ_real : (κ : ℝ) ≤ L * (n : ℝ) * r / (2 * C) := by
        by_cases hnonneg : 0 ≤ L * (n : ℝ) * r / (2 * C)
        · exact (Nat.le_floor_iff hnonneg).mp hκ
        · have hK0 : K = 0 := Nat.floor_of_nonpos (not_le.mp hnonneg).le
          omega
      obtain ⟨hR_bd, hL_bd⟩ := (mem_repTypicalSet_iff.mp hY).2 κ hκ1 hκ_real
      have hR' : TauCeti.orderStatistic ⟨ℓ + κ, hℓκ_lt⟩ Y ≤
          leftMedian Y + (κ : ℝ) * C / (L * (n : ℝ)) := by linarith [hR_bd hℓκ_lt]
      have hL' : leftMedian Y - (κ : ℝ) * C / (L * (n : ℝ)) ≤
          TauCeti.orderStatistic ⟨ℓ - κ, by omega⟩ Y := by linarith [hL_bd hκ_le_ℓ]
      rw [TauCeti.orderStatistic_le_iff] at hR'
      rw [le_orderStatistic_iff_card_le] at hL'
      dsimp only [Fin.val_mk] at hL'
      have hsub : n - (ℓ - κ) = n - ℓ + κ := by omega
      rw [hsub] at hL'
      exact ⟨hR', hL'⟩
  · intro hcnt
    obtain ⟨h0R, h0L⟩ := hcnt 0 (Nat.zero_le K)
    simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, sub_zero] at h0R h0L
    have hmed_le : leftMedian Y ≤ ξ := (leftMedian_le_iff Y ξ).mpr h0R
    have hmed_ge : ξ ≤ leftMedian Y := by
      rw [leftMedian_def, le_orderStatistic_iff_card_le]
      exact h0L
    have hmed : leftMedian Y = ξ := le_antisymm hmed_le hmed_ge
    refine ⟨mem_repTypicalSet_iff.mpr ⟨hmed ▸ hξ, ?_⟩, hmed⟩
    intro κ _ hκ_real
    have hnonneg : 0 ≤ L * (n : ℝ) * r / (2 * C) := le_trans (Nat.cast_nonneg κ) hκ_real
    have hκK : κ ≤ K := (Nat.le_floor_iff hnonneg).mpr hκ_real
    obtain ⟨hR_cnt, hL_cnt⟩ := hcnt κ hκK
    refine ⟨fun hR ↦ ?_, fun hL ↦ ?_⟩
    · have hord : TauCeti.orderStatistic ⟨ℓ + κ, hR⟩ Y ≤
          ξ + (κ : ℝ) * C / (L * (n : ℝ)) :=
        (TauCeti.orderStatistic_le_iff ⟨ℓ + κ, hR⟩ Y _).mpr hR_cnt
      linarith
    · have hord : ξ - (κ : ℝ) * C / (L * (n : ℝ)) ≤
          TauCeti.orderStatistic ⟨ℓ - κ, by omega⟩ Y := by
        rw [le_orderStatistic_iff_card_le]
        dsimp only [Fin.val_mk]
        have hsub : n - (ℓ - κ) = n - ℓ + κ := by omega
        rw [hsub]
        exact hL_cnt
      linarith

private lemma monotone_of_lt_card {n : ℕ} {f : Fin n → ℝ} (hf : Monotone f)
    {P : ℝ → Prop} [DecidablePred P] (hP : ∀ {x y : ℝ}, x ≤ y → P y → P x)
    {j : Fin n} (hj : j.1 < (Finset.univ.filter fun k : Fin n ↦ P (f k)).card) :
    P (f j) := by
  by_contra hnot
  have hsub : Finset.univ.filter (fun k : Fin n ↦ P (f k)) ⊆
      Finset.univ.filter (fun k : Fin n ↦ k.1 < j.1) := by
    intro k hk
    rw [Finset.mem_filter] at hk ⊢
    refine ⟨Finset.mem_univ k, ?_⟩
    by_contra hkj
    rw [not_lt] at hkj
    exact hnot (hP (hf (Fin.mk_le_mk.mpr hkj)) hk.2)
  have hcard1 := Finset.card_le_card hsub
  have hcard2 : (Finset.univ.filter fun k : Fin n ↦ k.1 < j.1).card ≤ j.1 := by
    refine (Finset.card_le_card_of_injOn Fin.val (t := Finset.range j.1)
      (fun k hk ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_filter.mp hk).2))
      (fun _ _ _ _ h ↦ Fin.ext h)).trans ?_
    rw [Finset.card_range]
  omega

private lemma monotone_of_sub_le_card {n : ℕ} {f : Fin n → ℝ} (hf : Monotone f)
    {P : ℝ → Prop} [DecidablePred P] (hP : ∀ {x y : ℝ}, x ≤ y → P x → P y)
    {j : Fin n} (hj : n - (Finset.univ.filter fun k : Fin n ↦ P (f k)).card ≤ j.1) :
    P (f j) := by
  by_contra hnot
  have hsub : Finset.univ.filter (fun k : Fin n ↦ P (f k)) ⊆
      Finset.univ.filter (fun k : Fin n ↦ j.1 < k.1) := by
    intro k hk
    rw [Finset.mem_filter] at hk ⊢
    refine ⟨Finset.mem_univ k, ?_⟩
    by_contra hkj
    rw [not_lt] at hkj
    exact hnot (hP (hf (Fin.mk_le_mk.mpr hkj)) hk.2)
  have hcard1 := Finset.card_le_card hsub
  have hcard2 : (Finset.univ.filter fun k : Fin n ↦ j.1 < k.1).card ≤ n - (j.1 + 1) := by
    refine (Finset.card_le_card_of_injOn Fin.val (t := Finset.Ico (j.1 + 1) n)
      (fun k hk ↦ Finset.mem_coe.mpr (Finset.mem_Ico.mpr
        ⟨Nat.succ_le_of_lt (Finset.mem_filter.mp hk).2, k.isLt⟩))
      (fun _ _ _ _ h ↦ Fin.ext h)).trans ?_
    rw [Nat.card_Ico]
  have hjlt : j.1 < n := j.isLt
  omega

private lemma card_filter_lt_val (n b : ℕ) (hb : b ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ j.1 < b).card = b := by
  trans (Finset.range b).card
  · refine Finset.card_bij (fun (j : Fin n) _ ↦ j.1)
      (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun (j₁ : Fin n) _ (j₂ : Fin n) _ h ↦ Fin.ext h) (fun k hk ↦ ?_)
    exact ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hb⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩
  · rw [Finset.card_range]

private lemma card_filter_sub_le_val (n a : ℕ) (ha : a ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ n - a ≤ j.1).card = a := by
  trans (Finset.range a).card
  · refine Finset.card_bij (fun (j : Fin n) _ ↦ j.1 - (n - a))
      (fun j hj ↦ Finset.mem_range.mpr
        (by have := (Finset.mem_filter.mp hj).2; have := j.isLt; omega))
      (fun (j₁ : Fin n) hj₁ (j₂ : Fin n) hj₂ h ↦ ?_) (fun k hk ↦ ?_)
    · have h1 : n - a ≤ j₁.1 := (Finset.mem_filter.mp hj₁).2
      have h2 : n - a ≤ j₂.1 := (Finset.mem_filter.mp hj₂).2
      exact Fin.ext (by omega)
    · have hk_lt : k < a := Finset.mem_range.mp hk
      exact ⟨⟨n - a + k, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
  · rw [Finset.card_range]

private lemma card_ge_of_prefix_union_suffix {n u v req : ℕ} (hu : u ≤ n) (hv : v ≤ n)
    (hreq_n : req ≤ n) (hreq_uv : req ≤ u + v) {S : Finset (Fin n)}
    (hsub : (Finset.univ.filter fun j : Fin n ↦ j.1 < u) ∪
        (Finset.univ.filter fun j : Fin n ↦ n - v ≤ j.1) ⊆ S) :
    req ≤ S.card := by
  have hle := Finset.card_le_card hsub
  by_cases hfull : n - v ≤ u
  · have huniv : (Finset.univ.filter fun j : Fin n ↦ j.1 < u) ∪
        (Finset.univ.filter fun j : Fin n ↦ n - v ≤ j.1) = Finset.univ := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    rw [huniv, Finset.card_univ, Fintype.card_fin] at hle
    omega
  · have hdisj : Disjoint (Finset.univ.filter fun j : Fin n ↦ j.1 < u)
        (Finset.univ.filter fun j : Fin n ↦ n - v ≤ j.1) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      rw [Finset.mem_filter] at hj1 hj2
      omega
    rw [Finset.card_union_of_disjoint hdisj, card_filter_lt_val n u hu,
      card_filter_sub_le_val n v hv] at hle
    omega

private lemma sup_sub_card_le_of_union {n K : ℕ} (c : ℕ → ℕ)
    (P Q : ℕ → Fin n → Prop) [∀ κ i, Decidable (P κ i)] [∀ κ i, Decidable (Q κ i)]
    (D : Finset (Fin n))
    (hc : ∀ κ ≤ K, c κ ≤ (Finset.univ.filter fun i : Fin n ↦ Q κ i).card)
    (hsub : ∀ κ ≤ K, ∀ i : Fin n, Q κ i → P κ i ∨ i ∈ D) :
    Finset.sup (Finset.range (K + 1)) (fun κ ↦ c κ - (Finset.univ.filter fun i ↦ P κ i).card) ≤
      D.card := by
  refine Finset.sup_le fun κ hκ ↦ ?_
  have hκK : κ ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hκ)
  have hinc : Finset.univ.filter (fun i : Fin n ↦ Q κ i) ⊆
      Finset.univ.filter (fun i : Fin n ↦ P κ i) ∪ D := by
    intro i hi
    rw [Finset.mem_union, Finset.mem_filter]
    rcases hsub κ hκK i (Finset.mem_filter.mp hi).2 with hp | hd
    · exact Or.inl ⟨Finset.mem_univ i, hp⟩
    · exact Or.inr hd
  have hcard := (Finset.card_le_card hinc).trans (Finset.card_union_le _ _)
  have hck := hc κ hκK
  omega

private lemma sup_range_sub_card_congr {n K : ℕ} (c : ℕ → ℕ)
    (P Q : ℕ → Fin n → Prop) [∀ κ i, Decidable (P κ i)] [∀ κ i, Decidable (Q κ i)]
    (h : ∀ κ ≤ K, ∀ i : Fin n, P κ i ↔ Q κ i) :
    Finset.sup (Finset.range (K + 1))
        (fun κ ↦ c κ - (Finset.univ.filter fun i ↦ P κ i).card) =
      Finset.sup (Finset.range (K + 1))
        (fun κ ↦ c κ - (Finset.univ.filter fun i ↦ Q κ i).card) := by
  refine Finset.sup_congr rfl fun κ hκ ↦ ?_
  congr 2; ext i
  simpa [Finset.mem_filter] using h κ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hκ)) i

private lemma needRight_le_card_gt {L C r : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hLr : L * r ≤ 1 / 2) (hC : 1 / 2 < C) (X : Fin n → ℝ) (ξ : ℝ) :
    typicalHammingNeedRight L C r n X ξ ≤ (Finset.univ.filter fun i : Fin n ↦ ξ < X i).card := by
  have hC_pos : 0 < C := by linarith
  have h2K_lt := two_mul_floor_lt_of_params (n := n) hLr hC
  rw [typicalHammingNeedRight_def]
  refine sup_sub_card_le_of_union _ _ (fun _ _ ↦ True) _
    (fun κ hκ ↦ by simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; omega)
    fun κ _ i _ ↦ ?_
  by_cases h : X i ≤ ξ
  · exact Or.inl (le_add_of_le_of_nonneg h (by positivity))
  · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_le.mp h⟩)

private lemma needLeft_le_card_lt {L C r : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hLr : L * r ≤ 1 / 2) (hC : 1 / 2 < C) (X : Fin n → ℝ) (ξ : ℝ) :
    typicalHammingNeedLeft L C r n X ξ ≤ (Finset.univ.filter fun i : Fin n ↦ X i < ξ).card := by
  have hC_pos : 0 < C := by linarith
  have h2K_lt := two_mul_floor_lt_of_params (n := n) hLr hC
  rw [typicalHammingNeedLeft_def]
  refine sup_sub_card_le_of_union _ _ (fun _ _ ↦ True) _
    (fun κ hκ ↦ by simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; omega)
    fun κ _ i _ ↦ ?_
  by_cases h : ξ ≤ X i
  · exact Or.inl ((sub_le_self ξ (by positivity)).trans h)
  · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_le.mp h⟩)

private lemma typicalHamming_le_hammingDist {L R r C : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hLr : L * r ≤ 1 / 2) (hC : 1 / 2 < C) (X : Fin n → ℝ) {ξ : ℝ}
    (hξ : ξ ∈ Set.Icc (-R - r / 2) (R + r / 2))
    {Y : Fin n → ℝ} (hY : Y ∈ repTypicalSet L R r C n) (hmed : leftMedian Y = ξ) :
    typicalHamming L R r C n X ξ ≤ hammingDist X Y := by
  have hcnt := (repTypicalSet_and_leftMedian_iff_counts hLr hC hξ Y).mp ⟨hY, hmed⟩
  have hC_pos : 0 < C := by linarith
  let DR : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ X i ≠ Y i ∧ ξ < X i
  let DL : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ X i ≠ Y i ∧ X i < ξ
  have hR_le : typicalHammingNeedRight L C r n X ξ ≤ DR.card := by
    rw [typicalHammingNeedRight_def]
    refine sup_sub_card_le_of_union _ _ _ DR (fun κ hκ ↦ (hcnt κ hκ).1) fun κ _ i hYi ↦ ?_
    by_cases hXi : X i ≤ ξ + (κ : ℝ) * C / (L * (n : ℝ))
    · exact Or.inl hXi
    · rw [not_le] at hXi
      have hδ : 0 ≤ (κ : ℝ) * C / (L * (n : ℝ)) := by positivity
      exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨by linarith, by linarith⟩⟩)
  have hL_le : typicalHammingNeedLeft L C r n X ξ ≤ DL.card := by
    rw [typicalHammingNeedLeft_def]
    refine sup_sub_card_le_of_union _ _ _ DL (fun κ hκ ↦ (hcnt κ hκ).2) fun κ _ i hYi ↦ ?_
    by_cases hXi : ξ - (κ : ℝ) * C / (L * (n : ℝ)) ≤ X i
    · exact Or.inl hXi
    · rw [not_le] at hXi
      have hδ : 0 ≤ (κ : ℝ) * C / (L * (n : ℝ)) := by positivity
      exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨by linarith, by linarith⟩⟩)
  have hdisj : Disjoint DR DL := by
    rw [Finset.disjoint_left]
    intro i hiR hiL
    rw [Finset.mem_filter] at hiR hiL
    linarith [hiR.2.2, hiL.2.2]
  have hunion : DR ∪ DL ⊆ Finset.univ.filter fun i : Fin n ↦ X i ≠ Y i := by
    intro i hi
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hi
    rw [Finset.mem_filter]
    rcases hi with ⟨_, hne, _⟩ | ⟨_, hne, _⟩ <;> exact ⟨Finset.mem_univ i, hne⟩
  have hdist_eq : (Finset.univ.filter fun i : Fin n ↦ X i ≠ Y i).card = hammingDist X Y := rfl
  have hsum : DR.card + DL.card ≤ hammingDist X Y := by
    rw [← Finset.card_union_of_disjoint hdisj, ← hdist_eq]
    exact Finset.card_le_card hunion
  rw [typicalHamming_def]
  omega

private lemma greedyOutput_mem_and_dist {L R r C : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hLr : L * r ≤ 1 / 2) (hC : 1 / 2 < C) (X : Fin n → ℝ) {ξ : ℝ}
    (hξ : ξ ∈ Set.Icc (-R - r / 2) (R + r / 2)) :
    typicalHammingGreedyOutput L R r C n X ξ ∈ repTypicalSet L R r C n ∧
      leftMedian (typicalHammingGreedyOutput L R r C n X ξ) = ξ ∧
      hammingDist X (typicalHammingGreedyOutput L R r C n X ξ) =
        typicalHamming L R r C n X ξ := by
  let π : Equiv.Perm (Fin n) := Tuple.sort X
  let a := typicalHammingNeedRight L C r n X ξ
  let b := typicalHammingNeedLeft L C r n X ξ
  let Y : Fin n → ℝ := fun j ↦ if j.1 < b ∨ n - a ≤ j.1 then ξ else X (π j)
  let X' := typicalHammingGreedyOutput L R r C n X ξ
  have hX'i : ∀ i : Fin n, X' i = Y (π.symm i) := fun i ↦ by
    simp [X', Y, typicalHammingGreedyOutput_def, π, a, b]
  have ha_le : a ≤ (Finset.univ.filter fun i : Fin n ↦ ξ < X i).card :=
    needRight_le_card_gt hL hLr hC X ξ
  have hb_le : b ≤ (Finset.univ.filter fun i : Fin n ↦ X i < ξ).card :=
    needLeft_le_card_lt hL hLr hC X ξ
  have hsort : Monotone (X ∘ π) := Tuple.monotone_sort X
  have hcL_eq : (Finset.univ.filter fun i : Fin n ↦ X i < ξ).card =
      (Finset.univ.filter fun j : Fin n ↦ (X ∘ π) j < ξ).card :=
    Finset.card_equiv π.symm fun i ↦ by simp
  have hcR_eq : (Finset.univ.filter fun i : Fin n ↦ ξ < X i).card =
      (Finset.univ.filter fun j : Fin n ↦ ξ < (X ∘ π) j).card :=
    Finset.card_equiv π.symm fun i ↦ by simp
  have hc_sum : (Finset.univ.filter fun i : Fin n ↦ X i < ξ).card +
      (Finset.univ.filter fun i : Fin n ↦ ξ < X i).card ≤ n := by
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ X i < ξ)
        (Finset.univ.filter fun i : Fin n ↦ ξ < X i) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      rw [Finset.mem_filter] at hi1 hi2
      linarith [hi1.2, hi2.2]
    rw [← Finset.card_union_of_disjoint hdisj]
    simpa [Fintype.card_fin] using
      Finset.card_le_univ ((Finset.univ.filter fun i : Fin n ↦ X i < ξ) ∪
        (Finset.univ.filter fun i : Fin n ↦ ξ < X i))
  have hab_le_n : b + a ≤ n := by omega
  have ha_le_n : a ≤ n := by omega
  have hb_le_n : b ≤ n := by omega
  have hdist : hammingDist X X' = a + b := by
    have hcard_eq : hammingDist X X' =
        (Finset.univ.filter fun j : Fin n ↦ X (π j) ≠ Y j).card := by
      rw [hammingDist]
      refine Finset.card_equiv π.symm fun i ↦ ?_
      simp [hX'i i]
    have hfilt_eq : (Finset.univ.filter fun j : Fin n ↦ X (π j) ≠ Y j) =
        Finset.univ.filter fun j : Fin n ↦ j.1 < b ∨ n - a ≤ j.1 := by
      ext j
      rw [Finset.mem_filter, Finset.mem_filter]
      refine and_congr_right fun _ ↦ ?_
      dsimp only [Y]
      split_ifs with hj
      · simp only [hj, iff_true]
        rcases hj with hjL | hjR
        · exact ne_of_lt (monotone_of_lt_card hsort (fun hxy h ↦ lt_of_le_of_lt hxy h)
            (hcL_eq ▸ Nat.lt_of_lt_of_le hjL hb_le))
        · exact ne_of_gt (monotone_of_sub_le_card hsort (fun hxy h ↦ lt_of_lt_of_le h hxy)
            (by omega))
      · exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h hj⟩
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin n ↦ j.1 < b)
        (Finset.univ.filter fun j : Fin n ↦ n - a ≤ j.1) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      rw [Finset.mem_filter] at hj1 hj2
      omega
    have hunion : (Finset.univ.filter fun j : Fin n ↦ j.1 < b ∨ n - a ≤ j.1) =
        (Finset.univ.filter fun j : Fin n ↦ j.1 < b) ∪
          (Finset.univ.filter fun j : Fin n ↦ n - a ≤ j.1) := by
      ext j; simp [Finset.mem_union]
    rw [hcard_eq, hfilt_eq, hunion, Finset.card_union_of_disjoint hdisj,
      card_filter_lt_val n b hb_le_n, card_filter_sub_le_val n a ha_le_n, add_comm]
  have hcnt : ∀ κ ≤ Nat.floor (L * (n : ℝ) * r / (2 * C)),
      (n - 1) / 2 + κ + 1 ≤
          (Finset.univ.filter fun i : Fin n ↦
            X' i ≤ ξ + (κ : ℝ) * C / (L * (n : ℝ))).card ∧
        n - (n - 1) / 2 + κ ≤
          (Finset.univ.filter fun i : Fin n ↦
            ξ - (κ : ℝ) * C / (L * (n : ℝ)) ≤ X' i).card := by
    intro κ hκ
    have hn_pos : 0 < n := NeZero.pos n
    have hC_pos : 0 < C := by linarith
    have h2K_lt : 2 * Nat.floor (L * (n : ℝ) * r / (2 * C)) < n :=
      two_mul_floor_lt_of_params hLr hC
    have hδ : 0 ≤ (κ : ℝ) * C / (L * (n : ℝ)) := by positivity
    refine ⟨?_, ?_⟩
    · have hperm : (Finset.univ.filter fun i : Fin n ↦
          X' i ≤ ξ + (κ : ℝ) * C / (L * (n : ℝ))).card =
          (Finset.univ.filter fun j : Fin n ↦
            Y j ≤ ξ + (κ : ℝ) * C / (L * (n : ℝ))).card :=
        Finset.card_equiv π.symm fun i ↦ by simp [hX'i i]
      rw [hperm]
      let mR := (Finset.univ.filter fun i : Fin n ↦
        X i ≤ ξ + (κ : ℝ) * C / (L * (n : ℝ))).card
      have hmR_eq : mR = (Finset.univ.filter fun j : Fin n ↦
          (X ∘ π) j ≤ ξ + (κ : ℝ) * C / (L * (n : ℝ))).card :=
        Finset.card_equiv π.symm fun i ↦ by simp
      have hmR_le_n : mR ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _
      have ha_req : (n - 1) / 2 + κ + 1 ≤ mR + a := by
        have hsup : ((n - 1) / 2 + κ + 1) - mR ≤ a :=
          Finset.le_sup (f := fun κ : ℕ ↦ ((n - 1) / 2 + κ + 1) -
            (Finset.univ.filter fun i : Fin n ↦ X i ≤ ξ + (κ : ℝ) * C / (L * (n : ℝ))).card)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hκ))
        omega
      refine card_ge_of_prefix_union_suffix hmR_le_n ha_le_n (by omega) ha_req fun j hj ↦ ?_
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hj
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ j, ?_⟩
      dsimp only [Y]
      rcases hj with ⟨_, hj1⟩ | ⟨_, hj2⟩
      · split_ifs
        · linarith
        · exact monotone_of_lt_card hsort (fun hxy h ↦ hxy.trans h) (hmR_eq ▸ hj1)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hj2) h]
        linarith
    · have hperm : (Finset.univ.filter fun i : Fin n ↦
          ξ - (κ : ℝ) * C / (L * (n : ℝ)) ≤ X' i).card =
          (Finset.univ.filter fun j : Fin n ↦
            ξ - (κ : ℝ) * C / (L * (n : ℝ)) ≤ Y j).card :=
        Finset.card_equiv π.symm fun i ↦ by simp [hX'i i]
      rw [hperm]
      let mL := (Finset.univ.filter fun i : Fin n ↦
        ξ - (κ : ℝ) * C / (L * (n : ℝ)) ≤ X i).card
      have hmL_eq : mL = (Finset.univ.filter fun j : Fin n ↦
          ξ - (κ : ℝ) * C / (L * (n : ℝ)) ≤ (X ∘ π) j).card :=
        Finset.card_equiv π.symm fun i ↦ by simp
      have hmL_le_n : mL ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _
      have hb_req : n - (n - 1) / 2 + κ ≤ b + mL := by
        have hsup : (n - (n - 1) / 2 + κ) - mL ≤ b :=
          Finset.le_sup (f := fun κ : ℕ ↦ (n - (n - 1) / 2 + κ) -
            (Finset.univ.filter fun i : Fin n ↦ ξ - (κ : ℝ) * C / (L * (n : ℝ)) ≤ X i).card)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hκ))
        omega
      refine card_ge_of_prefix_union_suffix hb_le_n hmL_le_n (by omega) hb_req fun j hj ↦ ?_
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hj
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ j, ?_⟩
      dsimp only [Y]
      rcases hj with ⟨_, hj1⟩ | ⟨_, hj2⟩
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hj1) h]
        linarith
      · split_ifs
        · linarith
        · exact monotone_of_sub_le_card hsort (fun hxy h ↦ h.trans hxy) (hmL_eq ▸ hj2)
  obtain ⟨hmem, hmed⟩ := (repTypicalSet_and_leftMedian_iff_counts hLr hC hξ X').mpr hcnt
  exact ⟨hmem, hmed, hdist⟩

/-- Optimality and `sInf` equivalence for `typicalHamming` and `typicalHammingGreedyOutput`
(`Claim 4.7` and `Lemma 4.1` / `Lemma 4.6`). -/
theorem typicalHamming_isMin {L R r C : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (_hR : 0 < R) (_hr : 0 < r) (hLr : L * r ≤ 1 / 2) (hC : 1 / 2 < C)
    (X : Fin n → ℝ) {ξ : ℝ} (hξ : ξ ∈ Set.Icc (-R - r / 2) (R + r / 2)) :
    (typicalHammingGreedyOutput L R r C n X ξ ∈ repTypicalSet L R r C n ∧
      leftMedian (typicalHammingGreedyOutput L R r C n X ξ) = ξ ∧
      hammingDist X (typicalHammingGreedyOutput L R r C n X ξ) =
        typicalHamming L R r C n X ξ) ∧
    (∀ Y ∈ repTypicalSet L R r C n, leftMedian Y = ξ →
      typicalHamming L R r C n X ξ ≤ hammingDist X Y) ∧
    typicalHamming L R r C n X ξ =
      sInf {k : ℕ | ∃ Y ∈ repTypicalSet L R r C n, leftMedian Y = ξ ∧ hammingDist X Y = k} ∧
    typicalHamming L R r C n X ξ ≤ n := by
  have hgreedy := greedyOutput_mem_and_dist hL hLr hC X hξ
  have hmin : ∀ Y ∈ repTypicalSet L R r C n, leftMedian Y = ξ →
      typicalHamming L R r C n X ξ ≤ hammingDist X Y :=
    fun Y hY hmed ↦ typicalHamming_le_hammingDist hL hLr hC X hξ hY hmed
  have hsInf : typicalHamming L R r C n X ξ =
      sInf {k : ℕ | ∃ Y ∈ repTypicalSet L R r C n, leftMedian Y = ξ ∧ hammingDist X Y = k} := by
    refine le_antisymm ?_ ?_
    · refine le_csInf ⟨typicalHamming L R r C n X ξ,
        ⟨typicalHammingGreedyOutput L R r C n X ξ, hgreedy.1, hgreedy.2.1, hgreedy.2.2⟩⟩ ?_
      rintro k ⟨Y, hY, hmed, rfl⟩
      exact hmin Y hY hmed
    · exact Nat.sInf_le ⟨typicalHammingGreedyOutput L R r C n X ξ,
        hgreedy.1, hgreedy.2.1, hgreedy.2.2⟩
  have hle_n : typicalHamming L R r C n X ξ ≤ n := by
    rw [← hgreedy.2.2]
    simpa [Fintype.card_fin] using (hammingDist_le_card_fintype :
      hammingDist X (typicalHammingGreedyOutput L R r C n X ξ) ≤ _)
  exact ⟨hgreedy, hmin, hsInf, hle_n⟩

end GreedyTypicalHamming

/-! ### Anchor Points and Piecewise Constancy (`Claim 4.8`) -/

section AnchorPoints

/-- Ordered list of anchor points associated to a sample `X : Fin n → ℝ`: the interval endpoints
`-R - r / 2`, `R + r / 2`, the sample points `X i`, and the symmetric shifts
`X i ± κ * C / (L * n)` for `1 ≤ κ ≤ ⌊L * n * r / (2 * C)⌋`. -/
noncomputable def anchorPointList (L R r C : ℝ) (n : ℕ) (X : Fin n → ℝ) : List ℝ :=
  let K := Nat.floor (L * (n : ℝ) * r / (2 * C))
  [-R - r / 2, R + r / 2] ++
    (List.finRange n).flatMap fun i ↦
      X i :: (List.range K).flatMap fun k ↦
        [X i + ((k + 1 : ℕ) : ℝ) * C / (L * (n : ℝ)),
         X i - ((k + 1 : ℕ) : ℝ) * C / (L * (n : ℝ))]

/-- Unfolding formula for `anchorPointList`. -/
lemma anchorPointList_def (L R r C : ℝ) (n : ℕ) (X : Fin n → ℝ) :
    anchorPointList L R r C n X =
      [-R - r / 2, R + r / 2] ++
        (List.finRange n).flatMap fun i ↦
          X i :: (List.range (Nat.floor (L * (n : ℝ) * r / (2 * C)))).flatMap fun k ↦
            [X i + ((k + 1 : ℕ) : ℝ) * C / (L * (n : ℝ)),
             X i - ((k + 1 : ℕ) : ℝ) * C / (L * (n : ℝ))] := by
  rw [anchorPointList]

/-- Finite set of anchor points `anchorPointSet L R r C n X` (`ℙ` in `MainAlgorithm.tex`). -/
noncomputable def anchorPointSet (L R r C : ℝ) (n : ℕ) (X : Fin n → ℝ) : Finset ℝ :=
  (anchorPointList L R r C n X).toFinset

/-- Unfolding formula for `anchorPointSet`. -/
lemma anchorPointSet_def (L R r C : ℝ) (n : ℕ) (X : Fin n → ℝ) :
    anchorPointSet L R r C n X = (anchorPointList L R r C n X).toFinset := by
  rw [anchorPointSet]

private lemma anchorPointList_length (L R r C : ℝ) (n : ℕ) (X : Fin n → ℝ) :
    (anchorPointList L R r C n X).length =
      (2 * Nat.floor (L * (n : ℝ) * r / (2 * C)) + 1) * n + 2 := by
  let K := Nat.floor (L * (n : ℝ) * r / (2 * C))
  rw [anchorPointList_def, List.length_append, List.length_cons, List.length_cons,
    List.length_nil, List.length_flatMap]
  have hmap : ∀ i ∈ List.finRange n,
      (X i :: (List.range K).flatMap fun k ↦
        [X i + ((k + 1 : ℕ) : ℝ) * C / (L * (n : ℝ)),
         X i - ((k + 1 : ℕ) : ℝ) * C / (L * (n : ℝ))]).length = 2 * K + 1 := by
    intro i _
    rw [List.length_cons, List.length_flatMap]
    have hinner : ∀ k ∈ List.range K,
        [X i + ((k + 1 : ℕ) : ℝ) * C / (L * (n : ℝ)),
         X i - ((k + 1 : ℕ) : ℝ) * C / (L * (n : ℝ))].length = 2 := fun _ _ ↦ rfl
    rw [List.map_congr_left hinner, List.map_const', List.sum_replicate, smul_eq_mul,
      List.length_range]
    ring
  rw [List.map_congr_left hmap, List.map_const', List.sum_replicate, smul_eq_mul,
    List.length_finRange]
  ring

private lemma neg_endpoint_mem_anchorPointSet (L R r C : ℝ) (n : ℕ) (X : Fin n → ℝ) :
    -R - r / 2 ∈ anchorPointSet L R r C n X := by
  rw [anchorPointSet_def, List.mem_toFinset, anchorPointList_def]; simp

private lemma pos_endpoint_mem_anchorPointSet (L R r C : ℝ) (n : ℕ) (X : Fin n → ℝ) :
    R + r / 2 ∈ anchorPointSet L R r C n X := by
  rw [anchorPointSet_def, List.mem_toFinset, anchorPointList_def]; simp

private lemma add_shift_mem_anchorPointSet (L R r C : ℝ) (n : ℕ) (X : Fin n → ℝ) (i : Fin n)
    {κ : ℕ} (hκ : κ ≤ Nat.floor (L * (n : ℝ) * r / (2 * C))) :
    X i + (κ : ℝ) * C / (L * (n : ℝ)) ∈ anchorPointSet L R r C n X := by
  rw [anchorPointSet_def, List.mem_toFinset, anchorPointList_def, List.mem_append]
  refine Or.inr (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩)
  by_cases hκ0 : κ = 0
  · subst hκ0; simp
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hκ0
    refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr (by omega), ?_⟩)
    simp

private lemma sub_shift_mem_anchorPointSet (L R r C : ℝ) (n : ℕ) (X : Fin n → ℝ) (i : Fin n)
    {κ : ℕ} (hκ : κ ≤ Nat.floor (L * (n : ℝ) * r / (2 * C))) :
    X i - (κ : ℝ) * C / (L * (n : ℝ)) ∈ anchorPointSet L R r C n X := by
  rw [anchorPointSet_def, List.mem_toFinset, anchorPointList_def, List.mem_append]
  refine Or.inr (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩)
  by_cases hκ0 : κ = 0
  · subst hκ0; simp
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hκ0
    refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr (by omega), ?_⟩)
    simp

/-- Cardinality bound on `anchorPointSet`: at most `(2 * ⌊L * n * r / (2 * C)⌋ + 1) * n + 2`. -/
theorem anchorPointSet_card_le (L R r C : ℝ) (n : ℕ) (X : Fin n → ℝ) :
    (anchorPointSet L R r C n X).card ≤
      (2 * Nat.floor (L * (n : ℝ) * r / (2 * C)) + 1) * n + 2 := by
  rw [anchorPointSet_def, ← anchorPointList_length L R r C n X]
  exact List.toFinset_card_le _

/-- Quadratic cardinality bound `(anchorPointSet L R r C n X).card ≤ 3 * n ^ 2` when
`L * r ≤ 1 / 2`, `1 / 2 < C`, and `1 ≤ n`. -/
theorem anchorPointSet_card_le_three_sq {L R r C : ℝ} {n : ℕ} [NeZero n]
    (hLr : L * r ≤ 1 / 2) (hC : 1 / 2 < C) (X : Fin n → ℝ) :
    (anchorPointSet L R r C n X).card ≤ 3 * n ^ 2 := by
  have hn : 1 ≤ n := NeZero.pos n
  have h2K : 2 * Nat.floor (L * (n : ℝ) * r / (2 * C)) < n :=
    two_mul_floor_lt_of_params hLr hC
  have h1 : (2 * Nat.floor (L * (n : ℝ) * r / (2 * C)) + 1) * n + 2 ≤ n * n + 2 := by
    have hle : 2 * Nat.floor (L * (n : ℝ) * r / (2 * C)) + 1 ≤ n := by omega
    nlinarith
  have h2 : n * n + 2 ≤ 3 * n ^ 2 := by nlinarith
  exact (anchorPointSet_card_le L R r C n X).trans (h1.trans h2)

/-- Piecewise constancy of `typicalHamming` on anchor-free intervals (`Claim 4.8`):
if `ξ₁` and `ξ₂` lie on the same side of every anchor point in
`anchorPointSet L R r C n X`, then `typicalHamming L R r C n X ξ₁ = typicalHamming L R r C n X ξ₂`.
-/
theorem typicalHamming_eq_on_anchorFree_interval {L R r C : ℝ} {n : ℕ}
    (X : Fin n → ℝ) {ξ₁ ξ₂ : ℝ}
    (_hξ₁ : ξ₁ ∈ Set.Icc (-R - r / 2) (R + r / 2))
    (_hξ₂ : ξ₂ ∈ Set.Icc (-R - r / 2) (R + r / 2))
    (hfree : ∀ p ∈ anchorPointSet L R r C n X, (p ≤ ξ₁ ↔ p ≤ ξ₂) ∧ (ξ₁ ≤ p ↔ ξ₂ ≤ p)) :
    typicalHamming L R r C n X ξ₁ = typicalHamming L R r C n X ξ₂ := by
  have hR : typicalHammingNeedRight L C r n X ξ₁ = typicalHammingNeedRight L C r n X ξ₂ := by
    rw [typicalHammingNeedRight_def, typicalHammingNeedRight_def]
    refine sup_range_sub_card_congr _ _ _ fun κ hκ i ↦ ?_
    simpa [sub_le_iff_le_add] using (hfree _ (sub_shift_mem_anchorPointSet L R r C n X i hκ)).1
  have hL : typicalHammingNeedLeft L C r n X ξ₁ = typicalHammingNeedLeft L C r n X ξ₂ := by
    rw [typicalHammingNeedLeft_def, typicalHammingNeedLeft_def]
    refine sup_range_sub_card_congr _ _ _ fun κ hκ i ↦ ?_
    simpa [sub_le_iff_le_add] using (hfree _ (add_shift_mem_anchorPointSet L R r C n X i hκ)).2
  rw [typicalHamming_def, typicalHamming_def, hR, hL]

end AnchorPoints

/-! ### Exact Finite Anchor Formula and Joint Measurability -/

section AnchorInfAndMeasurability

/-- Right-hand limit `lim_{ξ → p^+} typicalHamming(X, ξ)`, replacing the left-side condition
`p - c ≤ X i` by the strict inequality `p - c < X i`. -/
noncomputable def typicalHammingRightLim (L C r : ℝ) (n : ℕ) (X : Fin n → ℝ) (p : ℝ) : ℕ :=
  let K := Nat.floor (L * (n : ℝ) * r / (2 * C))
  let ℓ := (n - 1) / 2
  typicalHammingNeedRight L C r n X p +
    Finset.sup (Finset.range (K + 1)) fun κ ↦
      (n - ℓ + κ) - (Finset.univ.filter fun i : Fin n ↦
        p - (κ : ℝ) * C / (L * (n : ℝ)) < X i).card

/-- Unfolding formula for `typicalHammingRightLim`. -/
lemma typicalHammingRightLim_def (L C r : ℝ) (n : ℕ) (X : Fin n → ℝ) (p : ℝ) :
    typicalHammingRightLim L C r n X p =
      typicalHammingNeedRight L C r n X p +
        Finset.sup (Finset.range (Nat.floor (L * (n : ℝ) * r / (2 * C)) + 1)) fun κ ↦
          (n - (n - 1) / 2 + κ) - (Finset.univ.filter fun i : Fin n ↦
            p - (κ : ℝ) * C / (L * (n : ℝ)) < X i).card := by
  rw [typicalHammingRightLim]

/-- Left-hand limit `lim_{ξ → p^-} typicalHamming(X, ξ)`, replacing the right-side condition
`X i ≤ p + c` by the strict inequality `X i < p + c`. -/
noncomputable def typicalHammingLeftLim (L C r : ℝ) (n : ℕ) (X : Fin n → ℝ) (p : ℝ) : ℕ :=
  let K := Nat.floor (L * (n : ℝ) * r / (2 * C))
  let ℓ := (n - 1) / 2
  (Finset.sup (Finset.range (K + 1)) fun κ ↦
    (ℓ + κ + 1) - (Finset.univ.filter fun i : Fin n ↦
      X i < p + (κ : ℝ) * C / (L * (n : ℝ))).card) +
    typicalHammingNeedLeft L C r n X p

/-- Unfolding formula for `typicalHammingLeftLim`. -/
lemma typicalHammingLeftLim_def (L C r : ℝ) (n : ℕ) (X : Fin n → ℝ) (p : ℝ) :
    typicalHammingLeftLim L C r n X p =
      (Finset.sup (Finset.range (Nat.floor (L * (n : ℝ) * r / (2 * C)) + 1)) fun κ ↦
        ((n - 1) / 2 + κ + 1) - (Finset.univ.filter fun i : Fin n ↦
          X i < p + (κ : ℝ) * C / (L * (n : ℝ))).card) +
        typicalHammingNeedLeft L C r n X p := by
  rw [typicalHammingLeftLim]

/-- Finite index type parametrizing all candidate anchor points for sample size `n` and spacing
cutoff `K`: the two endpoints `±(R + r / 2)` and the signed shifts `(i, κ, sgn)`. -/
inductive AnchorIdx (n K : ℕ) : Type
  | leftEnd : AnchorIdx n K
  | rightEnd : AnchorIdx n K
  | shift (i : Fin n) (κ : Fin (K + 1)) (sgn : Bool) : AnchorIdx n K
  deriving DecidableEq

instance (n K : ℕ) : Nonempty (AnchorIdx n K) := ⟨.leftEnd⟩

instance (n K : ℕ) : Fintype (AnchorIdx n K) :=
  Fintype.ofEquiv (Unit ⊕ Unit ⊕ (Fin n × Fin (K + 1) × Bool))
    { toFun := fun
        | .inl () => .leftEnd
        | .inr (.inl ()) => .rightEnd
        | .inr (.inr (i, κ, s)) => .shift i κ s
      invFun := fun
        | .leftEnd => .inl ()
        | .rightEnd => .inr (.inl ())
        | .shift i κ s => .inr (.inr (i, κ, s))
      left_inv := by rintro (⟨⟩ | ⟨⟨⟩ | ⟨i, κ, s⟩⟩) <;> rfl
      right_inv := by rintro (⟨⟩ | ⟨⟩ | ⟨i, κ, s⟩) <;> rfl }

/-- Anchor point value in `ℝ` corresponding to index `idx`. -/
noncomputable def anchorVal (L R r C : ℝ) (n : ℕ) (X : Fin n → ℝ)
    (idx : AnchorIdx n (Nat.floor (L * (n : ℝ) * r / (2 * C)))) : ℝ :=
  match idx with
  | .leftEnd => -R - r / 2
  | .rightEnd => R + r / 2
  | .shift i κ true => X i + (κ.1 : ℝ) * C / (L * (n : ℝ))
  | .shift i κ false => X i - (κ.1 : ℝ) * C / (L * (n : ℝ))

/-- Candidate exponent contribution at anchor index `idx`, taking the minimum over the point
evaluation (`p ∈ [-R - r/2, R + r/2]`), the right limit (`p ∈ [-R - r/2, R + r/2)`), and the
left limit (`p ∈ (-R - r/2, R + r/2]`), falling back to the valid left-endpoint value outside
those intervals. -/
noncomputable def anchorCandExponent (L R r C ε : ℝ) (n : ℕ) (X : Fin n → ℝ) (ω : ℝ)
    (idx : AnchorIdx n (Nat.floor (L * (n : ℝ) * r / (2 * C)))) : ℝ :=
  let p := anchorVal L R r C n X idx
  let f := fun (d : ℕ) (ξ : ℝ) ↦
    (ε / 2) * (d : ℝ) -
      (ε / 4) * min ((L * (n : ℝ) / (3 * C)) * |ξ - ω|) (L * r * (n : ℝ) / (2 * C))
  let base := f (typicalHamming L R r C n X (-R - r / 2)) (-R - r / 2)
  min (if p ∈ Set.Icc (-R - r / 2) (R + r / 2) then f (typicalHamming L R r C n X p) p else base)
    (min (if p ∈ Set.Ico (-R - r / 2) (R + r / 2) then
          f (typicalHammingRightLim L C r n X p) p else base)
      (if p ∈ Set.Ioc (-R - r / 2) (R + r / 2) then
        f (typicalHammingLeftLim L C r n X p) p else base))

/-- Unfolding formula for `anchorCandExponent`. -/
lemma anchorCandExponent_def (L R r C ε : ℝ) (n : ℕ) (X : Fin n → ℝ) (ω : ℝ)
    (idx : AnchorIdx n (Nat.floor (L * (n : ℝ) * r / (2 * C)))) :
    anchorCandExponent L R r C ε n X ω idx =
      let p := anchorVal L R r C n X idx
      let f := fun (d : ℕ) (ξ : ℝ) ↦
        (ε / 2) * (d : ℝ) -
          (ε / 4) * min ((L * (n : ℝ) / (3 * C)) * |ξ - ω|) (L * r * (n : ℝ) / (2 * C))
      let base := f (typicalHamming L R r C n X (-R - r / 2)) (-R - r / 2)
      min (if p ∈ Set.Icc (-R - r / 2) (R + r / 2) then
            f (typicalHamming L R r C n X p) p else base)
        (min (if p ∈ Set.Ico (-R - r / 2) (R + r / 2) then
              f (typicalHammingRightLim L C r n X p) p else base)
          (if p ∈ Set.Ioc (-R - r / 2) (R + r / 2) then
            f (typicalHammingLeftLim L C r n X p) p else base)) := by
  rw [anchorCandExponent]

private lemma exists_anchorIdx_of_mem_anchorPointSet {L R r C : ℝ} {n : ℕ} (X : Fin n → ℝ)
    {p : ℝ} (hp : p ∈ anchorPointSet L R r C n X) :
    ∃ idx : AnchorIdx n (Nat.floor (L * (n : ℝ) * r / (2 * C))),
      anchorVal L R r C n X idx = p := by
  rw [anchorPointSet_def, List.mem_toFinset, anchorPointList_def, List.mem_append] at hp
  rcases hp with hp_end | hp_shift
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_end
    rcases hp_end with rfl | rfl
    · exact ⟨.leftEnd, rfl⟩
    · exact ⟨.rightEnd, rfl⟩
  · rw [List.mem_flatMap] at hp_shift
    rcases hp_shift with ⟨i, _, hi⟩
    rw [List.mem_cons] at hi
    rcases hi with rfl | hi_k
    · exact ⟨.shift i 0 true, by simp [anchorVal]⟩
    · rw [List.mem_flatMap] at hi_k
      rcases hi_k with ⟨k, hk, hmem⟩
      rw [List.mem_range] at hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact ⟨.shift i ⟨k + 1, by omega⟩ true, rfl⟩
      · exact ⟨.shift i ⟨k + 1, by omega⟩ false, rfl⟩

private lemma scoreFn_ge_neg_cap {slope cap ε ω : ℝ} (hε : 0 ≤ ε) (d : ℕ) (ξ : ℝ) :
    -(ε / 4) * cap ≤ (ε / 2) * (d : ℝ) - (ε / 4) * min (slope * |ξ - ω|) cap := by
  have h1 : 0 ≤ (ε / 2) * (d : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have h2 : (ε / 4) * min (slope * |ξ - ω|) cap ≤ (ε / 4) * cap :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
  linarith

private lemma unnormalizedExponent_eq_iInf_Icc {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hR : 0 < R) (hr : 0 < r) (hLr : L * r ≤ 1 / 2) (hC : 1 / 2 < C)
    (hε : 0 ≤ ε) (X : Fin n → ℝ) (ω : ℝ) :
    unnormalizedExponent L R r C ε n X ω =
      ⨅ ξ : Set.Icc (-R - r / 2) (R + r / 2),
        (ε / 2) * (typicalHamming L R r C n X ξ.1 : ℝ) -
          (ε / 4) * min ((L * (n : ℝ) / (3 * C)) * |ξ.1 - ω|) (L * r * (n : ℝ) / (2 * C)) := by
  have hC_pos : 0 < C := by linarith
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-R - r / 2) (R + r / 2) := ⟨by linarith, by linarith⟩
  have _ : Nonempty (Set.Icc (-R - r / 2) (R + r / 2)) := ⟨⟨0, h0_mem⟩⟩
  have _ : Nonempty {X' : Fin n → ℝ // X' ∈ repTypicalSet L R r C n} :=
    ⟨⟨0, zero_mem_repTypicalSet hL hR hr hC_pos n⟩⟩
  let f : ℕ → ℝ → ℝ := fun d ξ ↦
    (ε / 2) * (d : ℝ) -
      (ε / 4) * min ((L * (n : ℝ) / (3 * C)) * |ξ - ω|) (L * r * (n : ℝ) / (2 * C))
  have hbdd_typ : BddBelow (Set.range fun X' : {X' : Fin n → ℝ // X' ∈ repTypicalSet L R r C n} ↦
      f (hammingDist X X'.1) (leftMedian X'.1)) :=
    ⟨-(ε / 4) * (L * r * (n : ℝ) / (2 * C)),
      by rintro _ ⟨X', rfl⟩; exact scoreFn_ge_neg_cap hε _ _⟩
  have hbdd_Icc : BddBelow (Set.range fun ξ : Set.Icc (-R - r / 2) (R + r / 2) ↦
      f (typicalHamming L R r C n X ξ.1) ξ.1) :=
    ⟨-(ε / 4) * (L * r * (n : ℝ) / (2 * C)),
      by rintro _ ⟨ξ, rfl⟩; exact scoreFn_ge_neg_cap hε _ _⟩
  rw [unnormalizedExponent_def]
  change (⨅ X' : {X' : Fin n → ℝ // X' ∈ repTypicalSet L R r C n},
      f (hammingDist X X'.1) (leftMedian X'.1)) =
    ⨅ ξ : Set.Icc (-R - r / 2) (R + r / 2), f (typicalHamming L R r C n X ξ.1) ξ.1
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun ξ ↦ ?_
    have hg := (typicalHamming_isMin hL hR hr hLr hC X ξ.2).1
    have hle := ciInf_le hbdd_typ ⟨typicalHammingGreedyOutput L R r C n X ξ.1, hg.1⟩
    simpa [hg.2.1, hg.2.2] using hle
  · refine le_ciInf fun X' ↦ ?_
    have hm_mem : leftMedian X'.1 ∈ Set.Icc (-R - r / 2) (R + r / 2) :=
      (mem_repTypicalSet_iff.mp X'.2).1
    have hmin := (typicalHamming_isMin hL hR hr hLr hC X hm_mem).2.1 X'.1 X'.2 rfl
    have hminR : (typicalHamming L R r C n X (leftMedian X'.1) : ℝ) ≤
        (hammingDist X X'.1 : ℝ) := by exact_mod_cast hmin
    have hmono : f (typicalHamming L R r C n X (leftMedian X'.1)) (leftMedian X'.1) ≤
        f (hammingDist X X'.1) (leftMedian X'.1) := by
      dsimp only [f]
      have hmul := mul_le_mul_of_nonneg_left hminR (by linarith : 0 ≤ ε / 2)
      linarith
    exact (ciInf_le hbdd_Icc ⟨leftMedian X'.1, hm_mem⟩).trans hmono

private lemma typicalHamming_eq_rightLim_on_anchorFree {L R r C : ℝ} {n : ℕ}
    (X : Fin n → ℝ) {p q : ℝ} (hno : ∀ a ∈ anchorPointSet L R r C n X, ¬ (p < a ∧ a < q))
    {ξ : ℝ} (hξ : ξ ∈ Set.Ioo p q) :
    typicalHamming L R r C n X ξ = typicalHammingRightLim L C r n X p := by
  have hR : typicalHammingNeedRight L C r n X ξ = typicalHammingNeedRight L C r n X p := by
    rw [typicalHammingNeedRight_def, typicalHammingNeedRight_def]
    refine sup_range_sub_card_congr _ _ _ fun κ hκ i ↦ ?_
    have hnot := hno _ (sub_shift_mem_anchorPointSet L R r C n X i hκ)
    constructor <;> intro h
    · by_contra hgt
      exact hnot ⟨by linarith [not_le.mp hgt], by linarith [hξ.2]⟩
    · linarith [hξ.1]
  have hL : typicalHammingNeedLeft L C r n X ξ =
      Finset.sup (Finset.range (Nat.floor (L * (n : ℝ) * r / (2 * C)) + 1)) fun κ ↦
        (n - (n - 1) / 2 + κ) - (Finset.univ.filter fun i : Fin n ↦
          p - (κ : ℝ) * C / (L * (n : ℝ)) < X i).card := by
    rw [typicalHammingNeedLeft_def]
    refine sup_range_sub_card_congr _ _ _ fun κ hκ i ↦ ?_
    have hnot := hno _ (add_shift_mem_anchorPointSet L R r C n X i hκ)
    constructor <;> intro h
    · linarith [hξ.1]
    · by_contra hlt
      exact hnot ⟨by linarith, by linarith [not_le.mp hlt, hξ.2]⟩
  rw [typicalHamming_def, typicalHammingRightLim_def, hR, hL]

private lemma typicalHamming_eq_leftLim_on_anchorFree {L R r C : ℝ} {n : ℕ}
    (X : Fin n → ℝ) {p q : ℝ} (hno : ∀ a ∈ anchorPointSet L R r C n X, ¬ (p < a ∧ a < q))
    {ξ : ℝ} (hξ : ξ ∈ Set.Ioo p q) :
    typicalHamming L R r C n X ξ = typicalHammingLeftLim L C r n X q := by
  have hR : typicalHammingNeedRight L C r n X ξ =
      Finset.sup (Finset.range (Nat.floor (L * (n : ℝ) * r / (2 * C)) + 1)) fun κ ↦
        ((n - 1) / 2 + κ + 1) - (Finset.univ.filter fun i : Fin n ↦
          X i < q + (κ : ℝ) * C / (L * (n : ℝ))).card := by
    rw [typicalHammingNeedRight_def]
    refine sup_range_sub_card_congr _ _ _ fun κ hκ i ↦ ?_
    have hnot := hno _ (sub_shift_mem_anchorPointSet L R r C n X i hκ)
    constructor <;> intro h
    · linarith [hξ.2]
    · by_contra hgt
      exact hnot ⟨by linarith [not_le.mp hgt, hξ.1], by linarith⟩
  have hL : typicalHammingNeedLeft L C r n X ξ = typicalHammingNeedLeft L C r n X q := by
    rw [typicalHammingNeedLeft_def, typicalHammingNeedLeft_def]
    refine sup_range_sub_card_congr _ _ _ fun κ hκ i ↦ ?_
    have hnot := hno _ (add_shift_mem_anchorPointSet L R r C n X i hκ)
    constructor <;> intro h
    · by_contra hlt
      exact hnot ⟨by linarith [hξ.1], by linarith [not_le.mp hlt]⟩
    · linarith [hξ.2]
  rw [typicalHamming_def, typicalHammingLeftLim_def, hR, hL]

private lemma scoreFn_interval_min_le {slope cap ε : ℝ} (hslope : 0 ≤ slope) (hε : 0 ≤ ε)
    {pL ξ pR ω : ℝ} (hL : pL ≤ ξ) (hR : ξ ≤ pR) (d : ℕ) :
    min ((ε / 2) * (d : ℝ) - (ε / 4) * min (slope * |pL - ω|) cap)
        ((ε / 2) * (d : ℝ) - (ε / 4) * min (slope * |pR - ω|) cap) ≤
      (ε / 2) * (d : ℝ) - (ε / 4) * min (slope * |ξ - ω|) cap := by
  have habs : |ξ - ω| ≤ max |pL - ω| |pR - ω| := by
    rcases le_total ω ξ with hω | hω
    · refine le_max_of_le_right ?_
      rw [abs_of_nonneg (sub_nonneg.mpr hω)]
      exact le_trans (by linarith) (le_abs_self (pR - ω))
    · refine le_max_of_le_left ?_
      rw [abs_of_nonpos (sub_nonpos.mpr hω)]
      exact le_trans (by linarith) (neg_le_abs (pL - ω))
  rcases le_total |pL - ω| |pR - ω| with h | h
  · have hle : |ξ - ω| ≤ |pR - ω| := habs.trans (max_le h le_rfl)
    have hmin : min (slope * |ξ - ω|) cap ≤ min (slope * |pR - ω|) cap :=
      min_le_min (mul_le_mul_of_nonneg_left hle hslope) le_rfl
    have hmul := mul_le_mul_of_nonneg_left hmin (by linarith : 0 ≤ ε / 4)
    exact min_le_of_right_le (by linarith)
  · have hle : |ξ - ω| ≤ |pL - ω| := habs.trans (max_le le_rfl h)
    have hmin : min (slope * |ξ - ω|) cap ≤ min (slope * |pL - ω|) cap :=
      min_le_min (mul_le_mul_of_nonneg_left hle hslope) le_rfl
    have hmul := mul_le_mul_of_nonneg_left hmin (by linarith : 0 ≤ ε / 4)
    exact min_le_of_left_le (by linarith)

private lemma scoreFn_diff_le (slope cap ε ω : ℝ) (hslope : 0 ≤ slope) (hε : 0 ≤ ε)
    (d : ℕ) (p q : ℝ) :
    ((ε / 2) * (d : ℝ) - (ε / 4) * min (slope * |p - ω|) cap) -
        ((ε / 2) * (d : ℝ) - (ε / 4) * min (slope * |q - ω|) cap) ≤
      (ε / 4) * (slope * |p - q|) := by
  have htri : |q - ω| ≤ |p - ω| + |p - q| := by
    have heq : q - ω = (p - ω) + (q - p) := by ring
    rw [heq, abs_sub_comm p q]
    exact abs_add_le _ _
  have hmin : min (slope * |q - ω|) cap ≤ min (slope * |p - ω|) cap + slope * |p - q| := by
    have h1 : min (slope * |q - ω|) cap ≤ slope * |q - ω| := min_le_left _ _
    have h2 : min (slope * |q - ω|) cap ≤ cap := min_le_right _ _
    rcases le_total (slope * |p - ω|) cap with hc | hc
    · rw [min_eq_left hc]; exact h1.trans (by nlinarith)
    · rw [min_eq_right hc]
      exact h2.trans (le_add_of_nonneg_right (mul_nonneg hslope (abs_nonneg _)))
  have hmul := mul_le_mul_of_nonneg_left hmin (by linarith : 0 ≤ ε / 4)
  linarith

private lemma le_scoreFn_at_endpoint_of_Ioo {slope cap ε ω u : ℝ} (hslope : 0 ≤ slope)
    (hε : 0 ≤ ε) {a b z : ℝ} (hab : a < b) (hz : z = a ∨ z = b) (d : ℕ)
    (hle : ∀ ξ ∈ Set.Ioo a b, u ≤ (ε / 2) * (d : ℝ) - (ε / 4) * min (slope * |ξ - ω|) cap) :
    u ≤ (ε / 2) * (d : ℝ) - (ε / 4) * min (slope * |z - ω|) cap := by
  by_contra hlt
  rw [not_le] at hlt
  let gap := u - ((ε / 2) * (d : ℝ) - (ε / 4) * min (slope * |z - ω|) cap)
  have hgap : 0 < gap := sub_pos.mpr hlt
  let δ := min ((b - a) / 2) (gap / (2 * ((ε / 4) * slope + 1)))
  have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hgap (by positivity))
  have hδ_lt : δ < b - a := (min_le_left _ _).trans_lt (by linarith)
  have hden : 0 < (ε / 4) * slope + 1 := by positivity
  have h3 : (ε / 4) * (slope * δ) ≤ gap / 2 := by
    have hδ_le : δ ≤ gap / (2 * ((ε / 4) * slope + 1)) := min_le_right _ _
    have hm1 : (ε / 4) * slope * δ ≤ ((ε / 4) * slope + 1) * δ := by nlinarith [hδ_pos.le]
    have hm2 : ((ε / 4) * slope + 1) * δ ≤
        ((ε / 4) * slope + 1) * (gap / (2 * ((ε / 4) * slope + 1))) :=
      mul_le_mul_of_nonneg_left hδ_le hden.le
    have heq : ((ε / 4) * slope + 1) * (gap / (2 * ((ε / 4) * slope + 1))) = gap / 2 := by
      field_simp [hden.ne']
    linarith
  dsimp only [gap] at h3
  rcases hz with hz | hz
  · have h1 := hle (a + δ) ⟨by linarith, by linarith⟩
    have h2 := scoreFn_diff_le slope cap ε ω hslope hε d (a + δ) z
    rw [show |a + δ - z| = δ from by rw [hz, add_sub_cancel_left, abs_of_pos hδ_pos]] at h2
    linarith
  · have h1 := hle (b - δ) ⟨by linarith, by linarith⟩
    have h2 := scoreFn_diff_le slope cap ε ω hslope hε d (b - δ) z
    rw [show |b - δ - z| = δ from by
      rw [hz, show b - δ - b = -δ by ring, abs_neg, abs_of_pos hδ_pos]] at h2
    linarith

/-- Exact finite anchor-index minimum formula for `unnormalizedExponent`: evaluates
`typicalHamming` at in-range anchor points, `typicalHammingRightLim` at left-closed anchors,
and `typicalHammingLeftLim` at right-closed anchors. -/
theorem unnormalizedExponent_eq_anchorInf {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hR : 0 < R) (hr : 0 < r) (hLr : L * r ≤ 1 / 2) (hC : 1 / 2 < C)
    (hε : 0 ≤ ε) (X : Fin n → ℝ) (ω : ℝ) :
    unnormalizedExponent L R r C ε n X ω =
      (Finset.univ :
        Finset (AnchorIdx n (Nat.floor (L * (n : ℝ) * r / (2 * C))))).inf'
          Finset.univ_nonempty (anchorCandExponent L R r C ε n X ω) := by
  let a₀ : ℝ := -R - r / 2
  let b₀ : ℝ := R + r / 2
  let slope : ℝ := L * (n : ℝ) / (3 * C)
  let cap : ℝ := L * r * (n : ℝ) / (2 * C)
  let f : ℕ → ℝ → ℝ := fun d ξ ↦
    (ε / 2) * (d : ℝ) - (ε / 4) * min (slope * |ξ - ω|) cap
  have hC_pos : 0 < C := by linarith
  have hslope : 0 ≤ slope := by dsimp [slope]; positivity
  have ha₀_mem : a₀ ∈ Set.Icc a₀ b₀ := ⟨le_rfl, by dsimp [a₀, b₀]; linarith⟩
  have hb₀_mem : b₀ ∈ Set.Icc a₀ b₀ := ⟨by dsimp [a₀, b₀]; linarith, le_rfl⟩
  have _ : Nonempty (Set.Icc (-R - r / 2) (R + r / 2)) := ⟨⟨a₀, ha₀_mem⟩⟩
  have h_iInf := unnormalizedExponent_eq_iInf_Icc hL hR hr hLr hC hε X ω
  have hbdd_Icc : BddBelow (Set.range fun ξ : Set.Icc a₀ b₀ ↦
      f (typicalHamming L R r C n X ξ.1) ξ.1) :=
    ⟨-(ε / 4) * cap, by rintro _ ⟨ξ, rfl⟩; exact scoreFn_ge_neg_cap hε _ _⟩
  have hle_pt : ∀ {ξ : ℝ}, ξ ∈ Set.Icc a₀ b₀ →
      unnormalizedExponent L R r C ε n X ω ≤ f (typicalHamming L R r C n X ξ) ξ := by
    intro ξ hξ
    rw [h_iInf]
    exact ciInf_le hbdd_Icc ⟨ξ, hξ⟩
  let S : Finset ℝ := (anchorPointSet L R r C n X).filter (fun p ↦ a₀ ≤ p ∧ p ≤ b₀)
  have ha₀_S : a₀ ∈ S := Finset.mem_filter.mpr
    ⟨neg_endpoint_mem_anchorPointSet L R r C n X, ha₀_mem⟩
  have hb₀_S : b₀ ∈ S := Finset.mem_filter.mpr
    ⟨pos_endpoint_mem_anchorPointSet L R r C n X, hb₀_mem⟩
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' Finset.univ_nonempty _ fun idx _ ↦ ?_
    rw [anchorCandExponent_def]
    let p := anchorVal L R r C n X idx
    change min (if p ∈ Set.Icc a₀ b₀ then f (typicalHamming L R r C n X p) p
          else f (typicalHamming L R r C n X a₀) a₀)
        (min (if p ∈ Set.Ico a₀ b₀ then f (typicalHammingRightLim L C r n X p) p
            else f (typicalHamming L R r C n X a₀) a₀)
          (if p ∈ Set.Ioc a₀ b₀ then f (typicalHammingLeftLim L C r n X p) p
            else f (typicalHamming L R r C n X a₀) a₀)) ≥ _
    refine le_min ?_ (le_min ?_ ?_)
    · split_ifs with hp
      · exact hle_pt hp
      · exact hle_pt ha₀_mem
    · split_ifs with hp
      · let Sgt := S.filter (fun q ↦ p < q)
        have hSgt : Sgt.Nonempty := ⟨b₀, Finset.mem_filter.mpr ⟨hb₀_S, hp.2⟩⟩
        let q := Sgt.min' hSgt
        have hq_mem : q ∈ Sgt := Finset.min'_mem Sgt hSgt
        have hp_lt_q : p < q := (Finset.mem_filter.mp hq_mem).2
        have hq_le_b₀ : q ≤ b₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hq_mem).1).2.2
        have hno : ∀ a ∈ anchorPointSet L R r C n X, ¬ (p < a ∧ a < q) := by
          intro a ha ⟨hpa, haq⟩
          have haS : a ∈ S := Finset.mem_filter.mpr ⟨ha, ⟨hp.1.trans hpa.le, haq.le.trans hq_le_b₀⟩⟩
          have hle : q ≤ a := Finset.min'_le Sgt a (Finset.mem_filter.mpr ⟨haS, hpa⟩)
          linarith
        refine le_scoreFn_at_endpoint_of_Ioo hslope hε hp_lt_q (Or.inl rfl)
          (typicalHammingRightLim L C r n X p) fun ξ hξ ↦ ?_
        have h1 := hle_pt ⟨hp.1.trans hξ.1.le, hξ.2.le.trans hq_le_b₀⟩
        rwa [typicalHamming_eq_rightLim_on_anchorFree X hno hξ] at h1
      · exact hle_pt ha₀_mem
    · split_ifs with hp
      · let Slt := S.filter (fun q ↦ q < p)
        have hSlt : Slt.Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨ha₀_S, hp.1⟩⟩
        let q := Slt.max' hSlt
        have hq_mem : q ∈ Slt := Finset.max'_mem Slt hSlt
        have hq_lt_p : q < p := (Finset.mem_filter.mp hq_mem).2
        have ha₀_le_q : a₀ ≤ q := (Finset.mem_filter.mp (Finset.mem_filter.mp hq_mem).1).2.1
        have hno : ∀ a ∈ anchorPointSet L R r C n X, ¬ (q < a ∧ a < p) := by
          intro a ha ⟨hqa, hap⟩
          have haS : a ∈ S := Finset.mem_filter.mpr ⟨ha, ⟨ha₀_le_q.trans hqa.le, hap.le.trans hp.2⟩⟩
          have hle : a ≤ q := Finset.le_max' Slt a (Finset.mem_filter.mpr ⟨haS, hap⟩)
          linarith
        refine le_scoreFn_at_endpoint_of_Ioo hslope hε hq_lt_p (Or.inr rfl)
          (typicalHammingLeftLim L C r n X p) fun ξ hξ ↦ ?_
        have h1 := hle_pt ⟨ha₀_le_q.trans hξ.1.le, hξ.2.le.trans hp.2⟩
        rwa [typicalHamming_eq_leftLim_on_anchorFree X hno hξ] at h1
      · exact hle_pt ha₀_mem
  · rw [h_iInf]
    refine le_ciInf fun ξ_sub ↦ ?_
    rcases ξ_sub with ⟨ξ, hξ⟩
    by_cases hξS : ξ ∈ S
    · obtain ⟨idx, hidx⟩ := exists_anchorIdx_of_mem_anchorPointSet X (Finset.mem_filter.mp hξS).1
      refine (Finset.inf'_le _ (Finset.mem_univ idx)).trans ?_
      rw [anchorCandExponent_def]
      dsimp only
      rw [hidx]
      exact (min_le_left _ _).trans (by rw [ite_eq_left_iff.mpr fun h ↦ absurd hξ h])
    · have ha₀_lt : a₀ < ξ := lt_of_le_of_ne hξ.1 fun h ↦ hξS (h ▸ ha₀_S)
      have hξ_lt_b₀ : ξ < b₀ := lt_of_le_of_ne hξ.2 fun h ↦ hξS (h.symm ▸ hb₀_S)
      let Slt := S.filter (fun p ↦ p < ξ)
      let Sgt := S.filter (fun p ↦ ξ < p)
      have hSlt : Slt.Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨ha₀_S, ha₀_lt⟩⟩
      have hSgt : Sgt.Nonempty := ⟨b₀, Finset.mem_filter.mpr ⟨hb₀_S, hξ_lt_b₀⟩⟩
      let pL := Slt.max' hSlt
      let pR := Sgt.min' hSgt
      have hpL_mem := Finset.max'_mem Slt hSlt
      have hpR_mem := Finset.min'_mem Sgt hSgt
      have hpL_S : pL ∈ S := (Finset.mem_filter.mp hpL_mem).1
      have hpR_S : pR ∈ S := (Finset.mem_filter.mp hpR_mem).1
      have hpL_lt : pL < ξ := (Finset.mem_filter.mp hpL_mem).2
      have hpR_gt : ξ < pR := (Finset.mem_filter.mp hpR_mem).2
      have hpL_Ico : pL ∈ Set.Ico a₀ b₀ :=
        ⟨(Finset.mem_filter.mp hpL_S).2.1, hpL_lt.trans hξ_lt_b₀⟩
      have hpR_Ioc : pR ∈ Set.Ioc a₀ b₀ :=
        ⟨ha₀_lt.trans hpR_gt, (Finset.mem_filter.mp hpR_S).2.2⟩
      have hno : ∀ a ∈ anchorPointSet L R r C n X, ¬ (pL < a ∧ a < pR) := by
        intro a ha ⟨ha1, ha2⟩
        have haS : a ∈ S := Finset.mem_filter.mpr
          ⟨ha, ⟨hpL_Ico.1.trans ha1.le, ha2.le.trans hpR_Ioc.2⟩⟩
        rcases lt_trichotomy a ξ with h1 | rfl | h2
        · have := Finset.le_max' Slt a (Finset.mem_filter.mpr ⟨haS, h1⟩); linarith
        · exact hξS haS
        · have := Finset.min'_le Sgt a (Finset.mem_filter.mpr ⟨haS, h2⟩); linarith
      have hdL : typicalHamming L R r C n X ξ = typicalHammingRightLim L C r n X pL :=
        typicalHamming_eq_rightLim_on_anchorFree X hno ⟨hpL_lt, hpR_gt⟩
      have hdR : typicalHamming L R r C n X ξ = typicalHammingLeftLim L C r n X pR :=
        typicalHamming_eq_leftLim_on_anchorFree X hno ⟨hpL_lt, hpR_gt⟩
      obtain ⟨idxL, hidxL⟩ :=
        exists_anchorIdx_of_mem_anchorPointSet X (Finset.mem_filter.mp hpL_S).1
      obtain ⟨idxR, hidxR⟩ :=
        exists_anchorIdx_of_mem_anchorPointSet X (Finset.mem_filter.mp hpR_S).1
      have hboundL : (Finset.univ : Finset _).inf' Finset.univ_nonempty
          (anchorCandExponent L R r C ε n X ω) ≤ f (typicalHamming L R r C n X ξ) pL := by
        refine (Finset.inf'_le _ (Finset.mem_univ idxL)).trans ?_
        rw [anchorCandExponent_def]
        dsimp only
        rw [hidxL]
        refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hpL_Ico h, hdL]
      have hboundR : (Finset.univ : Finset _).inf' Finset.univ_nonempty
          (anchorCandExponent L R r C ε n X ω) ≤ f (typicalHamming L R r C n X ξ) pR := by
        refine (Finset.inf'_le _ (Finset.mem_univ idxR)).trans ?_
        rw [anchorCandExponent_def]
        dsimp only
        rw [hidxR]
        refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hpR_Ioc h, hdR]
      exact (le_min hboundL hboundR).trans
        (scoreFn_interval_min_le hslope hε hpL_lt.le hpR_gt.le _)

private lemma measurable_sup_sub_card {n K : ℕ} (c : ℕ → ℕ)
    (P : ℕ → Fin n → ((Fin n → ℝ) × ℝ) → Prop) [∀ κ i, DecidablePred (P κ i)]
    (hP : ∀ κ i, MeasurableSet {p : (Fin n → ℝ) × ℝ | P κ i p}) :
    Measurable fun p : (Fin n → ℝ) × ℝ ↦ Finset.sup (Finset.range K) fun κ ↦
      c κ - (Finset.univ.filter fun i : Fin n ↦ P κ i p).card := by
  classical
  have hsup : ∀ s : Finset ℕ, Measurable fun p : (Fin n → ℝ) × ℝ ↦
      s.sup fun κ ↦ c κ - (Finset.univ.filter fun i : Fin n ↦ P κ i p).card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [measurable_const]
    | insert a t _ ih =>
      have heq : (fun p : (Fin n → ℝ) × ℝ ↦
            (insert a t).sup fun κ ↦ c κ - (Finset.univ.filter fun i : Fin n ↦ P κ i p).card) =
          fun p ↦ max (c a - (Finset.univ.filter fun i : Fin n ↦ P a i p).card)
            (t.sup fun κ ↦ c κ - (Finset.univ.filter fun i : Fin n ↦ P κ i p).card) := by
        ext p; rw [Finset.sup_insert]
      rw [heq]
      have hcard : Measurable fun p : (Fin n → ℝ) × ℝ ↦
          (Finset.univ.filter fun i : Fin n ↦ P a i p).card := by
        have hsum : (fun p : (Fin n → ℝ) × ℝ ↦
              (Finset.univ.filter fun i : Fin n ↦ P a i p).card) =
            fun p ↦ ∑ i : Fin n, if P a i p then (1 : ℕ) else 0 := by
          ext p; exact Finset.card_filter _ Finset.univ
        rw [hsum]
        exact Finset.measurable_sum Finset.univ fun i _ ↦
          Measurable.ite (hP a i) measurable_const measurable_const
      exact (measurable_const.sub hcard).max ih
  exact hsup (Finset.range K)

private lemma measurable_finset_inf'_real {α ι : Type*} [MeasurableSpace α]
    {s : Finset ι} (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun x : α ↦ s.inf' hs fun i ↦ f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert a t _ ih =>
    by_cases ht : t.Nonempty
    · have heq : (fun x : α ↦ (insert a t).inf' hs fun i ↦ f i x) =
          fun x : α ↦ min (f a x) (t.inf' ht fun i ↦ f i x) := by
        ext x; rw [Finset.inf'_insert ht]
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).min
        (ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    · obtain rfl : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      have heq : (fun x : α ↦ (insert a (∅ : Finset ι)).inf' hs fun i ↦ f i x) = f a := by
        ext x; change ({a} : Finset ι).inf' hs (fun i ↦ f i x) = f a x
        rw [Finset.inf'_singleton]
      rw [heq]
      exact hf a (Finset.mem_insert_self a ∅)

private lemma measurable_anchorVal (L R r C : ℝ) (n : ℕ)
    (idx : AnchorIdx n (Nat.floor (L * (n : ℝ) * r / (2 * C)))) :
    Measurable fun p : (Fin n → ℝ) × ℝ ↦ anchorVal L R r C n p.1 idx := by
  cases idx with
  | leftEnd => exact measurable_const
  | rightEnd => exact measurable_const
  | shift i κ sgn =>
    cases sgn
    · exact ((measurable_pi_apply i).comp measurable_fst).sub_const _
    · exact ((measurable_pi_apply i).comp measurable_fst).add_const _

private lemma measurable_typicalHammingNeedRight (L C r : ℝ) (n : ℕ)
    {g : (Fin n → ℝ) × ℝ → ℝ} (hg : Measurable g) :
    Measurable fun p : (Fin n → ℝ) × ℝ ↦ typicalHammingNeedRight L C r n p.1 (g p) := by
  have heq : (fun p : (Fin n → ℝ) × ℝ ↦ typicalHammingNeedRight L C r n p.1 (g p)) =
      fun p ↦ Finset.sup (Finset.range (Nat.floor (L * (n : ℝ) * r / (2 * C)) + 1)) fun κ ↦
        ((n - 1) / 2 + κ + 1) - (Finset.univ.filter fun i : Fin n ↦
          p.1 i ≤ g p + (κ : ℝ) * C / (L * (n : ℝ))).card := by
    ext p; exact typicalHammingNeedRight_def L C r n p.1 (g p)
  rw [heq]
  exact measurable_sup_sub_card _ _ fun κ i ↦
    measurableSet_le ((measurable_pi_apply i).comp measurable_fst) (hg.add_const _)

private lemma measurable_typicalHammingNeedLeft (L C r : ℝ) (n : ℕ)
    {g : (Fin n → ℝ) × ℝ → ℝ} (hg : Measurable g) :
    Measurable fun p : (Fin n → ℝ) × ℝ ↦ typicalHammingNeedLeft L C r n p.1 (g p) := by
  have heq : (fun p : (Fin n → ℝ) × ℝ ↦ typicalHammingNeedLeft L C r n p.1 (g p)) =
      fun p ↦ Finset.sup (Finset.range (Nat.floor (L * (n : ℝ) * r / (2 * C)) + 1)) fun κ ↦
        (n - (n - 1) / 2 + κ) - (Finset.univ.filter fun i : Fin n ↦
          g p - (κ : ℝ) * C / (L * (n : ℝ)) ≤ p.1 i).card := by
    ext p; exact typicalHammingNeedLeft_def L C r n p.1 (g p)
  rw [heq]
  exact measurable_sup_sub_card _ _ fun κ i ↦
    measurableSet_le (hg.sub_const _) ((measurable_pi_apply i).comp measurable_fst)

private lemma measurable_typicalHammingRightLim (L C r : ℝ) (n : ℕ)
    {g : (Fin n → ℝ) × ℝ → ℝ} (hg : Measurable g) :
    Measurable fun p : (Fin n → ℝ) × ℝ ↦ typicalHammingRightLim L C r n p.1 (g p) := by
  have heq : (fun p : (Fin n → ℝ) × ℝ ↦ typicalHammingRightLim L C r n p.1 (g p)) =
      fun p ↦ typicalHammingNeedRight L C r n p.1 (g p) +
        Finset.sup (Finset.range (Nat.floor (L * (n : ℝ) * r / (2 * C)) + 1)) fun κ ↦
          (n - (n - 1) / 2 + κ) - (Finset.univ.filter fun i : Fin n ↦
            g p - (κ : ℝ) * C / (L * (n : ℝ)) < p.1 i).card := by
    ext p; exact typicalHammingRightLim_def L C r n p.1 (g p)
  rw [heq]
  exact (measurable_typicalHammingNeedRight L C r n hg).add
    (measurable_sup_sub_card _ _ fun κ i ↦
      measurableSet_lt (hg.sub_const _) ((measurable_pi_apply i).comp measurable_fst))

private lemma measurable_typicalHammingLeftLim (L C r : ℝ) (n : ℕ)
    {g : (Fin n → ℝ) × ℝ → ℝ} (hg : Measurable g) :
    Measurable fun p : (Fin n → ℝ) × ℝ ↦ typicalHammingLeftLim L C r n p.1 (g p) := by
  have heq : (fun p : (Fin n → ℝ) × ℝ ↦ typicalHammingLeftLim L C r n p.1 (g p)) =
      fun p ↦ (Finset.sup (Finset.range (Nat.floor (L * (n : ℝ) * r / (2 * C)) + 1)) fun κ ↦
        ((n - 1) / 2 + κ + 1) - (Finset.univ.filter fun i : Fin n ↦
          p.1 i < g p + (κ : ℝ) * C / (L * (n : ℝ))).card) +
        typicalHammingNeedLeft L C r n p.1 (g p) := by
    ext p; exact typicalHammingLeftLim_def L C r n p.1 (g p)
  rw [heq]
  exact (measurable_sup_sub_card _ _ fun κ i ↦
      measurableSet_lt ((measurable_pi_apply i).comp measurable_fst) (hg.add_const _)).add
    (measurable_typicalHammingNeedLeft L C r n hg)

private lemma measurable_anchorCandExponent (L R r C ε : ℝ) (n : ℕ)
    (idx : AnchorIdx n (Nat.floor (L * (n : ℝ) * r / (2 * C)))) :
    Measurable fun p : (Fin n → ℝ) × ℝ ↦ anchorCandExponent L R r C ε n p.1 p.2 idx := by
  have hval : Measurable fun p : (Fin n → ℝ) × ℝ ↦ anchorVal L R r C n p.1 idx :=
    measurable_anchorVal L R r C n idx
  have hscore : ∀ {d : (Fin n → ℝ) × ℝ → ℕ} {g : (Fin n → ℝ) × ℝ → ℝ},
      Measurable d → Measurable g →
      Measurable fun p : (Fin n → ℝ) × ℝ ↦
        (ε / 2) * (d p : ℝ) -
          (ε / 4) * min ((L * (n : ℝ) / (3 * C)) * |g p - p.2|) (L * r * (n : ℝ) / (2 * C)) := by
    intro d g hd hg
    have hdR : Measurable fun p ↦ (d p : ℝ) := measurable_from_top.comp hd
    have hmin : Measurable fun p : (Fin n → ℝ) × ℝ ↦
        min ((L * (n : ℝ) / (3 * C)) * |g p - p.2|) (L * r * (n : ℝ) / (2 * C)) :=
      (measurable_const.mul (continuous_abs.measurable.comp (hg.sub measurable_snd))).min
        measurable_const
    exact (measurable_const.mul hdR).sub (measurable_const.mul hmin)
  have hTH : ∀ {g : (Fin n → ℝ) × ℝ → ℝ}, Measurable g →
      Measurable fun p : (Fin n → ℝ) × ℝ ↦ typicalHamming L R r C n p.1 (g p) := by
    intro g hg
    have heq : (fun p : (Fin n → ℝ) × ℝ ↦ typicalHamming L R r C n p.1 (g p)) =
        fun p ↦ typicalHammingNeedRight L C r n p.1 (g p) +
          typicalHammingNeedLeft L C r n p.1 (g p) := by
      ext p; exact typicalHamming_def L R r C n p.1 (g p)
    rw [heq]
    exact (measurable_typicalHammingNeedRight L C r n hg).add
      (measurable_typicalHammingNeedLeft L C r n hg)
  have hc : Measurable (fun _ : (Fin n → ℝ) × ℝ ↦ -R - r / 2) := measurable_const
  have hbase := hscore (hTH hc) hc
  have hb1 := hscore (hTH hval) hval
  have hb2 := hscore (measurable_typicalHammingRightLim L C r n hval) hval
  have hb3 := hscore (measurable_typicalHammingLeftLim L C r n hval) hval
  simp_rw [anchorCandExponent_def]
  exact (Measurable.ite (measurableSet_Icc.preimage hval) hb1 hbase).min
    ((Measurable.ite (measurableSet_Ico.preimage hval) hb2 hbase).min
      (Measurable.ite (measurableSet_Ioc.preimage hval) hb3 hbase))

/-- Joint measurability of `unnormalizedExponent L R r C ε n` on `(Fin n → ℝ) × ℝ`. -/
theorem measurable_unnormalizedExponent {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hR : 0 < R) (hr : 0 < r) (hLr : L * r ≤ 1 / 2) (hC : 1 / 2 < C)
    (hε : 0 ≤ ε) :
    Measurable fun p : (Fin n → ℝ) × ℝ ↦ unnormalizedExponent L R r C ε n p.1 p.2 := by
  have heq : (fun p : (Fin n → ℝ) × ℝ ↦ unnormalizedExponent L R r C ε n p.1 p.2) =
      fun p ↦ (Finset.univ :
        Finset (AnchorIdx n (Nat.floor (L * (n : ℝ) * r / (2 * C))))).inf'
          Finset.univ_nonempty (anchorCandExponent L R r C ε n p.1 p.2) := by
    ext p
    exact unnormalizedExponent_eq_anchorInf hL hR hr hLr hC hε p.1 p.2
  rw [heq]
  exact measurable_finset_inf'_real Finset.univ_nonempty _ fun idx _ ↦
    measurable_anchorCandExponent L R r C ε n idx

/-- Joint measurability of `unnormalizedDensity L R r C ε n` on `(Fin n → ℝ) × ℝ`. -/
theorem measurable_unnormalizedDensity {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hR : 0 < R) (hr : 0 < r) (hLr : L * r ≤ 1 / 2) (hC : 1 / 2 < C)
    (hε : 0 ≤ ε) :
    Measurable fun p : (Fin n → ℝ) × ℝ ↦ unnormalizedDensity L R r C ε n p.1 p.2 := by
  have heq : (fun p : (Fin n → ℝ) × ℝ ↦ unnormalizedDensity L R r C ε n p.1 p.2) =
      (Prod.snd ⁻¹' mechDomain R C r).indicator
        (fun p ↦ Real.exp (unnormalizedExponent L R r C ε n p.1 p.2)) := by
    ext ⟨X, ω⟩
    rw [unnormalizedDensity_def]
    by_cases hω : ω ∈ mechDomain R C r <;> simp [hω]
  rw [heq]
  exact (Real.continuous_exp.measurable.comp
    (measurable_unnormalizedExponent hL hR hr hLr hC hε)).indicator
      ((measurableSet_mechDomain R C r).preimage measurable_snd)

/-- Measurability of the normalizing constant `extendedNormConst L R r C ε n : (Fin n → ℝ) → ℝ`.
-/
theorem measurable_extendedNormConst {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hR : 0 < R) (hr : 0 < r) (hLr : L * r ≤ 1 / 2) (hC : 1 / 2 < C)
    (hε : 0 ≤ ε) :
    Measurable (extendedNormConst L R r C ε n) := by
  have heq : extendedNormConst L R r C ε n =
      fun X ↦ ∫ ω, unnormalizedDensity L R r C ε n X ω ∂(volume.restrict (mechDomain R C r)) := by
    ext X
    exact extendedNormConst_def L R r C ε n X
  rw [heq]
  exact ((measurable_unnormalizedDensity hL hR hr hLr hC hε).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (mechDomain R C r))).measurable

/-- Giry-monad measurability of `explicitExtendedMech L R r C ε n : (Fin n → ℝ) → Measure ℝ`.
-/
theorem measurable_explicitExtendedMech {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hR : 0 < R) (hr : 0 < r) (hLr : L * r ≤ 1 / 2) (hC : 1 / 2 < C)
    (hε : 0 ≤ ε) :
    Measurable (explicitExtendedMech L R r C ε n) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have heq : (fun X : Fin n → ℝ ↦ explicitExtendedMech L R r C ε n X s) =
      fun X ↦ (ENNReal.ofReal (extendedNormConst L R r C ε n X))⁻¹ *
        ∫⁻ ω, ENNReal.ofReal (unnormalizedDensity L R r C ε n X ω) ∂(volume.restrict s) := by
    ext X
    rw [explicitExtendedMech_def, smul_apply, smul_eq_mul, withDensity_apply _ hs]
  rw [heq]
  have hinv : Measurable fun X : Fin n → ℝ ↦
      (ENNReal.ofReal (extendedNormConst L R r C ε n X))⁻¹ :=
    (ENNReal.measurable_ofReal.comp
      (measurable_extendedNormConst hL hR hr hLr hC hε)).inv
  have hlint : Measurable fun X : Fin n → ℝ ↦
      ∫⁻ ω, ENNReal.ofReal (unnormalizedDensity L R r C ε n X ω) ∂(volume.restrict s) :=
    (ENNReal.measurable_ofReal.comp
      (measurable_unnormalizedDensity hL hR hr hLr hC hε)).lintegral_prod_right'
  exact hinv.mul hlint

/-- `explicitExtendedMech L R r C ε n` is a measurable randomized algorithm (`IsRandomizedAlg`).
-/
theorem isRandomizedAlg_explicitExtendedMech {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hR : 0 < R) (hr : 0 < r) (hLr : L * r ≤ 1 / 2) (hC : 1 / 2 < C)
    (hε : 0 ≤ ε) :
    IsRandomizedAlg (explicitExtendedMech L R r C ε n) :=
  (isRandomizedAlg_iff _).mpr
    ⟨isProbabilityMeasure_explicitExtendedMech hL hR hr (by linarith) hε,
      measurable_explicitExtendedMech hL hR hr hLr hC hε⟩

/-- `explicitExtendedMech L R r C ε n` is a measurable pure `ε`-differentially private
algorithm (`IsPureDPAlg`). -/
theorem isPureDPAlg_explicitExtendedMech {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hR : 0 < R) (hr : 0 < r) (hLr : L * r ≤ 1 / 2) (hC : 1 / 2 < C)
    (hε : 0 ≤ ε) :
    IsPureDPAlg (explicitExtendedMech L R r C ε n) ε :=
  (isPureDPAlg_iff _ _).mpr
    ⟨isRandomizedAlg_explicitExtendedMech hL hR hr hLr hC hε,
      explicitExtendedMech_isDifferentiallyPrivate hL hR hr (by linarith) hε⟩

end AnchorInfAndMeasurability

end Papers.arxiv_2011_06202
