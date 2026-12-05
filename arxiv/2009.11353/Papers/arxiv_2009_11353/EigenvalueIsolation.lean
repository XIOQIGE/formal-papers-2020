module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Avrachenkov, Andrei Bobu,
   Maximilien Dreveton, "Higher-Order Spectral Clustering for Geometric Graphs",
   arXiv:2009.11353 (accepted author version, Journal of Fourier Analysis and Applications 27:22,
   2021), https://arxiv.org/abs/2009.11353, DOI:
   https://doi.org/10.1007/s00041-021-09825-2. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2009_11353.SpectralMeasure

import all Papers.arxiv_2009_11353.Defs
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Spectral Isolation of the Ideal Eigenvalue for SGBM

Formalizes Proposition 1 (`proposition:unicity_eigenvector_general_case` in
`hosc_main_text_modified_after_reviews.tex:324-356`) of `arXiv:2009.11353`:

* Measurability of any matrix-determined event on `SGBMSpace d k` via finite `{0, 1}` matrix
  factorization (`measurableSet_of_sgbmAdjMatrix`).
* Deterministic Fourier gap around `(μ_in - μ_out) / 2` under the isolation conditions (9)–(10)
  and `μ_in ≠ μ_out`, combined with Theorem 1 (`thm_eigenspectrum_adjacency_matrix`) on nested
  intervals to establish almost-sure multiplicity one and linear spectral separation (`ε * 2k`)
  of the ideal eigenvalue (`prop_unicity_eigenvector_general_case`).
* Marginal convergence in probability on `sgbmMeasure d k` (`tendsto_prob_eigenvalue_isolation`)
  for downstream use in the consistency theorems.

## Main declarations

* `Papers.arxiv_2009_11353.measurableSet_of_sgbmAdjMatrix`: measurability of SGBM events
  factoring through `(ω.1, sgbmAdjMatrix FIn FOut ω)`.
* `Papers.arxiv_2009_11353.IsIdealEigenvalueIsolated`: multiplicity-one and linear gap
  isolation predicate for the eigenvalue closest to `((μ_in - μ_out) / 2) * n`.
* `Papers.arxiv_2009_11353.prop_unicity_eigenvector_general_case`: Proposition 1 (almost-sure
  version on `sgbmSeqMeasure d`).
* `Papers.arxiv_2009_11353.tendsto_prob_eigenvalue_isolation`: Proposition 1 (convergence in
  probability on `sgbmMeasure d k`).

## Source correspondence

* Section 3.2 (`proposition:unicity_eigenvector_general_case`,
  `hosc_main_text_modified_after_reviews.tex:324-356`): `IsIdealEigenvalueIsolated`,
  `prop_unicity_eigenvector_general_case`, `tendsto_prob_eigenvalue_isolation`.

## Formalization notes

* The proof of Theorem 1 in `SpectralMeasure.lean` uses Parseval's identity at moments `m ≥ 4`,
  so Proposition 1 holds without assuming pointwise Fourier series convergence at `0`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2009_11353

open scoped Papers.arxiv_2009_11353

private theorem isolationCondMeanSum_iff_priv {d : ℕ} (FIn FOut : Torus d → ℝ) :
    IsolationCondMeanSum FIn FOut ↔
      ∀ k : Fin d → ℤ,
        torusFourierCoeff FIn k + torusFourierCoeff FOut k ≠ edgeDensity FIn - edgeDensity FOut :=
  by rfl

private theorem isolationCondMeanDiff_iff_priv {d : ℕ} (FIn FOut : Torus d → ℝ) :
    IsolationCondMeanDiff FIn FOut ↔
      ∀ k : Fin d → ℤ, k ≠ 0 →
        torusFourierCoeff FIn k - torusFourierCoeff FOut k ≠ edgeDensity FIn - edgeDensity FOut :=
  by rfl

/-- Any predicate on `(ω.1, sgbmAdjMatrix FIn FOut ω)` cuts out a measurable set in
`SGBMSpace d k`, since `BalancedLabeling k` is finite and `sgbmAdjMatrix` is `{0, 1}`-valued. -/
theorem measurableSet_of_sgbmAdjMatrix {d k : ℕ} {FIn FOut : Torus d → ℝ}
    (hIn : IsValidConnectivity FIn) (hOut : IsValidConnectivity FOut)
    (P : BalancedLabeling k → Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ → Prop) :
    MeasurableSet {ω : SGBMSpace d k | P ω.1 (sgbmAdjMatrix FIn FOut ω)} := by
  let enc : SGBMSpace d k → BalancedLabeling k × (Fin (2 * k) → Fin (2 * k) → Bool) :=
    fun ω ↦ (ω.1, fun i j ↦ decide (sgbmAdjMatrix FIn FOut ω i j = 1))
  let dec : BalancedLabeling k × (Fin (2 * k) → Fin (2 * k) → Bool) → Prop :=
    fun p ↦ P p.1 (Matrix.of fun i j ↦ if p.2 i j then (1 : ℝ) else 0)
  have henc_m : Measurable enc := by
    refine measurable_fst.prodMk
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_)
    have hm := measurable_sgbmAdjMatrix_entry hIn.measurable hOut.measurable i j
    have hfun : (fun ω : SGBMSpace d k ↦ decide (sgbmAdjMatrix FIn FOut ω i j = 1)) =
        fun ω ↦ if sgbmAdjMatrix FIn FOut ω i j = 1 then true else false :=
      funext fun ω ↦ by simp
    rw [hfun]
    exact Measurable.ite (hm (measurableSet_singleton (1 : ℝ))) measurable_const measurable_const
  have hmat : ∀ ω : SGBMSpace d k,
      (Matrix.of fun i j ↦ if (enc ω).2 i j then (1 : ℝ) else 0) =
        sgbmAdjMatrix FIn FOut ω := by
    intro ω
    ext i j
    rcases sgbmAdjMatrix_mem_zero_one FIn FOut ω i j with h | h <;> simp [enc, h]
  have hpre : {ω : SGBMSpace d k | P ω.1 (sgbmAdjMatrix FIn FOut ω)} = enc ⁻¹' {p | dec p} := by
    ext ω
    change P ω.1 (sgbmAdjMatrix FIn FOut ω) ↔
      P ω.1 (Matrix.of fun i j ↦ if (enc ω).2 i j then (1 : ℝ) else 0)
    rw [hmat ω]
  rw [hpre]
  exact (Set.toFinite _).measurableSet.preimage henc_m

/-- Spectral isolation of the eigenvalue closest to `λ_* = ((μ_in - μ_out) / 2) * n`:
`n > 0`, the closest eigenvalue `λ_{i^*}` has multiplicity one (`λ_j ≠ λ_{i^*}` for `j ≠ i^*`),
lies within `ε * n` of `λ_*`, and every other eigenvalue `λ_j` (`j ≠ i^*`) is separated from
`λ_*` by more than `2 * ε * n` and from `λ_{i^*}` by more than `ε * n`. -/
def IsIdealEigenvalueIsolated {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (μIn μOut ε : ℝ) : Prop :=
  0 < n ∧ ∀ hn : 0 < n,
    let iStar := idealEigenvalueIndex hn A hA μIn μOut
    (∀ j : Fin n, j ≠ iStar →
      hA.eigenvalues j ≠ hA.eigenvalues iStar ∧
        ε * (n : ℝ) < |hA.eigenvalues j - hA.eigenvalues iStar| ∧
        (2 * ε) * (n : ℝ) < |hA.eigenvalues j - ((μIn - μOut) / 2) * (n : ℝ)|) ∧
      |hA.eigenvalues iStar - ((μIn - μOut) / 2) * (n : ℝ)| ≤ ε * (n : ℝ)

theorem isIdealEigenvalueIsolated_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (μIn μOut ε : ℝ) :
    IsIdealEigenvalueIsolated A hA μIn μOut ε ↔
      0 < n ∧ ∀ hn : 0 < n,
        let iStar := idealEigenvalueIndex hn A hA μIn μOut
        (∀ j : Fin n, j ≠ iStar →
          hA.eigenvalues j ≠ hA.eigenvalues iStar ∧
            ε * (n : ℝ) < |hA.eigenvalues j - hA.eigenvalues iStar| ∧
            (2 * ε) * (n : ℝ) < |hA.eigenvalues j - ((μIn - μOut) / 2) * (n : ℝ)|) ∧
          |hA.eigenvalues iStar - ((μIn - μOut) / 2) * (n : ℝ)| ≤ ε * (n : ℝ) :=
  Iff.rfl

theorem IsIdealEigenvalueIsolated.pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {hA : A.IsHermitian} {μIn μOut ε : ℝ}
    (h : IsIdealEigenvalueIsolated A hA μIn μOut ε) : 0 < n :=
  ((isIdealEigenvalueIsolated_iff A hA μIn μOut ε).mp h).1

theorem IsIdealEigenvalueIsolated.sep_eig {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {hA : A.IsHermitian} {μIn μOut ε : ℝ}
    (h : IsIdealEigenvalueIsolated A hA μIn μOut ε) (hn : 0 < n) {j : Fin n}
    (hj : j ≠ idealEigenvalueIndex hn A hA μIn μOut) :
    ε * (n : ℝ) < |hA.eigenvalues j - hA.eigenvalues (idealEigenvalueIndex hn A hA μIn μOut)| :=
  ((((isIdealEigenvalueIsolated_iff A hA μIn μOut ε).mp h).2 hn).1 j hj).2.1

theorem IsIdealEigenvalueIsolated.sep_target {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {hA : A.IsHermitian} {μIn μOut ε : ℝ}
    (h : IsIdealEigenvalueIsolated A hA μIn μOut ε) (hn : 0 < n) {j : Fin n}
    (hj : j ≠ idealEigenvalueIndex hn A hA μIn μOut) :
    (2 * ε) * (n : ℝ) < |hA.eigenvalues j - ((μIn - μOut) / 2) * (n : ℝ)| :=
  ((((isIdealEigenvalueIsolated_iff A hA μIn μOut ε).mp h).2 hn).1 j hj).2.2

theorem IsIdealEigenvalueIsolated.dist_ideal_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {hA : A.IsHermitian} {μIn μOut ε : ℝ}
    (h : IsIdealEigenvalueIsolated A hA μIn μOut ε) (hn : 0 < n) :
    |hA.eigenvalues (idealEigenvalueIndex hn A hA μIn μOut) - ((μIn - μOut) / 2) * (n : ℝ)| ≤
      ε * (n : ℝ) :=
  (((isIdealEigenvalueIsolated_iff A hA μIn μOut ε).mp h).2 hn).2

private lemma exists_fourier_spectral_gap {d : ℕ} {FIn FOut : Torus d → ℝ}
    (hIn : IsValidConnectivity FIn) (hOut : IsValidConnectivity FOut)
    (hSum : IsolationCondMeanSum FIn FOut) (hDiff : IsolationCondMeanDiff FIn FOut)
    (hne : edgeDensity FIn ≠ edgeDensity FOut) :
    ∃ ε : ℝ, 0 < ε ∧ 2 * ε < |(edgeDensity FIn - edgeDensity FOut) / 2| ∧
      (∀ k : Fin d → ℤ,
        3 * ε ≤ |(torusFourierCoeff FIn k + torusFourierCoeff FOut k) / 2 -
          (edgeDensity FIn - edgeDensity FOut) / 2|) ∧
      (∀ k : Fin d → ℤ, k ≠ 0 →
        3 * ε ≤ |(torusFourierCoeff FIn k - torusFourierCoeff FOut k) / 2 -
          (edgeDensity FIn - edgeDensity FOut) / 2|) := by
  classical
  set μIn := edgeDensity FIn
  set μOut := edgeDensity FOut
  set lamStar := (μIn - μOut) / 2
  have hlamStar : lamStar ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne) two_ne_zero
  have hhalf_pos : 0 < |lamStar| / 2 := by positivity
  let gPlus : (Fin d → ℤ) → ℝ := fun k ↦ (torusFourierCoeff FIn k + torusFourierCoeff FOut k) / 2
  let gMinus : (Fin d → ℤ) → ℝ := fun k ↦ (torusFourierCoeff FIn k - torusFourierCoeff FOut k) / 2
  have htend_plus : Tendsto gPlus cofinite (𝓝 0) := by
    have h := ((tendsto_torusFourierCoeff_cofinite_zero hIn).add
      (tendsto_torusFourierCoeff_cofinite_zero hOut)).div_const 2
    simpa [gPlus] using h
  have htend_minus : Tendsto gMinus cofinite (𝓝 0) := by
    have h := ((tendsto_torusFourierCoeff_cofinite_zero hIn).sub
      (tendsto_torusFourierCoeff_cofinite_zero hOut)).div_const 2
    simpa [gMinus] using h
  have hfin_plus : ({k : Fin d → ℤ | |lamStar| / 2 ≤ |gPlus k|}).Finite := by
    have hev : ∀ᶠ k in cofinite, |gPlus k| < |lamStar| / 2 := by
      have hm := htend_plus (Metric.ball_mem_nhds 0 hhalf_pos)
      filter_upwards [hm] with k hk
      simpa [Metric.mem_ball, Real.dist_eq, sub_zero] using hk
    simpa [Filter.eventually_cofinite, not_lt] using hev
  have hfin_minus : ({k : Fin d → ℤ | |lamStar| / 2 ≤ |gMinus k|}).Finite := by
    have hev : ∀ᶠ k in cofinite, |gMinus k| < |lamStar| / 2 := by
      have hm := htend_minus (Metric.ball_mem_nhds 0 hhalf_pos)
      filter_upwards [hm] with k hk
      simpa [Metric.mem_ball, Real.dist_eq, sub_zero] using hk
    simpa [Filter.eventually_cofinite, not_lt] using hev
  let S : Finset (Fin d → ℤ) := hfin_plus.toFinset ∪ hfin_minus.toFinset
  let gaps : Finset ℝ := {|lamStar| / 2} ∪
    (S.image fun k ↦ |gPlus k - lamStar|) ∪
    ((S.erase 0).image fun k ↦ |gMinus k - lamStar|)
  have hgaps_ne : gaps.Nonempty := ⟨|lamStar| / 2, by simp [gaps]⟩
  have hgaps_pos : ∀ x ∈ gaps, 0 < x := by
    intro x hx
    simp only [gaps, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_erase] at hx
    rcases hx with (rfl | ⟨k, _, rfl⟩) | ⟨k, ⟨hk0, _⟩, rfl⟩
    · exact hhalf_pos
    · rw [abs_pos, sub_ne_zero]
      intro heq
      have heq' : torusFourierCoeff FIn k + torusFourierCoeff FOut k = μIn - μOut := by
        dsimp [gPlus, lamStar] at heq; linarith
      exact (isolationCondMeanSum_iff_priv FIn FOut).mp hSum k heq'
    · rw [abs_pos, sub_ne_zero]
      intro heq
      have heq' : torusFourierCoeff FIn k - torusFourierCoeff FOut k = μIn - μOut := by
        dsimp [gMinus, lamStar] at heq; linarith
      exact (isolationCondMeanDiff_iff_priv FIn FOut).mp hDiff k hk0 heq'
  let δ₀ : ℝ := gaps.min' hgaps_ne
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_min'_iff gaps hgaps_ne).mpr hgaps_pos
  have hδ₀_half : δ₀ ≤ |lamStar| / 2 := Finset.min'_le gaps _ (by simp [gaps])
  refine ⟨δ₀ / 4, by positivity, by linarith, fun k ↦ ?_, fun k hk0 ↦ ?_⟩
  · by_cases hkS : k ∈ S
    · have hle : δ₀ ≤ |gPlus k - lamStar| := by
        refine Finset.min'_le gaps _ ?_
        exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, hkS, rfl⟩))
      linarith
    · have hk_not : ¬ |lamStar| / 2 ≤ |gPlus k| := fun h ↦
        hkS (Finset.mem_union_left _ (hfin_plus.mem_toFinset.mpr h))
      have hlt : |gPlus k| < |lamStar| / 2 := not_le.mp hk_not
      have htri : |lamStar| - |gPlus k| ≤ |gPlus k - lamStar| := by
        have h1 := abs_sub_le lamStar (gPlus k) 0
        rw [sub_zero, sub_zero, abs_sub_comm lamStar (gPlus k)] at h1
        linarith
      linarith
  · by_cases hkS : k ∈ S
    · have hkE : k ∈ S.erase 0 := Finset.mem_erase.mpr ⟨hk0, hkS⟩
      have hle : δ₀ ≤ |gMinus k - lamStar| := by
        refine Finset.min'_le gaps _ ?_
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, hkE, rfl⟩)
      linarith
    · have hk_not : ¬ |lamStar| / 2 ≤ |gMinus k| := fun h ↦
        hkS (Finset.mem_union_right _ (hfin_minus.mem_toFinset.mpr h))
      have hlt : |gMinus k| < |lamStar| / 2 := not_le.mp hk_not
      have htri : |lamStar| - |gMinus k| ≤ |gMinus k - lamStar| := by
        have h1 := abs_sub_le lamStar (gMinus k) 0
        rw [sub_zero, sub_zero, abs_sub_comm lamStar (gMinus k)] at h1
        linarith
      linarith

private lemma limitingSpectralMeasure_interval_subset_eq {d : ℕ}
    {FIn FOut : Torus d → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hPlus : ∀ k : Fin d → ℤ,
      3 * ε ≤ |(torusFourierCoeff FIn k + torusFourierCoeff FOut k) / 2 -
        (edgeDensity FIn - edgeDensity FOut) / 2|)
    (hMinus : ∀ k : Fin d → ℤ, k ≠ 0 →
      3 * ε ≤ |(torusFourierCoeff FIn k - torusFourierCoeff FOut k) / 2 -
        (edgeDensity FIn - edgeDensity FOut) / 2|)
    {s : Set ℝ} (hs_meas : MeasurableSet s)
    (hs_sub : s ⊆ Icc ((edgeDensity FIn - edgeDensity FOut) / 2 - 2 * ε)
      ((edgeDensity FIn - edgeDensity FOut) / 2 + 2 * ε)) :
    limitingSpectralMeasure FIn FOut s =
      s.indicator (1 : ℝ → ℝ≥0∞) ((edgeDensity FIn - edgeDensity FOut) / 2) := by
  set lamStar := (edgeDensity FIn - edgeDensity FOut) / 2
  rw [limitingSpectralMeasure_apply FIn FOut hs_meas]
  have hterm0 :
      (Measure.dirac ((torusFourierCoeff FIn 0 + torusFourierCoeff FOut 0) / 2) s +
        Measure.dirac ((torusFourierCoeff FIn 0 - torusFourierCoeff FOut 0) / 2) s) =
        s.indicator (1 : ℝ → ℝ≥0∞) lamStar := by
    have hnot_plus :
        (torusFourierCoeff FIn 0 + torusFourierCoeff FOut 0) / 2 ∉ s := fun hmem ↦ by
      have hcc := hs_sub hmem
      have habs :
          |(torusFourierCoeff FIn 0 + torusFourierCoeff FOut 0) / 2 - lamStar| ≤ 2 * ε :=
        abs_le.mpr ⟨by linarith [hcc.1], by linarith [hcc.2]⟩
      linarith [hPlus 0, habs]
    have hminus0 : (torusFourierCoeff FIn 0 - torusFourierCoeff FOut 0) / 2 = lamStar := by
      rw [← edgeDensity_eq_fourier_zero FIn, ← edgeDensity_eq_fourier_zero FOut]
    rw [hminus0, Measure.dirac_apply' _ hs_meas, Set.indicator_of_notMem hnot_plus, zero_add,
      Measure.dirac_apply' _ hs_meas]
  have hterm_ne : ∀ k : Fin d → ℤ, k ≠ 0 →
      (Measure.dirac ((torusFourierCoeff FIn k + torusFourierCoeff FOut k) / 2) s +
        Measure.dirac ((torusFourierCoeff FIn k - torusFourierCoeff FOut k) / 2) s) = 0 := by
    intro k hk0
    have hnot_plus :
        (torusFourierCoeff FIn k + torusFourierCoeff FOut k) / 2 ∉ s := fun hmem ↦ by
      have hcc := hs_sub hmem
      have habs :
          |(torusFourierCoeff FIn k + torusFourierCoeff FOut k) / 2 - lamStar| ≤ 2 * ε :=
        abs_le.mpr ⟨by linarith [hcc.1], by linarith [hcc.2]⟩
      linarith [hPlus k, habs]
    have hnot_minus :
        (torusFourierCoeff FIn k - torusFourierCoeff FOut k) / 2 ∉ s := fun hmem ↦ by
      have hcc := hs_sub hmem
      have habs :
          |(torusFourierCoeff FIn k - torusFourierCoeff FOut k) / 2 - lamStar| ≤ 2 * ε :=
        abs_le.mpr ⟨by linarith [hcc.1], by linarith [hcc.2]⟩
      linarith [hMinus k hk0, habs]
    rw [Measure.dirac_apply' _ hs_meas, Set.indicator_of_notMem hnot_plus,
      Measure.dirac_apply' _ hs_meas, Set.indicator_of_notMem hnot_minus, add_zero]
  rw [tsum_eq_single (0 : Fin d → ℤ) hterm_ne, hterm0]

private lemma empiricalSpectralMeasure_Icc_toReal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (a b : ℝ) :
    (empiricalSpectralMeasure A hA (Icc a b)).toReal =
      ((Finset.univ.filter fun i : Fin n ↦ hA.eigenvalues i / (n : ℝ) ∈ Icc a b).card : ℝ) := by
  classical
  rw [empiricalSpectralMeasure_apply A hA measurableSet_Icc]
  have hsum : (∑ i : Fin n, Measure.dirac (hA.eigenvalues i / (n : ℝ)) (Icc a b)) =
      ((Finset.univ.filter fun i : Fin n ↦ hA.eigenvalues i / (n : ℝ) ∈ Icc a b).card : ℝ≥0∞) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Measure.dirac_apply' _ measurableSet_Icc]
    by_cases hi : hA.eigenvalues i / (n : ℝ) ∈ Icc a b <;> simp [hi]
  rw [hsum, ENNReal.toReal_natCast]

private lemma isIdealEigenvalueIsolated_of_count_eq_one {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) {μIn μOut ε : ℝ} (hε : 0 < ε)
    (hcard1 :
      (Finset.univ.filter fun i : Fin n ↦
        hA.eigenvalues i / (n : ℝ) ∈ Icc ((μIn - μOut) / 2 - ε) ((μIn - μOut) / 2 + ε)).card =
        1)
    (hcard2 :
      (Finset.univ.filter fun i : Fin n ↦
        hA.eigenvalues i / (n : ℝ) ∈
          Icc ((μIn - μOut) / 2 - 2 * ε) ((μIn - μOut) / 2 + 2 * ε)).card = 1) :
    IsIdealEigenvalueIsolated A hA μIn μOut ε := by
  classical
  set lamStar := (μIn - μOut) / 2
  set S₁ := Finset.univ.filter fun i : Fin n ↦
    hA.eigenvalues i / (n : ℝ) ∈ Icc (lamStar - ε) (lamStar + ε)
  set S₂ := Finset.univ.filter fun i : Fin n ↦
    hA.eigenvalues i / (n : ℝ) ∈ Icc (lamStar - 2 * ε) (lamStar + 2 * ε)
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard1
  have hi₀_mem1 : i₀ ∈ S₁ := by rw [hi₀]; exact Finset.mem_singleton_self i₀
  have hi₀_Icc1 : hA.eigenvalues i₀ / (n : ℝ) ∈ Icc (lamStar - ε) (lamStar + ε) :=
    (Finset.mem_filter.mp hi₀_mem1).2
  have hi₀_Icc2 : hA.eigenvalues i₀ / (n : ℝ) ∈ Icc (lamStar - 2 * ε) (lamStar + 2 * ε) :=
    ⟨by linarith [hi₀_Icc1.1], by linarith [hi₀_Icc1.2]⟩
  have hi₀_mem2 : i₀ ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_Icc2⟩
  have hS₂_eq : S₂ = {i₀} := by
    obtain ⟨i₂, hi₂⟩ := Finset.card_eq_one.mp hcard2
    rw [hi₂, Finset.mem_singleton] at hi₀_mem2
    subst hi₀_mem2
    exact hi₂
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hi₀_abs : |hA.eigenvalues i₀ - lamStar * (n : ℝ)| ≤ ε * (n : ℝ) := by
    have hdiv : |hA.eigenvalues i₀ / (n : ℝ) - lamStar| ≤ ε :=
      abs_le.mpr ⟨by linarith [hi₀_Icc1.1], by linarith [hi₀_Icc1.2]⟩
    have hmul : |(hA.eigenvalues i₀ / (n : ℝ) - lamStar) * (n : ℝ)| ≤ ε * (n : ℝ) := by
      rw [abs_mul, abs_of_pos hn_pos]
      exact mul_le_mul_of_nonneg_right hdiv hn_pos.le
    rwa [sub_mul, div_mul_cancel₀ _ hn_pos.ne'] at hmul
  have hj_out : ∀ j : Fin n, j ≠ i₀ →
      (2 * ε) * (n : ℝ) < |hA.eigenvalues j - lamStar * (n : ℝ)| := by
    intro j hj
    have hj_not : j ∉ S₂ := by rw [hS₂_eq, Finset.mem_singleton]; exact hj
    have hj_not_Icc : ¬ hA.eigenvalues j / (n : ℝ) ∈ Icc (lamStar - 2 * ε) (lamStar + 2 * ε) :=
      fun h ↦ hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hdiv : 2 * ε < |hA.eigenvalues j / (n : ℝ) - lamStar| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hj_not_Icc
      rcases hj_not_Icc with hlt | hgt
      · exact lt_abs.mpr (Or.inr (by linarith))
      · exact lt_abs.mpr (Or.inl (by linarith))
    have hmul : (2 * ε) * (n : ℝ) < |(hA.eigenvalues j / (n : ℝ) - lamStar) * (n : ℝ)| := by
      rw [abs_mul, abs_of_pos hn_pos]
      exact mul_lt_mul_of_pos_right hdiv hn_pos
    rwa [sub_mul, div_mul_cancel₀ _ hn_pos.ne'] at hmul
  refine (isIdealEigenvalueIsolated_iff A hA μIn μOut ε).mpr ⟨hn, fun hn' ↦ ?_⟩
  set iStar := idealEigenvalueIndex hn' A hA μIn μOut
  have hiStar_eq : iStar = i₀ := by
    by_contra hne
    have hmin := idealEigenvalueIndex_spec hn' A hA μIn μOut i₀
    have hgt := hj_out iStar hne
    have hlt_eps : ε * (n : ℝ) < (2 * ε) * (n : ℝ) := by nlinarith
    linarith
  rw [hiStar_eq]
  refine ⟨fun j hj ↦ ?_, hi₀_abs⟩
  have hj_targ := hj_out j hj
  have hj_eig : ε * (n : ℝ) < |hA.eigenvalues j - hA.eigenvalues i₀| := by
    have htri := abs_sub_le (hA.eigenvalues j) (hA.eigenvalues i₀) (lamStar * (n : ℝ))
    linarith
  have hj_ne : hA.eigenvalues j ≠ hA.eigenvalues i₀ := by
    intro heq
    rw [heq, sub_self, abs_zero] at hj_eig
    nlinarith
  exact ⟨hj_ne, hj_eig, hj_targ⟩

/-- Proposition 1 (`proposition:unicity_eigenvector_general_case`, almost-sure form):
under the Fourier isolation conditions (9)–(10) and `μ_in ≠ μ_out`, there exists `ε > 0` such that
`sgbmSeqMeasure`-almost surely, for all sufficiently large `k`, the eigenvalue of `A` closest to
`((μ_in - μ_out) / 2) * (2k)` has multiplicity one and every other eigenvalue is separated from
both `((μ_in - μ_out) / 2) * (2k)` (by more than `2 * ε * 2k`) and `λ_{i^*}` (by more than
`ε * 2k`). -/
theorem prop_unicity_eigenvector_general_case {d : ℕ}
    {FIn FOut : Torus d → ℝ} (hIn : IsValidConnectivity FIn) (hOut : IsValidConnectivity FOut)
    (hSum : IsolationCondMeanSum FIn FOut) (hDiff : IsolationCondMeanDiff FIn FOut)
    (hne : edgeDensity FIn ≠ edgeDensity FOut) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ᵐ Ω ∂(sgbmSeqMeasure d),
        ∀ᶠ k : ℕ in atTop,
          IsIdealEigenvalueIsolated (sgbmAdjMatrix FIn FOut (Ω k))
            (sgbmAdjMatrix_isHermitian FIn FOut (Ω k))
            (edgeDensity FIn) (edgeDensity FOut) ε := by
  obtain ⟨ε, hε, h0_out, hPlus, hMinus⟩ :=
    exists_fourier_spectral_gap hIn hOut hSum hDiff hne
  refine ⟨ε, hε, ?_⟩
  set lamStar := (edgeDensity FIn - edgeDensity FOut) / 2
  let B₁ : Set ℝ := Icc (lamStar - ε) (lamStar + ε)
  let B₂ : Set ℝ := Icc (lamStar - 2 * ε) (lamStar + 2 * ε)
  have hB₁_m : MeasurableSet B₁ := measurableSet_Icc
  have hB₂_m : MeasurableSet B₂ := measurableSet_Icc
  have hB₁_sub : B₁ ⊆ B₂ := fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h0_not_B₂ : (0 : ℝ) ∉ closure B₂ := by
    rw [closure_Icc]
    intro hmem
    have habs : |(0 : ℝ) - lamStar| ≤ 2 * ε :=
      abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    rw [zero_sub, abs_neg] at habs
    linarith
  have h0_not_B₁ : (0 : ℝ) ∉ closure B₁ := fun h ↦ h0_not_B₂ (closure_mono hB₁_sub h)
  have hfr₁ : limitingSpectralMeasure FIn FOut (frontier B₁) = 0 := by
    have hsub : frontier B₁ ⊆ B₂ := isClosed_Icc.frontier_subset.trans hB₁_sub
    have hnot : lamStar ∉ frontier B₁ := by
      rw [frontier_Icc (by linarith : lamStar - ε ≤ lamStar + ε)]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨by linarith, by linarith⟩
    rw [limitingSpectralMeasure_interval_subset_eq hε hPlus hMinus
      isClosed_frontier.measurableSet hsub, Set.indicator_of_notMem hnot]
  have hfr₂ : limitingSpectralMeasure FIn FOut (frontier B₂) = 0 := by
    have hsub : frontier B₂ ⊆ B₂ := isClosed_Icc.frontier_subset
    have hnot : lamStar ∉ frontier B₂ := by
      rw [frontier_Icc (by linarith : lamStar - 2 * ε ≤ lamStar + 2 * ε)]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨by linarith, by linarith⟩
    rw [limitingSpectralMeasure_interval_subset_eq hε hPlus hMinus
      isClosed_frontier.measurableSet hsub, Set.indicator_of_notMem hnot]
  have hμB₁ : (limitingSpectralMeasure FIn FOut B₁).toReal = 1 := by
    have hmem : lamStar ∈ B₁ := ⟨by linarith, by linarith⟩
    rw [limitingSpectralMeasure_interval_subset_eq hε hPlus hMinus hB₁_m hB₁_sub,
      Set.indicator_of_mem hmem]
    simp
  have hμB₂ : (limitingSpectralMeasure FIn FOut B₂).toReal = 1 := by
    have hmem : lamStar ∈ B₂ := ⟨by linarith, by linarith⟩
    rw [limitingSpectralMeasure_interval_subset_eq hε hPlus hMinus hB₂_m (Subset.refl B₂),
      Set.indicator_of_mem hmem]
    simp
  filter_upwards [thm_eigenspectrum_adjacency_matrix hIn hOut] with Ω hΩ
  have ht1 := hΩ hB₁_m h0_not_B₁ hfr₁
  have ht2 := hΩ hB₂_m h0_not_B₂ hfr₂
  rw [hμB₁] at ht1
  rw [hμB₂] at ht2
  have hev1 : ∀ᶠ k : ℕ in atTop,
      (Finset.univ.filter fun i : Fin (2 * k) ↦
        (sgbmAdjMatrix_isHermitian FIn FOut (Ω k)).eigenvalues i / ((2 * k : ℕ) : ℝ) ∈ B₁).card =
        1 := by
    filter_upwards [Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp ht1 (1 / 2) (by norm_num))]
      with k hk
    rw [Real.dist_eq, empiricalSpectralMeasure_Icc_toReal] at hk
    have hk_lt : |((Finset.univ.filter fun i : Fin (2 * k) ↦
        (sgbmAdjMatrix_isHermitian FIn FOut (Ω k)).eigenvalues i /
          ((2 * k : ℕ) : ℝ) ∈ B₁).card : ℝ) - 1| < 1 / 2 := hk
    set c : ℕ := (Finset.univ.filter fun i : Fin (2 * k) ↦
      (sgbmAdjMatrix_isHermitian FIn FOut (Ω k)).eigenvalues i / ((2 * k : ℕ) : ℝ) ∈ B₁).card
    have hbounds := abs_lt.mp hk_lt
    have h0 : (0 : ℝ) < (c : ℝ) := by linarith
    have h2 : (c : ℝ) < 2 := by linarith
    have hc0 : 0 < c := Nat.cast_pos.mp h0
    have hc2 : c < 2 := Nat.cast_lt.mp h2
    omega
  have hev2 : ∀ᶠ k : ℕ in atTop,
      (Finset.univ.filter fun i : Fin (2 * k) ↦
        (sgbmAdjMatrix_isHermitian FIn FOut (Ω k)).eigenvalues i / ((2 * k : ℕ) : ℝ) ∈ B₂).card =
        1 := by
    filter_upwards [Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp ht2 (1 / 2) (by norm_num))]
      with k hk
    rw [Real.dist_eq, empiricalSpectralMeasure_Icc_toReal] at hk
    have hk_lt : |((Finset.univ.filter fun i : Fin (2 * k) ↦
        (sgbmAdjMatrix_isHermitian FIn FOut (Ω k)).eigenvalues i /
          ((2 * k : ℕ) : ℝ) ∈ B₂).card : ℝ) - 1| < 1 / 2 := hk
    set c : ℕ := (Finset.univ.filter fun i : Fin (2 * k) ↦
      (sgbmAdjMatrix_isHermitian FIn FOut (Ω k)).eigenvalues i / ((2 * k : ℕ) : ℝ) ∈ B₂).card
    have hbounds := abs_lt.mp hk_lt
    have h0 : (0 : ℝ) < (c : ℝ) := by linarith
    have h2 : (c : ℝ) < 2 := by linarith
    have hc0 : 0 < c := Nat.cast_pos.mp h0
    have hc2 : c < 2 := Nat.cast_lt.mp h2
    omega
  filter_upwards [eventually_ge_atTop 1, hev1, hev2] with k hk hc1 hc2
  exact isIdealEigenvalueIsolated_of_count_eq_one (by omega : 0 < 2 * k)
    (sgbmAdjMatrix_isHermitian FIn FOut (Ω k)) hε hc1 hc2

private lemma tendsto_sgbmMeasure_real_of_ae_eventually {d : ℕ}
    {B : ∀ k : ℕ, Set (SGBMSpace d k)} (hB : ∀ k, MeasurableSet (B k))
    (hae : ∀ᵐ Ω ∂(sgbmSeqMeasure d), ∀ᶠ k : ℕ in atTop, Ω k ∉ B k) :
    Tendsto (fun k : ℕ ↦ (sgbmMeasure d k).real (B k)) atTop (𝓝 0) := by
  let S : ℕ → Set (∀ n : ℕ, SGBMSpace d n) := fun k ↦ {Ω | Ω k ∈ B k}
  have hS_meas : ∀ k : ℕ, MeasurableSet (S k) := fun k ↦ (measurable_pi_apply k) (hB k)
  have hS_eq : ∀ k : ℕ, sgbmSeqMeasure d (S k) = sgbmMeasure d k (B k) := fun k ↦ by
    rw [sgbmSeqMeasure_def]
    have hmp := measurePreserving_eval_infinitePi (fun n ↦ sgbmMeasure d n) k
    exact hmp.measure_preimage (hB k).nullMeasurableSet
  let T : ℕ → Set (∀ n : ℕ, SGBMSpace d n) := fun N ↦ ⋃ k ≥ N, S k
  have hT_meas : ∀ N : ℕ, NullMeasurableSet (T N) (sgbmSeqMeasure d) := fun N ↦
    (MeasurableSet.biUnion (Set.to_countable _) fun k _ ↦ hS_meas k).nullMeasurableSet
  have hT_anti : Antitone T := fun N₁ N₂ hN ↦
    Set.iUnion_mono' fun k ↦ ⟨k, Set.iUnion_subset fun hk ↦
      Set.subset_iUnion_of_subset (hN.trans hk) Subset.rfl⟩
  have hT_inter : (⋂ N : ℕ, T N) = {Ω | ¬ ∀ᶠ k : ℕ in atTop, Ω k ∉ B k} := by
    ext Ω
    simp only [T, S, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, Filter.eventually_atTop,
      not_exists, not_forall, not_not]
  have hT_null : sgbmSeqMeasure d (⋂ N : ℕ, T N) = 0 := by
    rw [hT_inter]
    exact ae_iff.mp hae
  have hT_tend : Tendsto (fun N : ℕ ↦ sgbmSeqMeasure d (T N)) atTop (𝓝 0) := by
    rw [← hT_null]
    exact MeasureTheory.tendsto_measure_iInter_atTop hT_meas hT_anti
      ⟨0, measure_ne_top (sgbmSeqMeasure d) (T 0)⟩
  have hS_tend : Tendsto (fun k : ℕ ↦ sgbmSeqMeasure d (S k)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT_tend
      (fun _ ↦ zero_le)
      (fun k ↦ measure_mono (Set.subset_iUnion_of_subset k (Set.subset_iUnion_of_subset (le_refl k)
        Subset.rfl)))
  have hreal : Tendsto (fun k : ℕ ↦ (sgbmSeqMeasure d (S k)).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hS_tend
  refine hreal.congr fun k ↦ ?_
  rw [Measure.real_def, hS_eq k]

/-- Proposition 1 (`proposition:unicity_eigenvector_general_case`, convergence in probability on
`sgbmMeasure d k`): under the Fourier isolation conditions (9)–(10) and `μ_in ≠ μ_out`, there exists
`ε > 0` such that the probability that `A` fails `IsIdealEigenvalueIsolated ... ε` tends to `0` as
`k → ∞`. -/
theorem tendsto_prob_eigenvalue_isolation {d : ℕ}
    {FIn FOut : Torus d → ℝ} (hIn : IsValidConnectivity FIn) (hOut : IsValidConnectivity FOut)
    (hSum : IsolationCondMeanSum FIn FOut) (hDiff : IsolationCondMeanDiff FIn FOut)
    (hne : edgeDensity FIn ≠ edgeDensity FOut) :
    ∃ ε : ℝ, 0 < ε ∧
      Tendsto (fun k : ℕ ↦
        (sgbmMeasure d k).real {ω : SGBMSpace d k |
          ¬ IsIdealEigenvalueIsolated (sgbmAdjMatrix FIn FOut ω)
            (sgbmAdjMatrix_isHermitian FIn FOut ω) (edgeDensity FIn) (edgeDensity FOut) ε})
        atTop (𝓝 0) := by
  obtain ⟨ε, hε, hae⟩ := prop_unicity_eigenvector_general_case hIn hOut hSum hDiff hne
  refine ⟨ε, hε, tendsto_sgbmMeasure_real_of_ae_eventually (fun k ↦ ?_) ?_⟩
  · have heq :
        {ω : SGBMSpace d k |
          ¬ IsIdealEigenvalueIsolated (sgbmAdjMatrix FIn FOut ω)
            (sgbmAdjMatrix_isHermitian FIn FOut ω) (edgeDensity FIn) (edgeDensity FOut) ε} =
        {ω : SGBMSpace d k |
          ¬ ∃ hA : (sgbmAdjMatrix FIn FOut ω).IsHermitian,
            IsIdealEigenvalueIsolated (sgbmAdjMatrix FIn FOut ω) hA
              (edgeDensity FIn) (edgeDensity FOut) ε} := by
      ext ω
      simp only [Set.mem_ofPred_eq, not_iff_not]
      exact ⟨fun h ↦ ⟨sgbmAdjMatrix_isHermitian FIn FOut ω, h⟩, fun ⟨_, h⟩ ↦ h⟩
    rw [heq]
    exact measurableSet_of_sgbmAdjMatrix hIn hOut fun _ A ↦
      ¬ ∃ hA : A.IsHermitian, IsIdealEigenvalueIsolated A hA (edgeDensity FIn) (edgeDensity FOut) ε
  · simpa only [Set.mem_ofPred_eq, not_not] using hae

end Papers.arxiv_2009_11353
