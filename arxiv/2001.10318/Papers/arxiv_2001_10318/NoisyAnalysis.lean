/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaos Nikolaou, Henry Reeve, Gavin
   Brown, "Margin Maximization as Lossless Maximal Compression", arXiv:2001.10318 (v1),
   https://arxiv.org/abs/2001.10318v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2001_10318.NoiselessCharacterization
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

import Mathlib.Analysis.Convex.Jensen

/-!
# Noisy-Data Analysis: Conditional Class Probabilities, Losslessness, and Margin Maximizer Failure

Formalizes Section 3.3 and Appendix A (`losslessIFFCapturesCCProbLemma`,
`losslessIFFCapturesCCProbLemmaP`) of Nikolaou, Reeve, and Brown,
*Margin Maximization as Lossless Maximal Compression* (`arXiv:2001.10318v1`):
- `condProbTrue`: conditional positive class probability $\mathbb{P}(Y = +1 \mid X = x)$,
- `mutualInfoRV_comp_eq_iff`: for any map `f : X → Z` (not restricted to `[-1, 1]`),
  $I(X; Y) = I(f(X); Y)$ iff $x \mapsto \mathbb{P}(Y = +1 \mid X = x)$ is constant on fibers
  $f^{-1}(z) \cap \mathrm{supp}(P_X)$,
- `isLossless_iff_condProbTrue_const_on_fibers` & empirical specialization,
- `not_isLossless_of_isMarginMaximizer_of_distinct_pos_condProbTrue`: why margin maximizers fail
  to be lossless when two positive-mass features lie on the same majority side with distinct
  conditional probabilities,
- `exists_isRiskMinimizer_and_isLossless`: existence of a model that is simultaneously a risk
  minimizer and lossless (by encoding `condProbTrue` into a small open subinterval around `0` with
  matching sign).

## Main declarations

- `Papers.arxiv_2001_10318.condProbTrue`: conditional probability $\mathbb{P}(Y = +1 \mid X = x)$.
- `Papers.arxiv_2001_10318.mutualInfoRV_comp_eq_iff`: fiber-constancy characterization of
  lossless compression (`losslessIFFCapturesCCProbLemma`, `losslessIFFCapturesCCProbLemmaP`).
- `Papers.arxiv_2001_10318.isLossless_iff_condProbTrue_const_on_fibers`: specialization to
  `[-1, 1]`-valued models.
- `Papers.arxiv_2001_10318.not_isLossless_of_isMarginMaximizer_of_distinct_pos_condProbTrue`:
  lossiness of margin maximizers on noisy distributions with distinct positive-side (or
  negative-side) class probabilities.
- `Papers.arxiv_2001_10318.exists_isRiskMinimizer_and_isLossless`: existence of a lossless
  risk minimizer for any finitely supported probability distribution.

## Source correspondence

- Section 3.3 (`losslessIFFCapturesCCProbLemma`, `L431–433`) & Appendix A
  (`losslessIFFCapturesCCProbLemmaP`, `L780–781`): `condProbTrue`, `mutualInfoRV_comp_eq_iff`,
  `isLossless_iff_condProbTrue_const_on_fibers`,
  `isLossless_empiricalDist_iff_condProbTrue_const_on_fibers`.
- Section 3.3 (`L423–442`) & Table 2 (`tab:noisy_vs_noiseless`, `L453–463`):
  `not_isLossless_of_isMarginMaximizer_of_distinct_pos_condProbTrue`,
  `not_isLossless_of_isMarginMaximizer_of_distinct_neg_condProbTrue`,
  `exists_isRiskMinimizer_and_isLossless`.

## Formalization Notes

See `README.md#formalization-notes` and `TableErrata.lean` regarding the unqualified claim in
Section 3.3 (`L423`) and Table 2 (`L460–461`) that "No margin maximizer is lossless" on noisy
datasets and "Some training error minimizers are LMCs" on every noisy dataset.
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2001_10318

section ConditionalClassProbability

variable {X : Type*} [MeasurableSpace X]

/-- Conditional positive class probability $p_P(x) = \mathbb{P}(Y = +1 \mid X = x)$, defined as
`P.real {(x, true)} / P.fst.real {x}`. -/
@[expose] noncomputable def condProbTrue (P : Measure (X × Bool)) (x : X) : ℝ :=
  P.real {(x, true)} / P.fst.real {x}

/-- Definitional unfolding of `condProbTrue`. -/
lemma condProbTrue_def (P : Measure (X × Bool)) (x : X) :
    condProbTrue P x = P.real {(x, true)} / P.fst.real {x} :=
  rfl

/-- `condProbTrue P x` always lies in `[0, 1]`. -/
theorem condProbTrue_mem_Icc [MeasurableSingletonClass X] (P : Measure (X × Bool))
    [IsFiniteMeasure P] (x : X) :
    condProbTrue P x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [condProbTrue_def]
  by_cases hx0 : P.fst.real {x} = 0
  · simp [hx0]
  · have hfst_pos : 0 < P.fst.real {x} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hx0)
    have hle : P.real {(x, true)} ≤ P.fst.real {x} := by
      rw [Measure.real, Measure.real, Measure.fst_apply (measurableSet_singleton x)]
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ⟨a, b⟩ h ↦ ?_)
      simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h
      simp [h.1]
    exact ⟨div_nonneg measureReal_nonneg hfst_pos.le, (div_le_one hfst_pos).mpr hle⟩

private lemma real_fst_eq_add_bool_noisy [MeasurableSingletonClass X]
    (P : Measure (X × Bool)) [IsFiniteMeasure P] (x : X) :
    P.fst.real {x} = P.real {(x, true)} + P.real {(x, false)} := by
  have hpre :
      (Prod.fst : X × Bool → X) ⁻¹' {x} = ({(x, true)} : Set (X × Bool)) ∪ {(x, false)} := by
    ext ⟨a, b⟩
    cases b <;> simp
  rw [Measure.real, Measure.fst_apply (measurableSet_singleton x), hpre,
    measure_union (by simp) (measurableSet_singleton _),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), Measure.real, Measure.real]

/-- On support points, `P.real {(x, true)} = P.fst.real {x} * condProbTrue P x`. -/
theorem fst_mul_condProbTrue_eq (P : Measure (X × Bool)) (x : X) (hx : P.fst.real {x} ≠ 0) :
    P.fst.real {x} * condProbTrue P x = P.real {(x, true)} := by
  rw [condProbTrue_def, mul_div_cancel₀ _ hx]

/-- `condProbTrue P x` satisfies `1 / 2 < condProbTrue P x` iff
`P.real {(x, false)} < P.real {(x, true)}`. -/
theorem half_lt_condProbTrue_iff [MeasurableSingletonClass X] (P : Measure (X × Bool))
    [IsFiniteMeasure P] (x : X) (hx : P.fst.real {x} ≠ 0) :
    (1 / 2 : ℝ) < condProbTrue P x ↔ P.real {(x, false)} < P.real {(x, true)} := by
  have hpos : 0 < P.fst.real {x} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hx)
  rw [condProbTrue_def, div_lt_div_iff₀ (by norm_num) hpos, one_mul,
    real_fst_eq_add_bool_noisy P x]
  constructor <;> intro h <;> linarith

/-- `condProbTrue P x < 1 / 2` iff `P.real {(x, true)} < P.real {(x, false)}`. -/
theorem condProbTrue_lt_half_iff [MeasurableSingletonClass X] (P : Measure (X × Bool))
    [IsFiniteMeasure P] (x : X) (hx : P.fst.real {x} ≠ 0) :
    condProbTrue P x < (1 / 2 : ℝ) ↔ P.real {(x, true)} < P.real {(x, false)} := by
  have hpos : 0 < P.fst.real {x} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hx)
  rw [condProbTrue_def, div_lt_div_iff₀ hpos (by norm_num), one_mul,
    real_fst_eq_add_bool_noisy P x]
  constructor <;> intro h <;> linarith

end ConditionalClassProbability

section LosslessFibers

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Z] [MeasurableSingletonClass Z]

omit [MeasurableSingletonClass X] in
private lemma prod_finset_support (P : Measure (X × Bool)) (hP : IsFinitelySupported P) :
    ∃ SX : Finset X,
      P ((SX ×ˢ (Finset.univ : Finset Bool) : Finset (X × Bool)) : Set (X × Bool))ᶜ = 0 := by
  classical
  obtain ⟨S, hS⟩ := hP
  refine ⟨S.image Prod.fst, ?_⟩
  refine measure_mono_null (fun p hp ↦ ?_) hS
  intro hmem
  apply hp
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true]
  exact Finset.mem_image_of_mem Prod.fst hmem

private lemma pushforward_fiber_support (P : Measure (X × Bool))
    (hP : IsFinitelySupported P) {SX : Finset X}
    (hSX : P ((SX ×ˢ (Finset.univ : Finset Bool) : Finset (X × Bool)) : Set (X × Bool))ᶜ = 0)
    (f : X → Z) [DecidableEq Z] :
    (P.map fun p : X × Bool ↦ (f p.1, p.2))
      (((SX.image f) ×ˢ (Finset.univ : Finset Bool) : Finset (Z × Bool)) :
        Set (Z × Bool))ᶜ = 0 := by
  have hf_meas : AEMeasurable (fun p : X × Bool ↦ (f p.1, p.2)) P :=
    hP.aemeasurable (fun p ↦ (f p.1, p.2))
  rw [Measure.map_apply_of_aemeasurable hf_meas ((SX.image f) ×ˢ Finset.univ).measurableSet.compl]
  refine measure_mono_null (fun p hp ↦ ?_) hSX
  intro hmem
  apply hp
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true]
  exact Finset.mem_image_of_mem f (Finset.mem_product.mp hmem).1

/-- For any finitely supported probability distribution `P` on `X × Bool` and arbitrary function
`f : X → Z`, $I_P(X; Y) = I_P(f(X); Y)$ holds if and only if
$x \mapsto \mathbb{P}(Y = +1 \mid X = x)$ is constant on the support intersection of every fiber
$f^{-1}(z)$. -/
theorem mutualInfoRV_comp_eq_iff (P : Measure (X × Bool)) [IsProbabilityMeasure P]
    (hP : IsFinitelySupported P) (f : X → Z) :
    mutualInfoRV (fun p : X × Bool ↦ f p.1) Prod.snd P =
        mutualInfoRV (Prod.fst : X × Bool → X) Prod.snd P ↔
      ∀ x₁ x₂ : X, P.fst {x₁} ≠ 0 → P.fst {x₂} ≠ 0 → f x₁ = f x₂ →
        condProbTrue P x₁ = condProbTrue P x₂ := by
  classical
  obtain ⟨SX, hSX⟩ := prod_finset_support P hP
  let ρF : Measure (Z × Bool) := P.map fun p : X × Bool ↦ (f p.1, p.2)
  have hρF_supp : ρF (((SX.image f) ×ˢ (Finset.univ : Finset Bool) : Finset (Z × Bool)) :
      Set (Z × Bool))ᶜ = 0 := pushforward_fiber_support P hP hSX f
  have hP_pos_only : ∀ x : X, P.fst.real {x} ≠ 0 → x ∈ SX := fun x hx0 ↦ by
    by_contra hnot
    have ht0 := measureReal_singleton_eq_zero_of_compl_null (x := (x, true)) hSX (by simp [hnot])
    have hf0 := measureReal_singleton_eq_zero_of_compl_null (x := (x, false)) hSX (by simp [hnot])
    exact hx0 (by rw [real_fst_eq_add_bool_noisy, ht0, hf0, add_zero])
  have hf_meas : AEMeasurable (fun p : X × Bool ↦ f p.1) P :=
    hP.aemeasurable (fun p ↦ f p.1)
  have hfst_meas : AEMeasurable (Prod.fst : X × Bool → X) P := hP.aemeasurable Prod.fst
  have hsnd_meas : AEMeasurable (Prod.snd : X × Bool → Bool) P := hP.aemeasurable Prod.snd
  have hpairF : IsFinitelySupported (P.map fun p : X × Bool ↦ (p.2, f p.1)) :=
    hP.map (fun p ↦ (p.2, f p.1))
  have hpairX : IsFinitelySupported (P.map fun p : X × Bool ↦ (p.2, p.1)) :=
    hP.map Prod.swap
  have hpairF' : IsFinitelySupported (P.map fun p : X × Bool ↦ (f p.1, p.2)) :=
    hP.map (fun p ↦ (f p.1, p.2))
  have hpairX' : IsFinitelySupported (P.map fun p : X × Bool ↦ (p.1, p.2)) := by
    simpa using hP
  rw [← ENNReal.toReal_eq_toReal_iff'
    (mutualInfoRV_ne_top_of_isFinitelySupported hf_meas hsnd_meas hpairF')
    (mutualInfoRV_ne_top_of_isFinitelySupported hfst_meas hsnd_meas hpairX'),
    mutualInfoRV_comm hf_meas hsnd_meas, mutualInfoRV_comm hfst_meas hsnd_meas,
    toReal_mutualInfoRV_eq_sub_condEntropyRVSupport hsnd_meas hf_meas hpairF,
    toReal_mutualInfoRV_eq_sub_condEntropyRVSupport hsnd_meas hfst_meas hpairX]
  have hiff_ce :
      ((shannonEntropyRV Prod.snd P).toReal -
          condEntropyRVSupport Prod.snd (fun p : X × Bool ↦ f p.1) P =
        (shannonEntropyRV Prod.snd P).toReal - condEntropyRVSupport Prod.snd Prod.fst P) ↔
      condEntropyRVSupport Prod.snd (fun p : X × Bool ↦ f p.1) P =
        condEntropyRVSupport Prod.snd Prod.fst P := by
    constructor <;> intro h <;> linarith
  rw [hiff_ce]
  have hρF_prob : IsProbabilityMeasure ρF :=
    ⟨by
      rw [Measure.map_apply_of_aemeasurable (hP.aemeasurable (fun p ↦ (f p.1, p.2)))
        MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hce_F_def : condEntropyRVSupport (Prod.snd : X × Bool → Bool) (fun p : X × Bool ↦ f p.1) P =
      condEntropyRVSupport (Prod.snd : Z × Bool → Bool) Prod.fst ρF := by
    rw [condEntropyRVSupport_def, condEntropyRVSupport_def]
    congr 1
    have hmap : (P.map fun p : X × Bool ↦ (p.2, f p.1)) =
        (P.map fun p : X × Bool ↦ (f p.1, p.2)).map Prod.swap := by
      rw [AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable
        (hP.aemeasurable (fun p ↦ (f p.1, p.2)))]
      rfl
    exact hmap
  rw [hce_F_def, condEntropyRVSupport_bool_eq_sum_binEntropy hSX,
    condEntropyRVSupport_bool_eq_sum_binEntropy hρF_supp]
  have hρF_fst_eq : ∀ z : Z, ρF.fst.real {z} =
      ∑ x ∈ SX with f x = z, P.fst.real {x} := by
    intro z
    rw [Measure.real, Measure.fst_apply (measurableSet_singleton z),
      Measure.map_apply_of_aemeasurable (hP.aemeasurable (fun p ↦ (f p.1, p.2)))
        ((measurableSet_singleton z).preimage measurable_fst), ← Measure.real]
    have hpre_pre : (fun p : X × Bool ↦ (f p.1, p.2)) ⁻¹' ((Prod.fst : Z × Bool → Z) ⁻¹' {z}) =
        (fun p : X × Bool ↦ f p.1) ⁻¹' {z} := rfl
    rw [hpre_pre, IsFinitelySupported.measureReal_eq_sum hSX _, Finset.sum_product]
    simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, Fintype.sum_bool]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [real_fst_eq_add_bool_noisy]
    by_cases hfx : f x = z <;> simp [hfx]
  have hρF_true_eq : ∀ z : Z, ρF.real {(z, true)} =
      ∑ x ∈ SX with f x = z, P.real {(x, true)} := by
    intro z
    rw [Measure.real, Measure.map_apply_of_aemeasurable (hP.aemeasurable (fun p ↦ (f p.1, p.2)))
      (measurableSet_singleton (z, true)), ← Measure.real,
      IsFinitelySupported.measureReal_eq_sum hSX _, Finset.sum_product]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, Fintype.sum_bool,
      Prod.mk.injEq]
    by_cases hfx : f x = z <;> simp [hfx]
  simp_rw [← condProbTrue_def]
  have hpart : (∑ x ∈ SX, P.fst.real {x} * Real.binEntropy (condProbTrue P x)) =
      ∑ z ∈ SX.image f, ∑ x ∈ SX with f x = z,
        P.fst.real {x} * Real.binEntropy (condProbTrue P x) :=
    (Finset.sum_fiberwise_of_maps_to (s := SX) (t := SX.image f) (g := f)
      (fun x hx ↦ Finset.mem_image_of_mem f hx)
      (fun x ↦ P.fst.real {x} * Real.binEntropy (condProbTrue P x))).symm
  have hterm_le : ∀ z ∈ SX.image f,
      (∑ x ∈ SX with f x = z, P.fst.real {x} * Real.binEntropy (condProbTrue P x)) ≤
        ρF.fst.real {z} * Real.binEntropy (condProbTrue ρF z) := by
    intro z _
    by_cases hz0 : ρF.fst.real {z} = 0
    · rw [hz0, zero_mul]
      have hsum0 : (∑ x ∈ SX with f x = z, P.fst.real {x}) = 0 := by
        simpa [hρF_fst_eq z] using hz0
      have hx0_all : ∀ x ∈ SX.filter (fun x ↦ f x = z), P.fst.real {x} = 0 := by
        intro x hx
        have hnn : ∀ y ∈ SX.filter (fun x ↦ f x = z), 0 ≤ P.fst.real {y} :=
          fun _ _ ↦ measureReal_nonneg
        exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 x hx
      have hsum_zero :
          (∑ x ∈ SX with f x = z, P.fst.real {x} * Real.binEntropy (condProbTrue P x)) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by rw [hx0_all x hx, zero_mul]
      rw [hsum_zero]
    · have hz_pos : 0 < ρF.fst.real {z} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hz0)
      let t := (SX.filter fun x ↦ f x = z).filter fun x ↦ P.fst.real {x} ≠ 0
      let w : X → ℝ := fun x ↦ P.fst.real {x} / ρF.fst.real {z}
      have hw_nonneg : ∀ x ∈ t, 0 ≤ w x := fun x _ ↦
        div_nonneg measureReal_nonneg hz_pos.le
      have hw_sum : ∑ x ∈ t, w x = 1 := by
        simp only [w, ← Finset.sum_div]
        rw [div_eq_one_iff_eq hz0, hρF_fst_eq z]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hx0 : P.fst.real {x} = 0 <;> simp [hx0]
      have hp_mem : ∀ x ∈ t, condProbTrue P x ∈ Set.Icc (0 : ℝ) 1 := fun x _ ↦
        condProbTrue_mem_Icc P x
      have hconv := Real.strictConcave_binEntropy.concaveOn.le_map_sum hw_nonneg hw_sum hp_mem
      have hw_arg : (∑ x ∈ t, w x • condProbTrue P x) = condProbTrue ρF z := by
        simp only [smul_eq_mul, w]
        rw [condProbTrue_def ρF z]
        have hnum : (∑ x ∈ t, (P.fst.real {x} / ρF.fst.real {z}) * condProbTrue P x) =
            (∑ x ∈ t, P.fst.real {x} * condProbTrue P x) / ρF.fst.real {z} := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun x _ ↦ by ring
        rw [hnum, hρF_true_eq z]
        congr 1
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hx0 : P.fst.real {x} = 0
        · have hle_t : P.real {(x, true)} ≤ P.fst.real {x} := by
            rw [real_fst_eq_add_bool_noisy]; exact le_add_of_nonneg_right measureReal_nonneg
          have ht0 : P.real {(x, true)} = 0 :=
            le_antisymm (hle_t.trans_eq hx0) measureReal_nonneg
          simp [hx0, ht0]
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hx0), fst_mul_condProbTrue_eq P x hx0]
      rw [hw_arg] at hconv
      have hmul := mul_le_mul_of_nonneg_left hconv hz_pos.le
      have hlhs : (∑ x ∈ SX with f x = z, P.fst.real {x} * Real.binEntropy (condProbTrue P x)) =
          ρF.fst.real {z} * ∑ x ∈ t, w x • Real.binEntropy (condProbTrue P x) := by
        rw [Finset.mul_sum]
        simp only [smul_eq_mul, w, t]
        conv_rhs => rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hx0 : P.fst.real {x} = 0
        · simp [hx0]
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hx0)]
          field_simp [hz0]
      rwa [hlhs]
  rw [hpart]
  constructor
  · intro heq x₁ x₂ hx₁ hx₂ hfeq
    have hx₁r : P.fst.real {x₁} ≠ 0 := by
      rw [Measure.real]; exact ENNReal.toReal_ne_zero.mpr ⟨hx₁, measure_ne_top _ _⟩
    have hx₂r : P.fst.real {x₂} ≠ 0 := by
      rw [Measure.real]; exact ENNReal.toReal_ne_zero.mpr ⟨hx₂, measure_ne_top _ _⟩
    have hx₁SX := hP_pos_only x₁ hx₁r
    have hx₂SX := hP_pos_only x₂ hx₂r
    let z := f x₁
    have hz_mem : z ∈ SX.image f := Finset.mem_image_of_mem f hx₁SX
    have hz_pos : 0 < ρF.fst.real {z} := by
      rw [hρF_fst_eq z]
      refine lt_of_lt_of_le (lt_of_le_of_ne measureReal_nonneg (Ne.symm hx₁r)) ?_
      exact Finset.single_le_sum (f := fun x ↦ P.fst.real {x}) (fun _ _ ↦ measureReal_nonneg)
        (Finset.mem_filter.mpr ⟨hx₁SX, rfl⟩)
    have hdiff_nn : ∀ z' ∈ SX.image f,
        0 ≤ ρF.fst.real {z'} * Real.binEntropy (condProbTrue ρF z') -
          ∑ x ∈ SX with f x = z', P.fst.real {x} * Real.binEntropy (condProbTrue P x) :=
      fun z' hz' ↦ sub_nonneg.mpr (hterm_le z' hz')
    have hsum_diff :
        ∑ z' ∈ SX.image f,
          (ρF.fst.real {z'} * Real.binEntropy (condProbTrue ρF z') -
            ∑ x ∈ SX with f x = z', P.fst.real {x} * Real.binEntropy (condProbTrue P x)) = 0 := by
      rw [Finset.sum_sub_distrib, heq, sub_self]
    rw [Finset.sum_eq_zero_iff_of_nonneg hdiff_nn] at hsum_diff
    have hz_eq :
        ρF.fst.real {z} * Real.binEntropy (condProbTrue ρF z) =
          ∑ x ∈ SX with f x = z, P.fst.real {x} * Real.binEntropy (condProbTrue P x) :=
      sub_eq_zero.mp (hsum_diff z hz_mem)
    let t := (SX.filter fun x ↦ f x = z).filter fun x ↦ P.fst.real {x} ≠ 0
    let w : X → ℝ := fun x ↦ P.fst.real {x} / ρF.fst.real {z}
    have hw_pos : ∀ x ∈ t, 0 < w x := fun x hx ↦
      div_pos (lt_of_le_of_ne measureReal_nonneg (Ne.symm (Finset.mem_filter.mp hx).2)) hz_pos
    have hw_sum : ∑ x ∈ t, w x = 1 := by
      simp only [w, ← Finset.sum_div]
      rw [div_eq_one_iff_eq hz_pos.ne', hρF_fst_eq z, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx0 : P.fst.real {x} = 0 <;> simp [hx0]
    have hp_mem : ∀ x ∈ t, condProbTrue P x ∈ Set.Icc (0 : ℝ) 1 := fun x _ ↦
      condProbTrue_mem_Icc P x
    have hw_arg : (∑ x ∈ t, w x • condProbTrue P x) = condProbTrue ρF z := by
      simp only [smul_eq_mul, w]
      rw [condProbTrue_def ρF z]
      have hnum : (∑ x ∈ t, (P.fst.real {x} / ρF.fst.real {z}) * condProbTrue P x) =
          (∑ x ∈ t, P.fst.real {x} * condProbTrue P x) / ρF.fst.real {z} := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hnum, hρF_true_eq z]
      congr 1
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx0 : P.fst.real {x} = 0
      · have hle_t : P.real {(x, true)} ≤ P.fst.real {x} := by
          rw [real_fst_eq_add_bool_noisy]; exact le_add_of_nonneg_right measureReal_nonneg
        have ht0 : P.real {(x, true)} = 0 :=
          le_antisymm (hle_t.trans_eq hx0) measureReal_nonneg
        simp [hx0, ht0]
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hx0), fst_mul_condProbTrue_eq P x hx0]
    have hjen_eq : Real.binEntropy (∑ x ∈ t, w x • condProbTrue P x) =
        ∑ x ∈ t, w x • Real.binEntropy (condProbTrue P x) := by
      rw [hw_arg]
      have hmul_eq : ρF.fst.real {z} * Real.binEntropy (condProbTrue ρF z) =
          ρF.fst.real {z} * ∑ x ∈ t, w x • Real.binEntropy (condProbTrue P x) := by
        rw [hz_eq, Finset.mul_sum]
        simp only [smul_eq_mul, w, t]
        conv_rhs => rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hx0 : P.fst.real {x} = 0
        · simp [hx0]
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hx0)]
          field_simp [hz_pos.ne']
      exact mul_left_cancel₀ hz_pos.ne' hmul_eq
    have hconst :=
      (Real.strictConcave_binEntropy.map_sum_eq_iff_of_pos hw_pos hw_sum hp_mem).mp hjen_eq
    have hx₁t : x₁ ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hx₁SX, rfl⟩, hx₁r⟩
    have hx₂t : x₂ ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hx₂SX, hfeq.symm⟩, hx₂r⟩
    exact hconst hx₁t hx₂t
  · intro hconst
    refine Eq.symm ?_
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hz0 : ρF.fst.real {z} = 0
    · rw [hz0, zero_mul]
      have hsum0 : (∑ x ∈ SX with f x = z, P.fst.real {x}) = 0 := by
        simpa [hρF_fst_eq z] using hz0
      have hx0_all : ∀ x ∈ SX.filter (fun x ↦ f x = z), P.fst.real {x} = 0 := by
        intro x hx
        have hnn : ∀ y ∈ SX.filter (fun x ↦ f x = z), 0 ≤ P.fst.real {y} :=
          fun _ _ ↦ measureReal_nonneg
        exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 x hx
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [hx0_all x hx, zero_mul]
    · have hex : ∃ x₀ ∈ SX, f x₀ = z ∧ P.fst.real {x₀} ≠ 0 := by
        by_contra hnone
        push Not at hnone
        have hsum0 : (∑ x ∈ SX with f x = z, P.fst.real {x}) = 0 :=
          Finset.sum_eq_zero fun x hx ↦
            hnone x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
        exact hz0 (hρF_fst_eq z ▸ hsum0)
      obtain ⟨x₀, _, hfx₀, hx₀r⟩ := hex
      have hx₀_meas : P.fst {x₀} ≠ 0 := fun h0 ↦ hx₀r (by simp [Measure.real, h0])
      have hratio : condProbTrue ρF z = condProbTrue P x₀ := by
        rw [condProbTrue_def, div_eq_iff hz0, hρF_true_eq z, hρF_fst_eq z, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hfx := (Finset.mem_filter.mp hx).2
        by_cases hxr : P.fst.real {x} = 0
        · have hle_t : P.real {(x, true)} ≤ P.fst.real {x} := by
            rw [real_fst_eq_add_bool_noisy]; exact le_add_of_nonneg_right measureReal_nonneg
          have ht0 : P.real {(x, true)} = 0 :=
            le_antisymm (hle_t.trans_eq hxr) measureReal_nonneg
          rw [hxr, mul_zero, ht0]
        · have hx_meas : P.fst {x} ≠ 0 := fun h0 ↦ hxr (by simp [Measure.real, h0])
          rw [← hconst x x₀ hx_meas hx₀_meas (hfx.trans hfx₀.symm), mul_comm,
            fst_mul_condProbTrue_eq P x hxr]
      rw [hratio, hρF_fst_eq z, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hfx := (Finset.mem_filter.mp hx).2
      by_cases hxr : P.fst.real {x} = 0
      · simp [hxr]
      · have hx_meas : P.fst {x} ≠ 0 := fun h0 ↦ hxr (by simp [Measure.real, h0])
        rw [hconst x x₀ hx_meas hx₀_meas (hfx.trans hfx₀.symm)]

/-- Losslessness characterization for `[-1, 1]`-valued models in terms of conditional class
probability constancy on fibers. -/
theorem isLossless_iff_condProbTrue_const_on_fibers (P : Measure (X × Bool))
    [IsProbabilityMeasure P] (hP : IsFinitelySupported P) (f : X → Set.Icc (-1 : ℝ) 1) :
    IsLossless P f ↔
      ∀ x₁ x₂ : X, P.fst {x₁} ≠ 0 → P.fst {x₂} ≠ 0 → f x₁ = f x₂ →
        condProbTrue P x₁ = condProbTrue P x₂ := by
  rw [isLossless_def]
  exact mutualInfoRV_comp_eq_iff P hP f

/-- Empirical-measure specialization of `isLossless_iff_condProbTrue_const_on_fibers`. -/
theorem isLossless_empiricalDist_iff_condProbTrue_const_on_fibers {n : ℕ} [NeZero n]
    (S : Fin n → X × Bool) (f : X → Set.Icc (-1 : ℝ) 1) :
    IsLossless (empiricalDist S) f ↔
      ∀ x₁ x₂ : X, (empiricalDist S).fst {x₁} ≠ 0 → (empiricalDist S).fst {x₂} ≠ 0 →
        f x₁ = f x₂ →
          condProbTrue (empiricalDist S) x₁ = condProbTrue (empiricalDist S) x₂ :=
  isLossless_iff_condProbTrue_const_on_fibers (empiricalDist S)
    (isFinitelySupported_empiricalDist S) f

end LosslessFibers

section NoisyMarginAnalysis

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]

/-- If two positive-mass features `x₁, x₂` lie on the positive majority side
(`1 / 2 < condProbTrue P xᵢ`) with distinct conditional probabilities, then no margin maximizer is
lossless. -/
theorem not_isLossless_of_isMarginMaximizer_of_distinct_pos_condProbTrue
    (P : Measure (X × Bool)) [IsProbabilityMeasure P] (hP : IsFinitelySupported P)
    {h : X → ℝ} (hh : IsMarginMaximizer P h) (h_bound : ∀ x : X, h x ∈ Set.Icc (-1 : ℝ) 1)
    {x₁ x₂ : X} (hx₁ : P.fst {x₁} ≠ 0) (hx₂ : P.fst {x₂} ≠ 0)
    (hp₁ : (1 / 2 : ℝ) < condProbTrue P x₁) (hp₂ : (1 / 2 : ℝ) < condProbTrue P x₂)
    (hne : condProbTrue P x₁ ≠ condProbTrue P x₂) :
    ¬ IsLossless P (fun x ↦ ⟨h x, h_bound x⟩) := by
  intro hloss
  have hx₁r : P.fst.real {x₁} ≠ 0 := by
    rw [Measure.real]; exact ENNReal.toReal_ne_zero.mpr ⟨hx₁, measure_ne_top _ _⟩
  have hx₂r : P.fst.real {x₂} ≠ 0 := by
    rw [Measure.real]; exact ENNReal.toReal_ne_zero.mpr ⟨hx₂, measure_ne_top _ _⟩
  have hpt := ((isMarginMaximizer_iff_pointwise P hP h).1 hh).2
  have h1 : h x₁ = 1 := (hpt x₁ hx₁r).1 ((half_lt_condProbTrue_iff P x₁ hx₁r).1 hp₁)
  have h2 : h x₂ = 1 := (hpt x₂ hx₂r).1 ((half_lt_condProbTrue_iff P x₂ hx₂r).1 hp₂)
  have hfeq : (⟨h x₁, h_bound x₁⟩ : Set.Icc (-1 : ℝ) 1) = ⟨h x₂, h_bound x₂⟩ := by
    apply Subtype.ext
    exact h1.trans h2.symm
  exact hne ((isLossless_iff_condProbTrue_const_on_fibers P hP _).1 hloss x₁ x₂ hx₁ hx₂ hfeq)

/-- Dual criterion on the negative majority side (`condProbTrue P xᵢ < 1 / 2`). -/
theorem not_isLossless_of_isMarginMaximizer_of_distinct_neg_condProbTrue
    (P : Measure (X × Bool)) [IsProbabilityMeasure P] (hP : IsFinitelySupported P)
    {h : X → ℝ} (hh : IsMarginMaximizer P h) (h_bound : ∀ x : X, h x ∈ Set.Icc (-1 : ℝ) 1)
    {x₁ x₂ : X} (hx₁ : P.fst {x₁} ≠ 0) (hx₂ : P.fst {x₂} ≠ 0)
    (hp₁ : condProbTrue P x₁ < (1 / 2 : ℝ)) (hp₂ : condProbTrue P x₂ < (1 / 2 : ℝ))
    (hne : condProbTrue P x₁ ≠ condProbTrue P x₂) :
    ¬ IsLossless P (fun x ↦ ⟨h x, h_bound x⟩) := by
  intro hloss
  have hx₁r : P.fst.real {x₁} ≠ 0 := by
    rw [Measure.real]; exact ENNReal.toReal_ne_zero.mpr ⟨hx₁, measure_ne_top _ _⟩
  have hx₂r : P.fst.real {x₂} ≠ 0 := by
    rw [Measure.real]; exact ENNReal.toReal_ne_zero.mpr ⟨hx₂, measure_ne_top _ _⟩
  have hpt := ((isMarginMaximizer_iff_pointwise P hP h).1 hh).2
  have h1 : h x₁ = -1 := (hpt x₁ hx₁r).2 ((condProbTrue_lt_half_iff P x₁ hx₁r).1 hp₁)
  have h2 : h x₂ = -1 := (hpt x₂ hx₂r).2 ((condProbTrue_lt_half_iff P x₂ hx₂r).1 hp₂)
  have hfeq : (⟨h x₁, h_bound x₁⟩ : Set.Icc (-1 : ℝ) 1) = ⟨h x₂, h_bound x₂⟩ := by
    apply Subtype.ext
    exact h1.trans h2.symm
  exact hne ((isLossless_iff_condProbTrue_const_on_fibers P hP _).1 hloss x₁ x₂ hx₁ hx₂ hfeq)

/-- For every finitely supported probability distribution `P` (noisy or noiseless), there exists a
model `f : X → Set.Icc (-1 : ℝ) 1` that is simultaneously a risk minimizer and lossless, constructed
by injectively encoding `condProbTrue P x` into `[-1, 1]` with a sign-preserving tie-breaker at
`condProbTrue P x = 1 / 2`. -/
theorem exists_isRiskMinimizer_and_isLossless (P : Measure (X × Bool)) [IsProbabilityMeasure P]
    (hP : IsFinitelySupported P) :
    ∃ f : X → Set.Icc (-1 : ℝ) 1, IsRiskMinimizer P f ∧ IsLossless P f := by
  classical
  let f : X → Set.Icc (-1 : ℝ) 1 := fun x ↦
    if condProbTrue P x = 1 / 2
    then ⟨1 / 4, by norm_num⟩
    else if condProbTrue P x < 1 / 2
    then ⟨(condProbTrue P x - 1) / 2, by
      have hm := condProbTrue_mem_Icc P x
      constructor <;> linarith [hm.1, hm.2]⟩
    else ⟨(condProbTrue P x + 1) / 2, by
      have hm := condProbTrue_mem_Icc P x
      constructor <;> linarith [hm.1, hm.2]⟩
  obtain ⟨SX, hSX⟩ := prod_finset_support P hP
  refine ⟨f, ?_, ?_⟩
  · intro g
    have hbayes := isRiskMinimizer_bayesRiskMinimizer P hP g
    have hrisk_eq : risk P (fun x ↦ (f x : ℝ)) = risk P (fun x ↦ (bayesRiskMinimizer P x : ℝ)) := by
      rw [risk_eq_sum_of_isFinitelySupported hSX, risk_eq_sum_of_isFinitelySupported hSX]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [Fintype.sum_bool, labelVal_true, labelVal_false]
      by_cases hx0 : P.fst.real {x} = 0
      · have hle_t : P.real {(x, true)} ≤ P.fst.real {x} := by
          rw [real_fst_eq_add_bool_noisy]; exact le_add_of_nonneg_right measureReal_nonneg
        have hle_f : P.real {(x, false)} ≤ P.fst.real {x} := by
          rw [real_fst_eq_add_bool_noisy]; exact le_add_of_nonneg_left measureReal_nonneg
        have ht0 : P.real {(x, true)} = 0 := le_antisymm (hle_t.trans_eq hx0) measureReal_nonneg
        have hf0 : P.real {(x, false)} = 0 := le_antisymm (hle_f.trans_eq hx0) measureReal_nonneg
        simp [ht0, hf0]
      · rcases lt_trichotomy (condProbTrue P x) (1 / 2 : ℝ) with hlt | heq | hgt
        · have hne : condProbTrue P x ≠ 1 / 2 := hlt.ne
          have hval : (f x : ℝ) = (condProbTrue P x - 1) / 2 := by
            dsimp only [f]
            rw [ite_eq_right_of_eq_false _ _ (eq_false hne),
              ite_eq_left_of_eq_true _ _ (eq_true hlt)]
          have hneg : (f x : ℝ) < 0 := by
            have hm := condProbTrue_mem_Icc P x
            linarith [hm.2]
          have htf : P.real {(x, true)} < P.real {(x, false)} :=
            (condProbTrue_lt_half_iff P x hx0).1 hlt
          have hb : (bayesRiskMinimizer P x : ℝ) = -1 := bayesRiskMinimizer_coe_of_lt htf
          rw [Real.sign_of_neg hneg, hb, Real.sign_of_neg (by norm_num)]
        · have hval : (f x : ℝ) = 1 / 4 := by
            dsimp only [f]
            rw [ite_eq_left_of_eq_true _ _ (eq_true heq)]
          have hpos : 0 < (f x : ℝ) := by rw [hval]; norm_num
          have heq_prob : P.real {(x, false)} = P.real {(x, true)} := by
            have h1 : P.real {(x, true)} = P.fst.real {x} * (1 / 2) := by
              rw [← fst_mul_condProbTrue_eq P x hx0, heq]
            have h2 := real_fst_eq_add_bool_noisy P x
            linarith
          have hb : (bayesRiskMinimizer P x : ℝ) = 1 :=
            bayesRiskMinimizer_coe_of_le (le_of_eq heq_prob)
          rw [Real.sign_of_pos hpos, hb, Real.sign_one]
        · have hne : condProbTrue P x ≠ 1 / 2 := hgt.ne'
          have hnlt : ¬ condProbTrue P x < 1 / 2 := not_lt.mpr hgt.le
          have hval : (f x : ℝ) = (condProbTrue P x + 1) / 2 := by
            dsimp only [f]
            rw [ite_eq_right_of_eq_false _ _ (eq_false hne),
              ite_eq_right_of_eq_false _ _ (eq_false hnlt)]
          have hpos : 0 < (f x : ℝ) := by
            have hm := condProbTrue_mem_Icc P x
            linarith [hm.1]
          have hft : P.real {(x, false)} < P.real {(x, true)} :=
            (half_lt_condProbTrue_iff P x hx0).1 hgt
          have hb : (bayesRiskMinimizer P x : ℝ) = 1 :=
            bayesRiskMinimizer_coe_of_le hft.le
          rw [Real.sign_of_pos hpos, hb, Real.sign_one]
    exact hrisk_eq.trans_le hbayes
  · rw [isLossless_iff_condProbTrue_const_on_fibers P hP]
    intro x₁ x₂ _ _ hfeq
    have hval : (f x₁ : ℝ) = (f x₂ : ℝ) := congrArg Subtype.val hfeq
    have hm1 := condProbTrue_mem_Icc P x₁
    have hm2 := condProbTrue_mem_Icc P x₂
    dsimp only [f] at hval
    split_ifs at hval with heq1 heq2 hlt2 hlt1 heq2' hlt2'
    · exact heq1.trans heq2.symm
    · linarith [hm2.1]
    · linarith [hm2.2]
    · linarith [hm1.1]
    · linarith
    · linarith [hm1.1, hm2.1]
    · linarith [hm1.2]
    · linarith [hm1.2, hm2.2]
    · linarith

end NoisyMarginAnalysis

end Papers.arxiv_2001_10318
