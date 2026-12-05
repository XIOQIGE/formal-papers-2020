module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Tania Roa, Soledad Torres, and Ciprian Tudor, "Limit
distribution of the least square estimator with observations sampled at random
times driven by standard Brownian motion", arXiv:2012.08966v1 (2020-12-16),
https://arxiv.org/abs/2012.08966v1. Original paper copyright (c) 2020 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2012_08966.Defs
public import Papers.arxiv_2012_08966.StoppedBrownian
public import Papers.arxiv_2012_08966.Jittered

import PaperLib.Probability.FunctionalLimit.Donsker
import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2012_08966.JitteredBracket
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Joint Model Inhabitation and Source Discrepancy Counterexamples (`arXiv:2012.08966`)

This module provides:
1. **Joint model inhabitation (`exists_joint_jittered_renewal_brownian_model`)**: constructs a
   concrete probability space `(Ω, P)` carrying a standard real Brownian motion `W`, uniform
   jittered sampling perturbations `ν` on `[-1 / (2N), 1 / (2N)]` with second-moment constant
   `c₁ = 1 / 12`, and exponential renewal inter-arrival times `t` of rate `N`, such that `W` is
   independent of both `ν` and `t`. This confirms that all theorem hypotheses in this
   formalization hold jointly on a non-degenerate model.
2. **Compiling counterexamples for compiled statement discrepancies**:
   - `erratum_L2_conv_alpha_lt_one`: for `0 < α < 1`, `∫ (Q_N - 1 / 3)² ∂P → (1 - α³)² / 9 > 0`
     as `N → ∞`, showing that the `1 / 3` limit in Proposition 2 (`\label{L2-conv}`, line 488)
     requires `α = 1` whereas the general limit is `α³ / 3`.
   - `erratum_non_gaussian_fourth_moment`: for `N = 2` and uniform jittered noise (`c₁ = 1 / 12`),
     `∫ (2 A₂)⁴ ∂P > 3 * (∫ (2 A₂)² ∂P)²`, showing that `N A_N` is a non-degenerate Gaussian scale
     mixture rather than a pure Gaussian `√(E[(N A_N)²]) Z` as written in eq. (`\label{6d-1}`,
     line 537).
   - `erratum_AD_unscaled_obs_identity`: proves the algebraic identity
     `∑ i < m, τ_{i+1} Y_{τ_{i+1}} = a * N * D_N + N * A_N`, showing that for `a ≠ 0` the
     unscaled observation sum in eq. (`\label{AD}`, line 438) differs from `A_N` and diverges to
     `±∞` as `N → ∞`.

## Main declarations

- `Papers.«arxiv-2012.08966».exists_joint_jittered_renewal_brownian_model`
- `Papers.«arxiv-2012.08966».erratum_L2_conv_alpha_lt_one`
- `Papers.«arxiv-2012.08966».erratum_non_gaussian_fourth_moment`
- `Papers.«arxiv-2012.08966».erratum_AD_unscaled_obs_identity`

## Source correspondence

`RandomTimes-ARXIV.tex`:
- Section 2.1 (`\label{js}`, `\label{2d-1}`, `\label{rp}`, lines 361–382):
  `exists_joint_jittered_renewal_brownian_model`.
- Section 3 (`\label{AD}`, line 438): `erratum_AD_unscaled_obs_identity`.
- Section 4 (`\label{L2-conv}`, line 488; `\label{6d-1}`, line 537):
  `erratum_L2_conv_alpha_lt_one`, `erratum_non_gaussian_fourth_moment`.

## Formalization notes

Documents and provides compiling counterexamples on genuine carriers for the three compiled
statement/equation discrepancies in `RandomTimes-ARXIV.tex`
(`arXiv:2012.08966v1`, 2020-12-16):
- Proposition 2 (`\label{L2-conv}`, line 488): states `lim_{N → ∞} E[(Q_N - 1/3)²] = 0` without
  specifying `α = 1`; for `0 < α < 1`, the limit is `(1 - α³)² / 9 > 0`.
- Equation (`\label{6d-1}`, line 537): writes `E[h(N A_N)] = E[h(√(E[(N A_N)²]) Z)]` for general
  `h`, which fails for `h(x) = x⁴` whenever `Var(Q_N) > 0` (`N ≥ 2`).
- Equation (`\label{AD}`, line 438): writes `A_N = ∑_{i=0}^{N_α - 1} τ_{i+1} Y_{τ_{i+1}}` instead
  of `N⁻¹ ∑_{i=0}^{N_α - 1} τ_{i+1} ΔW_{τ_{i+1}}`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal Nat NNReal Topology

namespace Papers.arxiv_2012_08966

/-! ### 1. Concrete Joint Model Inhabitation -/

section JointModel

private noncomputable def jitteredUnitMeasure (N : ℕ) : Measure ℝ :=
  if 1 ≤ N then uniformMeasure (-(1 / (2 * (N : ℝ)))) (1 / (2 * (N : ℝ)))
  else uniformMeasure 0 1

private lemma isProbabilityMeasure_jitteredUnitMeasure (N : ℕ) :
    IsProbabilityMeasure (jitteredUnitMeasure N) := by
  by_cases hN : 1 ≤ N
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hlt : -(1 / (2 * (N : ℝ))) < 1 / (2 * (N : ℝ)) := by
      have : 0 < 1 / (2 * (N : ℝ)) := by positivity
      linarith
    simp only [jitteredUnitMeasure, hN, ↓reduceIte]
    exact isProbabilityMeasure_uniformMeasure hlt
  · simp only [jitteredUnitMeasure, hN, ↓reduceIte]
    exact isProbabilityMeasure_uniformMeasure zero_lt_one

private noncomputable def renewalUnitMeasure (N : ℕ) : Measure ℝ :=
  if 1 ≤ N then expMeasure (N : ℝ) else expMeasure 1

private lemma isProbabilityMeasure_renewalUnitMeasure (N : ℕ) :
    IsProbabilityMeasure (renewalUnitMeasure N) := by
  by_cases hN : 1 ≤ N
  · simp only [renewalUnitMeasure, hN, ↓reduceIte]
    exact isProbabilityMeasure_expMeasure (Nat.cast_pos.mpr hN)
  · simp only [renewalUnitMeasure, hN, ↓reduceIte]
    exact isProbabilityMeasure_expMeasure zero_lt_one

private lemma uniformMeasure_zero_one_map_one_sub :
    (uniformMeasure 0 1).map (fun x : ℝ ↦ 1 - x) = uniformMeasure 0 1 := by
  refine Measure.ext_of_Iic _ _ fun t ↦ ?_
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic, uniformMeasure_apply,
    uniformMeasure_apply]
  congr 1
  by_cases ht0 : t < 0
  · have h1 : (fun x : ℝ ↦ 1 - x) ⁻¹' Set.Iic t ∩ Set.Ioc 0 1 = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioc,
        Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro hxt hx0; linarith
    have h2 : Set.Iic t ∩ Set.Ioc (0 : ℝ) 1 = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, Set.mem_empty_iff_false,
        iff_false, not_and, not_le]
      intro hxt hx0; linarith
    rw [h1, h2]
  · push Not at ht0
    by_cases ht1 : 1 ≤ t
    · have h1 : (fun x : ℝ ↦ 1 - x) ⁻¹' Set.Iic t ∩ Set.Ioc 0 1 = Set.Ioc 0 1 := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioc,
          and_iff_right_iff_imp]
        intro hx; linarith [hx.1]
      have h2 : Set.Iic t ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 1 := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, and_iff_right_iff_imp]
        intro hx; linarith [hx.2]
      rw [h1, h2]
    · push Not at ht1
      have h2 : Set.Iic t ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 t := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
        exact ⟨fun ⟨hxt, hx0, _⟩ ↦ ⟨hx0, hxt⟩, fun ⟨hx0, hxt⟩ ↦ ⟨hxt, hx0, hxt.trans ht1.le⟩⟩
      have heq : (fun x : ℝ ↦ 1 - x) ⁻¹' Set.Iic t ∩ Set.Ioc 0 1 = Set.Icc (1 - t) 1 := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioc, Set.mem_Icc]
        exact ⟨fun ⟨hxt, _, hx1⟩ ↦ ⟨by linarith, hx1⟩,
          fun ⟨h1t, hx1⟩ ↦ ⟨by linarith, by linarith, hx1⟩⟩
      rw [heq, h2, Real.volume_Icc, Real.volume_Ioc]
      congr 1; ring

private lemma isJitteredNoise_pi :
    IsJitteredNoise
      (Measure.infinitePi fun p : ℕ × ℕ ↦ jitteredUnitMeasure p.1)
      (fun N i (ω : ℕ × ℕ → ℝ) ↦ ω (N, i)) (1 / 12) := by
  let Pν : Measure (ℕ × ℕ → ℝ) := Measure.infinitePi fun p : ℕ × ℕ ↦ jitteredUnitMeasure p.1
  have _ : ∀ p : ℕ × ℕ, IsProbabilityMeasure (jitteredUnitMeasure p.1) :=
    fun p ↦ isProbabilityMeasure_jitteredUnitMeasure p.1
  have hcoord (p : ℕ × ℕ) :
      HasLaw (fun ω : ℕ × ℕ → ℝ ↦ ω p) (jitteredUnitMeasure p.1) Pν :=
    ⟨(measurable_pi_apply p).aemeasurable, (Measure.infinitePi_map_eval _ p)⟩
  have hind_all : iIndepFun (fun (p : ℕ × ℕ) (ω : ℕ × ℕ → ℝ) ↦ ω p) Pν :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi hcoord
      aemeasurable_id).mpr ⟨aemeasurable_id, Measure.map_id⟩
  refine ⟨by norm_num, fun N hN ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hbd_pos : 0 < 1 / (2 * (N : ℝ)) := by positivity
  have hlt : -(1 / (2 * (N : ℝ))) < 1 / (2 * (N : ℝ)) := by linarith
  have hunit_eq : jitteredUnitMeasure N =
      uniformMeasure (-(1 / (2 * (N : ℝ)))) (1 / (2 * (N : ℝ))) := by
    simp [jitteredUnitMeasure, hN]
  have hlaw_i (i : ℕ) :
      HasLaw (fun ω : ℕ × ℕ → ℝ ↦ ω (N, i))
        (uniformMeasure (-(1 / (2 * (N : ℝ)))) (1 / (2 * (N : ℝ)))) Pν := by
    simpa only [hunit_eq] using hcoord (N, i)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hinj : Function.Injective (fun i : Fin N ↦ (N, i.1 + 1)) := by
      intro i j hij; ext; exact Nat.succ.inj (Prod.mk.inj hij).2
    exact hind_all.precomp hinj
  · intro i
    exact (hlaw_i (i.1 + 1)).identDistrib (hlaw_i 1)
  · intro i _ _
    exact ⟨(measurable_pi_apply (N, i)).aemeasurable, hasPDF_of_hasLaw_uniformMeasure (hlaw_i i)⟩
  · intro i _ _
    rw [(hlaw_i i).map_eq]
    have haff := map_uniformMeasure_affine (a := -(1 / (2 * (N : ℝ)))) (b := 1 / (2 * (N : ℝ))) hlt
    rw [← haff, Measure.map_map measurable_neg (by fun_prop)]
    have hcomp :
        (Neg.neg ∘ fun x : ℝ ↦ -(1 / (2 * (N : ℝ))) +
          (1 / (2 * (N : ℝ)) - -(1 / (2 * (N : ℝ)))) * x) =
        (fun x : ℝ ↦ -(1 / (2 * (N : ℝ))) +
          (1 / (2 * (N : ℝ)) - -(1 / (2 * (N : ℝ)))) * x) ∘ (fun x : ℝ ↦ 1 - x) := by
      ext x; simp only [Function.comp_apply]; ring
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), uniformMeasure_zero_one_map_one_sub]
  · intro i _ _
    have hae := ((hlaw_i i).ae_iff measurableSet_Ioc.mem).mpr ae_mem_Ioc_uniformMeasure
    filter_upwards [hae] with ω hω
    exact Set.Ioc_subset_Icc_self hω
  · intro i _ _
    let μu := uniformMeasure (-(1 / (2 * (N : ℝ)))) (1 / (2 * (N : ℝ)))
    have hvar : variance id μu = ∫ x : ℝ, x ^ 2 ∂μu := by
      rw [variance_eq_integral measurable_id.aemeasurable]
      simp only [id_eq]
      rw [integral_id_uniformMeasure hlt]
      simp
    change ∫ ω, (fun x : ℝ ↦ x ^ 2) (ω (N, i)) ∂Pν = _
    rw [← integral_map (hlaw_i i).aemeasurable (continuous_pow 2).aestronglyMeasurable,
      (hlaw_i i).map_eq]
    change ∫ x : ℝ, x ^ 2 ∂μu = _
    rw [← hvar, variance_id_uniformMeasure hlt]
    have hlen : 1 / (2 * (N : ℝ)) - -(1 / (2 * (N : ℝ))) = 1 / (N : ℝ) := by field_simp; ring
    rw [hlen]; field_simp

private lemma isRenewalIncrements_pi :
    IsRenewalIncrements
      (Measure.infinitePi fun p : ℕ × ℕ ↦ renewalUnitMeasure p.1)
      (fun N j (ω : ℕ × ℕ → ℝ) ↦ ω (N, j)) := by
  let Pt : Measure (ℕ × ℕ → ℝ) := Measure.infinitePi fun p : ℕ × ℕ ↦ renewalUnitMeasure p.1
  have _ : ∀ p : ℕ × ℕ, IsProbabilityMeasure (renewalUnitMeasure p.1) :=
    fun p ↦ isProbabilityMeasure_renewalUnitMeasure p.1
  have hcoord (p : ℕ × ℕ) :
      HasLaw (fun ω : ℕ × ℕ → ℝ ↦ ω p) (renewalUnitMeasure p.1) Pt :=
    ⟨(measurable_pi_apply p).aemeasurable, (Measure.infinitePi_map_eval _ p)⟩
  have hind_all : iIndepFun (fun (p : ℕ × ℕ) (ω : ℕ × ℕ → ℝ) ↦ ω p) Pt :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi hcoord
      aemeasurable_id).mpr ⟨aemeasurable_id, Measure.map_id⟩
  intro N hN
  refine ⟨?_, ?_⟩
  · have hinj : Function.Injective (fun j : ℕ ↦ (N, j + 1)) := by
      intro j₁ j₂ hij; exact Nat.succ.inj (Prod.mk.inj hij).2
    exact hind_all.precomp hinj
  · intro j _
    have hunit : renewalUnitMeasure N = expMeasure (N : ℝ) := by simp [renewalUnitMeasure, hN]
    simpa only [hunit] using hcoord (N, j)

private lemma isJitteredNoise_comap {Ω Ω₁ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁]
    {P : Measure Ω} {P₁ : Measure Ω₁} {proj : Ω → Ω₁} (hproj : Measurable proj)
    (hmap : P.map proj = P₁) {ν₀ : ℕ → ℕ → Ω₁ → ℝ} {c₁ : ℝ} (hν : IsJitteredNoise P₁ ν₀ c₁) :
    IsJitteredNoise P (fun N i ω ↦ ν₀ N i (proj ω)) c₁ := by
  have _ : IsProbabilityMeasure P₁ := hν.isProbabilityMeasure
  have _ : IsProbabilityMeasure P := ⟨by
    rw [← Set.preimage_univ (f := proj), ← Measure.map_apply hproj MeasurableSet.univ, hmap]
    exact measure_univ⟩
  refine ⟨hν.pos_const, fun N hN ↦ ?_⟩
  have hae_i (i : ℕ) (hi1 : 1 ≤ i) (hiN : i ≤ N) : AEMeasurable (ν₀ N i) (P.map proj) := by
    rw [hmap]; exact hν.aemeasurable_noise hN hi1 hiN
  have hmap_i (i : ℕ) (hi1 : 1 ≤ i) (hiN : i ≤ N) :
      P.map (fun ω ↦ ν₀ N i (proj ω)) = P₁.map (ν₀ N i) := by
    have hcomp : (fun ω ↦ ν₀ N i (proj ω)) = (ν₀ N i) ∘ proj := rfl
    rw [hcomp, ← (hae_i i hi1 hiN).map_map_of_aemeasurable hproj.aemeasurable, hmap]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hae_fin : AEMeasurable (fun x (i : Fin N) ↦ ν₀ N (i.1 + 1) x) (P.map proj) :=
      aemeasurable_pi_iff.mpr fun i ↦ hae_i (i.1 + 1) (Nat.succ_pos i.1) i.2
    change iIndepFun (fun i ω ↦ ((fun x (i : Fin N) ↦ ν₀ N (i.1 + 1) x) ∘ proj) ω i) P
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀ (hae_fin.comp_measurable hproj),
      ← hae_fin.map_map_of_aemeasurable hproj.aemeasurable, hmap]
    have hpi :
        (Measure.infinitePi fun i : Fin N ↦
          Measure.map (fun ω ↦ ((fun x (i : Fin N) ↦ ν₀ N (i.1 + 1) x) ∘ proj) ω i) P) =
        (Measure.infinitePi fun i : Fin N ↦ Measure.map (ν₀ N (i.1 + 1)) P₁) := by
      congr 1; funext i; exact hmap_i _ (Nat.succ_pos _) (Fin.isLt _)
    rw [hpi]
    have hae_fin₁ : AEMeasurable (fun x (i : Fin N) ↦ ν₀ N (i.1 + 1) x) P₁ := by
      rwa [hmap] at hae_fin
    exact (iIndepFun_iff_map_fun_eq_infinitePi_map₀ hae_fin₁).mp (hν.iIndepFun hN)
  · intro i
    exact ⟨(hae_i (i.1 + 1) (Nat.succ_pos i.1) i.2).comp_measurable hproj,
      (hae_i 1 le_rfl hN).comp_measurable hproj, by
        rw [hmap_i _ (Nat.succ_pos i.1) i.2, hmap_i 1 le_rfl hN]
        exact (hν.identDistrib hN i).map_eq⟩
  · intro i hi1 hiN
    refine ⟨(hae_i i hi1 hiN).comp_measurable hproj, ?_⟩
    exact {
      aemeasurable' := (hae_i i hi1 hiN).comp_measurable hproj
      haveLebesgueDecomposition' := inferInstance
      absolutelyContinuous' := by
        rw [hmap_i i hi1 hiN]
        exact (hν.hasPDF_noise hN hi1 hiN).absolutelyContinuous
    }
  · intro i hi1 hiN
    rw [hmap_i i hi1 hiN]
    exact hν.map_neg_eq hN hi1 hiN
  · intro i hi1 hiN
    have hae : ∀ᵐ x ∂(P.map proj),
        ν₀ N i x ∈ Set.Icc (-(1 / (2 * (N : ℝ)))) (1 / (2 * (N : ℝ))) := by
      rw [hmap]; exact hν.ae_mem_Icc hN hi1 hiN
    exact ae_of_ae_map hproj.aemeasurable hae
  · intro i hi1 hiN
    have hae_sq : AEStronglyMeasurable (fun x ↦ ν₀ N i x ^ 2) (P.map proj) :=
      ((hae_i i hi1 hiN).pow_const 2).aestronglyMeasurable
    change ∫ ω, (fun x ↦ ν₀ N i x ^ 2) (proj ω) ∂P = _
    rw [← integral_map hproj.aemeasurable hae_sq, hmap]
    exact hν.integral_sq_noise hN hi1 hiN

private lemma isRenewalIncrements_comap {Ω Ω₁ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁]
    {P : Measure Ω} {P₁ : Measure Ω₁} {proj : Ω → Ω₁} (hproj : Measurable proj)
    (hmap : P.map proj = P₁) {t₀ : ℕ → ℕ → Ω₁ → ℝ} (ht : IsRenewalIncrements P₁ t₀) :
    IsRenewalIncrements P (fun N j ω ↦ t₀ N j (proj ω)) := by
  have _ : IsProbabilityMeasure P₁ := ht.isProbabilityMeasure
  have _ : IsProbabilityMeasure P := ⟨by
    rw [← Set.preimage_univ (f := proj), ← Measure.map_apply hproj MeasurableSet.univ, hmap]
    exact measure_univ⟩
  intro N hN
  have hae_j (j : ℕ) (hj : 1 ≤ j) : AEMeasurable (t₀ N j) (P.map proj) := by
    rw [hmap]; exact (ht.hasLaw hN hj).aemeasurable
  have hmap_j (j : ℕ) (hj : 1 ≤ j) : P.map (fun ω ↦ t₀ N j (proj ω)) = P₁.map (t₀ N j) := by
    have hcomp : (fun ω ↦ t₀ N j (proj ω)) = (t₀ N j) ∘ proj := rfl
    rw [hcomp, ← (hae_j j hj).map_map_of_aemeasurable hproj.aemeasurable, hmap]
  refine ⟨?_, ?_⟩
  · have hae_nat : AEMeasurable (fun x (j : ℕ) ↦ t₀ N (j + 1) x) (P.map proj) :=
      aemeasurable_pi_iff.mpr fun j ↦ hae_j (j + 1) (Nat.succ_pos j)
    change iIndepFun (fun j ω ↦ ((fun x (j : ℕ) ↦ t₀ N (j + 1) x) ∘ proj) ω j) P
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀ (hae_nat.comp_measurable hproj),
      ← hae_nat.map_map_of_aemeasurable hproj.aemeasurable, hmap]
    have hpi :
        (Measure.infinitePi fun j : ℕ ↦
          Measure.map (fun ω ↦ ((fun x (j : ℕ) ↦ t₀ N (j + 1) x) ∘ proj) ω j) P) =
        (Measure.infinitePi fun j : ℕ ↦ Measure.map (t₀ N (j + 1)) P₁) := by
      congr 1; funext j; exact hmap_j _ (Nat.succ_pos _)
    rw [hpi]
    have hae_nat₁ : AEMeasurable (fun x (j : ℕ) ↦ t₀ N (j + 1) x) P₁ := by
      rwa [hmap] at hae_nat
    exact (iIndepFun_iff_map_fun_eq_infinitePi_map₀ hae_nat₁).mp (ht.iIndepFun hN)
  · intro j hj
    exact ⟨(hae_j j hj).comp_measurable hproj,
      (hmap_j j hj).trans (ht.hasLaw hN hj).map_eq⟩

/-- **Joint model inhabitation**: there exists a probability space `(Ω, P)` carrying a standard
real Brownian motion `W`, uniform jittered perturbations `ν` on `[-1 / (2N), 1 / (2N)]` with
second-moment constant `c₁ = 1 / 12`, and exponential renewal inter-arrival times `t` of rate `N`,
such that `W` is independent of both `ν` and `t`. -/
theorem exists_joint_jittered_renewal_brownian_model :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (W : ℝ≥0 → Ω → ℝ) (ν : ℕ → ℕ → Ω → ℝ) (t : ℕ → ℕ → Ω → ℝ),
      IsBrownianReal W P ∧
      IsJitteredNoise P ν (1 / 12) ∧
      IsRenewalIncrements P t ∧
      (∀ N : ℕ, 1 ≤ N →
        IndepFun (fun ω (i : Fin N) ↦ ν N (i.1 + 1) ω) (fun ω s ↦ W s ω) P) ∧
      (∀ N : ℕ, 1 ≤ N →
        IndepFun (fun ω (j : ℕ) ↦ t N (j + 1) ω) (fun ω s ↦ W s ω) P) := by
  obtain ⟨Ω₁, mΩ₁, P₁, hP₁, W₀, hW₀, -⟩ := exists_standard_brownian_motion
  obtain ⟨γW₀, hγW₀_meas, -, hγW₀_ae, -⟩ := exists_clean_brownian_continuousMap.{_, 0} hW₀
  let Pν : Measure (ℕ × ℕ → ℝ) := Measure.infinitePi fun p : ℕ × ℕ ↦ jitteredUnitMeasure p.1
  let Pt : Measure (ℕ × ℕ → ℝ) := Measure.infinitePi fun p : ℕ × ℕ ↦ renewalUnitMeasure p.1
  have _ : ∀ p : ℕ × ℕ, IsProbabilityMeasure (jitteredUnitMeasure p.1) :=
    fun p ↦ isProbabilityMeasure_jitteredUnitMeasure p.1
  have _ : ∀ p : ℕ × ℕ, IsProbabilityMeasure (renewalUnitMeasure p.1) :=
    fun p ↦ isProbabilityMeasure_renewalUnitMeasure p.1
  let Ω := Ω₁ × (ℕ × ℕ → ℝ) × (ℕ × ℕ → ℝ)
  let P : Measure Ω := P₁.prod (Pν.prod Pt)
  let W : ℝ≥0 → Ω → ℝ := fun s ω ↦ W₀ s ω.1
  let ν : ℕ → ℕ → Ω → ℝ := fun N i ω ↦ ω.2.1 (N, i)
  let t : ℕ → ℕ → Ω → ℝ := fun N j ω ↦ ω.2.2 (N, j)
  have hmap_fst : P.map Prod.fst = P₁ := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hmap_ν : P.map (fun ω : Ω ↦ ω.2.1) = Pν := by
    have hcomp : (fun ω : Ω ↦ ω.2.1) = Prod.fst ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map measurable_fst measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]
  have hmap_t : P.map (fun ω : Ω ↦ ω.2.2) = Pt := by
    have hcomp : (fun ω : Ω ↦ ω.2.2) = Prod.snd ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map measurable_snd measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]
  have hind_fst_snd : IndepFun (Prod.fst : Ω → Ω₁) Prod.snd P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map
      measurable_fst.aemeasurable measurable_snd.aemeasurable]
    rw [Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, measure_univ, one_smul, one_smul]
    exact Measure.map_id
  have hae_W : (fun ω s ↦ W s ω) =ᵐ[P] (fun ω s ↦ γW₀ ω.1 s) := by
    have hae₁ : ∀ᵐ ω₁ ∂(P.map Prod.fst), ∀ s : ℝ≥0, W₀ s ω₁ = γW₀ ω₁ s := by
      rw [hmap_fst]; exact hγW₀_ae
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hae₁] with ω hω
    ext s; exact hω s
  have hmeas_γW₀ : Measurable (fun (ω₁ : Ω₁) (s : ℝ≥0) ↦ γW₀ ω₁ s) :=
    measurable_pi_iff.mpr fun s ↦ (ContinuousMap.measurable_eval (Y := ℝ) s).comp hγW₀_meas
  refine ⟨Ω, inferInstance, P, inferInstance, W, ν, t, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨fun I ↦ ?_⟩, ?_⟩
    · have hcomp : (fun ω : Ω ↦ I.restrict (W · ω)) =
          (fun ω₁ : Ω₁ ↦ I.restrict (W₀ · ω₁)) ∘ Prod.fst := rfl
      rw [hcomp]
      have hlaw₁ := hW₀.hasLaw I
      have hae_fst : AEMeasurable (fun ω₁ : Ω₁ ↦ I.restrict (W₀ · ω₁)) (P.map Prod.fst) := by
        rw [hmap_fst]; exact hlaw₁.aemeasurable
      exact ⟨hae_fst.comp_measurable measurable_fst, by
        rw [← hae_fst.map_map_of_aemeasurable measurable_fst.aemeasurable, hmap_fst, hlaw₁.map_eq]⟩
    · let N₀ : Set Ω₁ := toMeasurable P₁ {ω₁ : Ω₁ | Continuous (W₀ · ω₁)}ᶜ
      have hN₀_meas : MeasurableSet N₀ := measurableSet_toMeasurable P₁ _
      have hN₀_null : P₁ N₀ = 0 :=
        (measure_toMeasurable _).trans (ae_iff.mp hW₀.cont)
      have hP_null : P (Prod.fst ⁻¹' N₀) = 0 := by
        rw [← Measure.map_apply measurable_fst hN₀_meas, hmap_fst, hN₀_null]
      filter_upwards [compl_mem_ae_iff.mpr hP_null] with ω hω
      by_contra hnc
      exact hω (subset_toMeasurable P₁ _ hnc)
  · exact isJitteredNoise_comap (measurable_fst.comp measurable_snd) hmap_ν isJitteredNoise_pi
  · exact isRenewalIncrements_comap (measurable_snd.comp measurable_snd) hmap_t
      isRenewalIncrements_pi
  · intro N _
    have h1 : (fun ω : Ω ↦ fun i : Fin N ↦ ν N (i.1 + 1) ω) =
        (fun y : (ℕ × ℕ → ℝ) × (ℕ × ℕ → ℝ) ↦ fun i : Fin N ↦ y.1 (N, i.1 + 1)) ∘ Prod.snd := rfl
    have h2 : (fun ω : Ω ↦ fun s : ℝ≥0 ↦ γW₀ ω.1 s) =
        (fun ω₁ : Ω₁ ↦ fun s : ℝ≥0 ↦ γW₀ ω₁ s) ∘ Prod.fst := rfl
    have hind_γ : IndepFun (fun ω (i : Fin N) ↦ ν N (i.1 + 1) ω)
        (fun ω s ↦ γW₀ ω.1 s) P := by
      rw [h1, h2]
      exact hind_fst_snd.symm.comp
        (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply _).comp measurable_fst) hmeas_γW₀
    exact hind_γ.congr EventuallyEq.rfl hae_W.symm
  · intro N _
    have h1 : (fun ω : Ω ↦ fun j : ℕ ↦ t N (j + 1) ω) =
        (fun y : (ℕ × ℕ → ℝ) × (ℕ × ℕ → ℝ) ↦ fun j : ℕ ↦ y.2 (N, j + 1)) ∘ Prod.snd := rfl
    have h2 : (fun ω : Ω ↦ fun s : ℝ≥0 ↦ γW₀ ω.1 s) =
        (fun ω₁ : Ω₁ ↦ fun s : ℝ≥0 ↦ γW₀ ω₁ s) ∘ Prod.fst := rfl
    have hind_γ : IndepFun (fun ω (j : ℕ) ↦ t N (j + 1) ω)
        (fun ω s ↦ γW₀ ω.1 s) P := by
      rw [h1, h2]
      exact hind_fst_snd.symm.comp
        (measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply _).comp measurable_snd) hmeas_γW₀
    exact hind_γ.congr EventuallyEq.rfl hae_W.symm

end JointModel

/-! ### 2. Compiling Counterexamples for Statement Discrepancies -/

section ErrataCounterexamples

/-- **Counterexample to Proposition 2 (`\label{L2-conv}`, line 488) for `0 < α < 1`**:
under jittered sampling with `0 < α < 1`, `∫ (Q_N - 1/3)² ∂P → (1 - α³)² / 9 > 0` as `N → ∞`,
showing that the limit `0` in Proposition 2 holds only when `α = 1`. -/
theorem erratum_L2_conv_alpha_lt_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν : ℕ → ℕ → Ω → ℝ} {c₁ : ℝ} (hν : IsJitteredNoise P ν c₁)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < (1 - α ^ 3) ^ 2 / 9 ∧
      Tendsto (fun N : ℕ ↦ ∫ ω, (bracketStat (obsCount α N) (jitteredTime N · ν) ω - 1 / 3) ^ 2 ∂P)
        atTop (𝓝 ((1 - α ^ 3) ^ 2 / 9)) := by
  have _ : IsProbabilityMeasure P := hν.isProbabilityMeasure
  have hpos : 0 < (1 - α ^ 3) ^ 2 / 9 := by
    have hlt : α ^ 3 < 1 := pow_lt_one₀ hα0.le hα1 (by norm_num)
    positivity
  refine ⟨hpos, ?_⟩
  have hL2 := integral_sq_bracketStat_sub_tendsto_zero_jittered hν hα0 hα1.le
  have hint_diff (N : ℕ) :
      Integrable (fun ω ↦ bracketStat (obsCount α N) (jitteredTime N · ν) ω - α ^ 3 / 3) P := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · exact (integrable_bracketStat_jittered hν hN (obsCount_le_self hα1.le N)).sub
        (integrable_const _)
  have hint_sq (N : ℕ) :
      Integrable
        (fun ω ↦ (bracketStat (obsCount α N) (jitteredTime N · ν) ω - α ^ 3 / 3) ^ 2) P := by
    have hmN := obsCount_le_self hα1.le N
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · exact (integral_sq_sub_le_of_ae_abs_le (B := 5 + α ^ 3 / 3)
        (aemeasurable_bracketStat_jittered hν hmN)
        ((ae_bracketStat_nonneg_le hν hN hmN).mono fun ω hω ↦
          (abs_sub _ _).trans (by
            rw [abs_of_nonneg hω.1, abs_of_nonneg (by positivity)]; linarith [hω.2]))).1
  have hL1 : Tendsto
      (fun N : ℕ ↦ ∫ ω, (bracketStat (obsCount α N) (jitteredTime N · ν) ω - α ^ 3 / 3) ∂P)
      atTop (𝓝 0) := by
    have hsqrt : Tendsto
        (fun N : ℕ ↦ √(∫ ω, (bracketStat (obsCount α N) (jitteredTime N · ν) ω - α ^ 3 / 3) ^ 2 ∂P))
        atTop (𝓝 0) := by
      simpa using hL2.sqrt
    refine squeeze_zero_norm' (Eventually.of_forall fun N ↦ ?_) hsqrt
    rw [Real.norm_eq_abs]
    let f : Ω → ℝ := fun ω ↦ bracketStat (obsCount α N) (jitteredTime N · ν) ω - α ^ 3 / 3
    let m : ℝ := ∫ ω, |f ω| ∂P
    have hv : 0 ≤ ∫ ω, (|f ω| - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have heq_v : ∫ ω, (|f ω| - m) ^ 2 ∂P = (∫ ω, f ω ^ 2 ∂P) - m ^ 2 := by
      calc ∫ ω, (|f ω| - m) ^ 2 ∂P
          = ∫ ω, (f ω ^ 2 - 2 * m * |f ω| + m ^ 2) ∂P :=
              integral_congr_ae (ae_of_all _ fun ω ↦ by nlinarith [sq_abs (f ω)])
        _ = (∫ ω, (f ω ^ 2 - 2 * m * |f ω|) ∂P) + ∫ _ : Ω, (m ^ 2) ∂P :=
              integral_add ((hint_sq N).sub ((hint_diff N).abs.const_mul (2 * m)))
                (integrable_const _)
        _ = ((∫ ω, f ω ^ 2 ∂P) - 2 * m * m) + m ^ 2 := by
              rw [integral_sub (hint_sq N) ((hint_diff N).abs.const_mul (2 * m)),
                integral_const_mul, integral_const, probReal_univ, one_smul]
        _ = (∫ ω, f ω ^ 2 ∂P) - m ^ 2 := by ring
    have hsq_le : m ^ 2 ≤ ∫ ω, f ω ^ 2 ∂P := by linarith
    exact (abs_integral_le_integral_abs).trans (Real.le_sqrt_of_sq_le hsq_le)
  have hshift : (1 - α ^ 3) ^ 2 / 9 = (α ^ 3 / 3 - 1 / 3) ^ 2 := by ring
  have hlim : Tendsto
      (fun N : ℕ ↦
        (∫ ω, (bracketStat (obsCount α N) (jitteredTime N · ν) ω - α ^ 3 / 3) ^ 2 ∂P) +
          2 * (α ^ 3 / 3 - 1 / 3) *
            (∫ ω, (bracketStat (obsCount α N) (jitteredTime N · ν) ω - α ^ 3 / 3) ∂P) +
          (α ^ 3 / 3 - 1 / 3) ^ 2)
      atTop (𝓝 (0 + 2 * (α ^ 3 / 3 - 1 / 3) * 0 + (α ^ 3 / 3 - 1 / 3) ^ 2)) :=
    (hL2.add (hL1.const_mul (2 * (α ^ 3 / 3 - 1 / 3)))).add tendsto_const_nhds
  rw [zero_add, mul_zero, zero_add, ← hshift] at hlim
  refine hlim.congr fun N ↦ ?_
  let f : Ω → ℝ := fun ω ↦ bracketStat (obsCount α N) (jitteredTime N · ν) ω - α ^ 3 / 3
  let c : ℝ := α ^ 3 / 3 - 1 / 3
  calc (∫ ω, (bracketStat (obsCount α N) (jitteredTime N · ν) ω - α ^ 3 / 3) ^ 2 ∂P) +
        2 * (α ^ 3 / 3 - 1 / 3) *
          (∫ ω, (bracketStat (obsCount α N) (jitteredTime N · ν) ω - α ^ 3 / 3) ∂P) +
        (1 - α ^ 3) ^ 2 / 9
      = ((∫ ω, f ω ^ 2 ∂P) + ∫ ω, 2 * c * f ω ∂P) + ∫ _ : Ω, (c ^ 2) ∂P := by
          rw [integral_const_mul, integral_const, probReal_univ, one_smul, hshift]
    _ = (∫ ω, (f ω ^ 2 + 2 * c * f ω) ∂P) + ∫ _ : Ω, (c ^ 2) ∂P := by
          rw [← integral_add (hint_sq N) ((hint_diff N).const_mul (2 * c))]
    _ = ∫ ω, (f ω ^ 2 + 2 * c * f ω + c ^ 2) ∂P := by
          have hadd2 : Integrable (fun ω ↦ f ω ^ 2 + 2 * c * f ω) P :=
            (hint_sq N).add ((hint_diff N).const_mul (2 * c))
          rw [← integral_add hadd2 (integrable_const (c ^ 2))]
    _ = ∫ ω, (bracketStat (obsCount α N) (jitteredTime N · ν) ω - 1 / 3) ^ 2 ∂P :=
          integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp [f, c]; ring)

/-- **Counterexample to the intermediate Gaussian identity in eq. (`\label{6d-1}`, line 537)**:
for any jittered sampling model with `N = 2` and `m = 1` (`N - 1`), `Q_2 = (1/2 + ν_{2,1})³` has
strictly positive variance, so `E[(2 A_2)⁴] = 3 E[Q_2²] > 3 (E[Q_2])² = E[(√(E[(2 A_2)²]) Z)⁴]`.
Thus `2 A_2` is a non-degenerate Gaussian scale mixture rather than a pure Gaussian random
variable. -/
theorem erratum_non_gaussian_fourth_moment {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {W : ℝ≥0 → Ω → ℝ} {ν : ℕ → ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    {c₁ : ℝ} (hW : IsBrownianReal W P) (hν : IsJitteredNoise P ν c₁)
    (hind : ∀ N : ℕ, 1 ≤ N →
      IndepFun (fun ω (i : Fin N) ↦ ν N (i.1 + 1) ω) (fun ω t ↦ W t ω) P)
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    ∫ ω', (√(∫ ω, ((2 : ℝ) * numStat 2 1 W (jitteredTime 2 · ν) ω) ^ 2 ∂P) * Z ω') ^ 4 ∂P' <
      ∫ ω, ((2 : ℝ) * numStat 2 1 W (jitteredTime 2 · ν) ω) ^ 4 ∂P := by
  have _ : IsProbabilityMeasure P := hν.isProbabilityMeasure
  have _ : IsProbabilityMeasure P' := hZ.isProbabilityMeasure
  have hQ_eq : ∀ᵐ ω ∂P, bracketStat 1 (jitteredTime 2 · ν) ω = (1 / 2 + ν 2 1 ω) ^ 3 := by
    filter_upwards [hν.ae_jitteredTime_coe (by omega : 1 ≤ 2) le_rfl (by omega : 1 ≤ 2)] with ω hω
    rw [bracketStat_def, Finset.sum_range_one, jitteredTime_zero, NNReal.coe_zero, sub_zero, hω]
    push_cast; ring
  have hQ_int : Integrable (fun ω ↦ bracketStat 1 (jitteredTime 2 · ν) ω) P :=
    integrable_bracketStat_jittered hν (by omega) (by omega)
  have hQ2_int : Integrable (fun ω ↦ bracketStat 1 (jitteredTime 2 · ν) ω ^ 2) P :=
    integrable_sq_bracketStat_jittered hν (by omega) (by omega)
  have hmom2 : ∫ ω, ((2 : ℝ) * numStat 2 1 W (jitteredTime 2 · ν) ω) ^ 2 ∂P =
      ∫ ω, bracketStat 1 (jitteredTime 2 · ν) ω ∂P := by
    simpa using integral_sq_mul_numStat_eq_integral_bracketStat_jittered hW hν hind
      (by omega : 1 ≤ 2) (by omega : 1 ≤ 2)
  have hmom4 : ∫ ω, ((2 : ℝ) * numStat 2 1 W (jitteredTime 2 · ν) ω) ^ 4 ∂P =
      3 * ∫ ω, bracketStat 1 (jitteredTime 2 · ν) ω ^ 2 ∂P := by
    have h4 := integral_pow_two_mul_stoppedIncSum_eq hW
      (aemeasurable_jitteredGrid hν (by omega : 1 ≤ 2))
      (ae_monotone_jitteredGrid hν (by omega : 1 ≤ 2))
      (measurable_jitteredCoeff 1)
      (indepFun_jitteredGrid hν hind (by omega : 1 ≤ 2)) (k := 2) (by
        simpa only [stoppedIncBracket_jitteredGrid] using hQ2_int)
    have hdf : ((2 * 2 - 1 : ℕ)‼ : ℝ) = 3 := by norm_num [Nat.doubleFactorial]
    simp_rw [stoppedIncSum_jitteredGrid (by omega : 1 ≤ 2) W ν, stoppedIncBracket_jitteredGrid]
      at h4
    rwa [hdf, show (2 * 2 : ℕ) = 4 by norm_num] at h4
  have hQ_pos : 0 < ∫ ω, bracketStat 1 (jitteredTime 2 · ν) ω ∂P := by
    rw [integral_bracketStat_eq_jittered hν (by omega : 1 ≤ 2) (by omega : 1 ≤ 2)]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add]
    have hc := hν.pos_const
    positivity
  have hZ4 :
      ∫ ω', (√(∫ ω, ((2 : ℝ) * numStat 2 1 W (jitteredTime 2 · ν) ω) ^ 2 ∂P) * Z ω') ^ 4 ∂P' =
        3 * (∫ ω, bracketStat 1 (jitteredTime 2 · ν) ω ∂P) ^ 2 := by
    rw [hmom2]
    let σ := √(∫ ω, bracketStat 1 (jitteredTime 2 · ν) ω ∂P)
    have hpow : (fun ω' : Ω' ↦ (σ * Z ω') ^ 4) = fun ω' ↦ σ ^ 4 * Z ω' ^ 4 := by
      ext ω'; ring
    rw [hpow, integral_const_mul,
      ← integral_map hZ.aemeasurable (continuous_pow 4).aestronglyMeasurable, hZ.map_eq]
    have hgauss4 : ∫ z : ℝ, z ^ 4 ∂gaussianReal 0 1 = 3 := by
      have h := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 2
      have hdf : ((2 * 2 - 1 : ℕ)‼ : ℝ) = 3 := by norm_num [Nat.doubleFactorial]
      simpa [hdf] using h
    rw [hgauss4]
    have hsq : σ ^ 4 = (∫ ω, bracketStat 1 (jitteredTime 2 · ν) ω ∂P) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hQ_pos.le]
    rw [hsq]; ring
  rw [hZ4, hmom4]
  suffices hvar : (∫ ω, bracketStat 1 (jitteredTime 2 · ν) ω ∂P) ^ 2 <
      ∫ ω, bracketStat 1 (jitteredTime 2 · ν) ω ^ 2 ∂P by linarith
  let mQ : ℝ := ∫ ω, bracketStat 1 (jitteredTime 2 · ν) ω ∂P
  have hvar_id : 0 < ∫ ω, (bracketStat 1 (jitteredTime 2 · ν) ω - mQ) ^ 2 ∂P := by
    by_contra hle
    have hzero : ∫ ω, (bracketStat 1 (jitteredTime 2 · ν) ω - mQ) ^ 2 ∂P = 0 :=
      le_antisymm (not_lt.mp hle) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hae0 : ∀ᵐ ω ∂P, (bracketStat 1 (jitteredTime 2 · ν) ω - mQ) ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
        (by
          have hexp : (fun ω ↦ (bracketStat 1 (jitteredTime 2 · ν) ω - mQ) ^ 2) =
              fun ω ↦ bracketStat 1 (jitteredTime 2 · ν) ω ^ 2 -
                2 * mQ * bracketStat 1 (jitteredTime 2 · ν) ω + mQ ^ 2 := by ext ω; ring
          rw [hexp]
          exact (hQ2_int.sub (hQ_int.const_mul _)).add (integrable_const _))).mp hzero
    have hae_const : ∀ᵐ ω ∂P, ν 2 1 ω = mQ ^ ((1 : ℝ) / 3) - 1 / 2 := by
      filter_upwards [hae0, hQ_eq] with ω h1 h2
      have hcube : (1 / 2 + ν 2 1 ω) ^ 3 = mQ := by
        linarith [sub_eq_zero.mp (sq_eq_zero_iff.mp h1), h2]
      have hpos_base : 0 ≤ 1 / 2 + ν 2 1 ω := by
        by_contra hneg
        have : (1 / 2 + ν 2 1 ω) ^ 3 < 0 := Odd.pow_neg ⟨1, rfl⟩ (not_le.mp hneg)
        linarith
      have hroot : ((1 / 2 + ν 2 1 ω) ^ 3) ^ ((1 : ℝ) / 3) = 1 / 2 + ν 2 1 ω := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpos_base]
        norm_num
      linarith [congrArg (fun x : ℝ ↦ x ^ ((1 : ℝ) / 3)) hcube, hroot]
    have haem : AEMeasurable (ν 2 1) P :=
      hν.aemeasurable_noise (by omega : 1 ≤ 2) le_rfl (by omega : 1 ≤ 2)
    have hnull : P ((ν 2 1) ⁻¹' {mQ ^ ((1 : ℝ) / 3) - 1 / 2}) = 0 := by
      rw [← Measure.map_apply_of_aemeasurable haem (measurableSet_singleton _)]
      exact (hν.hasPDF_noise (by omega : 1 ≤ 2) le_rfl (by omega : 1 ≤ 2)).absolutelyContinuous
        (measure_singleton _)
    let X : Ω → ℝ := haem.mk (ν 2 1)
    have hX_meas : Measurable X := haem.measurable_mk
    have hX_ae : ν 2 1 =ᵐ[P] X := haem.ae_eq_mk
    have hae_X : ∀ᵐ ω ∂P, X ω = mQ ^ ((1 : ℝ) / 3) - 1 / 2 := by
      filter_upwards [hae_const, hX_ae] with ω h1 h2; exact h2.symm.trans h1
    have hnull_X : P (X ⁻¹' {mQ ^ ((1 : ℝ) / 3) - 1 / 2}) = 0 := by
      have hset : (ν 2 1) ⁻¹' {mQ ^ ((1 : ℝ) / 3) - 1 / 2} =ᵐ[P]
          X ⁻¹' {mQ ^ ((1 : ℝ) / 3) - 1 / 2} :=
        hX_ae.mono fun ω hω ↦ by simp only [Set.mem_preimage, Set.mem_singleton_iff, hω]
      rwa [← measure_congr hset]
    have huniv_X : P (X ⁻¹' {mQ ^ ((1 : ℝ) / 3) - 1 / 2}) = 1 := by
      have hsum := measure_add_measure_compl (μ := P)
        ((measurableSet_singleton (mQ ^ ((1 : ℝ) / 3) - 1 / 2)).preimage hX_meas)
      have hcompl : (X ⁻¹' {mQ ^ ((1 : ℝ) / 3) - 1 / 2})ᶜ =
          {ω | ¬X ω = mQ ^ ((1 : ℝ) / 3) - 1 / 2} := rfl
      rw [measure_univ, hcompl, ae_iff.mp hae_X, add_zero] at hsum
      exact hsum
    exact absurd (hnull_X.symm.trans huniv_X) zero_ne_one
  have heq_int : ∫ ω, (bracketStat 1 (jitteredTime 2 · ν) ω - mQ) ^ 2 ∂P =
      (∫ ω, bracketStat 1 (jitteredTime 2 · ν) ω ^ 2 ∂P) - 2 * mQ * mQ + mQ ^ 2 := by
    calc ∫ ω, (bracketStat 1 (jitteredTime 2 · ν) ω - mQ) ^ 2 ∂P
        = ∫ ω, (bracketStat 1 (jitteredTime 2 · ν) ω ^ 2 -
            2 * mQ * bracketStat 1 (jitteredTime 2 · ν) ω + mQ ^ 2) ∂P :=
            integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
      _ = (∫ ω, (bracketStat 1 (jitteredTime 2 · ν) ω ^ 2 -
            2 * mQ * bracketStat 1 (jitteredTime 2 · ν) ω) ∂P) + ∫ _ : Ω, (mQ ^ 2) ∂P :=
            integral_add (hQ2_int.sub (hQ_int.const_mul (2 * mQ))) (integrable_const _)
      _ = ((∫ ω, bracketStat 1 (jitteredTime 2 · ν) ω ^ 2 ∂P) -
            2 * mQ * (∫ ω, bracketStat 1 (jitteredTime 2 · ν) ω ∂P)) + mQ ^ 2 := by
            rw [integral_sub hQ2_int (hQ_int.const_mul (2 * mQ)), integral_const_mul,
              integral_const, probReal_univ, one_smul]
      _ = (∫ ω, bracketStat 1 (jitteredTime 2 · ν) ω ^ 2 ∂P) - 2 * mQ * mQ + mQ ^ 2 := rfl
  rw [heq_int] at hvar_id
  change mQ ^ 2 < ∫ ω, bracketStat 1 (jitteredTime 2 · ν) ω ^ 2 ∂P
  linarith

/-- **Algebraic identity explaining the typographical slip in eq. (`\label{AD}`, line 438)**:
the unscaled observation sum `∑_{i=0}^{m-1} τ_{i+1} Y_{τ_{i+1}}` equals `a * N * D_N + N * A_N`,
so for `a ≠ 0` it diverges at rate `a * (α³ / 3) * N` rather than equalizing `A_N`. -/
theorem erratum_AD_unscaled_obs_identity {Ω : Type*} (a : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (τ : ℕ → Ω → ℝ≥0) {N m : ℕ} (hN : N ≠ 0) (ω : Ω) :
    (∑ i ∈ Finset.range m, (τ (i + 1) ω : ℝ) * regObs a W τ i ω) =
      a * (N : ℝ) * denomStat N m τ ω + (N : ℝ) * numStat N m W τ ω := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [denomStat_def, numStat_def]
  simp_rw [regObs_def, mul_add, Finset.sum_add_distrib]
  have h1 : (∑ i ∈ Finset.range m, (τ (i + 1) ω : ℝ) * (a * (τ (i + 1) ω : ℝ))) =
      a * (∑ i ∈ Finset.range m, (τ (i + 1) ω : ℝ) ^ 2) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1]
  field_simp

end ErrataCounterexamples

end Papers.arxiv_2012_08966

end
