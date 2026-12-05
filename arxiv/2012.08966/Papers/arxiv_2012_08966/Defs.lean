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

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.IdentDistrib

import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Sum

/-!
# Definitions, Sampling Schemes, and Regression Statistics (`arXiv:2012.08966`)

Core definitions and elementary properties for the least squares estimator of the drift parameter in
a linear regression model observed at random times driven by a standard Brownian motion:

- **Jittered sampling**: `jitteredTime` and `IsJitteredNoise` formalizing perturbations around the
  uniform grid `i / N` with i.i.d. symmetric bounded densities and scaled second moment `c₁ / N²`,
  together with integrability (`Lᵖ` membership), vanishing odd moments, a.e. strict monotonicity,
  and positivity.
- **Renewal sampling**: `renewalTime` and `IsRenewalIncrements` formalizing partial sums of i.i.d.
  exponential increments of rate `N`, together with a.e. strict monotonicity, Gamma marginals, and
  finite-`Lᵖ` integrability.
- **Regression model, LSE, and discrete asymptotics**: `obsCount`, `regObs`, `lseObj`, `lse`,
  `numStat`, `denomStat`, `bracketStat`, and `stepIntegrand`, along with variational optimality of
  the least squares estimator, the normalized error quotient identity, and discrete Riemann-sum
  limits.

## Main declarations

- `Papers.«arxiv-2012.08966».jitteredTime`, `Papers.«arxiv-2012.08966».IsJitteredNoise`,
  `Papers.«arxiv-2012.08966».isJitteredNoise_def`, `Papers.«arxiv-2012.08966».isJitteredNoise_iff`
- `Papers.«arxiv-2012.08966».renewalTime`, `Papers.«arxiv-2012.08966».IsRenewalIncrements`,
  `Papers.«arxiv-2012.08966».isRenewalIncrements_def`,
  `Papers.«arxiv-2012.08966».isRenewalIncrements_iff`
- `Papers.«arxiv-2012.08966».obsCount`, `Papers.«arxiv-2012.08966».regObs`,
  `Papers.«arxiv-2012.08966».lseObj`, `Papers.«arxiv-2012.08966».lse`,
  `Papers.«arxiv-2012.08966».numStat`, `Papers.«arxiv-2012.08966».denomStat`,
  `Papers.«arxiv-2012.08966».bracketStat`, `Papers.«arxiv-2012.08966».stepIntegrand`
- `Papers.«arxiv-2012.08966».lseObj_eq_add_sq`, `Papers.«arxiv-2012.08966».isMinOn_lse`,
  `Papers.«arxiv-2012.08966».eq_lse_of_isMinOn`, `Papers.«arxiv-2012.08966».lse_sub_eq_div`,
  `Papers.«arxiv-2012.08966».mul_lse_sub_eq_div`, `Papers.«arxiv-2012.08966».tendsto_obsCount_div`,
  `Papers.«arxiv-2012.08966».tendsto_sum_sq_div_cube`,
  `Papers.«arxiv-2012.08966».tendsto_sum_sq_obsCount_div_cube`

## Source correspondence

`RandomTimes-ARXIV.tex`:
- Section 1 & Section 3 (`\label{1}`, `\label{modelo}`, `\label{a-jt}`, `\label{DN-js}`,
  `\label{AD}`, lines 341–440): `regObs`, `lseObj`, `lse`, `numStat`, `denomStat`,
  `lseObj_eq_add_sq`, `isMinOn_lse`, `eq_lse_of_isMinOn`, `lse_sub_eq_div`, `mul_lse_sub_eq_div`.
- Section 2.1 (`\label{js}`, `\label{2d-1}`, `\label{rp}`, lines 361–382): `jitteredTime`,
  `IsJitteredNoise`, `renewalTime`, `IsRenewalIncrements`.
- Section 2.2 (`\label{sec22}`, lines 387–417): `obsCount`,
  `IsJitteredNoise.ae_jitteredTime_lt_one`,
  `IsRenewalIncrements.hasLaw_renewalTime_gammaMeasure`.
- Section 4 (`\label{qn}`, Remark, lines 473–530): `bracketStat`, `stepIntegrand`,
  `integral_sq_stepIntegrand_eq_bracketStat`.
- Section 6 (`\label{JS-E7}`, `\label{q3}`, lines 810, 884–885): `tendsto_obsCount_div`,
  `tendsto_sum_sq_div_cube`, `tendsto_sum_sq_obsCount_div_cube`.

## Formalization notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2012_08966

/-! ### 1. Jittered sampling -/

section Jittered

/-- Observation times for jittered sampling: `τ₀ = 0` and `τᵢ = (i / N + ν_{i, N})⁺` in
`ℝ≥0` for `i ≥ 1`. -/
noncomputable def jitteredTime {Ω : Type*} (N i : ℕ) (ν : ℕ → ℕ → Ω → ℝ) (ω : Ω) : ℝ≥0 :=
  if i = 0 then 0 else Real.toNNReal ((i : ℝ) / N + ν N i ω)

/-- Definitional expansion of `jitteredTime`. -/
theorem jitteredTime_def {Ω : Type*} (N i : ℕ) (ν : ℕ → ℕ → Ω → ℝ) (ω : Ω) :
    jitteredTime N i ν ω = if i = 0 then 0 else Real.toNNReal ((i : ℝ) / N + ν N i ω) := rfl

/-- At index `0`, the jittered sampling time is `0`. -/
@[simp, grind =]
theorem jitteredTime_zero {Ω : Type*} (N : ℕ) (ν : ℕ → ℕ → Ω → ℝ) (ω : Ω) :
    jitteredTime N 0 ν ω = 0 := by
  simp [jitteredTime_def]

/-- At a positive index `i + 1`, the jittered sampling time truncates `(i + 1) / N + ν N (i + 1) ω`
below at `0`. -/
@[simp, grind =]
theorem jitteredTime_succ {Ω : Type*} (N i : ℕ) (ν : ℕ → ℕ → Ω → ℝ) (ω : Ω) :
    jitteredTime N (i + 1) ν ω = Real.toNNReal (((i : ℝ) + 1) / N + ν N (i + 1) ω) := by
  simp [jitteredTime_def]

/-- Evaluation of `jitteredTime` at any nonzero index `i`. -/
theorem jitteredTime_of_ne_zero {Ω : Type*} {N i : ℕ} (hi : i ≠ 0) (ν : ℕ → ℕ → Ω → ℝ)
    (ω : Ω) :
    jitteredTime N i ν ω = Real.toNNReal ((i : ℝ) / N + ν N i ω) :=
  ite_eq_right hi

/-- Jittered sampling noise hypothesis: `0 < c₁`, and for every `N ≥ 1` the perturbations
`ν N 1, ..., ν N N` are mutually independent, identically distributed with law `ν N 1`,
a.e. measurable with probability densities, symmetric in law, a.e. supported in
`[-1 / (2N), 1 / (2N)]`, and have second moment `c₁ / N²`. -/
def IsJitteredNoise {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ν : ℕ → ℕ → Ω → ℝ) (c₁ : ℝ) : Prop :=
  0 < c₁ ∧ ∀ N : ℕ, 1 ≤ N →
    iIndepFun (fun i : Fin N ↦ ν N (i.1 + 1)) P ∧
    (∀ i : Fin N, IdentDistrib (ν N (i.1 + 1)) (ν N 1) P P) ∧
    (∀ i, 1 ≤ i → i ≤ N → AEMeasurable (ν N i) P ∧ HasPDF (ν N i) P) ∧
    (∀ i, 1 ≤ i → i ≤ N → (P.map (ν N i)).map Neg.neg = P.map (ν N i)) ∧
    (∀ i, 1 ≤ i → i ≤ N →
      ∀ᵐ ω ∂P, ν N i ω ∈ Set.Icc (-(1 / (2 * (N : ℝ)))) (1 / (2 * (N : ℝ)))) ∧
    (∀ i, 1 ≤ i → i ≤ N → ∫ ω, ν N i ω ^ 2 ∂P = c₁ / (N : ℝ) ^ 2)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ν : ℕ → ℕ → Ω → ℝ} {c₁ : ℝ}

/-- Definitional expansion of `IsJitteredNoise`. -/
theorem isJitteredNoise_def (P : Measure Ω) (ν : ℕ → ℕ → Ω → ℝ) (c₁ : ℝ) :
    IsJitteredNoise P ν c₁ =
      (0 < c₁ ∧ ∀ N : ℕ, 1 ≤ N →
        iIndepFun (fun i : Fin N ↦ ν N (i.1 + 1)) P ∧
        (∀ i : Fin N, IdentDistrib (ν N (i.1 + 1)) (ν N 1) P P) ∧
        (∀ i, 1 ≤ i → i ≤ N → AEMeasurable (ν N i) P ∧ HasPDF (ν N i) P) ∧
        (∀ i, 1 ≤ i → i ≤ N → (P.map (ν N i)).map Neg.neg = P.map (ν N i)) ∧
        (∀ i, 1 ≤ i → i ≤ N →
          ∀ᵐ ω ∂P, ν N i ω ∈ Set.Icc (-(1 / (2 * (N : ℝ)))) (1 / (2 * (N : ℝ)))) ∧
        (∀ i, 1 ≤ i → i ≤ N → ∫ ω, ν N i ω ^ 2 ∂P = c₁ / (N : ℝ) ^ 2)) := rfl

/-- Equational characterization of `IsJitteredNoise`. -/
@[simp, grind =]
theorem isJitteredNoise_iff :
    IsJitteredNoise P ν c₁ ↔
      0 < c₁ ∧ ∀ N : ℕ, 1 ≤ N →
        iIndepFun (fun i : Fin N ↦ ν N (i.1 + 1)) P ∧
        (∀ i : Fin N, IdentDistrib (ν N (i.1 + 1)) (ν N 1) P P) ∧
        (∀ i, 1 ≤ i → i ≤ N → AEMeasurable (ν N i) P ∧ HasPDF (ν N i) P) ∧
        (∀ i, 1 ≤ i → i ≤ N → (P.map (ν N i)).map Neg.neg = P.map (ν N i)) ∧
        (∀ i, 1 ≤ i → i ≤ N →
          ∀ᵐ ω ∂P, ν N i ω ∈ Set.Icc (-(1 / (2 * (N : ℝ)))) (1 / (2 * (N : ℝ)))) ∧
        (∀ i, 1 ≤ i → i ≤ N → ∫ ω, ν N i ω ^ 2 ∂P = c₁ / (N : ℝ) ^ 2) := Iff.rfl

/-- Under `IsJitteredNoise`, the second-moment constant `c₁` is strictly positive. -/
theorem IsJitteredNoise.pos_const (h : IsJitteredNoise P ν c₁) : 0 < c₁ := h.1

/-- Under `IsJitteredNoise`, the perturbations at scale `N ≥ 1` are mutually independent. -/
theorem IsJitteredNoise.iIndepFun (h : IsJitteredNoise P ν c₁) {N : ℕ} (hN : 1 ≤ N) :
    iIndepFun (fun i : Fin N ↦ ν N (i.1 + 1)) P := (h.2 N hN).1

/-- Under `IsJitteredNoise`, each perturbation `ν N (i + 1)` at scale `N ≥ 1` has the same law
as `ν N 1`. -/
theorem IsJitteredNoise.identDistrib (h : IsJitteredNoise P ν c₁) {N : ℕ} (hN : 1 ≤ N)
    (i : Fin N) :
    IdentDistrib (ν N (i.1 + 1)) (ν N 1) P P := (h.2 N hN).2.1 i

/-- Under `IsJitteredNoise`, each perturbation `ν N i` (`1 ≤ i ≤ N`) is a.e. measurable. -/
theorem IsJitteredNoise.aemeasurable_noise (h : IsJitteredNoise P ν c₁) {N i : ℕ}
    (hN : 1 ≤ N) (hi1 : 1 ≤ i) (hiN : i ≤ N) :
    AEMeasurable (ν N i) P := ((h.2 N hN).2.2.1 i hi1 hiN).1

/-- Under `IsJitteredNoise`, each perturbation `ν N i` (`1 ≤ i ≤ N`) has a probability density
function with respect to Lebesgue measure. -/
theorem IsJitteredNoise.hasPDF_noise (h : IsJitteredNoise P ν c₁) {N i : ℕ}
    (hN : 1 ≤ N) (hi1 : 1 ≤ i) (hiN : i ≤ N) :
    HasPDF (ν N i) P := ((h.2 N hN).2.2.1 i hi1 hiN).2

/-- Under `IsJitteredNoise`, the law of `ν N i` (`1 ≤ i ≤ N`) is symmetric about `0`. -/
theorem IsJitteredNoise.map_neg_eq (h : IsJitteredNoise P ν c₁) {N i : ℕ}
    (hN : 1 ≤ N) (hi1 : 1 ≤ i) (hiN : i ≤ N) :
    (P.map (ν N i)).map Neg.neg = P.map (ν N i) := (h.2 N hN).2.2.2.1 i hi1 hiN

/-- Under `IsJitteredNoise`, `ν N i` lies a.e. in `[-(2N)⁻¹, (2N)⁻¹]` for `1 ≤ i ≤ N`. -/
theorem IsJitteredNoise.ae_mem_Icc (h : IsJitteredNoise P ν c₁) {N i : ℕ}
    (hN : 1 ≤ N) (hi1 : 1 ≤ i) (hiN : i ≤ N) :
    ∀ᵐ ω ∂P, ν N i ω ∈ Set.Icc (-(1 / (2 * (N : ℝ)))) (1 / (2 * (N : ℝ))) :=
  (h.2 N hN).2.2.2.2.1 i hi1 hiN

/-- Under `IsJitteredNoise`, the second moment of `ν N i` (`1 ≤ i ≤ N`) equals `c₁ / N²`. -/
theorem IsJitteredNoise.integral_sq_noise (h : IsJitteredNoise P ν c₁) {N i : ℕ}
    (hN : 1 ≤ N) (hi1 : 1 ≤ i) (hiN : i ≤ N) :
    ∫ ω, ν N i ω ^ 2 ∂P = c₁ / (N : ℝ) ^ 2 :=
  (h.2 N hN).2.2.2.2.2 i hi1 hiN

/-- Under `IsJitteredNoise`, `P` is a probability measure. -/
theorem IsJitteredNoise.isProbabilityMeasure (h : IsJitteredNoise P ν c₁) :
    IsProbabilityMeasure P :=
  (h.iIndepFun le_rfl).isProbabilityMeasure

/-- Under `IsJitteredNoise`, each perturbation `ν N i` (`1 ≤ i ≤ N`) belongs to `Lᵖ(P)` for every
`p ∈ [0, ∞]`. -/
theorem IsJitteredNoise.memLp_noise (h : IsJitteredNoise P ν c₁) {N i : ℕ}
    (hN : 1 ≤ N) (hi1 : 1 ≤ i) (hiN : i ≤ N) (p : ℝ≥0∞) :
    MemLp (ν N i) p P := by
  have _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  refine MemLp.of_bound (h.aemeasurable_noise hN hi1 hiN).aestronglyMeasurable
    (1 / (2 * (N : ℝ))) ?_
  filter_upwards [h.ae_mem_Icc hN hi1 hiN] with ω hω
  rw [Real.norm_eq_abs, abs_le]
  exact hω

/-- Under `IsJitteredNoise`, all odd moments `∫ ν N i ^ (2k + 1) ∂P` vanish for `1 ≤ i ≤ N`. -/
theorem IsJitteredNoise.integral_pow_two_mul_add_one_eq_zero (h : IsJitteredNoise P ν c₁)
    {N i : ℕ} (hN : 1 ≤ N) (hi1 : 1 ≤ i) (hiN : i ≤ N) (k : ℕ) :
    ∫ ω, ν N i ω ^ (2 * k + 1) ∂P = 0 := by
  have h1 : ∫ ω, ν N i ω ^ (2 * k + 1) ∂P = ∫ x : ℝ, x ^ (2 * k + 1) ∂(P.map (ν N i)) :=
    (integral_map (h.aemeasurable_noise hN hi1 hiN)
      (measurable_id.pow_const _).aestronglyMeasurable).symm
  have h2 : ∫ x : ℝ, x ^ (2 * k + 1) ∂((P.map (ν N i)).map Neg.neg) =
      ∫ x : ℝ, (-x) ^ (2 * k + 1) ∂(P.map (ν N i)) :=
    integral_map measurable_neg.aemeasurable (measurable_id.pow_const _).aestronglyMeasurable
  rw [h.map_neg_eq hN hi1 hiN] at h2
  have h3 : (fun x : ℝ ↦ (-x) ^ (2 * k + 1)) = fun x : ℝ ↦ -(x ^ (2 * k + 1)) :=
    funext fun x ↦ Odd.neg_pow ⟨k, rfl⟩ x
  have h4 : ∫ ω, ν N i ω ^ (2 * k + 1) ∂P = -∫ ω, ν N i ω ^ (2 * k + 1) ∂P :=
    calc ∫ ω, ν N i ω ^ (2 * k + 1) ∂P
      _ = ∫ x : ℝ, x ^ (2 * k + 1) ∂(P.map (ν N i)) := h1
      _ = ∫ x : ℝ, (-x) ^ (2 * k + 1) ∂(P.map (ν N i)) := by rw [← h2]
      _ = ∫ x : ℝ, -(x ^ (2 * k + 1)) ∂(P.map (ν N i)) := by rw [h3]
      _ = -∫ x : ℝ, x ^ (2 * k + 1) ∂(P.map (ν N i)) := integral_neg _
      _ = -∫ ω, ν N i ω ^ (2 * k + 1) ∂P := by rw [← h1]
  linarith

/-- Under `IsJitteredNoise`, each perturbation `ν N i` (`1 ≤ i ≤ N`) has mean zero. -/
theorem IsJitteredNoise.integral_noise_eq_zero (h : IsJitteredNoise P ν c₁) {N i : ℕ}
    (hN : 1 ≤ N) (hi1 : 1 ≤ i) (hiN : i ≤ N) :
    ∫ ω, ν N i ω ∂P = 0 := by
  simpa using h.integral_pow_two_mul_add_one_eq_zero hN hi1 hiN 0

/-- Under `IsJitteredNoise`, the third moment of `ν N i` (`1 ≤ i ≤ N`) vanishes. -/
theorem IsJitteredNoise.integral_pow_three_noise_eq_zero (h : IsJitteredNoise P ν c₁) {N i : ℕ}
    (hN : 1 ≤ N) (hi1 : 1 ≤ i) (hiN : i ≤ N) :
    ∫ ω, ν N i ω ^ 3 ∂P = 0 :=
  h.integral_pow_two_mul_add_one_eq_zero hN hi1 hiN 1

/-- Under `IsJitteredNoise`, every jittered observation time `jitteredTime N i ν` for `i ≤ N` is
a.e. measurable. -/
theorem IsJitteredNoise.aemeasurable_jitteredTime (h : IsJitteredNoise P ν c₁) {N i : ℕ}
    (hN : 1 ≤ N) (hiN : i ≤ N) :
    AEMeasurable (jitteredTime N i ν) P := by
  by_cases hi0 : i = 0
  · subst hi0
    rw [show jitteredTime N 0 ν = fun _ ↦ 0 from funext (jitteredTime_zero N ν)]
    exact aemeasurable_const
  · rw [show jitteredTime N i ν = fun ω ↦ Real.toNNReal ((i : ℝ) / N + ν N i ω) from
      funext (jitteredTime_of_ne_zero hi0 ν)]
    exact continuous_real_toNNReal.measurable.comp_aemeasurable
      (aemeasurable_const.add (h.aemeasurable_noise hN (Nat.pos_of_ne_zero hi0) hiN))

private lemma ae_ne_of_hasPDF {P : Measure Ω} {X : Ω → ℝ} (hX : HasPDF X P) (c : ℝ) :
    ∀ᵐ ω ∂P, X ω ≠ c := by
  rw [ae_iff]
  simp only [not_not]
  change P (X ⁻¹' {c}) = 0
  rw [← Measure.map_apply_of_aemeasurable hX.aemeasurable (measurableSet_singleton c)]
  exact hX.absolutelyContinuous (measure_singleton c)

/-- Under `IsJitteredNoise`, each perturbation `ν N i` (`1 ≤ i ≤ N`) lies a.e. in the open
interval `(-1 / (2N), 1 / (2N))`. -/
theorem IsJitteredNoise.ae_mem_Ioo (h : IsJitteredNoise P ν c₁) {N i : ℕ}
    (hN : 1 ≤ N) (hi1 : 1 ≤ i) (hiN : i ≤ N) :
    ∀ᵐ ω ∂P, ν N i ω ∈ Set.Ioo (-(1 / (2 * (N : ℝ)))) (1 / (2 * (N : ℝ))) := by
  have hpdf := h.hasPDF_noise hN hi1 hiN
  filter_upwards [h.ae_mem_Icc hN hi1 hiN,
    ae_ne_of_hasPDF hpdf (-(1 / (2 * (N : ℝ)))),
    ae_ne_of_hasPDF hpdf (1 / (2 * (N : ℝ)))] with ω hω hlo hhi
  exact ⟨lt_of_le_of_ne hω.1 hlo.symm, lt_of_le_of_ne hω.2 hhi⟩

/-- Under `IsJitteredNoise`, the real value of `jitteredTime N i ν` for `1 ≤ i ≤ N` equals
`i / N + ν N i` almost everywhere. -/
theorem IsJitteredNoise.ae_jitteredTime_coe (h : IsJitteredNoise P ν c₁) {N i : ℕ}
    (hN : 1 ≤ N) (hi1 : 1 ≤ i) (hiN : i ≤ N) :
    ∀ᵐ ω ∂P, (jitteredTime N i ν ω : ℝ) = (i : ℝ) / N + ν N i ω := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hipos : (1 : ℝ) ≤ i := Nat.one_le_cast.mpr hi1
  filter_upwards [h.ae_mem_Icc hN hi1 hiN] with ω hω
  rw [jitteredTime_of_ne_zero (Nat.ne_of_gt hi1), Real.coe_toNNReal]
  have h1 : 1 / (N : ℝ) ≤ (i : ℝ) / N := by gcongr
  have h2 : 1 / (2 * (N : ℝ)) ≤ 1 / (N : ℝ) := one_div_le_one_div_of_le hNpos (by linarith)
  linarith [hω.1]

/-- Under `IsJitteredNoise`, simultaneously for all `1 ≤ i ≤ N`, `(jitteredTime N i ν ω : ℝ)`
equals `i / N + ν N i ω` almost everywhere. -/
theorem IsJitteredNoise.ae_forall_jitteredTime_coe (h : IsJitteredNoise P ν c₁) {N : ℕ}
    (hN : 1 ≤ N) :
    ∀ᵐ ω ∂P, ∀ i : ℕ, 1 ≤ i → i ≤ N → (jitteredTime N i ν ω : ℝ) = (i : ℝ) / N + ν N i ω := by
  have hall := (Filter.eventually_all_finset (Finset.Icc 1 N)).2 fun i hi ↦
    h.ae_jitteredTime_coe hN (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
  filter_upwards [hall] with ω hω i hi1 hiN using hω i (Finset.mem_Icc.mpr ⟨hi1, hiN⟩)

/-- Under `IsJitteredNoise`, the jittered observation times `jitteredTime N · ν` are a.e.
strictly increasing on `{0, ..., N}`. -/
theorem IsJitteredNoise.ae_strictMono_jitteredTime (h : IsJitteredNoise P ν c₁) {N : ℕ}
    (hN : 1 ≤ N) :
    ∀ᵐ ω ∂P, StrictMonoOn (fun i ↦ jitteredTime N i ν ω) (Set.Iic N) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hoo := (Filter.eventually_all_finset (Finset.Icc 1 N)).2 fun i hi ↦
    h.ae_mem_Ioo hN (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
  filter_upwards [h.ae_forall_jitteredTime_coe hN, hoo] with ω hcoe hIoo i hi j hj hij
  change (jitteredTime N i ν ω : ℝ) < (jitteredTime N j ν ω : ℝ)
  have hj1 : 1 ≤ j := Nat.succ_le_of_lt (Nat.zero_le i |>.trans_lt hij)
  have hjN : j ≤ N := Set.mem_Iic.mp hj
  rw [hcoe j hj1 hjN]
  have hjIoo := hIoo j (Finset.mem_Icc.mpr ⟨hj1, hjN⟩)
  by_cases hi0 : i = 0
  · subst hi0
    simp only [jitteredTime_zero, NNReal.coe_zero]
    have h1 : 1 / (N : ℝ) ≤ (j : ℝ) / N := by gcongr; exact Nat.one_le_cast.mpr hj1
    have h2 : 1 / (2 * (N : ℝ)) < 1 / (N : ℝ) := one_div_lt_one_div_of_lt hNpos (by linarith)
    linarith [hjIoo.1]
  · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
    have hiN : i ≤ N := Set.mem_Iic.mp hi
    rw [hcoe i hi1 hiN]
    have hiIoo := hIoo i (Finset.mem_Icc.mpr ⟨hi1, hiN⟩)
    have hdiv : ((i : ℝ) + 1) / N ≤ (j : ℝ) / N :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hij) hNpos.le
    have halg : (i : ℝ) / N + 1 / (2 * (N : ℝ)) = ((i : ℝ) + 1) / N - 1 / (2 * (N : ℝ)) := by
      field_simp; ring
    linarith [hiIoo.2, hjIoo.1]

/-- Under `IsJitteredNoise`, the jittered observation times `jitteredTime N · ν` are a.e.
monotone on `{0, ..., N}`. -/
theorem IsJitteredNoise.ae_monotone_jitteredTime (h : IsJitteredNoise P ν c₁) {N : ℕ}
    (hN : 1 ≤ N) :
    ∀ᵐ ω ∂P, MonotoneOn (fun i ↦ jitteredTime N i ν ω) (Set.Iic N) :=
  (h.ae_strictMono_jitteredTime hN).mono fun _ hω ↦ hω.monotoneOn

/-- Under `IsJitteredNoise`, the finite jittered grid `Fin (N + 1) → ℝ≥0` is a.e. strictly
increasing. -/
theorem IsJitteredNoise.ae_strictMono_jitteredTime_fin (h : IsJitteredNoise P ν c₁) {N : ℕ}
    (hN : 1 ≤ N) :
    ∀ᵐ ω ∂P, StrictMono (fun i : Fin (N + 1) ↦ jitteredTime N i.1 ν ω) :=
  (h.ae_strictMono_jitteredTime hN).mono fun _ hω i j hij ↦
    hω (Set.mem_Iic.mpr (Nat.le_of_lt_succ i.2)) (Set.mem_Iic.mpr (Nat.le_of_lt_succ j.2)) hij

/-- Under `IsJitteredNoise`, the finite jittered grid `Fin (N + 1) → ℝ≥0` is a.e. monotone. -/
theorem IsJitteredNoise.ae_monotone_jitteredTime_fin (h : IsJitteredNoise P ν c₁) {N : ℕ}
    (hN : 1 ≤ N) :
    ∀ᵐ ω ∂P, Monotone (fun i : Fin (N + 1) ↦ jitteredTime N i.1 ν ω) :=
  (h.ae_strictMono_jitteredTime_fin hN).mono fun _ hω ↦ hω.monotone

/-- Under `IsJitteredNoise`, each positive-index jittered time `jitteredTime N i ν` (`1 ≤ i ≤ N`)
is a.e. strictly positive. -/
theorem IsJitteredNoise.ae_jitteredTime_pos (h : IsJitteredNoise P ν c₁) {N i : ℕ}
    (hN : 1 ≤ N) (hi1 : 1 ≤ i) (hiN : i ≤ N) :
    ∀ᵐ ω ∂P, 0 < jitteredTime N i ν ω := by
  filter_upwards [h.ae_strictMono_jitteredTime hN] with ω hω
  rw [← jitteredTime_zero N ν ω]
  exact hω (Set.mem_Iic.mpr (Nat.zero_le N)) (Set.mem_Iic.mpr hiN) hi1

/-- Under `IsJitteredNoise`, every jittered time `jitteredTime N i ν` with `i < N` lies a.e.
strictly inside `[0, 1)`. -/
theorem IsJitteredNoise.ae_jitteredTime_lt_one (h : IsJitteredNoise P ν c₁) {N i : ℕ}
    (hN : 1 ≤ N) (hiN : i < N) :
    ∀ᵐ ω ∂P, (jitteredTime N i ν ω : ℝ) < 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  by_cases hi0 : i = 0
  · subst hi0; filter_upwards with ω; simp
  · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
    filter_upwards [h.ae_jitteredTime_coe hN hi1 hiN.le, h.ae_mem_Icc hN hi1 hiN.le]
      with ω hcoe hIcc
    rw [hcoe]
    have hi1_le : (i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hiN
    have hsub : (i : ℝ) / N ≤ ((N : ℝ) - 1) / N :=
      div_le_div_of_nonneg_right (by linarith) hNpos.le
    have hcalc : ((N : ℝ) - 1) / N + 1 / (2 * (N : ℝ)) = 1 - 1 / (2 * (N : ℝ)) := by
      field_simp; ring
    have hpos : 0 < 1 / (2 * (N : ℝ)) := by positivity
    linarith [hIcc.2]

end Jittered

/-! ### 2. Renewal sampling -/

section Renewal

/-- Observation times for renewal sampling: `τ₀ = 0` and `τᵢ = ∑_{j=0}^{i-1} (t N (j + 1))⁺`
in `ℝ≥0`. -/
noncomputable def renewalTime {Ω : Type*} (N i : ℕ) (t : ℕ → ℕ → Ω → ℝ) (ω : Ω) : ℝ≥0 :=
  ∑ j ∈ Finset.range i, Real.toNNReal (t N (j + 1) ω)

/-- Definitional expansion of `renewalTime`. -/
theorem renewalTime_def {Ω : Type*} (N i : ℕ) (t : ℕ → ℕ → Ω → ℝ) (ω : Ω) :
    renewalTime N i t ω = ∑ j ∈ Finset.range i, Real.toNNReal (t N (j + 1) ω) := rfl

/-- At index `0`, the renewal sampling time is `0`. -/
@[simp, grind =]
theorem renewalTime_zero {Ω : Type*} (N : ℕ) (t : ℕ → ℕ → Ω → ℝ) (ω : Ω) :
    renewalTime N 0 t ω = 0 := by
  simp [renewalTime_def]

/-- Inductive step of `renewalTime`: `τ_{i+1} = τᵢ + (t N (i + 1))⁺`. -/
@[simp, grind =]
theorem renewalTime_succ {Ω : Type*} (N i : ℕ) (t : ℕ → ℕ → Ω → ℝ) (ω : Ω) :
    renewalTime N (i + 1) t ω = renewalTime N i t ω + Real.toNNReal (t N (i + 1) ω) := by
  simp [renewalTime_def, Finset.sum_range_succ]

/-- Renewal sampling increments hypothesis: for every `N ≥ 1`, the inter-arrival times
`t N 1, t N 2, ...` are mutually independent and each `t N j` (`1 ≤ j`) has the exponential law
of rate `N`. -/
def IsRenewalIncrements {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (t : ℕ → ℕ → Ω → ℝ) : Prop :=
  ∀ N : ℕ, 1 ≤ N →
    iIndepFun (fun j : ℕ ↦ t N (j + 1)) P ∧
      ∀ j : ℕ, 1 ≤ j → HasLaw (t N j) (expMeasure (N : ℝ)) P

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {t : ℕ → ℕ → Ω → ℝ}

/-- Definitional expansion of `IsRenewalIncrements`. -/
theorem isRenewalIncrements_def (P : Measure Ω) (t : ℕ → ℕ → Ω → ℝ) :
    IsRenewalIncrements P t =
      (∀ N : ℕ, 1 ≤ N →
        iIndepFun (fun j : ℕ ↦ t N (j + 1)) P ∧
          ∀ j : ℕ, 1 ≤ j → HasLaw (t N j) (expMeasure (N : ℝ)) P) := rfl

/-- Equational characterization of `IsRenewalIncrements`. -/
@[simp, grind =]
theorem isRenewalIncrements_iff :
    IsRenewalIncrements P t ↔
      ∀ N : ℕ, 1 ≤ N →
        iIndepFun (fun j : ℕ ↦ t N (j + 1)) P ∧
          ∀ j : ℕ, 1 ≤ j → HasLaw (t N j) (expMeasure (N : ℝ)) P := Iff.rfl

/-- Under `IsRenewalIncrements`, the increments `(t N (j + 1))_{j ∈ ℕ}` are mutually independent
at each scale `N ≥ 1`. -/
theorem IsRenewalIncrements.iIndepFun (h : IsRenewalIncrements P t) {N : ℕ} (hN : 1 ≤ N) :
    iIndepFun (fun j : ℕ ↦ t N (j + 1)) P := (h N hN).1

/-- Under `IsRenewalIncrements`, each increment `t N j` (`1 ≤ j`) has law `expMeasure N` at scale
`N ≥ 1`. -/
theorem IsRenewalIncrements.hasLaw (h : IsRenewalIncrements P t) {N j : ℕ}
    (hN : 1 ≤ N) (hj : 1 ≤ j) :
    HasLaw (t N j) (expMeasure (N : ℝ)) P := (h N hN).2 j hj

/-- Under `IsRenewalIncrements`, `P` is a probability measure. -/
theorem IsRenewalIncrements.isProbabilityMeasure (h : IsRenewalIncrements P t) :
    IsProbabilityMeasure P :=
  (h.iIndepFun le_rfl).isProbabilityMeasure

/-- Under `IsRenewalIncrements`, each inter-arrival time `t N j` (`1 ≤ j`) is a.e. strictly
positive. -/
theorem IsRenewalIncrements.ae_pos_increment (h : IsRenewalIncrements P t) {N j : ℕ}
    (hN : 1 ≤ N) (hj : 1 ≤ j) :
    ∀ᵐ ω ∂P, 0 < t N j ω :=
  ae_pos_of_hasLaw_expMeasure (h.hasLaw hN hj)

/-- Under `IsRenewalIncrements`, simultaneously all inter-arrival times `t N j` (`1 ≤ j`) are
a.e. strictly positive. -/
theorem IsRenewalIncrements.ae_forall_pos_increment (h : IsRenewalIncrements P t) {N : ℕ}
    (hN : 1 ≤ N) :
    ∀ᵐ ω ∂P, ∀ j : ℕ, 1 ≤ j → 0 < t N j ω := by
  have hall : ∀ᵐ ω ∂P, ∀ j : ℕ, 0 < t N (j + 1) ω :=
    ae_all_iff.2 fun j ↦ h.ae_pos_increment hN (Nat.succ_pos j)
  filter_upwards [hall] with ω hω j hj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
  exact hω k

/-- Under `IsRenewalIncrements`, the real value of `renewalTime N i t` equals the partial sum
`∑ j ∈ Finset.range i, t N (j + 1)` almost everywhere. -/
theorem IsRenewalIncrements.ae_renewalTime_coe (h : IsRenewalIncrements P t) {N i : ℕ}
    (hN : 1 ≤ N) :
    ∀ᵐ ω ∂P, (renewalTime N i t ω : ℝ) = ∑ j ∈ Finset.range i, t N (j + 1) ω := by
  filter_upwards [h.ae_forall_pos_increment hN] with ω hω
  rw [renewalTime_def, NNReal.coe_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact Real.coe_toNNReal _ (hω (j + 1) (Nat.succ_pos j)).le

/-- Under `IsRenewalIncrements`, simultaneously for all `i : ℕ`, `(renewalTime N i t ω : ℝ)`
equals `∑ j ∈ Finset.range i, t N (j + 1) ω` almost everywhere. -/
theorem IsRenewalIncrements.ae_forall_renewalTime_coe (h : IsRenewalIncrements P t) {N : ℕ}
    (hN : 1 ≤ N) :
    ∀ᵐ ω ∂P, ∀ i : ℕ, (renewalTime N i t ω : ℝ) = ∑ j ∈ Finset.range i, t N (j + 1) ω :=
  ae_all_iff.2 fun _ ↦ h.ae_renewalTime_coe hN

/-- Under `IsRenewalIncrements`, the renewal observation times `renewalTime N · t` are a.e.
strictly increasing on `ℕ`. -/
theorem IsRenewalIncrements.ae_strictMono_renewalTime (h : IsRenewalIncrements P t) {N : ℕ}
    (hN : 1 ≤ N) :
    ∀ᵐ ω ∂P, StrictMono (fun i ↦ renewalTime N i t ω) := by
  filter_upwards [h.ae_forall_pos_increment hN] with ω hω
  refine strictMono_nat_of_lt_succ fun i ↦ ?_
  rw [renewalTime_succ]
  have hpos : 0 < Real.toNNReal (t N (i + 1) ω) :=
    Real.toNNReal_pos.mpr (hω (i + 1) (Nat.succ_pos i))
  exact lt_add_of_pos_right (renewalTime N i t ω) hpos

/-- Under `IsRenewalIncrements`, each positive-index renewal time `renewalTime N i t` (`1 ≤ i`)
is a.e. strictly positive. -/
theorem IsRenewalIncrements.ae_renewalTime_pos (h : IsRenewalIncrements P t) {N i : ℕ}
    (hN : 1 ≤ N) (hi : 1 ≤ i) :
    ∀ᵐ ω ∂P, 0 < renewalTime N i t ω := by
  filter_upwards [h.ae_strictMono_renewalTime hN] with ω hω
  rw [← renewalTime_zero N t ω]
  exact hω hi

/-- Under `IsRenewalIncrements`, every renewal observation time `renewalTime N i t` is a.e.
measurable. -/
theorem IsRenewalIncrements.aemeasurable_renewalTime (h : IsRenewalIncrements P t) {N i : ℕ}
    (hN : 1 ≤ N) :
    AEMeasurable (renewalTime N i t) P := by
  have hfun : renewalTime N i t = fun ω ↦ ∑ j ∈ Finset.range i, Real.toNNReal (t N (j + 1) ω) :=
    funext (renewalTime_def N i t)
  rw [hfun]
  refine Finset.aemeasurable_fun_sum (Finset.range i) fun j _ ↦ ?_
  exact continuous_real_toNNReal.measurable.comp_aemeasurable
    (h.hasLaw hN (Nat.succ_pos j)).aemeasurable

/-- Under `IsRenewalIncrements`, for `N ≥ 1` and `i ≥ 1`, the real-valued renewal time
`(renewalTime N i t · : ℝ)` follows the Gamma distribution `gammaMeasure i N`. -/
theorem IsRenewalIncrements.hasLaw_renewalTime_gammaMeasure (h : IsRenewalIncrements P t)
    {N i : ℕ} (hN : 1 ≤ N) (hi : 1 ≤ i) :
    HasLaw (fun ω ↦ (renewalTime N i t ω : ℝ)) (gammaMeasure (i : ℝ) (N : ℝ)) P := by
  have hs : (Finset.range i).Nonempty := Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hi)
  have hr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hlaw : HasLaw (fun ω ↦ ∑ j ∈ Finset.range i, t N (j + 1) ω)
      (gammaMeasure (∑ _ ∈ Finset.range i, (1 : ℝ)) (N : ℝ)) P :=
    (h.iIndepFun hN).hasLaw_sum_gammaMeasure hr hs (fun _ _ ↦ one_pos)
      fun j _ ↦ h.hasLaw hN (Nat.succ_pos j)
  have hsum : (∑ _ ∈ Finset.range i, (1 : ℝ)) = (i : ℝ) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [hsum] at hlaw
  exact hlaw.congr (h.ae_renewalTime_coe hN)

/-- Under `IsRenewalIncrements`, every real-valued renewal time `(renewalTime N i t · : ℝ)`
belongs to `Lᵖ(P)` for every finite exponent `p : ℝ≥0`. -/
theorem IsRenewalIncrements.memLp_renewalTime (h : IsRenewalIncrements P t) {N : ℕ}
    (hN : 1 ≤ N) (i : ℕ) (p : ℝ≥0) :
    MemLp (fun ω ↦ (renewalTime N i t ω : ℝ)) p P := by
  by_cases hi0 : i = 0
  · subst hi0
    have hzero : (fun ω ↦ (renewalTime N 0 t ω : ℝ)) = (0 : Ω → ℝ) := by
      ext ω
      simp
    rw [hzero]
    exact MemLp.zero
  · have hi : 1 ≤ i := Nat.pos_of_ne_zero hi0
    have hmem : MemLp id (p : ℝ≥0∞) (gammaMeasure (i : ℝ) (N : ℝ)) := by
      refine memLp_of_mem_interior_integrableExpSet ?_ p
      rw [integrableExpSet_id_gammaMeasure (Nat.cast_pos.mpr hi) (Nat.cast_pos.mpr hN),
        interior_Iio]
      exact Nat.cast_pos.mpr hN
    exact (h.hasLaw_renewalTime_gammaMeasure hN hi).memLp hmem

/-- Under `IsRenewalIncrements`, every real-valued renewal time `(renewalTime N i t · : ℝ)`
belongs to `Lᵖ(P)` for every `p : ℝ≥0∞` with `p ≠ ∞`. -/
theorem IsRenewalIncrements.memLp_renewalTime' (h : IsRenewalIncrements P t) {N : ℕ}
    (hN : 1 ≤ N) (i : ℕ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω ↦ (renewalTime N i t ω : ℝ)) p P := by
  lift p to ℝ≥0 using hp
  exact h.memLp_renewalTime hN i p

end Renewal

/-! ### 3. Regression model, LSE, statistics, and discrete asymptotics -/

section Regression

/-- Sample size `⌊α N⌋` at scale `N` and observation fraction `α`. -/
noncomputable def obsCount (α : ℝ) (N : ℕ) : ℕ := Nat.floor (α * (N : ℝ))

/-- Definitional expansion of `obsCount`. -/
theorem obsCount_def (α : ℝ) (N : ℕ) : obsCount α N = Nat.floor (α * (N : ℝ)) := rfl

/-- At `N = 0`, `obsCount α 0 = 0`. -/
@[simp, grind =]
theorem obsCount_zero (α : ℝ) : obsCount α 0 = 0 := by
  simp [obsCount_def]

/-- At `α = 0`, `obsCount 0 N = 0`. -/
@[simp, grind =]
theorem obsCount_zero_left (N : ℕ) : obsCount 0 N = 0 := by
  simp [obsCount_def]

/-- At `α = 1`, `obsCount 1 N = N`. -/
@[simp, grind =]
theorem obsCount_one (N : ℕ) : obsCount 1 N = N := by
  simp [obsCount_def]

/-- Linear regression observation at step `i`:
`Y_{τ_{i+1}} = a τ_{i+1} + (W_{τ_{i+1}} - W_{τᵢ})`. -/
def regObs {Ω : Type*} (a : ℝ) (W : ℝ≥0 → Ω → ℝ) (τ : ℕ → Ω → ℝ≥0) (i : ℕ) (ω : Ω) : ℝ :=
  a * (τ (i + 1) ω : ℝ) + (W (τ (i + 1) ω) ω - W (τ i ω) ω)

/-- Definitional expansion of `regObs`. -/
theorem regObs_def {Ω : Type*} (a : ℝ) (W : ℝ≥0 → Ω → ℝ) (τ : ℕ → Ω → ℝ≥0) (i : ℕ) (ω : Ω) :
    regObs a W τ i ω = a * (τ (i + 1) ω : ℝ) + (W (τ (i + 1) ω) ω - W (τ i ω) ω) := rfl

/-- Least squares objective `b ↦ ∑_{i=0}^{m-1} (Yᵢ - b τ_{i+1})²`. -/
def lseObj {Ω : Type*} (m : ℕ) (τ : ℕ → Ω → ℝ≥0) (Y : ℕ → Ω → ℝ) (ω : Ω) (b : ℝ) : ℝ :=
  ∑ i ∈ Finset.range m, (Y i ω - b * (τ (i + 1) ω : ℝ)) ^ 2

/-- Definitional expansion of `lseObj`. -/
theorem lseObj_def {Ω : Type*} (m : ℕ) (τ : ℕ → Ω → ℝ≥0) (Y : ℕ → Ω → ℝ) (ω : Ω) (b : ℝ) :
    lseObj m τ Y ω b = ∑ i ∈ Finset.range m, (Y i ω - b * (τ (i + 1) ω : ℝ)) ^ 2 := rfl

/-- At `m = 0`, the least squares objective vanishes. -/
@[simp, grind =]
theorem lseObj_zero {Ω : Type*} (τ : ℕ → Ω → ℝ≥0) (Y : ℕ → Ω → ℝ) (ω : Ω) (b : ℝ) :
    lseObj 0 τ Y ω b = 0 := by
  simp [lseObj_def]

/-- Closed-form least squares estimator `(∑_{i=0}^{m-1} τ_{i+1} Yᵢ) / (∑_{i=0}^{m-1} τ_{i+1}²)`. -/
noncomputable def lse {Ω : Type*} (m : ℕ) (τ : ℕ → Ω → ℝ≥0) (Y : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range m, (τ (i + 1) ω : ℝ) * Y i ω) /
    (∑ i ∈ Finset.range m, (τ (i + 1) ω : ℝ) ^ 2)

/-- Definitional expansion of `lse`. -/
theorem lse_def {Ω : Type*} (m : ℕ) (τ : ℕ → Ω → ℝ≥0) (Y : ℕ → Ω → ℝ) (ω : Ω) :
    lse m τ Y ω =
      (∑ i ∈ Finset.range m, (τ (i + 1) ω : ℝ) * Y i ω) /
        (∑ i ∈ Finset.range m, (τ (i + 1) ω : ℝ) ^ 2) := rfl

/-- Congruence of `lse` under observation sequences agreeing on `Finset.range m`. -/
theorem lse_congr {Ω : Type*} {m : ℕ} {τ : ℕ → Ω → ℝ≥0} {Y₁ Y₂ : ℕ → Ω → ℝ} {ω : Ω}
    (hY : ∀ i < m, Y₁ i ω = Y₂ i ω) :
    lse m τ Y₁ ω = lse m τ Y₂ ω := by
  simp only [lse_def]
  congr 1
  exact Finset.sum_congr rfl fun i hi ↦ by rw [hY i (Finset.mem_range.mp hi)]

/-- Normalized numerator statistic `A_N = N⁻¹ ∑_{i=0}^{m-1} τ_{i+1} (W_{τ_{i+1}} - W_{τᵢ})`. -/
noncomputable def numStat {Ω : Type*} (N m : ℕ) (W : ℝ≥0 → Ω → ℝ) (τ : ℕ → Ω → ℝ≥0)
    (ω : Ω) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i ∈ Finset.range m, (τ (i + 1) ω : ℝ) * (W (τ (i + 1) ω) ω - W (τ i ω) ω)

/-- Definitional expansion of `numStat`. -/
theorem numStat_def {Ω : Type*} (N m : ℕ) (W : ℝ≥0 → Ω → ℝ) (τ : ℕ → Ω → ℝ≥0) (ω : Ω) :
    numStat N m W τ ω =
      (N : ℝ)⁻¹ * ∑ i ∈ Finset.range m, (τ (i + 1) ω : ℝ) * (W (τ (i + 1) ω) ω - W (τ i ω) ω) :=
  rfl

/-- At `m = 0`, the numerator statistic vanishes. -/
@[simp, grind =]
theorem numStat_zero {Ω : Type*} (N : ℕ) (W : ℝ≥0 → Ω → ℝ) (τ : ℕ → Ω → ℝ≥0) (ω : Ω) :
    numStat N 0 W τ ω = 0 := by
  simp [numStat_def]

/-- Multiplying `numStat N m W τ ω` by `N` (when `N ≠ 0`) recovers the unnormalized sum
`∑_{i=0}^{m-1} τ_{i+1} (W_{τ_{i+1}} - W_{τᵢ})`. -/
theorem mul_numStat_eq_sum {Ω : Type*} {N m : ℕ} (hN : N ≠ 0) (W : ℝ≥0 → Ω → ℝ)
    (τ : ℕ → Ω → ℝ≥0) (ω : Ω) :
    (N : ℝ) * numStat N m W τ ω =
      ∑ i ∈ Finset.range m, (τ (i + 1) ω : ℝ) * (W (τ (i + 1) ω) ω - W (τ i ω) ω) := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [numStat_def, mul_inv_cancel_left₀ hNr]

/-- Normalized denominator statistic `D_N = N⁻¹ ∑_{i=0}^{m-1} τ_{i+1}²`. -/
noncomputable def denomStat {Ω : Type*} (N m : ℕ) (τ : ℕ → Ω → ℝ≥0) (ω : Ω) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i ∈ Finset.range m, (τ (i + 1) ω : ℝ) ^ 2

/-- Definitional expansion of `denomStat`. -/
theorem denomStat_def {Ω : Type*} (N m : ℕ) (τ : ℕ → Ω → ℝ≥0) (ω : Ω) :
    denomStat N m τ ω = (N : ℝ)⁻¹ * ∑ i ∈ Finset.range m, (τ (i + 1) ω : ℝ) ^ 2 := rfl

/-- At `m = 0`, the denominator statistic vanishes. -/
@[simp, grind =]
theorem denomStat_zero {Ω : Type*} (N : ℕ) (τ : ℕ → Ω → ℝ≥0) (ω : Ω) :
    denomStat N 0 τ ω = 0 := by
  simp [denomStat_def]

/-- The denominator statistic is always nonnegative. -/
theorem denomStat_nonneg {Ω : Type*} (N m : ℕ) (τ : ℕ → Ω → ℝ≥0) (ω : Ω) :
    0 ≤ denomStat N m τ ω := by
  rw [denomStat_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Conditional quadratic variation bracket `Q_N = ∑_{j=0}^{m-1} τ_{j+1}² (τ_{j+1} - τ_j)`. -/
def bracketStat {Ω : Type*} (m : ℕ) (τ : ℕ → Ω → ℝ≥0) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range m, (τ (j + 1) ω : ℝ) ^ 2 * ((τ (j + 1) ω : ℝ) - (τ j ω : ℝ))

/-- Definitional expansion of `bracketStat`. -/
theorem bracketStat_def {Ω : Type*} (m : ℕ) (τ : ℕ → Ω → ℝ≥0) (ω : Ω) :
    bracketStat m τ ω =
      ∑ j ∈ Finset.range m, (τ (j + 1) ω : ℝ) ^ 2 * ((τ (j + 1) ω : ℝ) - (τ j ω : ℝ)) := rfl

/-- At `m = 0`, the bracket statistic vanishes. -/
@[simp, grind =]
theorem bracketStat_zero {Ω : Type*} (τ : ℕ → Ω → ℝ≥0) (ω : Ω) :
    bracketStat 0 τ ω = 0 := by
  simp [bracketStat_def]

/-- Piecewise-constant predictable integrand
`H_N(s) = ∑_{i=0}^{m-1} τ_{i+1} 1_{(τᵢ, τ_{i+1}]}(s)`. -/
noncomputable def stepIntegrand {Ω : Type*} (m : ℕ) (τ : ℕ → Ω → ℝ≥0) (s : ℝ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range m,
    if (τ i ω : ℝ) < s ∧ s ≤ (τ (i + 1) ω : ℝ) then (τ (i + 1) ω : ℝ) else 0

/-- Definitional expansion of `stepIntegrand`. -/
theorem stepIntegrand_def {Ω : Type*} (m : ℕ) (τ : ℕ → Ω → ℝ≥0) (s : ℝ) (ω : Ω) :
    stepIntegrand m τ s ω =
      ∑ i ∈ Finset.range m,
        if (τ i ω : ℝ) < s ∧ s ≤ (τ (i + 1) ω : ℝ) then (τ (i + 1) ω : ℝ) else 0 := rfl

/-- At `m = 0`, the step integrand vanishes. -/
@[simp, grind =]
theorem stepIntegrand_zero {Ω : Type*} (τ : ℕ → Ω → ℝ≥0) (s : ℝ) (ω : Ω) :
    stepIntegrand 0 τ s ω = 0 := by
  simp [stepIntegrand_def]

private lemma interval_disjoint_of_monotoneOn {Ω : Type*} {m : ℕ} {τ : ℕ → Ω → ℝ≥0} {ω : Ω}
    (hτ : MonotoneOn (fun i ↦ τ i ω) (Set.Iic m)) {i j : ℕ}
    (hi : i ∈ Finset.range m) (hj : j ∈ Finset.range m) (hij : i ≠ j) {s : ℝ}
    (hsi : (τ i ω : ℝ) < s ∧ s ≤ (τ (i + 1) ω : ℝ)) :
    ¬ ((τ j ω : ℝ) < s ∧ s ≤ (τ (j + 1) ω : ℝ)) := by
  intro hsj
  rcases hij.lt_or_gt with hlt | hlt
  · have hle : (τ (i + 1) ω : ℝ) ≤ (τ j ω : ℝ) :=
      NNReal.coe_le_coe.mpr (hτ (Set.mem_Iic.mpr (Nat.succ_le_of_lt hlt |>.trans
        (Finset.mem_range.mp hj).le)) (Set.mem_Iic.mpr (Finset.mem_range.mp hj).le)
        (Nat.succ_le_of_lt hlt))
    linarith [hsi.2, hsj.1]
  · have hle : (τ (j + 1) ω : ℝ) ≤ (τ i ω : ℝ) :=
      NNReal.coe_le_coe.mpr (hτ (Set.mem_Iic.mpr (Nat.succ_le_of_lt hlt |>.trans
        (Finset.mem_range.mp hi).le)) (Set.mem_Iic.mpr (Finset.mem_range.mp hi).le)
        (Nat.succ_le_of_lt hlt))
    linarith [hsj.2, hsi.1]

/-- For a grid monotone on `Set.Iic m`, the squared step integrand decomposes as a sum over
disjoint half-open intervals `(τᵢ, τ_{i+1}]`. -/
theorem sq_stepIntegrand_eq_sum {Ω : Type*} {m : ℕ} {τ : ℕ → Ω → ℝ≥0} {ω : Ω}
    (hτ : MonotoneOn (fun i ↦ τ i ω) (Set.Iic m)) (s : ℝ) :
    stepIntegrand m τ s ω ^ 2 =
      ∑ i ∈ Finset.range m,
        if (τ i ω : ℝ) < s ∧ s ≤ (τ (i + 1) ω : ℝ) then (τ (i + 1) ω : ℝ) ^ 2 else 0 := by
  rw [stepIntegrand_def]
  by_cases hex : ∃ i ∈ Finset.range m, (τ i ω : ℝ) < s ∧ s ≤ (τ (i + 1) ω : ℝ)
  · obtain ⟨i₀, hi₀, hsi₀⟩ := hex
    rw [Finset.sum_eq_single i₀
        (fun j hj hne ↦ ite_eq_right (interval_disjoint_of_monotoneOn hτ hi₀ hj hne.symm hsi₀))
        (fun h ↦ (h hi₀).elim),
      Finset.sum_eq_single i₀
        (fun j hj hne ↦ ite_eq_right (interval_disjoint_of_monotoneOn hτ hi₀ hj hne.symm hsi₀))
        (fun h ↦ (h hi₀).elim),
      ite_eq_left hsi₀, ite_eq_left hsi₀]
  · push Not at hex
    rw [Finset.sum_eq_zero fun i hi ↦ ite_eq_right (fun hs ↦ (hex i hi hs.1).not_ge hs.2),
      Finset.sum_eq_zero fun i hi ↦ ite_eq_right (fun hs ↦ (hex i hi hs.1).not_ge hs.2),
      sq, mul_zero]

/-- For a grid monotone on `Set.Iic m`, the `L²(ℝ)` norm squared of `stepIntegrand m τ · ω`
equals `bracketStat m τ ω`. -/
theorem integral_sq_stepIntegrand_eq_bracketStat {Ω : Type*} {m : ℕ} {τ : ℕ → Ω → ℝ≥0} {ω : Ω}
    (hτ : MonotoneOn (fun i ↦ τ i ω) (Set.Iic m)) :
    ∫ s : ℝ, stepIntegrand m τ s ω ^ 2 = bracketStat m τ ω := by
  simp_rw [sq_stepIntegrand_eq_sum hτ]
  have hind : ∀ i : ℕ,
      (fun s : ℝ ↦
        if (τ i ω : ℝ) < s ∧ s ≤ (τ (i + 1) ω : ℝ) then (τ (i + 1) ω : ℝ) ^ 2 else 0) =
      (Set.Ioc (τ i ω : ℝ) (τ (i + 1) ω : ℝ)).indicator (fun _ ↦ (τ (i + 1) ω : ℝ) ^ 2) := by
    intro i; ext s
    by_cases hs : (τ i ω : ℝ) < s ∧ s ≤ (τ (i + 1) ω : ℝ) <;> simp [Set.indicator, Set.mem_Ioc, hs]
  have hint : ∀ i ∈ Finset.range m, Integrable (fun s : ℝ ↦
      if (τ i ω : ℝ) < s ∧ s ≤ (τ (i + 1) ω : ℝ) then (τ (i + 1) ω : ℝ) ^ 2 else 0) := by
    intro i _
    rw [hind i, integrable_indicator_iff measurableSet_Ioc]
    exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
  rw [integral_finsetSum _ hint, bracketStat_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : (τ i ω : ℝ) ≤ (τ (i + 1) ω : ℝ) :=
    NNReal.coe_le_coe.mpr (hτ (Set.mem_Iic.mpr (Finset.mem_range.mp hi).le)
      (Set.mem_Iic.mpr (Nat.succ_le_of_lt (Finset.mem_range.mp hi))) (Nat.le_succ i))
  rw [hind i, integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioc_of_le hi_le, mul_comm]

/-- Quadratic decomposition of the least squares objective around `lse`:
`lseObj m τ Y ω b = lseObj m τ Y ω (lse m τ Y ω) + (∑ τ_{i+1}²) * (b - lse m τ Y ω)²`. -/
theorem lseObj_eq_add_sq {Ω : Type*} (m : ℕ) (τ : ℕ → Ω → ℝ≥0) (Y : ℕ → Ω → ℝ)
    (ω : Ω) (b : ℝ) :
    lseObj m τ Y ω b =
      lseObj m τ Y ω (lse m τ Y ω) +
        (∑ i ∈ Finset.range m, (τ (i + 1) ω : ℝ) ^ 2) * (b - lse m τ Y ω) ^ 2 := by
  set S₂ : ℝ := ∑ i ∈ Finset.range m, (τ (i + 1) ω : ℝ) ^ 2
  set S₁ : ℝ := ∑ i ∈ Finset.range m, (τ (i + 1) ω : ℝ) * Y i ω
  have hobj : ∀ c : ℝ,
      lseObj m τ Y ω c = (∑ i ∈ Finset.range m, Y i ω ^ 2) - 2 * c * S₁ + c ^ 2 * S₂ := by
    intro c
    simp only [lseObj_def, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hcross : (∑ i ∈ Finset.range m, 2 * Y i ω * (c * (τ (i + 1) ω : ℝ))) = 2 * c * S₁ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hsq : (∑ i ∈ Finset.range m, (c * (τ (i + 1) ω : ℝ)) ^ 2) = c ^ 2 * S₂ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hcross, hsq]
  rw [hobj b, hobj (lse m τ Y ω)]
  by_cases hS₂ : S₂ = 0
  · have htau0 : ∀ i ∈ Finset.range m, (τ (i + 1) ω : ℝ) = 0 := fun i hi ↦ sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hS₂ i hi)
    have hS₁ : S₁ = 0 := Finset.sum_eq_zero fun i hi ↦ by rw [htau0 i hi, zero_mul]
    rw [hS₁, hS₂]; ring
  · have hlse : lse m τ Y ω = S₁ / S₂ := rfl; rw [hlse]; field_simp; ring

/-- The least squares estimator `lse m τ Y ω` globally minimizes `lseObj m τ Y ω` on `ℝ`. -/
theorem isMinOn_lse {Ω : Type*} (m : ℕ) (τ : ℕ → Ω → ℝ≥0) (Y : ℕ → Ω → ℝ) (ω : Ω) :
    IsMinOn (lseObj m τ Y ω) Set.univ (lse m τ Y ω) := by
  intro b _
  change lseObj m τ Y ω (lse m τ Y ω) ≤ lseObj m τ Y ω b
  rw [lseObj_eq_add_sq m τ Y ω b]
  exact le_add_of_nonneg_right
    (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _))

/-- Whenever `∑_{i=0}^{m-1} τ_{i+1}² ≠ 0`, any global minimizer of `lseObj m τ Y ω` equals
`lse m τ Y ω`. -/
theorem eq_lse_of_isMinOn {Ω : Type*} {m : ℕ} {τ : ℕ → Ω → ℝ≥0} {Y : ℕ → Ω → ℝ}
    {ω : Ω} {b : ℝ} (hmin : IsMinOn (lseObj m τ Y ω) Set.univ b)
    (hdenom : ∑ i ∈ Finset.range m, (τ (i + 1) ω : ℝ) ^ 2 ≠ 0) :
    b = lse m τ Y ω := by
  have hle : lseObj m τ Y ω b ≤ lseObj m τ Y ω (lse m τ Y ω) := hmin (Set.mem_univ _)
  rw [lseObj_eq_add_sq m τ Y ω b] at hle
  have hnonneg : 0 ≤ (∑ i ∈ Finset.range m, (τ (i + 1) ω : ℝ) ^ 2) * (b - lse m τ Y ω) ^ 2 :=
    mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
  have hzero : (∑ i ∈ Finset.range m, (τ (i + 1) ω : ℝ) ^ 2) * (b - lse m τ Y ω) ^ 2 = 0 := by
    linarith
  rcases mul_eq_zero.mp hzero with h0 | hsq
  · exact (hdenom h0).elim
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Estimation error decomposition `lse - a = numStat / denomStat` under `N ≠ 0` and
nonvanishing design sum `∑_{i=0}^{m-1} τ_{i+1}² ≠ 0`. -/
theorem lse_sub_eq_div {Ω : Type*} (a : ℝ) (W : ℝ≥0 → Ω → ℝ) (τ : ℕ → Ω → ℝ≥0) {N m : ℕ}
    (hN : N ≠ 0) {ω : Ω} (hdenom : ∑ i ∈ Finset.range m, (τ (i + 1) ω : ℝ) ^ 2 ≠ 0) :
    lse m τ (regObs a W τ) ω - a = numStat N m W τ ω / denomStat N m τ ω := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hnum_reg :
      (∑ i ∈ Finset.range m, (τ (i + 1) ω : ℝ) * regObs a W τ i ω) =
        a * (∑ i ∈ Finset.range m, (τ (i + 1) ω : ℝ) ^ 2) +
          ∑ i ∈ Finset.range m, (τ (i + 1) ω : ℝ) * (W (τ (i + 1) ω) ω - W (τ i ω) ω) := by
    simp_rw [regObs_def, mul_add, Finset.sum_add_distrib]
    congr 1; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [lse_def, numStat_def, denomStat_def, hnum_reg]
  field_simp; ring

/-- Normalized estimation error decomposition `N * (lse - a) = (N * numStat) / denomStat` under
`N ≠ 0` and nonvanishing design sum `∑_{i=0}^{m-1} τ_{i+1}² ≠ 0`. -/
theorem mul_lse_sub_eq_div {Ω : Type*} (a : ℝ) (W : ℝ≥0 → Ω → ℝ) (τ : ℕ → Ω → ℝ≥0)
    {N m : ℕ} (hN : N ≠ 0) {ω : Ω}
    (hdenom : ∑ i ∈ Finset.range m, (τ (i + 1) ω : ℝ) ^ 2 ≠ 0) :
    (N : ℝ) * (lse m τ (regObs a W τ) ω - a) =
      ((N : ℝ) * numStat N m W τ ω) / denomStat N m τ ω := by
  rw [lse_sub_eq_div a W τ hN hdenom, mul_div_assoc']

/-- Asymptotic proportion of observations: `⌊α N⌋ / N → α` as `N → ∞` for `0 ≤ α`. -/
theorem tendsto_obsCount_div {α : ℝ} (hα : 0 ≤ α) :
    Tendsto (fun N : ℕ ↦ (obsCount α N : ℝ) / (N : ℝ)) atTop (𝓝 α) := by
  have hlo : ∀ᶠ N : ℕ in atTop, α - (N : ℝ)⁻¹ ≤ (obsCount α N : ℝ) / (N : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hdiv := div_le_div_of_nonneg_right (Nat.sub_one_lt_floor (α * (N : ℝ))).le hNpos.le
    rwa [show (α * (N : ℝ) - 1) / (N : ℝ) = α - (N : ℝ)⁻¹ by field_simp] at hdiv
  have hhi : ∀ᶠ N : ℕ in atTop, (obsCount α N : ℝ) / (N : ℝ) ≤ α := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    exact (div_le_div_of_nonneg_right (Nat.floor_le (mul_nonneg hα hNpos.le)) hNpos.le).trans_eq
      (mul_div_cancel_right₀ α hNpos.ne')
  have hlim_lo : Tendsto (fun N : ℕ ↦ α - (N : ℝ)⁻¹) atTop (𝓝 α) := by
    simpa only [sub_zero, Function.comp_apply] using
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo tendsto_const_nhds hlo hhi

private lemma six_mul_sum_range_add_one_sq (n : ℕ) :
    6 * ∑ i ∈ Finset.range n, ((i : ℝ) + 1) ^ 2 =
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

/-- Riemann-sum limit of normalized squares:
`(∑ i ∈ Finset.range N, (i + 1)²) / N³ → 1 / 3` as `N → ∞`. -/
theorem tendsto_sum_sq_div_cube :
    Tendsto (fun N : ℕ ↦ (∑ i ∈ Finset.range N, ((i : ℝ) + 1) ^ 2) / (N : ℝ) ^ 3)
      atTop (𝓝 (1 / 3 : ℝ)) := by
  have heq : ∀ᶠ N : ℕ in atTop,
      (∑ i ∈ Finset.range N, ((i : ℝ) + 1) ^ 2) / (N : ℝ) ^ 3 =
        (2 + 3 * (N : ℝ)⁻¹ + ((N : ℝ)⁻¹) ^ 2) / 6 := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    have hsum := six_mul_sum_range_add_one_sq N
    field_simp; linarith [hsum]
  have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hpoly := ((tendsto_const_nhds (x := (2 : ℝ))).add
    ((tendsto_const_nhds (x := (3 : ℝ))).mul hinv)).add (hinv.pow 2) |>.div_const 6
  rw [show (2 + 3 * (0 : ℝ) + (0 : ℝ) ^ 2) / 6 = 1 / 3 by norm_num] at hpoly
  exact hpoly.congr' (EventuallyEq.symm heq)

private lemma tendsto_obsCount_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (obsCount α) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨Nat.ceil ((b : ℝ) / α), fun n hn ↦ Nat.le_floor ?_⟩
  have hdiv : (b : ℝ) / α ≤ (n : ℝ) := Nat.ceil_le.mp hn
  calc (b : ℝ) = α * ((b : ℝ) / α) := by field_simp
    _ ≤ α * (n : ℝ) := mul_le_mul_of_nonneg_left hdiv hα.le

/-- Asymptotic limit of the truncated square sum:
`(∑ i ∈ Finset.range (obsCount α N), (i + 1)²) / N³ → α³ / 3` as `N → ∞` for `0 ≤ α`. -/
theorem tendsto_sum_sq_obsCount_div_cube {α : ℝ} (hα : 0 ≤ α) :
    Tendsto
      (fun N : ℕ ↦ (∑ i ∈ Finset.range (obsCount α N), ((i : ℝ) + 1) ^ 2) / (N : ℝ) ^ 3)
      atTop (𝓝 (α ^ 3 / 3)) := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · simp
  · have hprod := (tendsto_sum_sq_div_cube.comp (tendsto_obsCount_atTop hα_pos)).mul
      ((tendsto_obsCount_div hα).pow 3)
    have heq : ∀ᶠ N : ℕ in atTop,
        ((∑ i ∈ Finset.range (obsCount α N), ((i : ℝ) + 1) ^ 2) / (obsCount α N : ℝ) ^ 3) *
          ((obsCount α N : ℝ) / (N : ℝ)) ^ 3 =
          (∑ i ∈ Finset.range (obsCount α N), ((i : ℝ) + 1) ^ 2) / (N : ℝ) ^ 3 := by
      filter_upwards [(tendsto_obsCount_atTop hα_pos).eventually_ge_atTop 1] with N hN
      have hm : (obsCount α N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
      rw [div_pow, div_mul_div_cancel₀ (pow_ne_zero 3 hm)]
    rw [show (1 / 3 : ℝ) * α ^ 3 = α ^ 3 / 3 by ring] at hprod
    exact hprod.congr' heq

end Regression

end Papers.arxiv_2012_08966
