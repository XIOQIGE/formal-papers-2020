module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihong Wu, Jiaming Xu, Sophie H. Yu,
   "Testing correlation of unlabeled random graphs", arXiv:2008.10097,
   https://arxiv.org/abs/2008.10097v4, DOI: https://doi.org/10.1214/22-aap1786. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Probability.Distributions.Poisson.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Sum

/-!
# Poisson Cycle Measure, Peeling Tower, and Backward Sequences

Tower construction `peelingM`, block rates `peelingLamReal`, backward peeling sequences
`peelingAlpha`, `peelingBeta`, `peelingPsi`, and Claims `(C1)`–`(C5)` for
`lmm:poisson_approximation` from Yihong Wu, Jiaming Xu, and Sophie H. Yu,
*Testing correlation of unlabeled random graphs* (`main.tex`).

## Main declarations

- **Measure & integrand**: `peelingPoissonMeasure`,
  `peelingPoissonMeasure_def`,
  `isProbabilityMeasure_peelingPoissonMeasure`,
  `hasLaw_eval_peelingPoissonMeasure`,
  `poissonPeelingIntegrand`, `poissonPeelingIntegrand_def`,
  `one_le_poissonPeelingIntegrand`,
  `lintegral_poissonPeelingIntegrand_mono_k`,
  `lintegral_poissonPeelingIntegrand_zero_s`.
- **Analytic helpers**: `exp_le_one_add_two_mul`,
  `exp_seven_fifths_lt`, `harmonic_sub_eq_sum_Ico`.
- **Recursive tower & Claims (C1)–(C3)**: `peelingX`,
  `peelingM`, `peelingM_zero`,
  `peelingM_one`, `peelingM_two_eq`,
  `peelingM_two_ge`, `peelingM_sq_le`,
  `peelingM_ge_three`, `peelingM_strictMono_from_one`,
  `peelingM_mono`, `peelingM_C1`,
  `exists_peeling_rank`.
- **Block rates & backward sequences (Claims (C4)–(C5))**:
  `peelingLamReal`, `peelingLamReal_def`,
  `peelingLamReal_nonneg`, `peelingLamReal_le_log`,
  `sum_exp_neg_peelingLam_le`,
  `peelingAlpha`, `peelingBeta`,
  `peelingPsi`, `peelingPsi_bounds`,
  `peelingAlpha_self`, `peelingBeta_self`,
  `peelingAlpha_sub_one`, `peelingBeta_sub_one`,
  `peelingAlpha_bounds`, `peelingBeta_one_le`.

## Source correspondence

- `lmm:poisson_approximation` tower & Claims `(C1)`–`(C5)` (`main.tex` lines 10276–10530):
  `peelingM`, `peelingM_C1`, `peelingM_sq_le`, `peelingM_C3`, `exists_peeling_rank`,
  `sum_exp_neg_peelingLam_le`, `peelingAlpha_bounds`, `peelingBeta_one_le`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Topology
open scoped ENNReal Nat NNReal

namespace Papers.arxiv_2008_10097

/-! ### Analytic and harmonic helpers -/

/-- Linear exponential upper bound `exp x ≤ 1 + 2 x` on `0 ≤ x ≤ 1`. -/
theorem exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + 2 * x := by
  have h := Real.abs_exp_sub_one_le (x := x) (by rwa [abs_of_nonneg hx0])
  rw [abs_of_nonneg hx0] at h
  linarith [(abs_le.mp h).2]

/-- Numerical upper bound `exp (7 / 5) < 4.14`. -/
theorem exp_seven_fifths_lt : Real.exp (7 / 5 : ℝ) < 4.14 := by
  have h1 : Real.exp 1 < 2.7183 := Real.exp_one_lt_d9.trans (by norm_num)
  have h2 : Real.exp (2 / 5 : ℝ) ≤ 1.52 := by
    have hb := Real.exp_bound' (x := 2 / 5) (by norm_num) (by norm_num) (n := 2) (by decide)
    simp [Finset.sum_range_succ, Nat.factorial] at hb
    linarith
  have hsplit : Real.exp (7 / 5 : ℝ) = Real.exp 1 * Real.exp (2 / 5 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  rw [hsplit]
  nlinarith [Real.exp_pos (2 / 5 : ℝ), Real.exp_pos (1 : ℝ)]

/-- Difference of harmonic numbers `(H_b - H_a)` as a `Finset.Ico a b` sum when `a ≤ b`. -/
theorem harmonic_sub_eq_sum_Ico {a b : ℕ} (hab : a ≤ b) :
    (harmonic b : ℝ) - (harmonic a : ℝ) = ∑ j ∈ Finset.Ico a b, ((j + 1 : ℕ) : ℝ)⁻¹ := by
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive _ (Nat.zero_le a) hab, add_sub_cancel_left]

private lemma harmonic_sub_le_log_div {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (harmonic b : ℝ) - (harmonic a : ℝ) ≤ Real.log ((b : ℝ) / (a : ℝ)) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb_pos : (0 : ℝ) < (b : ℝ) := lt_of_lt_of_le ha_pos (by exact_mod_cast hab)
  rw [harmonic_sub_eq_sum_Ico hab, Real.log_div hb_pos.ne' ha_pos.ne']
  have htel : Real.log (b : ℝ) - Real.log (a : ℝ) =
      ∑ j ∈ Finset.Ico a b, (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) := by
    rw [Finset.sum_Ico_eq_sum_range]
    have h := Finset.sum_range_sub (fun i ↦ Real.log ((a + i : ℕ) : ℝ)) (b - a)
    simp only [add_zero, Nat.add_sub_of_le hab] at h
    rw [← h]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Nat.add_assoc]
  rw [htel]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (ha.trans (Finset.mem_Ico.mp hj).1)
  have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  have hlog := Real.log_le_sub_one_of_pos (div_pos hj_pos hj1_pos)
  rw [Real.log_div hj_pos.ne' hj1_pos.ne'] at hlog
  have hdiff : (j : ℝ) / ((j + 1 : ℕ) : ℝ) - 1 = -((j + 1 : ℕ) : ℝ)⁻¹ := by
    push_cast; field_simp; ring
  linarith

private lemma exp_neg_harmonic_sub_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.exp (-((harmonic b : ℝ) - (harmonic a : ℝ))) ≤ 2 * (a : ℝ) / (b : ℝ) := by
  have hlog_le : Real.log (((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) ≤
      (harmonic b : ℝ) - (harmonic a : ℝ) := by
    rw [harmonic_sub_eq_sum_Ico hab, Real.log_div (by positivity) (by positivity)]
    have htel : Real.log ((b + 1 : ℕ) : ℝ) - Real.log ((a + 1 : ℕ) : ℝ) =
        ∑ j ∈ Finset.Ico a b, (Real.log ((j + 2 : ℕ) : ℝ) - Real.log ((j + 1 : ℕ) : ℝ)) := by
      rw [Finset.sum_Ico_eq_sum_range]
      have h := Finset.sum_range_sub (fun i ↦ Real.log ((a + i + 1 : ℕ) : ℝ)) (b - a)
      simp only [add_zero, Nat.add_sub_of_le hab] at h
      rw [← h]
      exact Finset.sum_congr rfl fun i _ ↦ by ring_nf
    rw [htel]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hj2 : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hj2 hj1)
    rw [Real.log_div hj2.ne' hj1.ne'] at hlog
    have hdiff : ((j + 2 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ) - 1 = ((j + 1 : ℕ) : ℝ)⁻¹ := by
      push_cast; field_simp; ring
    linarith
  have h2 : Real.exp (-((harmonic b : ℝ) - (harmonic a : ℝ))) ≤
      ((a + 1 : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ) := by
    calc Real.exp (-((harmonic b : ℝ) - (harmonic a : ℝ)))
        ≤ Real.exp (-Real.log (((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ))) :=
          Real.exp_le_exp.mpr (neg_le_neg hlog_le)
      _ = ((a + 1 : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ) := by
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  refine h2.trans ?_
  have ha' : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (ha.trans hab)
  rw [div_le_div_iff₀ (by positivity) hb_pos]
  push_cast
  nlinarith


/-! ### Recursive backward peeling (`lmm:poisson_approximation`) -/

/-- Independent product measure on `Fin k → ℕ` whose `j`-th coordinate has law
`Pois(1 / (j + 1))`, representing the asymptotic cycle counts `(Z₁, ..., Z_k)`. -/
noncomputable def peelingPoissonMeasure (k : ℕ) : Measure (Fin k → ℕ) :=
  Measure.pi fun j : Fin k ↦ poissonMeasure ((j.val + 1 : ℝ≥0)⁻¹)

/-- Definitional unfolding of `peelingPoissonMeasure`. -/
theorem peelingPoissonMeasure_def (k : ℕ) :
    peelingPoissonMeasure k = Measure.pi fun j : Fin k ↦ poissonMeasure ((j.val + 1 : ℝ≥0)⁻¹) := by
  rfl

/-- `peelingPoissonMeasure k` is a probability measure on `Fin k → ℕ`. -/
instance isProbabilityMeasure_peelingPoissonMeasure (k : ℕ) :
    IsProbabilityMeasure (peelingPoissonMeasure k) := by
  rw [peelingPoissonMeasure_def]
  have : ∀ j : Fin k, IsProbabilityMeasure (poissonMeasure ((j.val + 1 : ℝ≥0)⁻¹)) :=
    fun _ ↦ inferInstance
  infer_instance

/-- The `j`-th coordinate under `peelingPoissonMeasure k` has law `Pois(1 / (j + 1))`. -/
theorem hasLaw_eval_peelingPoissonMeasure (k : ℕ) (j : Fin k) :
    HasLaw (fun z : Fin k → ℕ ↦ z j) (poissonMeasure ((j.val + 1 : ℝ≥0)⁻¹))
      (peelingPoissonMeasure k) := by
  rw [peelingPoissonMeasure_def]
  exact (measurePreserving_eval (fun i : Fin k ↦ poissonMeasure ((i.val + 1 : ℝ≥0)⁻¹)) j).hasLaw

/-- Integrand of the Poisson backward peeling lemma (`lmm:poisson_approximation`):
`∏_{m=1}^k (1 + 1.04 s^m ∑_{ℓ ≤ 2m, ℓ ≤ k} Z_ℓ)^{Z_m} · exp((∑_{ℓ=1}^k Z_ℓ) / η)`. -/
noncomputable def poissonPeelingIntegrand (k : ℕ) (s η : ℝ) (z : Fin k → ℕ) : ℝ :=
  (∏ j : Fin k,
    (1 + (1.04 : ℝ) * s ^ (j.val + 1) *
      ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val + 1 ≤ 2 * (j.val + 1)),
        (z i : ℝ)) ^ z j) *
    Real.exp ((∑ j : Fin k, (z j : ℝ)) / η)

/-- Definitional unfolding of `poissonPeelingIntegrand`. -/
theorem poissonPeelingIntegrand_def (k : ℕ) (s η : ℝ) (z : Fin k → ℕ) :
    poissonPeelingIntegrand k s η z =
      (∏ j : Fin k,
        (1 + (1.04 : ℝ) * s ^ (j.val + 1) *
          ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val + 1 ≤ 2 * (j.val + 1)),
            (z i : ℝ)) ^ z j) *
        Real.exp ((∑ j : Fin k, (z j : ℝ)) / η) := by
  rfl

@[simp, grind =]
theorem poissonPeelingIntegrand_zero_k (s η : ℝ) (z : Fin 0 → ℕ) :
    poissonPeelingIntegrand 0 s η z = 1 := by
  simp [poissonPeelingIntegrand_def]

@[simp, grind =]
theorem poissonPeelingIntegrand_zero_s (k : ℕ) (η : ℝ) (z : Fin k → ℕ) :
    poissonPeelingIntegrand k 0 η z = Real.exp ((∑ j : Fin k, (z j : ℝ)) / η) := by
  simp [poissonPeelingIntegrand_def]

/-- For `s ≥ 0` and `η > 0`, `poissonPeelingIntegrand` is pointwise at least `1`. -/
theorem one_le_poissonPeelingIntegrand {k : ℕ} {s η : ℝ} (hs : 0 ≤ s) (hη : 0 < η)
    (z : Fin k → ℕ) : 1 ≤ poissonPeelingIntegrand k s η z := by
  rw [poissonPeelingIntegrand_def]
  have hprod : 1 ≤ ∏ j : Fin k,
      (1 + (1.04 : ℝ) * s ^ (j.val + 1) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val + 1 ≤ 2 * (j.val + 1)),
          (z i : ℝ)) ^ z j :=
    Finset.one_le_prod₀ fun j _ ↦ one_le_pow₀ <| by
      have : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val + 1 ≤ 2 * (j.val + 1)),
          (z i : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
      linarith [show 0 ≤ (1.04 : ℝ) * s ^ (j.val + 1) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val + 1 ≤ 2 * (j.val + 1)),
          (z i : ℝ) by positivity]
  have hexp : 1 ≤ Real.exp ((∑ j : Fin k, (z j : ℝ)) / η) :=
    Real.one_le_exp (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hη.le)
  nlinarith

private lemma poissonPeelingIntegrand_mono_k {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {s η : ℝ}
    (hs : 0 ≤ s) (hη : 0 < η) (z : Fin k₂ → ℕ) :
    poissonPeelingIntegrand k₁ s η (fun j ↦ z (Fin.castLE hk j)) ≤
      poissonPeelingIntegrand k₂ s η z := by
  let e : Fin k₁ ↪ Fin k₂ := Fin.castLEEmb hk
  let F : Fin k₂ → ℝ := fun j ↦
    (1 + (1.04 : ℝ) * s ^ (j.val + 1) *
      ∑ i ∈ Finset.univ.filter (fun i : Fin k₂ ↦ i.val + 1 ≤ 2 * (j.val + 1)),
        (z i : ℝ)) ^ z j
  rw [poissonPeelingIntegrand_def, poissonPeelingIntegrand_def]
  have hF1 : ∀ j : Fin k₂, 1 ≤ F j := fun j ↦ one_le_pow₀ <| by
    have : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k₂ ↦ i.val + 1 ≤ 2 * (j.val + 1)),
        (z i : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    linarith [show 0 ≤ (1.04 : ℝ) * s ^ (j.val + 1) *
      ∑ i ∈ Finset.univ.filter (fun i : Fin k₂ ↦ i.val + 1 ≤ 2 * (j.val + 1)),
        (z i : ℝ) by positivity]
  have hprod : (∏ j : Fin k₁,
      (1 + (1.04 : ℝ) * s ^ (j.val + 1) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin k₁ ↦ i.val + 1 ≤ 2 * (j.val + 1)),
          (z (e i) : ℝ)) ^ z (e j)) ≤ ∏ j : Fin k₂, F j := by
    calc ∏ j : Fin k₁,
            (1 + (1.04 : ℝ) * s ^ (j.val + 1) *
              ∑ i ∈ Finset.univ.filter (fun i : Fin k₁ ↦ i.val + 1 ≤ 2 * (j.val + 1)),
                (z (e i) : ℝ)) ^ z (e j)
        ≤ ∏ j : Fin k₁, F (e j) := by
          refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
          dsimp [F]
          have hsum_le : ∑ i ∈ Finset.univ.filter (fun i : Fin k₁ ↦ i.val + 1 ≤ 2 * (j.val + 1)),
              (z (e i) : ℝ) ≤
              ∑ i ∈ Finset.univ.filter (fun i : Fin k₂ ↦ i.val + 1 ≤ 2 * ((e j).val + 1)),
                (z i : ℝ) := by
            rw [← Finset.sum_map _ e (fun i ↦ (z i : ℝ))]
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) (fun _ _ _ ↦ by positivity)
            rcases Finset.mem_map.mp hi with ⟨i₀, hi₀, rfl⟩
            simpa [e] using (Finset.mem_filter.mp hi₀).2
          have hval : (e j).val = j.val := rfl
          rw [hval] at hsum_le ⊢
          gcongr
      _ = ∏ j ∈ Finset.univ.map e, F j := (Finset.prod_map Finset.univ e F).symm
      _ ≤ ∏ j : Fin k₂, F j :=
          Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
            (fun j _ ↦ zero_le_one.trans (hF1 j)) fun j _ _ ↦ hF1 j
  have hsum_tot : ∑ j : Fin k₁, (z (Fin.castLE hk j) : ℝ) ≤ ∑ j : Fin k₂, (z j : ℝ) := by
    have : ∑ j : Fin k₁, (z (e j) : ℝ) ≤ ∑ j : Fin k₂, (z j : ℝ) := by
      rw [← Finset.sum_map _ e (fun i ↦ (z i : ℝ))]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ by positivity)
    exact this
  exact mul_le_mul hprod (Real.exp_le_exp.mpr (by gcongr)) (Real.exp_pos _).le
    (Finset.prod_nonneg fun _ _ ↦ by positivity)

/-- Extended-integral monotonicity of `poissonPeelingIntegrand` in `k` (`k₁ ≤ k₂`). -/
theorem lintegral_poissonPeelingIntegrand_mono_k {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {s η : ℝ}
    (hs : 0 ≤ s) (hη : 0 < η) :
    ∫⁻ z, ENNReal.ofReal (poissonPeelingIntegrand k₁ s η z) ∂(peelingPoissonMeasure k₁) ≤
      ∫⁻ z, ENNReal.ofReal (poissonPeelingIntegrand k₂ s η z) ∂(peelingPoissonMeasure k₂) := by
  have hmp : MeasurePreserving (fun (z : Fin k₂ → ℕ) (j : Fin k₁) ↦ z (Fin.castLEEmb hk j))
      (peelingPoissonMeasure k₂) (peelingPoissonMeasure k₁) := by
    rw [peelingPoissonMeasure_def, peelingPoissonMeasure_def]
    have : ∀ j : Fin k₂, IsProbabilityMeasure (poissonMeasure ((j.val + 1 : ℝ≥0)⁻¹)) :=
      fun _ ↦ inferInstance
    simpa [Fin.castLEEmb] using
      TauCeti.measurePreserving_pi_comp_embedding
        (fun j : Fin k₂ ↦ poissonMeasure ((j.val + 1 : ℝ≥0)⁻¹)) (Fin.castLEEmb hk)
  rw [← hmp.lintegral_comp Measurable.of_discrete]
  exact lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (poissonPeelingIntegrand_mono_k hk hs hη z)

/-- Exact extended-integral value of `poissonPeelingIntegrand` at `s = 0`. -/
theorem lintegral_poissonPeelingIntegrand_zero_s (k : ℕ) {η : ℝ} :
    ∫⁻ z, ENNReal.ofReal (poissonPeelingIntegrand k 0 η z) ∂(peelingPoissonMeasure k) =
      ENNReal.ofReal (Real.exp ((harmonic k : ℝ) * (Real.exp η⁻¹ - 1))) := by
  let r : Fin k → ℝ≥0 := fun j ↦ ((j.val + 1 : ℝ≥0)⁻¹)
  have hmap : MeasurePreserving (fun z : Fin k → ℕ ↦ ∑ j : Fin k, z j)
      (peelingPoissonMeasure k) (poissonMeasure (∑ j : Fin k, r j)) := by
    refine ⟨Measurable.of_discrete, ?_⟩
    rw [peelingPoissonMeasure_def]
    exact TauCeti.Probability.map_sum_pi_poissonMeasure r
  have hrate : ((∑ j : Fin k, r j : ℝ≥0) : ℝ) = (harmonic k : ℝ) := by
    rw [NNReal.coe_sum]
    simp only [r, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, harmonic,
      Rat.cast_sum, Rat.cast_inv]
    simpa [Nat.cast_add, Nat.cast_one] using
      Fin.sum_univ_eq_sum_range (fun i ↦ ((i : ℝ) + 1)⁻¹) k
  have hcongr : ∫⁻ z, ENNReal.ofReal (poissonPeelingIntegrand k 0 η z) ∂(peelingPoissonMeasure k) =
      ∫⁻ z, ENNReal.ofReal (Real.exp ((∑ j : Fin k, z j : ℕ) / η)) ∂(peelingPoissonMeasure k) :=
    lintegral_congr fun z ↦ by simp [poissonPeelingIntegrand_zero_s, Nat.cast_sum]
  rw [hcongr, hmap.lintegral_comp (f := fun n : ℕ ↦ ENNReal.ofReal (Real.exp ((n : ℝ) / η)))
    Measurable.of_discrete]
  have hpow : ∀ n : ℕ, Real.exp ((n : ℝ) / η) = (Real.exp η⁻¹) ^ n := fun n ↦ by
    rw [← Real.exp_nat_mul, div_eq_mul_inv]
  simp_rw [hpow]
  rw [TauCeti.Probability.lintegral_ofReal_poissonMeasure (fun _ ↦ by positivity) _
    (TauCeti.Probability.hasSum_pow_poissonMeasure _ (Real.exp η⁻¹)), hrate, mul_comm]

/-! #### Recursive tower `m_ℓ` and Claims (C1)–(C5) -/

/-- Exponent scaling `3 · 2^{-(2j - 1)} · s^{-prev/2}` defining the peeling tower `peelingM`. -/
noncomputable def peelingX (s : ℝ) (j prev : ℕ) : ℝ :=
  3 / (2 : ℝ) ^ (2 * j - 1) * (Real.sqrt s)⁻¹ ^ prev

/-- Recursive peeling threshold tower `m_j` with `m_0 = 0`, `m_1 = 1`, and
`m_j = ⌊exp (peelingX s j m_{j - 1})⌋₊` for `j ≥ 2`. -/
noncomputable def peelingM (s : ℝ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => ⌊Real.exp (peelingX s (n + 2) (peelingM s (n + 1)))⌋₊

/-- Base case `m_0 = 0`. -/
@[simp, grind =]
theorem peelingM_zero (s : ℝ) : peelingM s 0 = 0 := by
  unfold peelingM; rfl

/-- Base case `m_1 = 1`. -/
@[simp, grind =]
theorem peelingM_one (s : ℝ) : peelingM s 1 = 1 := by
  unfold peelingM; rfl

/-- Explicit closed form `m_2 = ⌊exp (3 / 8 / √s)⌋₊`. -/
theorem peelingM_two_eq (s : ℝ) :
    peelingM s 2 = ⌊Real.exp ((3 / 8 : ℝ) * (Real.sqrt s)⁻¹)⌋₊ := by
  unfold peelingM peelingX; norm_num

private lemma inv_sqrt_ge_sqrt_ten {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 10) :
    Real.sqrt 10 ≤ (Real.sqrt s)⁻¹ := by
  rw [le_inv_comm₀ (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr hs0), ← Real.sqrt_inv]
  exact Real.sqrt_le_sqrt (by linarith)

private lemma sqrt_ten_gt : (3.16 : ℝ) < Real.sqrt 10 := by
  rw [show (3.16 : ℝ) = Real.sqrt ((3.16 : ℝ) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
  exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)

/-- Lower bound `3 ≤ m_2` for `0 < s ≤ 1 / 10`. -/
theorem peelingM_two_ge {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 10) : 3 ≤ peelingM s 2 := by
  change 3 ≤ ⌊Real.exp (peelingX s 2 1)⌋₊
  refine Nat.le_floor ?_
  have hx : (1.185 : ℝ) ≤ peelingX s 2 1 := by
    dsimp [peelingX]; norm_num; linarith [sqrt_ten_gt.le.trans (inv_sqrt_ge_sqrt_ten hs0 hs1)]
  have hexp : (3 : ℝ) ≤ Real.exp 1.185 := by
    have h := Real.sum_le_exp_of_nonneg (x := (1.185 : ℝ)) (by norm_num) 4
    simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
  exact_mod_cast hexp.trans (Real.exp_le_exp.mpr hx)

private lemma peelingM_three_ge {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 10) :
    2 * (peelingM s 2) ^ 2 ≤ peelingM s 3 := by
  have hind : ∀ n : ℕ, 3 ≤ n → 2 * (n : ℝ) ^ 2 ≤ Real.exp (3 / 32 * Real.sqrt 10 ^ n) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have hpow : (31.6 : ℝ) ≤ Real.sqrt 10 ^ 3 := by
        rw [show Real.sqrt 10 ^ 3 = Real.sqrt 10 ^ 2 * Real.sqrt 10 by ring,
          Real.sq_sqrt (by norm_num)]
        linarith [sqrt_ten_gt]
      have hexp : (18 : ℝ) ≤ Real.exp 2.9625 := by
        have h := Real.sum_le_exp_of_nonneg (x := (2.9625 : ℝ)) (by norm_num) 7
        simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
      rw [show 2 * ((3 : ℕ) : ℝ) ^ 2 = 18 by norm_num]
      exact hexp.trans (Real.exp_le_exp.mpr (by linarith))
    | succ k hk ih =>
      have hstep : 3 * (3 / 32 * Real.sqrt 10 ^ k) ≤ 3 / 32 * Real.sqrt 10 ^ (k + 1) := by
        rw [pow_succ]; nlinarith [sqrt_ten_gt, show 0 ≤ 3 / 32 * Real.sqrt 10 ^ k by positivity]
      have hk' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hpoly : 2 * ((k + 1 : ℕ) : ℝ) ^ 2 ≤ (2 * (k : ℝ) ^ 2) ^ 3 := by
        have h1 : 2 * ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by push_cast; nlinarith
        have h2 : 9 ≤ (k : ℝ) ^ 2 := by nlinarith
        have h3 : 4 * (k : ℝ) ^ 2 ≤ (2 * (k : ℝ) ^ 2) ^ 3 := by
          have : (2 * (k : ℝ) ^ 2) ^ 3 = 8 * ((k : ℝ) ^ 2) ^ 2 * (k : ℝ) ^ 2 := by ring
          nlinarith [sq_nonneg ((k : ℝ) ^ 2)]
        linarith
      calc 2 * ((k + 1 : ℕ) : ℝ) ^ 2 ≤ (2 * (k : ℝ) ^ 2) ^ 3 := hpoly
        _ ≤ (Real.exp (3 / 32 * Real.sqrt 10 ^ k)) ^ 3 := by gcongr
        _ = Real.exp (3 * (3 / 32 * Real.sqrt 10 ^ k)) := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp (3 / 32 * Real.sqrt 10 ^ (k + 1)) := Real.exp_le_exp.mpr hstep
  change 2 * (peelingM s 2) ^ 2 ≤ ⌊Real.exp (peelingX s 3 (peelingM s 2))⌋₊
  refine Nat.le_floor ?_
  have h1 := hind (peelingM s 2) (peelingM_two_ge hs0 hs1)
  have h2 : 3 / 32 * Real.sqrt 10 ^ peelingM s 2 ≤ peelingX s 3 (peelingM s 2) := by
    dsimp [peelingX]
    rw [show 3 / (2 : ℝ) ^ (2 * 3 - 1) = 3 / 32 by norm_num]
    gcongr
    exact inv_sqrt_ge_sqrt_ten hs0 hs1
  exact_mod_cast h1.trans (Real.exp_le_exp.mpr h2)

/-- Claim (C2): `m_j ≥ m_{j-1}²`, `m_j ≥ 3`, and `m_j ≥ 6 m_{j-1}` (for `j ≥ 3`). -/
private lemma peelingM_C2_aux {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 10) :
    ∀ j : ℕ, 2 ≤ j →
      (peelingM s (j - 1)) ^ 2 ≤ peelingM s j ∧ 3 ≤ peelingM s j ∧
      (3 ≤ j → 6 * peelingM s (j - 1) ≤ peelingM s j ∧ 3 ≤ peelingM s (j - 1)) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    have hm2 := peelingM_two_ge hs0 hs1
    exact ⟨by change 1 ^ 2 ≤ peelingM s 2; omega, hm2, fun h ↦ by omega⟩
  | succ k hk ih =>
    rcases hk.eq_or_lt with rfl | hk3
    · have hm2 := peelingM_two_ge hs0 hs1; have hm3 := peelingM_three_ge hs0 hs1
      exact ⟨by nlinarith, by nlinarith, fun _ ↦ ⟨by nlinarith, hm2⟩⟩
    · have ⟨h6, hm_prev3⟩ := ih.2.2 hk3
      have hsq : (peelingM s k) ^ 2 ≤ peelingM s (k + 1) := by
        obtain ⟨d, rfl⟩ : ∃ d, k = d + 2 := ⟨k - 2, by omega⟩
        change (peelingM s (d + 2)) ^ 2 ≤ ⌊Real.exp (peelingX s (d + 3) (peelingM s (d + 2)))⌋₊
        refine Nat.le_floor ?_
        have hfloor : (peelingM s (d + 2) : ℝ) ≤
            Real.exp (peelingX s (d + 2) (peelingM s (d + 1))) :=
          Nat.floor_le (Real.exp_pos _).le
        have hu := inv_sqrt_ge_sqrt_ten hs0 hs1
        have hu1 : 1 ≤ (Real.sqrt s)⁻¹ :=
          (by linarith [sqrt_ten_gt] : (1 : ℝ) ≤ Real.sqrt 10).trans hu
        have hm_d1 : 3 ≤ peelingM s (d + 1) := hm_prev3
        have hpow_ge : (8 : ℝ) ≤ (Real.sqrt s)⁻¹ ^ (5 * peelingM s (d + 1)) := by
          calc (8 : ℝ) ≤ 10 := by norm_num
            _ = (Real.sqrt 10) ^ 2 := (Real.sq_sqrt (by norm_num)).symm
            _ ≤ (Real.sqrt s)⁻¹ ^ 2 := by gcongr
            _ ≤ (Real.sqrt s)⁻¹ ^ (5 * peelingM s (d + 1)) := pow_le_pow_right₀ hu1 (by omega)
        have hx_le : 2 * peelingX s (d + 2) (peelingM s (d + 1)) ≤
            peelingX s (d + 3) (peelingM s (d + 2)) := by
          dsimp [peelingX]
          rw [show 2 * (d + 3) - 1 = (2 * (d + 2) - 1) + 2 by omega, pow_add]
          have hpow6 : (Real.sqrt s)⁻¹ ^ (6 * peelingM s (d + 1)) ≤
              (Real.sqrt s)⁻¹ ^ (peelingM s (d + 2)) := pow_le_pow_right₀ hu1 h6
          have hrew : (Real.sqrt s)⁻¹ ^ (6 * peelingM s (d + 1)) =
              (Real.sqrt s)⁻¹ ^ (peelingM s (d + 1)) *
                (Real.sqrt s)⁻¹ ^ (5 * peelingM s (d + 1)) := by
            rw [← pow_add]; congr 1; omega
          calc 2 * (3 / (2 : ℝ) ^ (2 * (d + 2) - 1) * (Real.sqrt s)⁻¹ ^ peelingM s (d + 1))
              = 3 / ((2 : ℝ) ^ (2 * (d + 2) - 1) * 2 ^ 2) *
                  (Real.sqrt s)⁻¹ ^ peelingM s (d + 1) * 8 := by ring
            _ ≤ 3 / ((2 : ℝ) ^ (2 * (d + 2) - 1) * 2 ^ 2) *
                  (Real.sqrt s)⁻¹ ^ peelingM s (d + 1) *
                  (Real.sqrt s)⁻¹ ^ (5 * peelingM s (d + 1)) := by gcongr
            _ = 3 / ((2 : ℝ) ^ (2 * (d + 2) - 1) * 2 ^ 2) *
                  (Real.sqrt s)⁻¹ ^ (6 * peelingM s (d + 1)) := by rw [mul_assoc, ← hrew]
            _ ≤ 3 / ((2 : ℝ) ^ (2 * (d + 2) - 1) * 2 ^ 2) *
                  (Real.sqrt s)⁻¹ ^ peelingM s (d + 2) := by gcongr
        calc ((peelingM s (d + 2) ^ 2 : ℕ) : ℝ)
            = (peelingM s (d + 2) : ℝ) ^ 2 := by push_cast; rfl
          _ ≤ (Real.exp (peelingX s (d + 2) (peelingM s (d + 1)))) ^ 2 := by gcongr
          _ = Real.exp (2 * peelingX s (d + 2) (peelingM s (d + 1))) := by
              rw [← Real.exp_nat_mul]; norm_num
          _ ≤ Real.exp (peelingX s (d + 3) (peelingM s (d + 2))) := Real.exp_le_exp.mpr hx_le
      have hmk6 : 6 ≤ peelingM s k := by nlinarith [ih.2.1, ih.1]
      exact ⟨hsq, by nlinarith [ih.2.1], fun _ ↦ ⟨by rw [Nat.add_sub_cancel]; nlinarith, by
        rw [Nat.add_sub_cancel]; exact ih.2.1⟩⟩

/-- Super-quadratic growth `m_{j - 1} ^ 2 ≤ m_j` for `j ≥ 2` and `0 < s ≤ 1 / 10` (`(C2)`). -/
theorem peelingM_sq_le {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 10) {j : ℕ} (hj : 2 ≤ j) :
    (peelingM s (j - 1)) ^ 2 ≤ peelingM s j := (peelingM_C2_aux hs0 hs1 j hj).1

/-- Lower bound `3 ≤ m_j` for `j ≥ 2` and `0 < s ≤ 1 / 10`. -/
theorem peelingM_ge_three {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 10) {j : ℕ} (hj : 2 ≤ j) :
    3 ≤ peelingM s j := (peelingM_C2_aux hs0 hs1 j hj).2.1

private lemma peelingM_ge_pow_two {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 10) {j : ℕ} (hj : 2 ≤ j) :
    (peelingM s 2) ^ (2 ^ (j - 2)) ≤ peelingM s j := by
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ, pow_mul]
    have hsq := peelingM_sq_le hs0 hs1 (j := k + 1) (by omega)
    rw [Nat.add_sub_cancel] at hsq
    exact (Nat.pow_le_pow_left ih 2).trans hsq

/-- Strict monotonicity `m_j < m_{j + 1}` for `j ≥ 1` and `0 < s ≤ 1 / 10`. -/
theorem peelingM_strictMono_from_one {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 10)
    {j : ℕ} (hj : 1 ≤ j) : peelingM s j < peelingM s (j + 1) := by
  rcases hj.eq_or_lt with rfl | hj2
  · have := peelingM_two_ge hs0 hs1; change 1 < peelingM s 2; omega
  · have h3 := peelingM_ge_three hs0 hs1 hj2
    have hsq := peelingM_sq_le hs0 hs1 (j := j + 1) (by omega)
    rw [Nat.add_sub_cancel] at hsq
    nlinarith

/-- Monotonicity of `peelingM s` on `ℕ` for `0 < s ≤ 1 / 10`. -/
theorem peelingM_mono {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 10) : Monotone (peelingM s) :=
  monotone_nat_of_le_succ fun j ↦ match j with
    | 0 => by change 0 ≤ 1; omega
    | k + 1 => (peelingM_strictMono_from_one hs0 hs1 (Nat.succ_pos k)).le

private lemma peelingM_le_exp_X {s : ℝ} {j : ℕ} (hj : 2 ≤ j) :
    (peelingM s j : ℝ) ≤ Real.exp (peelingX s j (peelingM s (j - 1))) := by
  obtain ⟨d, rfl⟩ : ∃ d, j = d + 2 := ⟨j - 2, by omega⟩
  exact Nat.floor_le (Real.exp_pos _).le

/-- Claim `(C1)`: `(log m_j) · s^{m_{j-1}+1} ≤ (log m_j)^2 · s^{m_{j-1}+1} ≤ 9 s / 2^{4j-2}`. -/
theorem peelingM_C1 {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 10) {j : ℕ} (hj : 2 ≤ j) :
    Real.log (peelingM s j : ℝ) * s ^ (peelingM s (j - 1) + 1) ≤
      (Real.log (peelingM s j : ℝ)) ^ 2 * s ^ (peelingM s (j - 1) + 1) ∧
    (Real.log (peelingM s j : ℝ)) ^ 2 * s ^ (peelingM s (j - 1) + 1) ≤
      9 * s / (2 : ℝ) ^ (4 * j - 2) := by
  have hm3 : (3 : ℝ) ≤ (peelingM s j : ℝ) := by exact_mod_cast peelingM_ge_three hs0 hs1 hj
  have hlog1 : 1 ≤ Real.log (peelingM s j : ℝ) :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
  have hlog_le : Real.log (peelingM s j : ℝ) ≤ peelingX s j (peelingM s (j - 1)) :=
    (Real.log_le_iff_le_exp (by linarith)).mpr (peelingM_le_exp_X hj)
  refine ⟨by gcongr; nlinarith, ?_⟩
  have hsq_inv : ((Real.sqrt s)⁻¹ ^ peelingM s (j - 1)) ^ 2 * s ^ peelingM s (j - 1) = 1 := by
    rw [pow_right_comm, ← mul_pow, inv_pow, Real.sq_sqrt hs0.le, inv_mul_cancel₀ hs0.ne', one_pow]
  have hpow2 : ((2 : ℝ) ^ (2 * j - 1)) ^ 2 = (2 : ℝ) ^ (4 * j - 2) := by
    rw [← pow_mul]; congr 1; omega
  calc (Real.log (peelingM s j : ℝ)) ^ 2 * s ^ (peelingM s (j - 1) + 1)
      ≤ (peelingX s j (peelingM s (j - 1))) ^ 2 * s ^ (peelingM s (j - 1) + 1) := by gcongr
    _ = (9 / (2 : ℝ) ^ (4 * j - 2)) *
          (((Real.sqrt s)⁻¹ ^ peelingM s (j - 1)) ^ 2 * s ^ peelingM s (j - 1)) * s := by
        dsimp [peelingX]; rw [mul_pow, div_pow, hpow2, pow_succ]; ring
    _ = 9 * s / (2 : ℝ) ^ (4 * j - 2) := by rw [hsq_inv, mul_one]; ring

private lemma peelingM_C3 {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 10) {j : ℕ} (hj : 2 ≤ j) :
    Real.log (peelingM s (j + 1) : ℝ) * s ^ peelingM s j ≤
      (1 / 8 : ℝ) * (Real.log (peelingM s j : ℝ) * s ^ peelingM s (j - 1)) := by
  have hexp_sub : ∀ x : ℝ, 7 / 5 ≤ x → Real.exp (x / Real.sqrt 2) ≤ Real.exp x - 1 := by
    intro x hx
    have hsq : (1 / Real.sqrt 2 : ℝ) ≤ 5 / 7 := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
      have : (7 : ℝ) ^ 2 ≤ (5 * Real.sqrt 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have h57 : x / Real.sqrt 2 ≤ 5 / 7 * x := by
      rw [show x / Real.sqrt 2 = (1 / Real.sqrt 2) * x by ring]
      exact mul_le_mul_of_nonneg_right hsq (by linarith)
    have hdiff : Real.exp x - Real.exp (5 / 7 * x) =
        Real.exp (5 / 7 * x) * (Real.exp (2 / 7 * x) - 1) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    have hge1 : 1 ≤ Real.exp x - Real.exp (5 / 7 * x) := by
      rw [hdiff]
      nlinarith [Real.exp_le_exp.mpr (show (1 : ℝ) ≤ 5 / 7 * x by linarith),
        Real.add_one_le_exp (2 / 7 * x), Real.exp_one_gt_d9]
    linarith [Real.exp_le_exp.mpr h57]
  have hlow : 9 / (2 : ℝ) ^ (4 * j - 1) ≤
      (Real.log (peelingM s j : ℝ)) ^ 2 * s ^ peelingM s (j - 1) := by
    have hfrom_x : 7 / 5 ≤ peelingX s j (peelingM s (j - 1)) →
        9 / (2 : ℝ) ^ (4 * j - 1) ≤ (Real.log (peelingM s j : ℝ)) ^ 2 * s ^ peelingM s (j - 1) := by
      intro hx
      obtain ⟨d, rfl⟩ : ∃ d, j = d + 2 := ⟨j - 2, by omega⟩
      have hm_gt := (hexp_sub _ hx).trans
        (Nat.sub_one_lt_floor (Real.exp (peelingX s (d + 2) (peelingM s (d + 1))))).le
      have hlog_ge : peelingX s (d + 2) (peelingM s (d + 1)) / Real.sqrt 2 ≤
          Real.log (peelingM s (d + 2) : ℝ) :=
        (Real.le_log_iff_exp_le (by exact_mod_cast (by linarith [peelingM_ge_three hs0 hs1 hj] :
          0 < peelingM s (d + 2)))).mpr hm_gt
      have hsq_inv : ((Real.sqrt s)⁻¹ ^ peelingM s (d + 1)) ^ 2 * s ^ peelingM s (d + 1) = 1 := by
        rw [pow_right_comm, ← mul_pow, inv_pow, Real.sq_sqrt hs0.le,
          inv_mul_cancel₀ hs0.ne', one_pow]
      have hpow2 : 2 * ((2 : ℝ) ^ (2 * (d + 2) - 1)) ^ 2 = (2 : ℝ) ^ (4 * (d + 2) - 1) := by
        rw [← pow_mul, ← pow_succ']; congr 1; omega
      have hx_nn : 0 ≤ peelingX s (d + 2) (peelingM s (d + 1)) / Real.sqrt 2 := by
        dsimp [peelingX]; positivity
      calc 9 / (2 : ℝ) ^ (4 * (d + 2) - 1)
          = (peelingX s (d + 2) (peelingM s (d + 1)) / Real.sqrt 2) ^ 2 *
              s ^ peelingM s (d + 1) := by
            dsimp [peelingX]
            rw [div_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
            calc 9 / (2 : ℝ) ^ (4 * (d + 2) - 1)
                = 9 / (2 * ((2 : ℝ) ^ (2 * (d + 2) - 1)) ^ 2) *
                    (((Real.sqrt s)⁻¹ ^ peelingM s (d + 1)) ^ 2 * s ^ peelingM s (d + 1)) := by
                  rw [hpow2, hsq_inv, mul_one]
              _ = 3 ^ 2 / ((2 : ℝ) ^ (2 * (d + 2) - 1)) ^ 2 *
                    ((Real.sqrt s)⁻¹ ^ peelingM s (d + 1)) ^ 2 / 2 * s ^ peelingM s (d + 1) := by
                  ring
        _ ≤ (Real.log (peelingM s (d + 2) : ℝ)) ^ 2 * s ^ peelingM s (d + 1) := by gcongr
    rcases hj.eq_or_lt with rfl | hj3
    · by_cases hx : 7 / 5 ≤ peelingX s 2 1
      · exact hfrom_x hx
      · push Not at hx; dsimp [peelingX] at hx; norm_num at hx
        have hsqrt_gt : (15 / 56 : ℝ) < Real.sqrt s := by
          have := mul_lt_mul_of_pos_right hx (Real.sqrt_pos.mpr hs0)
          rw [mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hs0).ne', mul_one] at this; linarith
        have hs_gt : (225 / 3136 : ℝ) < s := by
          have := pow_lt_pow_left₀ hsqrt_gt (by norm_num) (by norm_num : 2 ≠ 0)
          rw [Real.sq_sqrt hs0.le] at this; norm_num at this; exact this
        have hm2 : (3 : ℝ) ≤ (peelingM s 2 : ℝ) := by exact_mod_cast peelingM_two_ge hs0 hs1
        have hlog1 : 1 ≤ Real.log (peelingM s 2 : ℝ) :=
          (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
        change 9 / (2 : ℝ) ^ 7 ≤ (Real.log (peelingM s 2 : ℝ)) ^ 2 * s ^ 1
        rw [pow_one]; nlinarith
    · refine hfrom_x (Real.exp_le_exp.mp ?_)
      have h3 := peelingM_ge_three hs0 hs1 (j := j - 1) (by omega)
      have hsq := peelingM_sq_le hs0 hs1 hj
      have hm_ge9 : (9 : ℝ) ≤ (peelingM s j : ℝ) := by
        exact_mod_cast (by nlinarith : 9 ≤ peelingM s j)
      exact (exp_seven_fifths_lt.le.trans (by linarith)).trans (peelingM_le_exp_X hj)
  have hup : (Real.log (peelingM s (j + 1) : ℝ)) ^ 2 * s ^ peelingM s j ≤
      9 / (2 : ℝ) ^ (4 * j + 2) := by
    have hup_s := (peelingM_C1 hs0 hs1 (show 2 ≤ j + 1 by omega)).2
    rw [Nat.add_sub_cancel, show 4 * (j + 1) - 2 = 4 * j + 2 by omega] at hup_s
    have hmul_s : (Real.log (peelingM s (j + 1) : ℝ)) ^ 2 * s ^ peelingM s j * s ≤
        (9 / (2 : ℝ) ^ (4 * j + 2)) * s := by
      have hpow : s ^ (peelingM s j + 1) = s ^ peelingM s j * s := pow_succ _ _
      rw [hpow, ← mul_assoc] at hup_s
      have hsr : 9 * s / (2 : ℝ) ^ (4 * j + 2) = 9 / (2 : ℝ) ^ (4 * j + 2) * s := by ring
      linarith
    exact le_of_mul_le_mul_right hmul_s hs0
  have hsq_step : (Real.log (peelingM s (j + 1) : ℝ)) ^ 2 * s ^ peelingM s j ≤
      (1 / 8 : ℝ) * ((Real.log (peelingM s j : ℝ)) ^ 2 * s ^ peelingM s (j - 1)) := by
    have hpow8 : (2 : ℝ) ^ (4 * j + 2) = 8 * (2 : ℝ) ^ (4 * j - 1) := by
      rw [show 4 * j + 2 = (4 * j - 1) + 3 by omega, pow_add]; ring
    calc (Real.log (peelingM s (j + 1) : ℝ)) ^ 2 * s ^ peelingM s j
        ≤ 9 / (2 : ℝ) ^ (4 * j + 2) := hup
      _ = (1 / 8 : ℝ) * (9 / (2 : ℝ) ^ (4 * j - 1)) := by rw [hpow8]; ring
      _ ≤ (1 / 8 : ℝ) * ((Real.log (peelingM s j : ℝ)) ^ 2 * s ^ peelingM s (j - 1)) := by gcongr
  have hm3 : (3 : ℝ) ≤ (peelingM s j : ℝ) := by exact_mod_cast peelingM_ge_three hs0 hs1 hj
  have hlog_pos : 0 < Real.log (peelingM s j : ℝ) := Real.log_pos (by linarith)
  have hlog_mono : Real.log (peelingM s j : ℝ) ≤ Real.log (peelingM s (j + 1) : ℝ) :=
    Real.log_le_log (by linarith) (by exact_mod_cast peelingM_mono hs0 hs1 (Nat.le_succ j))
  refine le_of_mul_le_mul_right ?_ hlog_pos
  calc Real.log (peelingM s (j + 1) : ℝ) * s ^ peelingM s j * Real.log (peelingM s j : ℝ)
      ≤ (Real.log (peelingM s (j + 1) : ℝ)) ^ 2 * s ^ peelingM s j := by
        nlinarith [mul_nonneg (hlog_pos.le.trans hlog_mono) (pow_nonneg hs0.le (peelingM s j))]
    _ ≤ (1 / 8 : ℝ) * ((Real.log (peelingM s j : ℝ)) ^ 2 * s ^ peelingM s (j - 1)) := hsq_step
    _ = (1 / 8 : ℝ) * (Real.log (peelingM s j : ℝ) * s ^ peelingM s (j - 1)) *
          Real.log (peelingM s j : ℝ) := by ring

/-- Existence of the peeling rank `r ≥ 2` satisfying `m_{r-1} < k ≤ m_r` for `k ≥ 2`. -/
theorem exists_peeling_rank {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 10) {k : ℕ} (hk : 2 ≤ k) :
    ∃ r : ℕ, 2 ≤ r ∧ peelingM s (r - 1) < k ∧ k ≤ peelingM s r := by
  classical
  have hge : ∀ n : ℕ, 1 ≤ n → n ≤ peelingM s n := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (peelingM_strictMono_from_one hs0 hs1 hm))
  have hex : ∃ n : ℕ, k ≤ peelingM s n := ⟨k, hge k (by omega)⟩
  let r := Nat.find hex
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have : peelingM s r ≤ 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : r ≤ 1) with h0 | h1
      · rw [h0]; exact Nat.zero_le 1
      · rw [h1]; exact le_rfl
    have hspec : k ≤ peelingM s r := Nat.find_spec hex
    omega
  exact ⟨r, hr2, not_le.mp (Nat.find_min hex (by omega)), Nat.find_spec hex⟩

/-! #### Block rates `λ_ℓ`, backward sequences `α_ℓ, β_ℓ`, and Claims (C4)–(C5) -/

/-- Block rate `λ_ℓ = H_{min (2 m_ℓ) K} - H_{min (2 m_{ℓ-1}) K}` for backward peeling. -/
noncomputable def peelingLamReal (s : ℝ) (K ℓ : ℕ) : ℝ :=
  (harmonic (min (2 * peelingM s ℓ) K) : ℝ) - (harmonic (min (2 * peelingM s (ℓ - 1)) K) : ℝ)

/-- Definitional unfolding of `peelingLamReal`. -/
theorem peelingLamReal_def (s : ℝ) (K ℓ : ℕ) :
    peelingLamReal s K ℓ =
      (harmonic (min (2 * peelingM s ℓ) K) : ℝ) -
        (harmonic (min (2 * peelingM s (ℓ - 1)) K) : ℝ) := by
  unfold peelingLamReal; rfl

/-- Nonnegativity `0 ≤ peelingLamReal s K ℓ` for `0 < s ≤ 1 / 10`. -/
theorem peelingLamReal_nonneg {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 10) (K ℓ : ℕ) :
    0 ≤ peelingLamReal s K ℓ := by
  dsimp [peelingLamReal]
  rw [harmonic_sub_eq_sum_Ico (min_le_min_right K
    (Nat.mul_le_mul_left 2 (peelingM_mono hs0 hs1 (Nat.sub_le ℓ 1))))]
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

private lemma two_mul_peelingM_le_K {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 10)
    {k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) (hr1 : peelingM s (r - 1) < k) :
    2 * peelingM s (r - 1) ≤ min (k ^ 2) (peelingM s r) := by
  refine le_min (by nlinarith) ?_
  rcases hr.eq_or_lt with rfl | hr3
  · have := peelingM_two_ge hs0 hs1; change 2 * 1 ≤ peelingM s 2; omega
  · nlinarith [peelingM_ge_three hs0 hs1 (show 2 ≤ r - 1 by omega), peelingM_sq_le hs0 hs1 hr]

private lemma peelingM_pos_of_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 10) {j : ℕ} (hj : 1 ≤ j) :
    1 ≤ peelingM s j := by
  rcases hj.eq_or_lt with rfl | h2
  · exact le_rfl
  · linarith [peelingM_ge_three hs0 hs1 h2]

/-- Logarithmic upper bound `peelingLamReal s K ℓ ≤ log m_ℓ` for `2 ≤ ℓ ≤ r`. -/
theorem peelingLamReal_le_log {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 10)
    {k r ℓ : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) (hr1 : peelingM s (r - 1) < k)
    (hℓ2 : 2 ≤ ℓ) (hℓr : ℓ ≤ r) :
    peelingLamReal s (min (k ^ 2) (peelingM s r)) ℓ ≤ Real.log (peelingM s ℓ : ℝ) := by
  let K := min (k ^ 2) (peelingM s r)
  have hprev : 2 * peelingM s (ℓ - 1) ≤ K :=
    (Nat.mul_le_mul_left 2 (peelingM_mono hs0 hs1 (by omega))).trans
      (two_mul_peelingM_le_K hs0 hs1 hk hr hr1)
  have hstep : peelingLamReal s K ℓ ≤
      (harmonic (2 * peelingM s ℓ) : ℝ) - (harmonic (2 * peelingM s (ℓ - 1)) : ℝ) := by
    dsimp [peelingLamReal]; rw [min_eq_left hprev]
    have hnn : 0 ≤ (harmonic (2 * peelingM s ℓ) : ℝ) -
        (harmonic (min (2 * peelingM s ℓ) K) : ℝ) := by
      rw [harmonic_sub_eq_sum_Ico (min_le_left _ _)]
      exact Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  have hm1 := peelingM_pos_of_pos hs0 hs1 (show 1 ≤ ℓ - 1 by omega)
  refine (hstep.trans (harmonic_sub_le_log_div (by omega)
    (Nat.mul_le_mul_left 2 (peelingM_mono hs0 hs1 (Nat.sub_le ℓ 1))))).trans ?_
  have hm1_r : (1 : ℝ) ≤ (peelingM s (ℓ - 1) : ℝ) := by exact_mod_cast hm1
  have hmℓ_pos : (0 : ℝ) < (peelingM s ℓ : ℝ) := by
    exact_mod_cast (by linarith [peelingM_ge_three hs0 hs1 hℓ2] : 0 < peelingM s ℓ)
  refine Real.log_le_log (by push_cast; positivity) ?_
  push_cast; rw [div_le_iff₀ (by positivity)]; nlinarith

/-- Claim (C4): `∑_{ℓ=2}^r exp(-λ_ℓ) ≤ 8 / m_2 + 4 / k`. -/
theorem sum_exp_neg_peelingLam_le {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 10)
    {k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) (hr1 : peelingM s (r - 1) < k) :
    ∑ ℓ ∈ Finset.Icc 2 r, Real.exp (-(peelingLamReal s (min (k ^ 2) (peelingM s r)) ℓ)) ≤
      8 / (peelingM s 2 : ℝ) + 4 / (k : ℝ) := by
  let K := min (k ^ 2) (peelingM s r)
  have hK : 2 * peelingM s (r - 1) ≤ K := two_mul_peelingM_le_K hs0 hs1 hk hr hr1
  have hm2 : 3 ≤ peelingM s 2 := peelingM_two_ge hs0 hs1
  have hm2_pos : (0 : ℝ) < (peelingM s 2 : ℝ) := by exact_mod_cast (by omega : 0 < peelingM s 2)
  have hterm : ∀ ℓ ∈ Finset.Icc 2 r, Real.exp (-(peelingLamReal s K ℓ)) ≤
      4 * (peelingM s (ℓ - 1) : ℝ) / (peelingM s ℓ : ℝ) + (if ℓ = r then 4 / (k : ℝ) else 0) := by
    intro ℓ hℓ
    have hℓ' : 2 ≤ ℓ ∧ ℓ ≤ r := Finset.mem_Icc.mp hℓ
    have hprev : 2 * peelingM s (ℓ - 1) ≤ K :=
      (Nat.mul_le_mul_left 2 (peelingM_mono hs0 hs1 (by omega))).trans hK
    have ha1 : 1 ≤ 2 * peelingM s (ℓ - 1) := by
      linarith [peelingM_pos_of_pos hs0 hs1 (show 1 ≤ ℓ - 1 by omega)]
    by_cases hℓr : ℓ = r
    · rw [hℓr]; simp only [↓reduceIte]
      have ha1r : 1 ≤ 2 * peelingM s (r - 1) := by
        linarith [peelingM_pos_of_pos hs0 hs1 (show 1 ≤ r - 1 by omega)]
      have hmin2 : min (2 * peelingM s r) K = K :=
        min_eq_right ((min_le_right _ _).trans (by omega))
      have hbound : Real.exp (-(peelingLamReal s K r)) ≤
          4 * (peelingM s (r - 1) : ℝ) / (K : ℝ) := by
        dsimp [peelingLamReal]; rw [min_eq_left hK, hmin2]
        have h1 := exp_neg_harmonic_sub_le ha1r hK
        push_cast at h1
        exact h1.trans_eq (by ring)
      by_cases hKeq : k ^ 2 ≤ peelingM s r
      · have hK_val : K = k ^ 2 := min_eq_left hKeq
        have h1 : 4 * (peelingM s (r - 1) : ℝ) / (K : ℝ) ≤ 4 / (k : ℝ) := by
          rw [hK_val, Nat.cast_pow,
            div_le_div_iff₀ (by positivity) (by exact_mod_cast (by omega : 0 < k))]
          nlinarith [show (peelingM s (r - 1) : ℝ) ≤ k by exact_mod_cast hr1.le]
        linarith [show 0 ≤ 4 * (peelingM s (r - 1) : ℝ) / (peelingM s r : ℝ) by positivity]
      · have hK_val : K = peelingM s r := min_eq_right (le_of_not_ge hKeq)
        have hbound' : Real.exp (-(peelingLamReal s K r)) ≤
            4 * (peelingM s (r - 1) : ℝ) / (peelingM s r : ℝ) := by
          simpa only [← hK_val] using hbound
        linarith [show 0 ≤ 4 / (k : ℝ) by positivity]
    · simp only [hℓr, ↓reduceIte, add_zero]
      have hmin2 : min (2 * peelingM s ℓ) K = 2 * peelingM s ℓ :=
        min_eq_left ((Nat.mul_le_mul_left 2 (peelingM_mono hs0 hs1 (by omega))).trans hK)
      dsimp [peelingLamReal]; rw [min_eq_left hprev, hmin2]
      have h1 := exp_neg_harmonic_sub_le ha1
        (Nat.mul_le_mul_left 2 (peelingM_mono hs0 hs1 (Nat.sub_le ℓ 1)))
      have hmℓ_pos : (0 : ℝ) < (peelingM s ℓ : ℝ) := by
        exact_mod_cast (by linarith [peelingM_ge_three hs0 hs1 hℓ'.1] : 0 < peelingM s ℓ)
      push_cast at h1
      have hsimp : 2 * (2 * (peelingM s (ℓ - 1) : ℝ)) / (2 * (peelingM s ℓ : ℝ)) =
          2 * (peelingM s (ℓ - 1) : ℝ) / (peelingM s ℓ : ℝ) := by field_simp
      rw [hsimp] at h1
      have hnn : 0 ≤ (peelingM s (ℓ - 1) : ℝ) / (peelingM s ℓ : ℝ) := by positivity
      calc Real.exp (-((harmonic (2 * peelingM s ℓ) : ℝ) - (harmonic (2 * peelingM s (ℓ - 1)) : ℝ)))
          ≤ 2 * (peelingM s (ℓ - 1) : ℝ) / (peelingM s ℓ : ℝ) := h1
        _ ≤ 4 * (peelingM s (ℓ - 1) : ℝ) / (peelingM s ℓ : ℝ) := by
            rw [mul_div_assoc, mul_div_assoc]; linarith
  have hsum1 : ∑ ℓ ∈ Finset.Icc 2 r, Real.exp (-(peelingLamReal s K ℓ)) ≤
      4 * (∑ ℓ ∈ Finset.Icc 2 r, (peelingM s (ℓ - 1) : ℝ) / (peelingM s ℓ : ℝ)) + 4 / (k : ℝ) := by
    calc ∑ ℓ ∈ Finset.Icc 2 r, Real.exp (-(peelingLamReal s K ℓ))
        ≤ ∑ ℓ ∈ Finset.Icc 2 r, (4 * (peelingM s (ℓ - 1) : ℝ) / (peelingM s ℓ : ℝ) +
            (if ℓ = r then 4 / (k : ℝ) else 0)) := Finset.sum_le_sum hterm
      _ = (∑ ℓ ∈ Finset.Icc 2 r, 4 * ((peelingM s (ℓ - 1) : ℝ) / (peelingM s ℓ : ℝ))) +
            ∑ ℓ ∈ Finset.Icc 2 r, (if ℓ = r then 4 / (k : ℝ) else 0) := by
          rw [Finset.sum_add_distrib]; congr 1
          exact Finset.sum_congr rfl fun _ _ ↦ mul_div_assoc _ _ _
      _ = 4 * (∑ ℓ ∈ Finset.Icc 2 r,
            (peelingM s (ℓ - 1) : ℝ) / (peelingM s ℓ : ℝ)) + 4 / (k : ℝ) := by
          rw [← Finset.mul_sum, Finset.sum_ite_eq' (Finset.Icc 2 r) r]
          simp [Finset.mem_Icc, hr]
  suffices hratios : ∑ ℓ ∈ Finset.Icc 2 r, (peelingM s (ℓ - 1) : ℝ) / (peelingM s ℓ : ℝ) ≤
      2 / (peelingM s 2 : ℝ) by
    have : 4 * (2 / (peelingM s 2 : ℝ)) = 8 / (peelingM s 2 : ℝ) := by ring
    linarith
  rw [show Finset.Icc 2 r = insert 2 (Finset.Icc 3 r) by ext x; simp; omega,
    Finset.sum_insert (by simp)]
  have h2_term : (peelingM s (2 - 1) : ℝ) / (peelingM s 2 : ℝ) = 1 / (peelingM s 2 : ℝ) := by
    simp [peelingM]
  rw [h2_term]
  suffices htail : ∑ ℓ ∈ Finset.Icc 3 r, (peelingM s (ℓ - 1) : ℝ) / (peelingM s ℓ : ℝ) ≤
      1 / (peelingM s 2 : ℝ) by
    have : 1 / (peelingM s 2 : ℝ) + 1 / (peelingM s 2 : ℝ) = 2 / (peelingM s 2 : ℝ) := by ring
    linarith
  by_cases hr3 : r < 3
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  push Not at hr3
  rw [show Finset.Icc 3 r = insert 3 (Finset.Icc 4 r) by ext x; simp; omega,
    Finset.sum_insert (by simp)]
  have h3_term : (peelingM s (3 - 1) : ℝ) / (peelingM s 3 : ℝ) ≤ 1 / (2 * (peelingM s 2 : ℝ)) := by
    have hm3 : 2 * (peelingM s 2 : ℝ) ^ 2 ≤ (peelingM s 3 : ℝ) := by
      exact_mod_cast peelingM_three_ge hs0 hs1
    have hm3_pos : (0 : ℝ) < (peelingM s 3 : ℝ) := by nlinarith
    rw [show 3 - 1 = 2 by rfl, div_le_div_iff₀ hm3_pos (by positivity)]; nlinarith
  have h4_sum : ∑ ℓ ∈ Finset.Icc 4 r, (peelingM s (ℓ - 1) : ℝ) / (peelingM s ℓ : ℝ) ≤
      1 / (2 * (peelingM s 2 : ℝ)) := by
    have hle_pow : ∀ ℓ ∈ Finset.Icc 4 r,
        (peelingM s (ℓ - 1) : ℝ) / (peelingM s ℓ : ℝ) ≤ ((peelingM s 2 : ℝ)⁻¹) ^ (ℓ - 2) := by
      intro ℓ hℓ
      have hℓ4 : 4 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
      have hsq : (peelingM s (ℓ - 1) : ℝ) ^ 2 ≤ (peelingM s ℓ : ℝ) := by
        exact_mod_cast peelingM_sq_le hs0 hs1 (by omega)
      have hprev_pos : (0 : ℝ) < (peelingM s (ℓ - 1) : ℝ) := by
        exact_mod_cast (by linarith [peelingM_ge_three hs0 hs1 (show 2 ≤ ℓ - 1 by omega)] :
          0 < peelingM s (ℓ - 1))
      have hmℓ_pos : (0 : ℝ) < (peelingM s ℓ : ℝ) := by nlinarith
      have h1 : (peelingM s (ℓ - 1) : ℝ) / (peelingM s ℓ : ℝ) ≤ (peelingM s (ℓ - 1) : ℝ)⁻¹ := by
        rw [div_le_iff₀ hmℓ_pos, inv_mul_eq_div, le_div_iff₀ hprev_pos]; nlinarith
      have hge_pow : (peelingM s 2 : ℝ) ^ (ℓ - 2) ≤ (peelingM s (ℓ - 1) : ℝ) := by
        have h2exp : ℓ - 2 ≤ 2 ^ (ℓ - 3) := by have := Nat.lt_two_pow_self (n := ℓ - 3); omega
        have h1' := Nat.pow_le_pow_right (n := peelingM s 2) (by omega) h2exp
        have h2' := peelingM_ge_pow_two hs0 hs1 (show 2 ≤ ℓ - 1 by omega)
        rw [show ℓ - 1 - 2 = ℓ - 3 by omega] at h2'
        exact_mod_cast h1'.trans h2'
      exact h1.trans (by rw [inv_pow]; exact inv_anti₀ (by positivity) hge_pow)
    have hgeom : HasSum (fun n : ℕ ↦ ((peelingM s 2 : ℝ)⁻¹) ^ (n + 2))
        (((peelingM s 2 : ℝ)⁻¹) ^ 2 / (1 - (peelingM s 2 : ℝ)⁻¹)) := by
      have hlt1 : (peelingM s 2 : ℝ)⁻¹ < 1 :=
        inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < peelingM s 2))
      convert (hasSum_geometric_of_lt_one (by positivity) hlt1).mul_left
        (((peelingM s 2 : ℝ)⁻¹) ^ 2) using 1
      · ext n; rw [pow_add]; ring
      · ring
    calc ∑ ℓ ∈ Finset.Icc 4 r, (peelingM s (ℓ - 1) : ℝ) / (peelingM s ℓ : ℝ)
        ≤ ∑ ℓ ∈ Finset.Icc 4 r, ((peelingM s 2 : ℝ)⁻¹) ^ (ℓ - 2) := Finset.sum_le_sum hle_pow
      _ = ∑ n ∈ Finset.range (r + 1 - 4), ((peelingM s 2 : ℝ)⁻¹) ^ (n + 2) := by
          rw [show Finset.Icc 4 r = Finset.Ico 4 (r + 1) by ext x; simp,
            Finset.sum_Ico_eq_sum_range]
          exact Finset.sum_congr rfl fun n _ ↦ by congr 1; omega
      _ ≤ ((peelingM s 2 : ℝ)⁻¹) ^ 2 / (1 - (peelingM s 2 : ℝ)⁻¹) :=
          sum_le_hasSum _ (fun _ _ ↦ by positivity) hgeom
      _ ≤ 1 / (2 * (peelingM s 2 : ℝ)) := by
          have hm2' : (3 : ℝ) ≤ (peelingM s 2 : ℝ) := by exact_mod_cast hm2
          have hden : 0 < 1 - (peelingM s 2 : ℝ)⁻¹ :=
            sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
          rw [div_le_div_iff₀ hden (by positivity)]; field_simp; nlinarith
  have : 1 / (2 * (peelingM s 2 : ℝ)) + 1 / (2 * (peelingM s 2 : ℝ)) = 1 / (peelingM s 2 : ℝ) := by
    field_simp; ring
  linarith

private noncomputable def peelingAlphaStep (s : ℝ) (K ℓ : ℕ) (a : ℝ) : ℝ :=
  let lam := peelingLamReal s K ℓ
  let b := (1.04 : ℝ) * s ^ (peelingM s (ℓ - 1) + 1)
  let ξ := 1 + 2 * b * Real.exp (a + 1) * lam
  a + b * lam * Real.exp a * ξ + Real.log ξ

private noncomputable def peelingBetaStep (s : ℝ) (K ℓ : ℕ) (a b0 : ℝ) : ℝ :=
  let lam := peelingLamReal s K ℓ
  let b := (1.04 : ℝ) * s ^ (peelingM s (ℓ - 1) + 1)
  let ξ := 1 + 2 * b * Real.exp (a + 1) * lam
  b0 + lam * (Real.exp a * ξ - 1)

private noncomputable def peelingAlphaDown (s η : ℝ) (K r : ℕ) : ℕ → ℝ
  | 0 => 1 / η
  | j + 1 => peelingAlphaStep s K (r - j) (peelingAlphaDown s η K r j)

private noncomputable def peelingBetaDown (s η : ℝ) (K r : ℕ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => peelingBetaStep s K (r - j) (peelingAlphaDown s η K r j) (peelingBetaDown s η K r j)

/-- Backward linear exponential coefficient `α_ℓ` defined by downward recursion from
`α_r = 1 / η`. -/
noncomputable def peelingAlpha (s η : ℝ) (K r ℓ : ℕ) : ℝ :=
  peelingAlphaDown s η K r (r - ℓ)

/-- Backward scalar shift `β_ℓ` defined by downward recursion from `β_r = 0`. -/
noncomputable def peelingBeta (s η : ℝ) (K r ℓ : ℕ) : ℝ :=
  peelingBetaDown s η K r (r - ℓ)

/-- Per-stage contraction envelope `ψ_ℓ` for the backward recursion on `α_ℓ`. -/
noncomputable def peelingPsi (s : ℝ) (ℓ : ℕ) : ℝ :=
  let u := Real.log (peelingM s ℓ : ℝ) * s ^ (peelingM s (ℓ - 1) + 1)
  (2 + 4 * Real.exp 1) * (1.04 : ℝ) * u + 8 * Real.exp 1 * (1.04 : ℝ) ^ 2 * u ^ 2

/-- Bounds and geometric decay `ψ_{ℓ+1} ≤ ψ_ℓ / 8` for `peelingPsi`. -/
theorem peelingPsi_bounds {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 10) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    0 ≤ peelingPsi s ℓ ∧
    peelingPsi s ℓ ≤ 14 * (Real.log (peelingM s ℓ : ℝ) * s ^ (peelingM s (ℓ - 1) + 1)) ∧
    peelingPsi s ℓ ≤ (63 / 32 : ℝ) * s ∧
    peelingPsi s (ℓ + 1) ≤ (1 / 8 : ℝ) * peelingPsi s ℓ := by
  let u := Real.log (peelingM s ℓ : ℝ) * s ^ (peelingM s (ℓ - 1) + 1)
  have hm3 : (3 : ℝ) ≤ (peelingM s ℓ : ℝ) := by exact_mod_cast peelingM_ge_three hs0 hs1 hℓ
  have hu_nn : 0 ≤ u := mul_nonneg (Real.log_nonneg (by linarith)) (by positivity)
  have hC1 := peelingM_C1 hs0 hs1 hℓ
  have h4ℓ : (64 : ℝ) ≤ (2 : ℝ) ^ (4 * ℓ - 2) := by
    calc (64 : ℝ) = 2 ^ 6 := by norm_num
      _ ≤ (2 : ℝ) ^ (4 * ℓ - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hu_le_s : u ≤ 9 * s / 64 :=
    (hC1.1.trans hC1.2).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) h4ℓ)
  have he : Real.exp 1 < 2.7183 := Real.exp_one_lt_d9.trans (by norm_num)
  have h14 : peelingPsi s ℓ ≤ 14 * u := by
    dsimp [peelingPsi]
    have hsq : u ^ 2 ≤ (1 / 64 : ℝ) * u := by nlinarith
    have hcoeff : (2 + 4 * Real.exp 1) * (1.04 : ℝ) +
        8 * Real.exp 1 * (1.04 : ℝ) ^ 2 * (1 / 64 : ℝ) ≤ 14 := by linarith
    nlinarith [Real.exp_pos 1]
  have hstep : peelingPsi s (ℓ + 1) ≤ (1 / 8 : ℝ) * peelingPsi s ℓ := by
    let u1 := Real.log (peelingM s (ℓ + 1) : ℝ) * s ^ (peelingM s ℓ + 1)
    have hu1_nn : 0 ≤ u1 := mul_nonneg (Real.log_nonneg (by
      exact_mod_cast (by linarith [peelingM_ge_three hs0 hs1 (show 2 ≤ ℓ + 1 by omega)] :
        1 ≤ peelingM s (ℓ + 1)))) (by positivity)
    have hu1_le : u1 ≤ (1 / 8 : ℝ) * u := by
      dsimp [u1, u]; rw [pow_succ, pow_succ]; nlinarith [peelingM_C3 hs0 hs1 hℓ]
    dsimp [peelingPsi]
    have h1 := mul_le_mul_of_nonneg_left hu1_le
      (show 0 ≤ (2 + 4 * Real.exp 1) * (1.04 : ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_left (show u1 ^ 2 ≤ (1 / 8 : ℝ) * u ^ 2 by nlinarith)
      (show 0 ≤ 8 * Real.exp 1 * (1.04 : ℝ) ^ 2 by positivity)
    linarith
  exact ⟨by dsimp [peelingPsi]; positivity, h14, by linarith, hstep⟩

private lemma sum_peelingPsi_le {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 10) {a b : ℕ} (ha : 2 ≤ a) :
    ∑ t ∈ Finset.Icc a b, peelingPsi s t ≤ (8 / 7 : ℝ) * peelingPsi s a := by
  by_cases hab : b < a
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    linarith [(peelingPsi_bounds hs0 hs1 ha).1]
  have haux : ∀ d a, 2 ≤ a →
      ∑ t ∈ Finset.Icc a (a + d), peelingPsi s t ≤ (8 / 7 : ℝ) * peelingPsi s a := by
    intro d; induction d with
    | zero => intro a ha; simp; linarith [(peelingPsi_bounds hs0 hs1 ha).1]
    | succ d ih =>
      intro a ha
      rw [show Finset.Icc a (a + (d + 1)) = insert a (Finset.Icc (a + 1) ((a + 1) + d)) by
        ext x; simp; omega, Finset.sum_insert (by simp)]
      linarith [ih (a + 1) (by omega), (peelingPsi_bounds hs0 hs1 ha).2.2.2]
  rw [← show a + (b - a) = b by omega]; exact haux (b - a) a ha

/-- Claim (C5) for `α_ℓ`: backward induction gives `0 ≤ α_ℓ ≤ (9/7)/η + (36/49) ψ_{ℓ+1} ≤ 2/5`. -/
private lemma peelingAlphaDown_bounds {s η : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 10) (hη : 6 ≤ η)
    {k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) (hr1 : peelingM s (r - 1) < k) :
    ∀ j : ℕ, j ≤ r - 1 →
      0 ≤ peelingAlphaDown s η (min (k ^ 2) (peelingM s r)) r j ∧
      peelingAlphaDown s η (min (k ^ 2) (peelingM s r)) r j ≤
        (1 / η + (1 / 2 : ℝ) * ∑ t ∈ Finset.Icc (r - j + 1) r, peelingPsi s t) *
          Real.exp (∑ t ∈ Finset.Icc (r - j + 1) r, peelingPsi s t) ∧
      peelingAlphaDown s η (min (k ^ 2) (peelingM s r)) r j ≤
        (9 / 7 : ℝ) * (1 / η) + (36 / 49 : ℝ) * peelingPsi s (r - j + 1) ∧
      peelingAlphaDown s η (min (k ^ 2) (peelingM s r)) r j ≤ 2 / 5 := by
  let K := min (k ^ 2) (peelingM s r)
  have hαr : 1 / η ≤ 1 / 6 := (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
  have hexp835 : Real.exp (8 / 35 : ℝ) ≤ 9 / 7 := by
    have h := Real.exp_bound' (x := 8 / 35) (by norm_num) (by norm_num) (n := 2) (by decide)
    simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
  intro j hj
  induction j with
  | zero =>
    have hψ_nn := (peelingPsi_bounds hs0 hs1 (show 2 ≤ r - 0 + 1 by omega)).1
    have hemp : Finset.Icc (r - 0 + 1) r = ∅ := Finset.Icc_eq_empty (by omega)
    simp only [peelingAlphaDown, hemp, Finset.sum_empty, mul_zero, add_zero, Real.exp_zero, mul_one]
    exact ⟨by positivity, le_rfl, by linarith [show (0 : ℝ) ≤ 1 / η by positivity], by linarith⟩
  | succ j ih =>
    obtain ⟨ha_nn, ha_exp, _, ha_25⟩ := ih (by omega)
    let t : ℕ := r - j
    have ht2 : 2 ≤ t := by dsimp [t]; omega
    have hsub_eq : r - (j + 1) + 1 = t := by dsimp [t]; omega
    let a := peelingAlphaDown s η K r j
    let lam := peelingLamReal s K t
    let b := (1.04 : ℝ) * s ^ (peelingM s (t - 1) + 1)
    let u := Real.log (peelingM s t : ℝ) * s ^ (peelingM s (t - 1) + 1)
    have hlam_nn : 0 ≤ lam := peelingLamReal_nonneg hs0 hs1 K t
    have hlam_log : lam ≤ Real.log (peelingM s t : ℝ) :=
      peelingLamReal_le_log hs0 hs1 hk hr hr1 ht2 (by dsimp [t]; omega)
    have hnext_nn : 0 ≤ peelingAlphaStep s K t a := by
      have hterm_nn : 0 ≤ 2 * b * Real.exp (a + 1) * lam := by positivity
      have hlog_nn : 0 ≤ Real.log (1 + 2 * b * Real.exp (a + 1) * lam) :=
        Real.log_nonneg (by linarith)
      have hmid_nn : 0 ≤ b * lam * Real.exp a * (1 + 2 * b * Real.exp (a + 1) * lam) := by
        positivity
      exact add_nonneg (add_nonneg ha_nn hmid_nn) hlog_nn
    have hstep_lin : peelingAlphaStep s K t a ≤
        a * (1 + peelingPsi s t) + (1 / 2 : ℝ) * peelingPsi s t := by
      have he1 : Real.exp a ≤ 1 + 2 * a := exp_le_one_add_two_mul ha_nn (by linarith)
      have he2 : Real.exp (2 * a) ≤ 1 + 4 * a := by
        linarith [exp_le_one_add_two_mul (show 0 ≤ 2 * a by linarith) (by linarith)]
      have hlogξ : Real.log (1 + 2 * b * Real.exp (a + 1) * lam) ≤
          2 * b * Real.exp (a + 1) * lam := by
        have hpos : 0 < 1 + 2 * b * Real.exp (a + 1) * lam := by positivity
        linarith [Real.log_le_sub_one_of_pos hpos]
      have hbl : b * lam ≤ (1.04 : ℝ) * u := by
        dsimp [b, u]; nlinarith [show 0 ≤ (1.04 : ℝ) * s ^ (peelingM s (t - 1) + 1) by positivity]
      have hbl_nn : 0 ≤ b * lam := by positivity
      have hbl2 : (b * lam) ^ 2 ≤ ((1.04 : ℝ) * u) ^ 2 := by gcongr
      have hraw : peelingAlphaStep s K t a ≤
          a + (1 + 2 * Real.exp 1) * (b * lam) * Real.exp a +
            2 * Real.exp 1 * (b * lam) ^ 2 * Real.exp (2 * a) := by
        have h1 : b * lam * Real.exp a * (1 + 2 * b * Real.exp (a + 1) * lam) =
            b * lam * Real.exp a + 2 * Real.exp 1 * (b * lam) ^ 2 * Real.exp (2 * a) := by
          rw [Real.exp_add, show Real.exp (2 * a) = Real.exp a * Real.exp a by
            rw [← Real.exp_add]; congr 1; ring]; ring
        have h2 : Real.log (1 + 2 * b * Real.exp (a + 1) * lam) ≤
            2 * Real.exp 1 * (b * lam) * Real.exp a :=
          hlogξ.trans_eq (by rw [Real.exp_add]; ring)
        change a + b * lam * Real.exp a * (1 + 2 * b * Real.exp (a + 1) * lam) +
            Real.log (1 + 2 * b * Real.exp (a + 1) * lam) ≤ _
        linarith only [h1, h2]
      have hlin : a + (1 + 2 * Real.exp 1) * (b * lam) * Real.exp a +
            2 * Real.exp 1 * (b * lam) ^ 2 * Real.exp (2 * a) ≤
          a + (1 + 2 * Real.exp 1) * ((1.04 : ℝ) * u) * (1 + 2 * a) +
            2 * Real.exp 1 * ((1.04 : ℝ) * u) ^ 2 * (1 + 4 * a) := by gcongr
      refine (hraw.trans hlin).trans ?_
      dsimp [peelingPsi]
      have hu2_nn : 0 ≤ Real.exp 1 * ((1.04 : ℝ) * u) ^ 2 := by positivity
      nlinarith only [hu2_nn]
    let S := ∑ v ∈ Finset.Icc (r - j + 1) r, peelingPsi s v
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun v hv ↦
      (peelingPsi_bounds hs0 hs1 (show 2 ≤ v by have := (Finset.mem_Icc.mp hv).1; omega)).1
    have hsum_eq : ∑ v ∈ Finset.Icc (r - (j + 1) + 1) r, peelingPsi s v = peelingPsi s t + S := by
      rw [hsub_eq, show Finset.Icc t r = insert t (Finset.Icc (t + 1) r) by ext x; simp; omega,
        Finset.sum_insert (by simp)]
    have hψt := peelingPsi_bounds hs0 hs1 ht2
    have hnew_exp : peelingAlphaDown s η K r (j + 1) ≤
        (1 / η + (1 / 2 : ℝ) * (peelingPsi s t + S)) * Real.exp (peelingPsi s t + S) := by
      change peelingAlphaStep s K t a ≤ _
      have h1ψ : 1 + peelingPsi s t ≤ Real.exp (peelingPsi s t) := by
        linarith [Real.add_one_le_exp (peelingPsi s t)]
      have ha_prod : a * (1 + peelingPsi s t) ≤
          (1 / η + (1 / 2 : ℝ) * S) * Real.exp (peelingPsi s t + S) :=
        (mul_le_mul ha_exp h1ψ (by linarith [hψt.1]) (by positivity)).trans_eq
          (by rw [mul_assoc, ← Real.exp_add, add_comm S])
      have hhalf : (1 / 2 : ℝ) * peelingPsi s t ≤
          (1 / 2 : ℝ) * peelingPsi s t * Real.exp (peelingPsi s t + S) :=
        le_mul_of_one_le_right (by linarith [hψt.1]) (Real.one_le_exp (by linarith [hψt.1, hS_nn]))
      linarith only [hstep_lin, ha_prod, hhalf]
    have hsum_le : peelingPsi s t + S ≤ (8 / 7 : ℝ) * peelingPsi s t := by
      rw [← hsum_eq, hsub_eq]; exact sum_peelingPsi_le hs0 hs1 ht2
    have hψt_le : peelingPsi s t ≤ 1 / 5 := by linarith only [hψt.2.2.1, hs1]
    have hexp_le97 : Real.exp (peelingPsi s t + S) ≤ 9 / 7 :=
      (Real.exp_le_exp.mpr (by linarith only [hsum_le, hψt_le])).trans hexp835
    have hnew_lin : peelingAlphaDown s η K r (j + 1) ≤
        (9 / 7 : ℝ) * (1 / η) + (36 / 49 : ℝ) * peelingPsi s t := by
      have hfac : 1 / η + (1 / 2 : ℝ) * (peelingPsi s t + S) ≤
          1 / η + (1 / 2 : ℝ) * ((8 / 7 : ℝ) * peelingPsi s t) := by linarith only [hsum_le]
      have hpos_rhs : 0 ≤ 1 / η + (1 / 2 : ℝ) * ((8 / 7 : ℝ) * peelingPsi s t) :=
        add_nonneg (by positivity) (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) hψt.1))
      exact (hnew_exp.trans (mul_le_mul hfac hexp_le97 (Real.exp_pos _).le hpos_rhs)).trans_eq
        (by ring)
    rw [hsum_eq, hsub_eq]
    exact ⟨hnext_nn, hnew_exp, hnew_lin, by linarith only [hnew_lin, hαr, hψt_le]⟩

/-- Boundary value `α_r = 1 / η`. -/
@[simp, grind =]
theorem peelingAlpha_self (s η : ℝ) (K r : ℕ) : peelingAlpha s η K r r = 1 / η := by
  simp [peelingAlpha, peelingAlphaDown]

/-- Boundary value `β_r = 0`. -/
@[simp, grind =]
theorem peelingBeta_self (s η : ℝ) (K r : ℕ) : peelingBeta s η K r r = 0 := by
  simp [peelingBeta, peelingBetaDown]

/-- One-step backward recurrence relating `α_{ℓ - 1}` and `α_ℓ` for `1 ≤ ℓ ≤ r`. -/
theorem peelingAlpha_sub_one (s η : ℝ) {K r ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓr : ℓ ≤ r) :
    peelingAlpha s η K r (ℓ - 1) =
      peelingAlpha s η K r ℓ +
        (1.04 : ℝ) * s ^ (peelingM s (ℓ - 1) + 1) * peelingLamReal s K ℓ *
          Real.exp (peelingAlpha s η K r ℓ) *
          (1 + 2 * ((1.04 : ℝ) * s ^ (peelingM s (ℓ - 1) + 1)) *
            Real.exp (peelingAlpha s η K r ℓ + 1) * peelingLamReal s K ℓ) +
        Real.log (1 + 2 * ((1.04 : ℝ) * s ^ (peelingM s (ℓ - 1) + 1)) *
          Real.exp (peelingAlpha s η K r ℓ + 1) * peelingLamReal s K ℓ) := by
  dsimp [peelingAlpha]
  rw [show r - (ℓ - 1) = (r - ℓ) + 1 by omega, peelingAlphaDown, show r - (r - ℓ) = ℓ by omega]
  rfl

/-- One-step backward recurrence relating `β_{ℓ - 1}` and `β_ℓ` for `1 ≤ ℓ ≤ r`. -/
theorem peelingBeta_sub_one (s η : ℝ) {K r ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓr : ℓ ≤ r) :
    peelingBeta s η K r (ℓ - 1) =
      peelingBeta s η K r ℓ +
        peelingLamReal s K ℓ *
          (Real.exp (peelingAlpha s η K r ℓ) *
            (1 + 2 * ((1.04 : ℝ) * s ^ (peelingM s (ℓ - 1) + 1)) *
              Real.exp (peelingAlpha s η K r ℓ + 1) * peelingLamReal s K ℓ) - 1) := by
  dsimp [peelingBeta]
  rw [show r - (ℓ - 1) = (r - ℓ) + 1 by omega, peelingBetaDown, show r - (r - ℓ) = ℓ by omega]
  rfl

/-- Claim (C5) for `α_ℓ`: `0 ≤ α_ℓ ≤ (9/7)/η + (36/49) ψ_{ℓ+1} ≤ 2/5` for `1 ≤ ℓ ≤ r`. -/
theorem peelingAlpha_bounds {s η : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 10) (hη : 6 ≤ η)
    {k r ℓ : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) (hr1 : peelingM s (r - 1) < k)
    (hℓ1 : 1 ≤ ℓ) (hℓr : ℓ ≤ r) :
    0 ≤ peelingAlpha s η (min (k ^ 2) (peelingM s r)) r ℓ ∧
    peelingAlpha s η (min (k ^ 2) (peelingM s r)) r ℓ ≤
      (9 / 7 : ℝ) * (1 / η) + (36 / 49 : ℝ) * peelingPsi s (ℓ + 1) ∧
    peelingAlpha s η (min (k ^ 2) (peelingM s r)) r ℓ ≤ 2 / 5 := by
  have h := peelingAlphaDown_bounds hs0 hs1 hη hk hr hr1 (r - ℓ) (by omega)
  rw [show r - (r - ℓ) + 1 = ℓ + 1 by omega] at h
  exact ⟨h.1, h.2.2.1, h.2.2.2⟩

/-- Claim (C5) for `β₁`: `β₁ ≤ (36 / 7) * (log k / η) + (27 / 10) * s`. -/
theorem peelingBeta_one_le {s η : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 10) (hη : 6 ≤ η)
    {k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) (hr1 : peelingM s (r - 1) < k) :
    peelingBeta s η (min (k ^ 2) (peelingM s r)) r 1 ≤
      (36 / 7 : ℝ) * (Real.log (k : ℝ) / η) + (27 / 10 : ℝ) * s := by
  let K := min (k ^ 2) (peelingM s r)
  have hstep : ∀ j : ℕ, j ≤ r - 1 →
      peelingBetaDown s η K r j ≤
        (18 / 7 : ℝ) * (1 / η) * ∑ t ∈ Finset.Icc (r - j + 1) r, peelingLamReal s K t +
          162 * s * ∑ t ∈ Finset.Icc (r - j + 1) r, ((2 : ℝ) ^ (4 * t - 2))⁻¹ := by
    intro j hj
    induction j with
    | zero => simp [peelingBetaDown]
    | succ j ih =>
      have hih := ih (by omega)
      let t : ℕ := r - j
      have ht2 : 2 ≤ t := by dsimp [t]; omega
      have hαb := peelingAlphaDown_bounds hs0 hs1 hη hk hr hr1 j (by omega)
      let a := peelingAlphaDown s η K r j
      let lam := peelingLamReal s K t
      let b := (1.04 : ℝ) * s ^ (peelingM s (t - 1) + 1)
      let u2 := (Real.log (peelingM s t : ℝ)) ^ 2 * s ^ (peelingM s (t - 1) + 1)
      have hlam_nn : 0 ≤ lam := peelingLamReal_nonneg hs0 hs1 K t
      have hlam_log : lam ≤ Real.log (peelingM s t : ℝ) :=
        peelingLamReal_le_log hs0 hs1 hk hr hr1 ht2 (by dsimp [t]; omega)
      have hψt := peelingPsi_bounds hs0 hs1 ht2
      have hdiff : lam * (Real.exp a * (1 + 2 * b * Real.exp (a + 1) * lam) - 1) ≤
          (18 / 7 : ℝ) * (1 / η) * lam + 162 * s * ((2 : ℝ) ^ (4 * t - 2))⁻¹ := by
        have he1 : Real.exp a ≤ 1 + 2 * a := exp_le_one_add_two_mul hαb.1 (by linarith [hαb.2.2.2])
        have he2 : Real.exp (2 * a) ≤ 13 / 5 := by
          have h2a_le : 2 * a ≤ 1 := by linarith [hαb.2.2.2]
          linarith [exp_le_one_add_two_mul (show 0 ≤ 2 * a by linarith [hαb.1]) h2a_le]
        have hrew : Real.exp a * (1 + 2 * b * Real.exp (a + 1) * lam) - 1 =
            (Real.exp a - 1) + 2 * Real.exp 1 * b * lam * Real.exp (2 * a) := by
          rw [Real.exp_add, show Real.exp (2 * a) = Real.exp a * Real.exp a by
            rw [← Real.exp_add]; congr 1; ring]; ring
        have h1 : lam * (Real.exp a * (1 + 2 * b * Real.exp (a + 1) * lam) - 1) ≤
            2 * a * lam + (26 / 5 : ℝ) * Real.exp 1 * b * lam ^ 2 := by
          rw [hrew]
          have hpos2 : 0 ≤ 2 * Real.exp 1 * b * lam := by positivity
          have h2a := mul_le_mul_of_nonneg_left he2 hpos2
          nlinarith only [he1, h2a, hlam_nn]
        have hψ_next : (72 / 49 : ℝ) * peelingPsi s (t + 1) * lam ≤ (18 / 7 : ℝ) * u2 := by
          have hp1 : (72 / 49 : ℝ) * peelingPsi s (t + 1) ≤ (9 / 49 : ℝ) * peelingPsi s t := by
            linarith only [hψt.2.2.2]
          have hp2 : (9 / 49 : ℝ) * peelingPsi s t ≤
              (18 / 7 : ℝ) * (Real.log (peelingM s t : ℝ) * s ^ (peelingM s (t - 1) + 1)) := by
            linarith only [hψt.2.1]
          have hlog_nn : 0 ≤ Real.log (peelingM s t : ℝ) := Real.log_nonneg (by
            exact_mod_cast (by linarith [peelingM_ge_three hs0 hs1 ht2] : 1 ≤ peelingM s t))
          calc (72 / 49 : ℝ) * peelingPsi s (t + 1) * lam
              ≤ ((18 / 7 : ℝ) * (Real.log (peelingM s t : ℝ) * s ^ (peelingM s (t - 1) + 1))) *
                  Real.log (peelingM s t : ℝ) :=
                mul_le_mul (hp1.trans hp2) hlam_log hlam_nn (by positivity)
            _ = (18 / 7 : ℝ) * u2 := by dsimp [u2]; ring
        have h2 : 2 * a * lam ≤ (18 / 7 : ℝ) * (1 / η) * lam + (18 / 7 : ℝ) * u2 := by
          have ha_mul := mul_le_mul_of_nonneg_right hαb.2.2.1 (show 0 ≤ 2 * lam by linarith)
          linarith only [ha_mul, hψ_next]
        have h3 : (26 / 5 : ℝ) * Real.exp 1 * b * lam ^ 2 ≤
            (26 / 5 : ℝ) * Real.exp 1 * (1.04 : ℝ) * u2 := by
          have hsq : lam ^ 2 ≤ (Real.log (peelingM s t : ℝ)) ^ 2 := by gcongr
          have hc : 0 ≤ (26 / 5 : ℝ) * Real.exp 1 * (1.04 : ℝ) * s ^ (peelingM s (t - 1) + 1) := by
            positivity
          have hmul := mul_le_mul_of_nonneg_left hsq hc
          dsimp [b, u2] at hmul ⊢; linarith only [hmul]
        have hcoeff : (18 / 7 : ℝ) + (26 / 5 : ℝ) * Real.exp 1 * (1.04 : ℝ) ≤ 18 := by
          linarith [Real.exp_one_lt_d9]
        have h18 : ((18 / 7 : ℝ) + (26 / 5 : ℝ) * Real.exp 1 * (1.04 : ℝ)) * u2 ≤
            162 * s * ((2 : ℝ) ^ (4 * t - 2))⁻¹ := by
          have hu2_nn : 0 ≤ u2 := by positivity
          have hC1 := (peelingM_C1 hs0 hs1 ht2).2
          rw [div_eq_mul_inv] at hC1
          nlinarith only [hcoeff, hu2_nn, hC1]
        linarith only [h1, h2, h3, h18]
      rw [show Finset.Icc (r - (j + 1) + 1) r = insert t (Finset.Icc (r - j + 1) r) by
        ext x; simp; dsimp [t]; omega,
        Finset.sum_insert (by simp; dsimp [t]; omega),
        Finset.sum_insert (by simp; dsimp [t]; omega)]
      change peelingBetaDown s η K r j +
          lam * (Real.exp a * (1 + 2 * b * Real.exp (a + 1) * lam) - 1) ≤ _
      linarith only [hih, hdiff]
  have h1 := hstep (r - 1) le_rfl
  rw [show r - (r - 1) + 1 = 2 by omega] at h1
  have hsum_lam : ∑ t ∈ Finset.Icc 2 r, peelingLamReal s K t ≤ 2 * Real.log (k : ℝ) := by
    have hK2 : 2 ≤ K := by
      have h1' := two_mul_peelingM_le_K hs0 hs1 hk hr hr1
      have h2' := peelingM_pos_of_pos hs0 hs1 (show 1 ≤ r - 1 by omega)
      omega
    have htel : ∑ t ∈ Finset.Icc 2 r, peelingLamReal s K t =
        (harmonic K : ℝ) - (harmonic 2 : ℝ) := by
      rw [show Finset.Icc 2 r = Finset.Ico 2 (r + 1) by ext x; simp, Finset.sum_Ico_eq_sum_range]
      have hsub_t := Finset.sum_range_sub
        (fun i ↦ (harmonic (min (2 * peelingM s (i + 1)) K) : ℝ)) (r + 1 - 2)
      rw [zero_add, show min (2 * peelingM s 1) K = 2 from min_eq_left hK2,
        show r + 1 - 2 + 1 = r by omega,
        show min (2 * peelingM s r) K = K from min_eq_right ((min_le_right _ _).trans (by omega))]
        at hsub_t
      rw [← hsub_t]
      exact Finset.sum_congr rfl fun i _ ↦ by
        dsimp [peelingLamReal]
        rw [show 2 + i = i + 1 + 1 by omega, Nat.add_sub_cancel]
    rw [htel]
    have hK_le : (K : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast min_le_left (k ^ 2) (peelingM s r)
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    calc (harmonic K : ℝ) - (harmonic 2 : ℝ) ≤ Real.log ((K : ℝ) / 2) :=
          harmonic_sub_le_log_div (by omega) hK2
      _ ≤ Real.log ((k : ℝ) ^ 2) := Real.log_le_log (by positivity) (by linarith)
      _ = 2 * Real.log (k : ℝ) := by rw [Real.log_pow]; norm_num
  have hsum_pow : ∑ t ∈ Finset.Icc 2 r, ((2 : ℝ) ^ (4 * t - 2))⁻¹ ≤ 1 / 60 := by
    have hgeom : HasSum (fun n : ℕ ↦ (1 / 64 : ℝ) * (1 / 16 : ℝ) ^ n) (1 / 60 : ℝ) := by
      convert (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num)).mul_left
        (1 / 64 : ℝ) using 1; norm_num
    rw [show Finset.Icc 2 r = Finset.Ico 2 (r + 1) by ext x; simp, Finset.sum_Ico_eq_sum_range]
    have hrew : ∑ n ∈ Finset.range (r + 1 - 2), ((2 : ℝ) ^ (4 * (2 + n) - 2))⁻¹ =
        ∑ n ∈ Finset.range (r + 1 - 2), (1 / 64 : ℝ) * (1 / 16 : ℝ) ^ n :=
      Finset.sum_congr rfl fun n _ ↦ by
        rw [show 4 * (2 + n) - 2 = 6 + 4 * n by omega, pow_add, pow_mul, mul_inv, one_div, one_div,
          inv_pow]; norm_num
    rw [hrew]; exact sum_le_hasSum _ (fun _ _ ↦ by positivity) hgeom
  change peelingBetaDown s η K r (r - 1) ≤ _
  calc peelingBetaDown s η K r (r - 1)
      ≤ (18 / 7 : ℝ) * (1 / η) * (2 * Real.log (k : ℝ)) + 162 * s * (1 / 60 : ℝ) :=
        h1.trans (add_le_add (mul_le_mul_of_nonneg_left hsum_lam (by positivity))
          (mul_le_mul_of_nonneg_left hsum_pow (by positivity)))
    _ = (36 / 7 : ℝ) * (Real.log (k : ℝ) / η) + (27 / 10 : ℝ) * s := by ring


end Papers.arxiv_2008_10097
