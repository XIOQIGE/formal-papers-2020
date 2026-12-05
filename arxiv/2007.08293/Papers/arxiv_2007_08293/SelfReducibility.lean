module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Friedrich, Andreas Göbel, Martin S.
   Krejca, Marcus Pappik, "Polymer Dynamics via Cliques: New Conditions for Approximations",
   arXiv:2007.08293, https://arxiv.org/abs/2007.08293, DOI:
   https://doi.org/10.1016/j.tcs.2022.11.035. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08293.Sampling

import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance

/-!
# Self-Reducibility Concentration and Partition Function Approximation

Formalization of `algo:appx_prt`, `lemma:appx_algo`, and `thm:appx_partition_function`
(`introduction.tex:161-167`, `algorithmic.tex:148-182`, `appendix.tex:549-638`) of *Polymer
Dynamics via Cliques: New Conditions for Approximations* (`arXiv:2007.08293`), proved under
standard Lean axioms.

## Main declarations

- Concentration (`lemma:appx_algo`): `appx_algo`.
- Prefix models & covers (`appendix.tex:637`): `prefixModel`, `prefixCover`,
  `prefixPolymerEquiv`, `prefixCliqueEquiv`, `zMax_prefixCover_le`, `prefixModel_satisfiesPMC`.
- Partition function approximation (`thm:appx_partition_function`): `approxPartitionAlg`,
  `measurable_approxPartitionAlg_out`, `appx_partition_function_explicit`,
  `appx_partition_function`.

## Source correspondence

- `content/introduction.tex`: lines 161–167
  (`thm:appx_partition_function`).
- `content/algorithmic.tex`: lines 148–182.
- `content/appendix.tex`: lines 549–638.

## Formalization Notes

None for the results in this module; Chebyshev concentration in `appx_algo` uses threshold
`(ε / 4) * E[hatPrtFrac]` (yielding `16 / ε^2 * (exp(ε^2 / 100) - 1) ≤ 16 / 99 < 1 / 4`),
avoiding the tight `25 / 99` slack in `appendix.tex:615`.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2007_08293

/-! ### 1. Concentration Analysis (`lemma:appx_algo`) -/

section AppxAlgo

variable {C : Type*}

private lemma exp_neg_quarter_le_one_sub_fifth {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (-t / 4) ≤ 1 - t / 5 := by
  have hsum : 1 + t / 4 + t ^ 2 / 32 ≤ Real.exp (t / 4) := by
    have hs := Real.sum_le_exp_of_nonneg (show 0 ≤ t / 4 by linarith) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.cast_one, pow_zero, div_one, Nat.factorial_one, pow_one,
      Nat.factorial_two, Nat.cast_ofNat] at hs
    linarith
  have hprod : 1 ≤ (1 - t / 5) * (1 + t / 4 + t ^ 2 / 32) := by
    have h8 : 0 ≤ t * (8 - 3 * t - t ^ 2) :=
      mul_nonneg ht0 (by nlinarith [sq_nonneg t])
    linarith
  have hprod_exp : 1 ≤ (1 - t / 5) * Real.exp (t / 4) :=
    hprod.trans (mul_le_mul_of_nonneg_left hsum (by linarith))
  rw [show -t / 4 = -(t / 4) by ring, Real.exp_neg, inv_eq_one_div]
  exact (div_le_iff₀ (Real.exp_pos (t / 4))).mpr hprod_exp

private lemma iIndepFun_hatSigma {P : PolymerModel C} {m s : ℕ} {Λ : CliqueCover P m}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ∀ i : Fin m, Fin s → Ω → RestrictedFamily P (selfReducibilityPrefix Λ (i.1 + 1))}
    (hX_meas : ∀ i j, AEMeasurable (X i j) μ)
    (hX_indep : iIndepFun (fun p : Fin m × Fin s ↦ X p.1 p.2) μ) :
    iIndepFun (hatSigma P Λ X) μ := by
  let _ : Countable C := P.countable
  let ind : Fin m → Fin s → Ω → ℝ := fun i j ω ↦ prefixIndicator P Λ i (X i j ω)
  have hind_meas : ∀ i j, AEMeasurable (ind i j) μ := fun i j ↦
    (measurable_prefixIndicator P Λ i).comp_aemeasurable (hX_meas i j)
  have hind_indep : iIndepFun (fun p : Fin m × Fin s ↦ ind p.1 p.2) μ :=
    hX_indep.comp₀ (fun p : Fin m × Fin s ↦ prefixIndicator P Λ p.1)
      (fun p ↦ hX_meas p.1 p.2)
      (fun p ↦ (measurable_prefixIndicator P Λ p.1).aemeasurable)
  let ν : Fin m → Fin s → Measure ℝ := fun i j ↦ μ.map (ind i j)
  have hν_prob : ∀ i j, IsProbabilityMeasure (ν i j) := fun i j ↦
    (Measure.isProbabilityMeasure_map_iff (hind_meas i j)).mpr inferInstance
  have hmap_pair :
      μ.map (fun ω (p : Fin m × Fin s) ↦ ind p.1 p.2 ω) =
        Measure.pi fun p : Fin m × Fin s ↦ ν p.1 p.2 :=
    hind_indep.map_fun_eq_pi_map (fun p ↦ hind_meas p.1 p.2)
  have hmap_curry :
      μ.map (fun ω (i : Fin m) (j : Fin s) ↦ ind i j ω) =
        Measure.pi fun i : Fin m ↦ Measure.pi fun j : Fin s ↦ ν i j := by
    have hcomp_fun :
        (fun ω (i : Fin m) (j : Fin s) ↦ ind i j ω) =
          MeasurableEquiv.curry (Fin m) (Fin s) ℝ ∘
            (fun ω (p : Fin m × Fin s) ↦ ind p.1 p.2 ω) := rfl
    rw [hcomp_fun, ← AEMeasurable.map_map_of_aemeasurable
      (MeasurableEquiv.curry (Fin m) (Fin s) ℝ).measurable.aemeasurable
      (aemeasurable_pi_iff.mpr fun p ↦ hind_meas p.1 p.2), hmap_pair]
    rw [← Measure.infinitePi_eq_pi, ← Measure.infinitePi_eq_pi]
    simp_rw [← Measure.infinitePi_eq_pi]
    change (Measure.infinitePi (fun p : Fin m × Fin s ↦ ν p.1 p.2)).map
        (MeasurableEquiv.curry (Fin m) (Fin s) ℝ) =
      Measure.infinitePi fun i : Fin m ↦ Measure.infinitePi fun j : Fin s ↦ ν i j
    exact Measure.infinitePi_map_curry ν
  let g : (Fin s → ℝ) → ℝ := fun v ↦ (s : ℝ)⁻¹ * ∑ j : Fin s, v j
  have hg_meas : Measurable g :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j)
  have hf_meas : Measurable (fun (f : Fin m → Fin s → ℝ) (i : Fin m) ↦ g (f i)) :=
    measurable_pi_iff.mpr fun i ↦ hg_meas.comp (measurable_pi_apply i)
  have hmap_hat :
      μ.map (fun ω (i : Fin m) ↦ hatSigma P Λ X i ω) =
        Measure.pi fun i : Fin m ↦ (Measure.pi fun j : Fin s ↦ ν i j).map g := by
    have hcomp_hat :
        (fun ω (i : Fin m) ↦ hatSigma P Λ X i ω) =
          (fun f (i : Fin m) ↦ g (f i)) ∘ (fun ω (i : Fin m) (j : Fin s) ↦ ind i j ω) := by
      ext ω i
      exact hatSigma_def P Λ X i ω
    rw [hcomp_hat, ← AEMeasurable.map_map_of_aemeasurable hf_meas.aemeasurable
      (aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ hind_meas i j),
      hmap_curry, Measure.pi_map_pi fun _ ↦ hg_meas.aemeasurable]
  have hpi_row : ∀ i : Fin m,
      (Measure.pi fun j : Fin s ↦ ν i j).map g = μ.map (hatSigma P Λ X i) := fun i ↦ by
    have hind_row : iIndepFun (fun j : Fin s ↦ ind i j) μ :=
      hind_indep.precomp (g := fun j : Fin s ↦ (i, j)) fun _ _ h ↦ congrArg Prod.snd h
    have hrow_eq := hind_row.map_fun_eq_pi_map (fun j ↦ hind_meas i j)
    have hcomp_row : hatSigma P Λ X i = g ∘ (fun ω (j : Fin s) ↦ ind i j ω) := by
      ext ω
      exact hatSigma_def P Λ X i ω
    rw [← hrow_eq, hcomp_row,
      ← AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable
        (aemeasurable_pi_iff.mpr fun j ↦ hind_meas i j)]
  simp_rw [hpi_row] at hmap_hat
  exact (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ aemeasurable_hatSigma P Λ hX_meas i)).mpr
    hmap_hat

/-- Self-reducibility approximation lemma (`lemma:appx_algo`, `algorithmic.tex:165-171`,
`appendix.tex:549-629`): averaging `s ≥ 1 + 125 * zMax P Λ * m / ε^2` independent
`(ε / (5 * zMax P Λ * m))`-approximate samples for each prefix `K_{i+1}` gives a randomized
`ε`-approximation of `partitionFunction P`. -/
theorem appx_algo (P : PolymerModel C) {m s : ℕ} (Λ : CliqueCover P m) {ε : ℝ}
    (hε : ε ∈ Set.Ioc 0 1) (hs : 1 + 125 * zMax P Λ * (m : ℝ) / ε ^ 2 ≤ (s : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ∀ i : Fin m, Fin s → Ω → RestrictedFamily P (selfReducibilityPrefix Λ (i.1 + 1)))
    (hX_meas : ∀ i j, AEMeasurable (X i j) μ)
    (hX_indep : iIndepFun (fun p : Fin m × Fin s ↦ X p.1 p.2) μ)
    (hX_tv : ∀ i j,
      probTvDist (restrictedGibbsMeasure P (selfReducibilityPrefix Λ (i.1 + 1)))
        (Measure.map (X i j) μ) ≤ ε / (5 * zMax P Λ * (m : ℝ))) :
    IsRandEpsApprox μ (approxPartitionEstimator P Λ X) (partitionFunction P) ε := by
  let _ : Countable C := P.countable
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr Λ.pos
  have hm_ge : (1 : ℝ) ≤ m := by exact_mod_cast Λ.pos
  have hzM := zMax_pos P Λ
  have hzM_ge := one_le_zMax P Λ
  have hs_ge_1 : (1 : ℝ) ≤ s := by
    have h0 : 0 ≤ 125 * zMax P Λ * (m : ℝ) / ε ^ 2 := by positivity
    linarith
  have hs_pos : (0 : ℝ) < s := lt_of_lt_of_le zero_lt_one hs_ge_1
  have hs_big : 125 * zMax P Λ * (m : ℝ) / ε ^ 2 ≤ (s : ℝ) := by linarith
  let εs : ℝ := ε / (5 * zMax P Λ * (m : ℝ))
  let ind : Fin m → Fin s → Ω → ℝ := fun i j ω ↦ prefixIndicator P Λ i (X i j ω)
  have hind_meas : ∀ i j, AEMeasurable (ind i j) μ := fun i j ↦
    (measurable_prefixIndicator P Λ i).comp_aemeasurable (hX_meas i j)
  have hind_bdd : ∀ i j ω, 0 ≤ ind i j ω ∧ ind i j ω ≤ 1 := fun i j ω ↦ by
    by_cases h : ((X i j ω).val : Set C) ⊆ selfReducibilityPrefix Λ i.1
    · simp [ind, prefixIndicator_mem h]
    · simp [ind, prefixIndicator_notMem h]
  have hind_memLp : ∀ i j, MemLp (ind i j) 2 μ := fun i j ↦
    MemLp.of_bound (hind_meas i j).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hind_bdd i j ω).1]
      exact (hind_bdd i j ω).2)
  have hind_int : ∀ i j, Integrable (ind i j) μ := fun i j ↦
    (hind_memLp i j).integrable one_le_two
  have hind_exp : ∀ i j,
      selfReducibilityRatio P Λ i - εs ≤ μ[ind i j] ∧
        μ[ind i j] ≤ selfReducibilityRatio P Λ i + εs := fun i j ↦ by
    let Ai : Set (RestrictedFamily P (selfReducibilityPrefix Λ (i.1 + 1))) :=
      {Γ | (Γ.val : Set C) ⊆ selfReducibilityPrefix Λ i.1}
    have hprob_map : IsProbabilityMeasure (Measure.map (X i j) μ) :=
      (Measure.isProbabilityMeasure_map_iff (hX_meas i j)).mpr inferInstance
    have hint_eq : μ[ind i j] = (Measure.map (X i j) μ).real Ai := by
      have hmap_int :
          μ[ind i j] = ∫ Γ, prefixIndicator P Λ i Γ ∂Measure.map (X i j) μ :=
        (integral_map (hX_meas i j)
          (measurable_prefixIndicator P Λ i).aestronglyMeasurable).symm
      have hset : prefixIndicator P Λ i = Ai.indicator 1 := by
        ext Γ
        by_cases h : (Γ.val : Set C) ⊆ selfReducibilityPrefix Λ i.1
        · simp [Ai, prefixIndicator_mem h, h]
        · simp [Ai, prefixIndicator_notMem h, h]
      rw [hmap_int, hset, integral_indicator_one MeasurableSet.of_discrete]
    have htv := abs_measureReal_sub_le_probTvDist
      (restrictedGibbsMeasure P (selfReducibilityPrefix Λ (i.1 + 1)))
      (Measure.map (X i j) μ) (MeasurableSet.of_discrete (s := Ai))
    rw [measureReal_restricted_prefix_eq P Λ i, ← hint_eq] at htv
    have hle := htv.trans (hX_tv i j)
    rw [abs_sub_le_iff] at hle
    exact ⟨by linarith [hle.1], by linarith [hle.2]⟩
  let Y : Fin m → Ω → ℝ := hatSigma P Λ X
  have hY_meas : ∀ i, AEMeasurable (Y i) μ := fun i ↦ aemeasurable_hatSigma P Λ hX_meas i
  have hY_bdd : ∀ i ω, 0 ≤ Y i ω ∧ Y i ω ≤ 1 := fun i ω ↦ by
    have hsum0 : 0 ≤ ∑ j : Fin s, ind i j ω :=
      Finset.sum_nonneg fun j _ ↦ (hind_bdd i j ω).1
    have hsum1 : ∑ j : Fin s, ind i j ω ≤ (s : ℝ) := by
      calc ∑ j : Fin s, ind i j ω ≤ ∑ _j : Fin s, (1 : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ (hind_bdd i j ω).2
        _ = (s : ℝ) := by simp
    refine ⟨?_, ?_⟩
    · dsimp only [Y]; rw [hatSigma_def]
      exact mul_nonneg (inv_nonneg.mpr hs_pos.le) hsum0
    · dsimp only [Y]; rw [hatSigma_def, ← div_eq_inv_mul]
      exact div_le_one_of_le₀ hsum1 hs_pos.le
  have hY_memLp : ∀ i, MemLp (Y i) 2 μ := fun i ↦
    MemLp.of_bound (hY_meas i).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hY_bdd i ω).1]
      exact (hY_bdd i ω).2)
  have hY_int : ∀ i, Integrable (Y i) μ := fun i ↦ (hY_memLp i).integrable one_le_two
  have hY_exp_eq : ∀ i, μ[Y i] = (s : ℝ)⁻¹ * ∑ j : Fin s, μ[ind i j] := fun i ↦ by
    have hY_eq : Y i = fun ω ↦ (s : ℝ)⁻¹ * ∑ j : Fin s, ind i j ω := by
      ext ω; exact hatSigma_def P Λ X i ω
    rw [hY_eq, integral_const_mul, integral_finsetSum _ fun j _ ↦ hind_int i j]
  have hY_exp_bnd : ∀ i,
      (1 - ε / (5 * (m : ℝ))) * selfReducibilityRatio P Λ i ≤ μ[Y i] ∧
        μ[Y i] ≤ (1 + ε / (5 * (m : ℝ))) * selfReducibilityRatio P Λ i := fun i ↦ by
    have hsum_lo : (s : ℝ) * (selfReducibilityRatio P Λ i - εs) ≤ ∑ j : Fin s, μ[ind i j] := by
      calc (s : ℝ) * (selfReducibilityRatio P Λ i - εs)
          = ∑ _j : Fin s, (selfReducibilityRatio P Λ i - εs) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        _ ≤ ∑ j : Fin s, μ[ind i j] := Finset.sum_le_sum fun j _ ↦ (hind_exp i j).1
    have hsum_hi : ∑ j : Fin s, μ[ind i j] ≤ (s : ℝ) * (selfReducibilityRatio P Λ i + εs) := by
      calc ∑ j : Fin s, μ[ind i j] ≤ ∑ _j : Fin s, (selfReducibilityRatio P Λ i + εs) :=
            Finset.sum_le_sum fun j _ ↦ (hind_exp i j).2
        _ = (s : ℝ) * (selfReducibilityRatio P Λ i + εs) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have h1 : selfReducibilityRatio P Λ i - εs ≤ μ[Y i] := by
      rw [hY_exp_eq i, ← inv_mul_cancel_left₀ hs_pos.ne' (selfReducibilityRatio P Λ i - εs)]
      exact mul_le_mul_of_nonneg_left hsum_lo (inv_nonneg.mpr hs_pos.le)
    have h2 : μ[Y i] ≤ selfReducibilityRatio P Λ i + εs := by
      rw [hY_exp_eq i, ← inv_mul_cancel_left₀ hs_pos.ne' (selfReducibilityRatio P Λ i + εs)]
      exact mul_le_mul_of_nonneg_left hsum_hi (inv_nonneg.mpr hs_pos.le)
    have hσ_lo := (selfReducibilityRatio_bounds P Λ i).1
    have hεs_le : εs ≤ (ε / (5 * (m : ℝ))) * selfReducibilityRatio P Λ i := by
      have heq : εs = (ε / (5 * (m : ℝ))) * (1 / zMax P Λ) := by
        simp only [εs]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hσ_lo (div_nonneg hε.1.le (by positivity))
    exact ⟨by linarith, by linarith⟩
  have hY_indep : iIndepFun Y μ := iIndepFun_hatSigma hX_meas hX_indep
  let hatProd : Ω → ℝ := fun ω ↦ ∏ i : Fin m, Y i ω
  have hprod_eq : (∏ i : Fin m, Y i) = hatProd := by ext ω; simp [hatProd]
  have hprod_meas : AEMeasurable hatProd μ := by
    rw [← hprod_eq]
    exact Finset.aemeasurable_prod Finset.univ fun i _ ↦ hY_meas i
  have hprod_bdd : ∀ ω, 0 ≤ hatProd ω ∧ hatProd ω ≤ 1 := fun ω ↦
    ⟨Finset.prod_nonneg fun i _ ↦ (hY_bdd i ω).1,
      Finset.prod_le_one₀ (fun i _ ↦ (hY_bdd i ω).1) fun i _ ↦ (hY_bdd i ω).2⟩
  have hprod_memLp : MemLp hatProd 2 μ :=
    MemLp.of_bound hprod_meas.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hprod_bdd ω).1]
      exact (hprod_bdd ω).2)
  have hprod_exp_eq : μ[hatProd] = ∏ i : Fin m, μ[Y i] :=
    hY_indep.integral_fun_prod_eq_prod_integral fun i ↦ (hY_meas i).aestronglyMeasurable
  have hσ_pos : ∀ i, 0 < selfReducibilityRatio P Λ i := fun i ↦
    lt_of_lt_of_le (one_div_pos.mpr hzM) (selfReducibilityRatio_bounds P Λ i).1
  have hσ_prod_eq : (∏ i : Fin m, selfReducibilityRatio P Λ i) = (partitionFunction P)⁻¹ := by
    rw [← selfReducibility_prod_eq P Λ, ← Finset.prod_inv_distrib]
    simp only [inv_inv]
  have h1_sub_nn : 0 ≤ 1 - ε / (5 * (m : ℝ)) := by
    have : ε / (5 * (m : ℝ)) ≤ 1 / 5 :=
      div_le_div₀ (by norm_num) hε.2 (by positivity) (by nlinarith)
    linarith
  have hprod_exp_lo : Real.exp (-ε / 4) * (partitionFunction P)⁻¹ ≤ μ[hatProd] := by
    rw [hprod_exp_eq, ← hσ_prod_eq]
    have hpow_le : Real.exp (-ε / 4) ≤ (1 - ε / (5 * (m : ℝ))) ^ m := by
      have hbase := exp_neg_quarter_le_one_sub_fifth
        (div_nonneg hε.1.le hm_pos.le)
        ((div_le_one hm_pos).mpr (hε.2.trans hm_ge))
      have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hbase m
      rw [← Real.exp_nat_mul] at hpow
      have heq : (m : ℝ) * (-(ε / (m : ℝ)) / 4) = -ε / 4 := by
        field_simp [hm_pos.ne']
      rw [heq, div_div, mul_comm (m : ℝ) 5] at hpow
      exact hpow
    calc Real.exp (-ε / 4) * ∏ i : Fin m, selfReducibilityRatio P Λ i
        ≤ (1 - ε / (5 * (m : ℝ))) ^ m * ∏ i : Fin m, selfReducibilityRatio P Λ i :=
          mul_le_mul_of_nonneg_right hpow_le
            (Finset.prod_nonneg fun i _ ↦ (hσ_pos i).le)
      _ = ∏ i : Fin m, ((1 - ε / (5 * (m : ℝ))) * selfReducibilityRatio P Λ i) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      _ ≤ ∏ i : Fin m, μ[Y i] :=
          Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg h1_sub_nn (hσ_pos i).le)
            fun i _ ↦ (hY_exp_bnd i).1
  have hprod_exp_hi : μ[hatProd] ≤ Real.exp (ε / 4) * (partitionFunction P)⁻¹ := by
    rw [hprod_exp_eq, ← hσ_prod_eq]
    have hpow_le : (1 + ε / (5 * (m : ℝ))) ^ m ≤ Real.exp (ε / 4) := by
      have h1 : 1 + ε / (5 * (m : ℝ)) ≤ Real.exp (ε / (5 * (m : ℝ))) := by
        linarith [Real.add_one_le_exp (ε / (5 * (m : ℝ)))]
      have hpow := pow_le_pow_left₀
        (add_nonneg zero_le_one (div_nonneg hε.1.le (by positivity))) h1 m
      rw [← Real.exp_nat_mul] at hpow
      have harg : (m : ℝ) * (ε / (5 * (m : ℝ))) = ε / 5 := by field_simp [hm_pos.ne']
      rw [harg] at hpow
      exact hpow.trans (Real.exp_le_exp.mpr (by linarith [hε.1]))
    calc ∏ i : Fin m, μ[Y i]
        ≤ ∏ i : Fin m, ((1 + ε / (5 * (m : ℝ))) * selfReducibilityRatio P Λ i) :=
          Finset.prod_le_prod₀ (fun i _ ↦ integral_nonneg fun ω ↦ (hY_bdd i ω).1)
            fun i _ ↦ (hY_exp_bnd i).2
      _ = (1 + ε / (5 * (m : ℝ))) ^ m * ∏ i : Fin m, selfReducibilityRatio P Λ i := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      _ ≤ Real.exp (ε / 4) * ∏ i : Fin m, selfReducibilityRatio P Λ i :=
          mul_le_mul_of_nonneg_right hpow_le
            (Finset.prod_nonneg fun i _ ↦ (hσ_pos i).le)
  have hY_exp_pos : ∀ i, 0 < μ[Y i] := fun i ↦
    lt_of_lt_of_le (mul_pos (by
      have : ε / (5 * (m : ℝ)) ≤ 1 / 5 :=
        div_le_div₀ (by norm_num) hε.2 (by positivity) (by nlinarith)
      linarith) (hσ_pos i)) (hY_exp_bnd i).1
  have hY_var_le : ∀ i, Var[Y i; μ] ≤ (s : ℝ)⁻¹ * μ[Y i] := fun i ↦ by
    have hind_row : iIndepFun (fun j : Fin s ↦ ind i j) μ := by
      have hcomp := hX_indep.comp₀ (fun p : Fin m × Fin s ↦ prefixIndicator P Λ p.1)
        (fun p ↦ hX_meas p.1 p.2)
        (fun p ↦ (measurable_prefixIndicator P Λ p.1).aemeasurable)
      exact hcomp.precomp (g := fun j : Fin s ↦ (i, j)) fun _ _ h ↦ congrArg Prod.snd h
    have hY_eq_fun : Y i = fun ω ↦ (s : ℝ)⁻¹ * ∑ j : Fin s, ind i j ω := by
      ext ω; exact hatSigma_def P Λ X i ω
    conv_lhs => rw [hY_eq_fun, variance_const_mul]
    have hsum_fn : (fun ω ↦ ∑ j : Fin s, ind i j ω) = ∑ j : Fin s, ind i j := by
      ext ω; simp
    have hsum_var :
        Var[fun ω ↦ ∑ j : Fin s, ind i j ω; μ] = ∑ j : Fin s, Var[ind i j; μ] := by
      rw [hsum_fn]
      exact IndepFun.variance_sum (fun j _ ↦ hind_memLp i j)
        fun j _ k _ hjk ↦ hind_row.indepFun hjk
    have hvar_each : ∀ j : Fin s, Var[ind i j; μ] ≤ μ[ind i j] := fun j ↦ by
      have hv := variance_le_sub_mul_sub (a := 0) (b := 1) (μ := μ)
        (Eventually.of_forall fun ω ↦ hind_bdd i j ω) (hind_meas i j)
      have hi0 : 0 ≤ μ[ind i j] := integral_nonneg fun ω ↦ (hind_bdd i j ω).1
      have hi1 : μ[ind i j] ≤ 1 := by
        calc μ[ind i j] ≤ ∫ _ω, (1 : ℝ) ∂μ :=
              integral_mono (hind_int i j) (integrable_const 1) fun ω ↦ (hind_bdd i j ω).2
          _ = 1 := by simp
      nlinarith
    have hsum_le : Var[fun ω ↦ ∑ j : Fin s, ind i j ω; μ] ≤ ∑ j : Fin s, μ[ind i j] := by
      rw [hsum_var]
      exact Finset.sum_le_sum fun j _ ↦ hvar_each j
    calc ((s : ℝ)⁻¹) ^ 2 * Var[fun ω ↦ ∑ j : Fin s, ind i j ω; μ]
        ≤ ((s : ℝ)⁻¹) ^ 2 * ∑ j : Fin s, μ[ind i j] :=
          mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
      _ = (s : ℝ)⁻¹ * μ[Y i] := by rw [hY_exp_eq i]; ring
  have hY_ratio_le : ∀ i, Var[Y i; μ] / μ[Y i] ^ 2 ≤ ε ^ 2 / (100 * (m : ℝ)) := fun i ↦ by
    have hμYi_lo : (4 / 5 : ℝ) / zMax P Λ ≤ μ[Y i] := by
      have h45 : (4 / 5 : ℝ) ≤ 1 - ε / (5 * (m : ℝ)) := by
        have : ε / (5 * (m : ℝ)) ≤ 1 / 5 :=
          div_le_div₀ (by norm_num) hε.2 (by positivity) (by nlinarith)
        linarith
      calc (4 / 5 : ℝ) / zMax P Λ = (4 / 5 : ℝ) * (1 / zMax P Λ) := by ring
        _ ≤ (1 - ε / (5 * (m : ℝ))) * selfReducibilityRatio P Λ i :=
          mul_le_mul h45 (selfReducibilityRatio_bounds P Λ i).1 (by positivity) (by positivity)
        _ ≤ μ[Y i] := (hY_exp_bnd i).1
    have h1 : Var[Y i; μ] / μ[Y i] ^ 2 ≤ 1 / ((s : ℝ) * μ[Y i]) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos (hY_exp_pos i)) (mul_pos hs_pos (hY_exp_pos i))]
      have hv := mul_le_mul_of_nonneg_right (hY_var_le i) (mul_pos hs_pos (hY_exp_pos i)).le
      have hmul : (s : ℝ)⁻¹ * μ[Y i] * ((s : ℝ) * μ[Y i]) = μ[Y i] ^ 2 := by
        field_simp [hs_pos.ne']
      linarith [hv, hmul]
    have h2 : 1 / ((s : ℝ) * μ[Y i]) ≤ ε ^ 2 / (100 * (m : ℝ)) := by
      have hprod_lo : 100 * (m : ℝ) / ε ^ 2 ≤ (s : ℝ) * μ[Y i] := by
        calc 100 * (m : ℝ) / ε ^ 2
            = (125 * zMax P Λ * (m : ℝ) / ε ^ 2) * ((4 / 5 : ℝ) / zMax P Λ) := by
              field_simp [hzM.ne', hε.1.ne']
              ring
          _ ≤ (s : ℝ) * μ[Y i] :=
            mul_le_mul hs_big hμYi_lo (by positivity) hs_pos.le
      rw [div_le_div_iff₀ (mul_pos hs_pos (hY_exp_pos i)) (by positivity)]
      have hmul := (div_le_iff₀ (sq_pos_of_pos hε.1)).mp hprod_lo
      linarith
    exact h1.trans h2
  have hprod_sq_exp : μ[hatProd ^ 2] = ∏ i : Fin m, μ[Y i ^ 2] := by
    have hsq_ind : iIndepFun (fun i ω ↦ Y i ω ^ 2) μ :=
      hY_indep.comp (fun _ x ↦ x ^ 2) fun _ ↦ measurable_id.pow_const 2
    have hprod_sq : hatProd ^ 2 = fun ω ↦ ∏ i : Fin m, Y i ω ^ 2 := by
      ext ω
      simp [hatProd, Finset.prod_pow]
    rw [hprod_sq]
    exact hsq_ind.integral_fun_prod_eq_prod_integral fun i ↦
      ((hY_meas i).pow_const 2).aestronglyMeasurable
  have hprod_exp_pos : 0 < μ[hatProd] := by
    rw [hprod_exp_eq]
    exact Finset.prod_pos fun i _ ↦ hY_exp_pos i
  have hvar_prod_le :
      Var[hatProd; μ] / μ[hatProd] ^ 2 ≤ Real.exp (ε ^ 2 / 100) - 1 := by
    rw [variance_eq_sub hprod_memLp, sub_div, div_self (sq_pos_of_pos hprod_exp_pos).ne',
      hprod_sq_exp, hprod_exp_eq, ← Finset.prod_pow, ← Finset.prod_div_distrib]
    have hterm_eq : ∀ i : Fin m,
        μ[Y i ^ 2] / μ[Y i] ^ 2 = 1 + Var[Y i; μ] / μ[Y i] ^ 2 := fun i ↦ by
      rw [variance_eq_sub (hY_memLp i)]
      field_simp [(hY_exp_pos i).ne']
      ring
    simp_rw [hterm_eq]
    have hprod_le :
        ∏ i : Fin m, (1 + Var[Y i; μ] / μ[Y i] ^ 2) ≤ (1 + ε ^ 2 / (100 * (m : ℝ))) ^ m := by
      calc ∏ i : Fin m, (1 + Var[Y i; μ] / μ[Y i] ^ 2)
          ≤ ∏ _i : Fin m, (1 + ε ^ 2 / (100 * (m : ℝ))) :=
            Finset.prod_le_prod₀ (fun i _ ↦ add_nonneg zero_le_one
              (div_nonneg (variance_nonneg _ _) (sq_nonneg _)))
              fun i _ ↦ add_le_add_right (hY_ratio_le i) 1
        _ = (1 + ε ^ 2 / (100 * (m : ℝ))) ^ m := by simp
    have hexp_pow : (1 + ε ^ 2 / (100 * (m : ℝ))) ^ m ≤ Real.exp (ε ^ 2 / 100) := by
      have h1 : 1 + ε ^ 2 / (100 * (m : ℝ)) ≤ Real.exp (ε ^ 2 / (100 * (m : ℝ))) := by
        linarith [Real.add_one_le_exp (ε ^ 2 / (100 * (m : ℝ)))]
      have hpow := pow_le_pow_left₀
        (add_nonneg zero_le_one (div_nonneg (sq_nonneg ε) (by positivity))) h1 m
      rw [← Real.exp_nat_mul] at hpow
      have heq : (m : ℝ) * (ε ^ 2 / (100 * (m : ℝ))) = ε ^ 2 / 100 := by
        field_simp [hm_pos.ne']
      rwa [heq] at hpow
    linarith [hprod_le.trans hexp_pow]
  have hexp_diff_le : Real.exp (ε ^ 2 / 100) - 1 ≤ ε ^ 2 / 99 := by
    have hx0 : 0 ≤ ε ^ 2 / 100 := by positivity
    have hx1 : ε ^ 2 / 100 ≤ 1 / 100 := by
      have : ε ^ 2 ≤ 1 := by nlinarith [hε.1, hε.2]
      linarith
    have hbd := Real.exp_bound_div_one_sub_of_interval hx0 (by linarith)
    have hdenom : (99 / 100 : ℝ) ≤ 1 - ε ^ 2 / 100 := by linarith
    have hfrac : 1 / (1 - ε ^ 2 / 100) - 1 ≤ ε ^ 2 / 99 := by
      have hne1 : 1 - ε ^ 2 / 100 ≠ 0 := by linarith
      have heq_sub : 1 / (1 - ε ^ 2 / 100) - 1 = (ε ^ 2 / 100) / (1 - ε ^ 2 / 100) := by
        rw [sub_eq_iff_eq_add, div_add_one hne1]
        ring
      rw [heq_sub]
      have heq : (ε ^ 2 / 100) / (1 - ε ^ 2 / 100) ≤ (ε ^ 2 / 100) / (99 / 100) :=
        div_le_div_of_nonneg_left hx0 (by norm_num) hdenom
      linarith
    linarith
  let c : ℝ := (ε / 4) * μ[hatProd]
  have hc_pos : 0 < c := mul_pos (div_pos hε.1 (by norm_num)) hprod_exp_pos
  let bad : Set Ω := {ω | c ≤ |hatProd ω - μ[hatProd]|}
  have hcheb : μ.real bad ≤ 1 / 4 := by
    have hmeas_le := meas_ge_le_variance_div_sq hprod_memLp hc_pos
    have hreal_le : μ.real bad ≤ Var[hatProd; μ] / c ^ 2 := by
      rw [measureReal_def]
      dsimp only [bad]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le).trans_eq
        (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)))
    have hvc : Var[hatProd; μ] / c ^ 2 = (16 / ε ^ 2) * (Var[hatProd; μ] / μ[hatProd] ^ 2) := by
      dsimp only [c]
      field_simp [hε.1.ne', hprod_exp_pos.ne']
      ring
    have h14 : (16 / ε ^ 2) * (ε ^ 2 / 99) ≤ (1 / 4 : ℝ) := by
      rw [show (16 / ε ^ 2) * (ε ^ 2 / 99) = 16 / 99 by field_simp [hε.1.ne']]
      norm_num
    calc μ.real bad ≤ Var[hatProd; μ] / c ^ 2 := hreal_le
      _ = (16 / ε ^ 2) * (Var[hatProd; μ] / μ[hatProd] ^ 2) := hvc
      _ ≤ (16 / ε ^ 2) * (ε ^ 2 / 99) :=
          mul_le_mul_of_nonneg_left (hvar_prod_le.trans hexp_diff_le)
            (div_nonneg (by norm_num) (sq_nonneg _))
      _ ≤ 1 / 4 := h14
  have hbad_nm : NullMeasurableSet bad μ := by
    have hdiff_meas : NullMeasurable (fun ω ↦ |hatProd ω - μ[hatProd]|) μ :=
      (continuous_abs.measurable.comp_aemeasurable (hprod_meas.sub_const _)).nullMeasurable
    exact measurableSet_Ici.preimage hdiff_meas
  have hcompl_ge : (3 / 4 : ℝ) ≤ μ.real badᶜ := by
    rw [probReal_compl_eq_one_sub₀ hbad_nm]
    linarith
  have hcompl_sub :
      badᶜ ⊆ {ω | (1 - ε) * partitionFunction P ≤ approxPartitionEstimator P Λ X ω ∧
        approxPartitionEstimator P Λ X ω ≤ (1 + ε) * partitionFunction P} := by
    intro ω hω
    have hlt : |hatProd ω - μ[hatProd]| < c := not_le.mp hω
    dsimp only [c] at hlt
    have hlo : (1 - ε / 4) * μ[hatProd] < hatProd ω := by
      linarith [(abs_sub_lt_iff.mp hlt).2]
    have hhi : hatProd ω < (1 + ε / 4) * μ[hatProd] := by
      linarith [(abs_sub_lt_iff.mp hlt).1]
    have hZ_pos : 0 < partitionFunction P := partitionFunction_pos P
    have hhat_pos : 0 < hatProd ω := lt_of_le_of_lt
      (mul_nonneg (by linarith [hε.2]) hprod_exp_pos.le) hlo
    have hlo_Z : (1 - ε / 4) * Real.exp (-ε / 4) * (partitionFunction P)⁻¹ ≤ hatProd ω := by
      have h1 : (1 - ε / 4) * Real.exp (-ε / 4) * (partitionFunction P)⁻¹ =
          (1 - ε / 4) * (Real.exp (-ε / 4) * (partitionFunction P)⁻¹) := by ring
      rw [h1]
      exact (mul_le_mul_of_nonneg_left hprod_exp_lo (by linarith [hε.2])).trans hlo.le
    have hhi_Z : hatProd ω ≤ (1 + ε / 4) * Real.exp (ε / 4) * (partitionFunction P)⁻¹ := by
      have h1 : (1 + ε / 4) * Real.exp (ε / 4) * (partitionFunction P)⁻¹ =
          (1 + ε / 4) * (Real.exp (ε / 4) * (partitionFunction P)⁻¹) := by ring
      rw [h1]
      exact hhi.le.trans (mul_le_mul_of_nonneg_left hprod_exp_hi
        (add_nonneg zero_le_one (div_nonneg hε.1.le (by norm_num))))
    have h1_sub_exp : 1 - ε ≤ ((1 + ε / 4) * Real.exp (ε / 4))⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ (mul_pos (by linarith [hε.1]) (Real.exp_pos _))]
      have hx4_0 : 0 ≤ ε / 4 := div_nonneg hε.1.le (by norm_num)
      have hexp_ub := Real.exp_bound_div_one_sub_of_interval hx4_0 (by linarith [hε.2])
      have hmul1 : (1 - ε) * (1 + ε / 4) * Real.exp (ε / 4) ≤
          (1 - ε) * (1 + ε / 4) * (1 / (1 - ε / 4)) := by
        refine mul_le_mul_of_nonneg_left hexp_ub (mul_nonneg (by linarith [hε.2])
          (add_nonneg zero_le_one (div_nonneg hε.1.le (by norm_num))))
      have hmul2 : (1 - ε) * (1 + ε / 4) ≤ 1 - ε / 4 := by
        nlinarith [hε.1, hε.2]
      calc (1 - ε) * ((1 + ε / 4) * Real.exp (ε / 4))
          = (1 - ε) * (1 + ε / 4) * Real.exp (ε / 4) := by ring
        _ ≤ (1 - ε) * (1 + ε / 4) * (1 / (1 - ε / 4)) := hmul1
        _ ≤ (1 - ε / 4) * (1 / (1 - ε / 4)) :=
          mul_le_mul_of_nonneg_right hmul2 (div_nonneg zero_le_one (by linarith [hε.2]))
        _ = 1 := by rw [mul_one_div, div_self (by linarith [hε.2])]
    have h1_add_exp : ((1 - ε / 4) * Real.exp (-ε / 4))⁻¹ ≤ 1 + ε := by
      rw [inv_eq_one_div, div_le_iff₀ (mul_pos (by linarith [hε.2]) (Real.exp_pos _))]
      have hhexp : 1 - ε / 4 ≤ Real.exp (-ε / 4) := by
        linarith [Real.add_one_le_exp (-ε / 4)]
      have hsq : 1 ≤ (1 + ε) * ((1 - ε / 4) * (1 - ε / 4)) := by
        nlinarith [sq_nonneg (1 - ε), hε.1, hε.2]
      calc 1 ≤ (1 + ε) * ((1 - ε / 4) * (1 - ε / 4)) := hsq
        _ ≤ (1 + ε) * ((1 - ε / 4) * Real.exp (-ε / 4)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhexp (by linarith [hε.2]))
            (add_nonneg zero_le_one hε.1.le)
    change (1 - ε) * partitionFunction P ≤ approxPartitionEstimator P Λ X ω ∧
      approxPartitionEstimator P Λ X ω ≤ (1 + ε) * partitionFunction P
    rw [approxPartitionEstimator_def]
    change (1 - ε) * partitionFunction P ≤ (hatProd ω)⁻¹ ∧
      (hatProd ω)⁻¹ ≤ (1 + ε) * partitionFunction P
    constructor
    · calc (1 - ε) * partitionFunction P
          ≤ ((1 + ε / 4) * Real.exp (ε / 4))⁻¹ * partitionFunction P :=
            mul_le_mul_of_nonneg_right h1_sub_exp hZ_pos.le
        _ = ((1 + ε / 4) * Real.exp (ε / 4) * (partitionFunction P)⁻¹)⁻¹ := by
            conv_rhs => rw [mul_inv_rev, inv_inv, mul_comm]
        _ ≤ (hatProd ω)⁻¹ := inv_anti₀ hhat_pos hhi_Z
    · calc (hatProd ω)⁻¹
          ≤ ((1 - ε / 4) * Real.exp (-ε / 4) * (partitionFunction P)⁻¹)⁻¹ :=
            inv_anti₀ (mul_pos (mul_pos (by linarith [hε.2]) (Real.exp_pos _))
              (inv_pos.mpr hZ_pos)) hlo_Z
        _ = ((1 - ε / 4) * Real.exp (-ε / 4))⁻¹ * partitionFunction P := by
            conv_lhs => rw [mul_inv_rev, inv_inv, mul_comm]
        _ ≤ (1 + ε) * partitionFunction P := mul_le_mul_of_nonneg_right h1_add_exp hZ_pos.le
  rw [isRandEpsApprox_iff]
  exact hcompl_ge.trans (measureReal_mono hcompl_sub)

end AppxAlgo

/-! ### 2. Partition Function Approximation (`thm:appx_partition_function`) -/

section ApproxPartitionFunction

variable {C : Type*}

/-- Induced polymer model on a nonempty self-reducibility prefix
`selfReducibilityPrefix Λ (i.1 + 1)`. -/
def prefixModel (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m) (i : Fin m)
    (hne : (selfReducibilityPrefix Λ (i.1 + 1)).Nonempty) :
    PolymerModel (selfReducibilityPrefix Λ (i.1 + 1)) where
  graph := P.graph.comap Subtype.val
  weight γ := P.weight γ.1
  weight_pos γ := P.weight_pos γ.1
  countable := let _ : Countable C := P.countable; inferInstance
  nonempty := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  summable_familyWeight := by
    classical
    let φ :
        {Γ : Finset (selfReducibilityPrefix Λ (i.1 + 1)) //
          ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ ≠ γ' → ¬ P.graph.Adj γ.1 γ'.1} →
        {Γ : Finset C // ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ ≠ γ' → ¬ P.graph.Adj γ γ'} :=
      fun Γ ↦ ⟨Γ.1.image Subtype.val, fun γ hγ γ' hγ' hne_val ↦ by
        rcases Finset.mem_image.mp hγ with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp hγ' with ⟨b, hb, rfl⟩
        exact Γ.2 a ha b hb fun hab ↦ hne_val (congrArg Subtype.val hab)⟩
    have hφ_inj : Function.Injective φ := fun Γ₁ Γ₂ h ↦ Subtype.ext
      (Finset.image_injective Subtype.val_injective (congrArg Subtype.val h))
    exact (P.summable_familyWeight.comp_injective hφ_inj).congr fun Γ ↦
      Finset.prod_image fun a _ b _ hab ↦ Subtype.ext hab

@[simp]
lemma prefixModel_incompat (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m) (i : Fin m)
    (hne : (selfReducibilityPrefix Λ (i.1 + 1)).Nonempty)
    (γ γ' : selfReducibilityPrefix Λ (i.1 + 1)) :
    (prefixModel P Λ i hne).incompat γ γ' ↔ P.incompat γ.1 γ'.1 := by
  simp [PolymerModel.incompat_iff, prefixModel, Subtype.ext_iff]

@[simp]
lemma prefixModel_weight (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m) (i : Fin m)
    (hne : (selfReducibilityPrefix Λ (i.1 + 1)).Nonempty)
    (γ : selfReducibilityPrefix Λ (i.1 + 1)) :
    (prefixModel P Λ i hne).weight γ = P.weight γ.1 := by rfl

/-- `Fin m` clique cover on `prefixModel P Λ i hne` obtained by keeping cliques `j ≤ i` and
setting cliques `j > i` to `∅` (`appendix.tex:637`). -/
def prefixCover (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m) (i : Fin m)
    (hne : (selfReducibilityPrefix Λ (i.1 + 1)).Nonempty) :
    CliqueCover (prefixModel P Λ i hne) m where
  pos := Λ.pos
  clique j := if j.1 ≤ i.1 then {γ | γ.1 ∈ Λ.clique j} else ∅
  isClique j := by
    rw [isPolymerClique_iff]
    intro γ hγ γ' hγ'
    split_ifs at hγ hγ' with hj
    · exact (prefixModel_incompat P Λ i hne γ γ').mpr
        (isPolymerClique_iff.mp (Λ.isClique j) γ.1 hγ γ'.1 hγ')
    · exact False.elim hγ
  cover γ := by
    let x : C := γ.1
    have hx : x ∈ selfReducibilityPrefix Λ (i.1 + 1) := γ.2
    rw [selfReducibilityPrefix_def] at hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    by_cases hlt : j.1 < i.1 + 1
    · simp only [hlt, ↓reduceIte] at hj
      exact ⟨j, by simp only [Nat.lt_succ_iff.mp hlt, ↓reduceIte]; exact hj⟩
    · simp only [hlt, ↓reduceIte] at hj
      exact False.elim hj

lemma prefixCover_clique_def (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m) (i : Fin m)
    (hne : (selfReducibilityPrefix Λ (i.1 + 1)).Nonempty) (j : Fin m) :
    (prefixCover P Λ i hne).clique j =
      if j.1 ≤ i.1 then {γ | γ.1 ∈ Λ.clique j} else ∅ := by rfl

/-- Equivalence between `PolymerFamily (prefixModel P Λ i hne)` and
`RestrictedFamily P (selfReducibilityPrefix Λ (i.1 + 1))`. -/
noncomputable def prefixPolymerEquiv (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    (i : Fin m) (hne : (selfReducibilityPrefix Λ (i.1 + 1)).Nonempty) :
    PolymerFamily (prefixModel P Λ i hne) ≃
      RestrictedFamily P (selfReducibilityPrefix Λ (i.1 + 1)) where
  toFun Γ := ⟨Γ.val.map (Function.Embedding.subtype _),
    isPolymerFamily_iff.mpr fun a ha b hb hab ↦ by
      simp only [Finset.mem_map, Function.Embedding.coe_subtype] at ha hb
      rcases ha with ⟨γ₁, hγ₁, rfl⟩
      rcases hb with ⟨γ₂, hγ₂, rfl⟩
      rw [← prefixModel_incompat P Λ i hne]
      exact isPolymerFamily_iff.mp Γ.prop γ₁ hγ₁ γ₂ hγ₂ fun h ↦ hab (congrArg Subtype.val h),
    fun x hx ↦ by
      simp only [Finset.mem_coe, Finset.mem_map, Function.Embedding.coe_subtype] at hx
      rcases hx with ⟨γ, _, rfl⟩
      exact γ.2⟩
  invFun Δ := by
    classical
    refine ⟨Δ.val.subtype (· ∈ selfReducibilityPrefix Λ (i.1 + 1)),
      isPolymerFamily_iff.mpr fun a ha b hb hab ↦ ?_⟩
    simp only [Finset.mem_subtype, prefixModel_incompat] at ha hb ⊢
    exact isPolymerFamily_iff.mp Δ.isFamily a.1 ha b.1 hb fun h ↦ hab (Subtype.ext h)
  left_inv Γ := by
    classical
    ext x
    simp only [Finset.mem_subtype, Finset.mem_map, Function.Embedding.coe_subtype]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ Subtype.ext hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  right_inv Δ := by
    classical
    ext x
    simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, Δ.subset hx⟩, hx, rfl⟩⟩

@[simp]
lemma prefixPolymerEquiv_apply_val (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m) (i : Fin m)
    (hne : (selfReducibilityPrefix Λ (i.1 + 1)).Nonempty)
    (Γ : PolymerFamily (prefixModel P Λ i hne)) :
    (prefixPolymerEquiv P Λ i hne Γ).val = Γ.val.map (Function.Embedding.subtype _) := by rfl

/-- Equivalence between `RestrictedFamily P (Λ.clique j)` and
`RestrictedFamily (prefixModel P Λ i hne) ((prefixCover P Λ i hne).clique j)` when `j.1 ≤ i.1`. -/
noncomputable def prefixCliqueEquiv (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    (i : Fin m) (hne : (selfReducibilityPrefix Λ (i.1 + 1)).Nonempty)
    (j : Fin m) (hj : j.1 ≤ i.1) :
    RestrictedFamily P (Λ.clique j) ≃
      RestrictedFamily (prefixModel P Λ i hne) ((prefixCover P Λ i hne).clique j) where
  toFun Γ := by
    classical
    refine ⟨Γ.val.subtype (· ∈ selfReducibilityPrefix Λ (i.1 + 1)),
      isPolymerFamily_iff.mpr fun a ha b hb hab ↦ ?_, ?_⟩
    · simp only [Finset.mem_subtype, prefixModel_incompat] at ha hb ⊢
      exact isPolymerFamily_iff.mp Γ.isFamily a.1 ha b.1 hb fun h ↦ hab (Subtype.ext h)
    · intro γ hγ
      simp only [Finset.mem_coe, Finset.mem_subtype] at hγ
      rw [prefixCover_clique_def]
      simp only [hj, ↓reduceIte]
      exact Γ.subset hγ
  invFun Δ := ⟨Δ.val.map (Function.Embedding.subtype _),
    isPolymerFamily_iff.mpr fun a ha b hb hab ↦ by
      simp only [Finset.mem_map, Function.Embedding.coe_subtype] at ha hb
      rcases ha with ⟨γ₁, hγ₁, rfl⟩
      rcases hb with ⟨γ₂, hγ₂, rfl⟩
      rw [← prefixModel_incompat P Λ i hne]
      exact isPolymerFamily_iff.mp Δ.isFamily γ₁ hγ₁ γ₂ hγ₂ fun h ↦ hab (congrArg Subtype.val h),
    fun x hx ↦ by
      simp only [Finset.mem_coe, Finset.mem_map, Function.Embedding.coe_subtype] at hx
      rcases hx with ⟨γ, hγ, rfl⟩
      have hcl := Δ.subset hγ
      rw [prefixCover_clique_def] at hcl
      simp only [hj, ↓reduceIte] at hcl
      exact hcl⟩
  left_inv Γ := by
    classical
    ext x
    simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype]
    refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, ?_⟩, hx, rfl⟩⟩
    rw [selfReducibilityPrefix_def]
    exact Set.mem_iUnion.mpr ⟨j, by simp only [Nat.lt_succ_of_le hj, ↓reduceIte]; exact Γ.subset hx⟩
  right_inv Δ := by
    classical
    ext x
    simp only [Finset.mem_subtype, Finset.mem_map, Function.Embedding.coe_subtype]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ Subtype.ext hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

private lemma prod_subtype_weight_eq (P : PolymerModel C) (s : Finset C)
    (p : C → Prop) [DecidablePred p] (hp : ∀ γ ∈ s, p γ) :
    ∏ x ∈ s.subtype p, P.weight x.1 = ∏ x ∈ s, P.weight x :=
  Finset.prod_bij (fun x _ ↦ x.1) (fun _ hx ↦ Finset.mem_subtype.mp hx)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun γ hγ ↦ ⟨⟨γ, hp γ hγ⟩, Finset.mem_subtype.mpr hγ, rfl⟩) fun _ _ ↦ rfl

private lemma gibbsMeasure_prefixModel_map (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    (i : Fin m) (hne : (selfReducibilityPrefix Λ (i.1 + 1)).Nonempty) :
    (gibbsMeasure (prefixModel P Λ i hne)).map (prefixPolymerEquiv P Λ i hne) =
      restrictedGibbsMeasure P (selfReducibilityPrefix Λ (i.1 + 1)) := by
  let _ : Countable C := P.countable
  let e := prefixPolymerEquiv P Λ i hne
  have he_meas : Measurable e := measurable_of_countable e
  have hZ :
      partitionFunction (prefixModel P Λ i hne) =
        restrictedPartitionFunction P (selfReducibilityPrefix Λ (i.1 + 1)) := by
    rw [partitionFunction_def, restrictedPartitionFunction_def, ← e.tsum_eq]
    refine tsum_congr fun Γ ↦ ?_
    simp only [familyWeight_def, RestrictedFamily.toPolymerFamily_val, e,
      prefixPolymerEquiv_apply_val, Finset.prod_map, Function.Embedding.coe_subtype,
      prefixModel_weight]
  rw [gibbsMeasure_def, restrictedGibbsMeasure_def, PMF.toMeasure_map _ _ he_meas]
  congr 1
  ext Δ
  rw [PMF.map_apply, tsum_eq_single (e.symm Δ)]
  · rw [e.apply_symm_apply]
    simp only [↓reduceIte, gibbsPMF_apply, restrictedGibbsPMF_apply, hZ]
    congr 2
    have hwt :
        familyWeight (prefixModel P Λ i hne) (e.symm Δ) =
          familyWeight P Δ.toPolymerFamily := by
      have heq :
          familyWeight P (e (e.symm Δ)).toPolymerFamily =
            familyWeight (prefixModel P Λ i hne) (e.symm Δ) := by
        simp only [familyWeight_def, RestrictedFamily.toPolymerFamily_val, e,
          prefixPolymerEquiv_apply_val, Finset.prod_map, Function.Embedding.coe_subtype,
          prefixModel_weight]
      simpa only [e.apply_symm_apply Δ] using heq.symm
    exact hwt
  · intro Γ hΓ
    have hneq : Δ ≠ e Γ := fun h ↦ hΓ (e.eq_symm_apply.mpr h.symm)
    simp only [hneq, ↓reduceIte]

/-- `zMax` does not increase on `prefixCover`. -/
theorem zMax_prefixCover_le (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m) (i : Fin m)
    (hne : (selfReducibilityPrefix Λ (i.1 + 1)).Nonempty) :
    zMax (prefixModel P Λ i hne) (prefixCover P Λ i hne) ≤ zMax P Λ := by
  rw [zMax_def]
  refine Finset.sup'_le _ _ fun j _ ↦ ?_
  by_cases hj : j.1 ≤ i.1
  · have hpart :
        restrictedPartitionFunction (prefixModel P Λ i hne)
            ((prefixCover P Λ i hne).clique j) =
          restrictedPartitionFunction P (Λ.clique j) := by
      rw [restrictedPartitionFunction_def, restrictedPartitionFunction_def,
        ← (prefixCliqueEquiv P Λ i hne j hj).tsum_eq]
      refine tsum_congr fun Γ ↦ ?_
      classical
      simp only [familyWeight_def, RestrictedFamily.toPolymerFamily_val, prefixCliqueEquiv,
        Equiv.coe_fn_mk, prefixModel_weight]
      refine prod_subtype_weight_eq P Γ.val _ fun γ hγ ↦ ?_
      rw [selfReducibilityPrefix_def]
      exact Set.mem_iUnion.mpr ⟨j, by
        simp only [Nat.lt_succ_of_le hj, ↓reduceIte]; exact Γ.subset hγ⟩
    rw [hpart]
    exact le_zMax P Λ j
  · have hemp : (prefixCover P Λ i hne).clique j = ∅ := by
      rw [prefixCover_clique_def]
      simp only [hj, ↓reduceIte]
    rw [hemp, restrictedPartitionFunction_empty]
    exact one_le_zMax P Λ

/-- `SatisfiesPMC` is preserved by `prefixModel` with `fun γ ↦ f γ.1`. -/
theorem prefixModel_satisfiesPMC {P : PolymerModel C} {m : ℕ} (Λ : CliqueCover P m) {f : C → ℝ}
    (hf : SatisfiesPMC P f) (i : Fin m) (hne : (selfReducibilityPrefix Λ (i.1 + 1)).Nonempty) :
    SatisfiesPMC (prefixModel P Λ i hne) (fun γ ↦ f γ.1) := by
  rcases satisfiesPMC_iff.mp hf with ⟨hf_pos, hf_sum⟩
  rw [satisfiesPMC_iff]
  refine ⟨fun γ ↦ hf_pos γ.1, fun γ ↦ ?_⟩
  let ι :
      {γ' : selfReducibilityPrefix Λ (i.1 + 1) //
          (prefixModel P Λ i hne).incompat γ' γ ∧ γ' ≠ γ} →
        {γ' : C // P.incompat γ' γ.1 ∧ γ' ≠ γ.1} :=
    fun γ' ↦ ⟨γ'.1.1, (prefixModel_incompat P Λ i hne γ'.1 γ).mp γ'.2.1,
      fun h ↦ γ'.2.2 (Subtype.ext h)⟩
  have hι_inj : Function.Injective ι := fun a b h ↦ by
    have hval : a.1.1 = b.1.1 :=
      congrArg (fun x : {γ' : C // P.incompat γ' γ.1 ∧ γ' ≠ γ.1} ↦ x.1) h
    exact Subtype.ext (Subtype.ext hval)
  have hterm :
      (fun γ' : {γ' : selfReducibilityPrefix Λ (i.1 + 1) //
          (prefixModel P Λ i hne).incompat γ' γ ∧ γ' ≠ γ} ↦
        f γ'.1.1 * ((prefixModel P Λ i hne).weight γ'.1 /
          (1 + (prefixModel P Λ i hne).weight γ'.1))) =
      (fun γ' : {γ' : C // P.incompat γ' γ.1 ∧ γ' ≠ γ.1} ↦
        f γ'.1 * (P.weight γ'.1 / (1 + P.weight γ'.1))) ∘ ι := by
    ext γ'
    simp [ι]
  have hnn : ∀ γ' : {γ' : C // P.incompat γ' γ.1 ∧ γ' ≠ γ.1},
      0 ≤ f γ'.1 * (P.weight γ'.1 / (1 + P.weight γ'.1)) := fun γ' ↦
    mul_nonneg (hf_pos γ'.1).le
      (div_nonneg (P.weight_pos γ'.1).le (by linarith [P.weight_pos γ'.1]))
  rw [hterm]
  exact ⟨(hf_sum γ.1).1.comp_injective hι_inj,
    (tsum_comp_le_tsum_of_inj (hf_sum γ.1).1 hnn hι_inj).trans (hf_sum γ.1).2⟩

/-- Inner clique sampler restricted to `prefixModel P Λ i hne`: transports `innerSampler j` via
`prefixCliqueEquiv` on cliques `j ≤ i` and outputs `∅` for `j > i`. -/
noncomputable def prefixInnerSampler (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    {ΩStep : Type*} (innerSampler : ∀ j : Fin m, ΩStep → RestrictedFamily P (Λ.clique j))
    (i : Fin m) (hne : (selfReducibilityPrefix Λ (i.1 + 1)).Nonempty) :
    ∀ j : Fin m, ΩStep →
      RestrictedFamily (prefixModel P Λ i hne) ((prefixCover P Λ i hne).clique j) :=
  fun j x ↦ if hj : j.1 ≤ i.1 then prefixCliqueEquiv P Λ i hne j hj (innerSampler j x)
    else
      ⟨∅, isPolymerFamily_iff.mpr fun _ h ↦ False.elim (Finset.notMem_empty _ h),
        fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩

private lemma prefixInnerSampler_of_le (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    {ΩStep : Type*} (innerSampler : ∀ j : Fin m, ΩStep → RestrictedFamily P (Λ.clique j))
    (i : Fin m) (hne : (selfReducibilityPrefix Λ (i.1 + 1)).Nonempty)
    {j : Fin m} (hj : j.1 ≤ i.1) (x : ΩStep) :
    prefixInnerSampler P Λ innerSampler i hne j x =
      prefixCliqueEquiv P Λ i hne j hj (innerSampler j x) := by
  simp only [prefixInnerSampler, hj, ↓reduceDIte]

private lemma prefixInnerSampler_of_gt (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    {ΩStep : Type*} (innerSampler : ∀ j : Fin m, ΩStep → RestrictedFamily P (Λ.clique j))
    (i : Fin m) (hne : (selfReducibilityPrefix Λ (i.1 + 1)).Nonempty)
    {j : Fin m} (hj : ¬ j.1 ≤ i.1) (x : ΩStep) :
    prefixInnerSampler P Λ innerSampler i hne j x = ∅ := by
  ext1
  simp only [prefixInnerSampler, hj, ↓reduceDIte, empty_restrictedFamily_val]

private noncomputable def prefixOracleOps (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    {ΩStep : Type*} [MeasurableSpace ΩStep] (ops : PolymerOracleAlg P Λ ΩStep)
    (i : Fin m) (hne : (selfReducibilityPrefix Λ (i.1 + 1)).Nonempty) :
    PolymerOracleAlg (prefixModel P Λ i hne) (prefixCover P Λ i hne) ΩStep where
  stepMeasure := ops.stepMeasure
  stepMeasure_prob := ops.stepMeasure_prob
  drawClique := ops.drawClique
  drawClique_law := ops.drawClique_law
  primTime := ops.primTime
  primTime_poly := ops.primTime_poly

/-- Single `steps`-step clique-dynamics output on `prefixModel P Λ i hne`, transported to
`RestrictedFamily P (selfReducibilityPrefix Λ (i.1 + 1))`, or `∅` when the prefix is empty. -/
noncomputable def prefixChainOut (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    {ΩStep : Type*} [MeasurableSpace ΩStep] (ops : PolymerOracleAlg P Λ ΩStep)
    (innerSampler : ∀ j : Fin m, ΩStep → RestrictedFamily P (Λ.clique j))
    (steps : ℕ) (i : Fin m) (ω : ℕ → ΩStep × ΩStep) :
    RestrictedFamily P (selfReducibilityPrefix Λ (i.1 + 1)) :=
  let _ := Classical.propDecidable ((selfReducibilityPrefix Λ (i.1 + 1)).Nonempty)
  if hne : (selfReducibilityPrefix Λ (i.1 + 1)).Nonempty then
    prefixPolymerEquiv P Λ i hne
      (randomizedChain (fun _ ↦ (∅ : PolymerFamily (prefixModel P Λ i hne)))
        (cliqueAlgStep (prefixModel P Λ i hne) (prefixCover P Λ i hne)
          (prefixInnerSampler P Λ innerSampler i hne) ops.drawClique) ω steps)
  else ∅

private lemma prefixChainOut_of_nonempty (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    {ΩStep : Type*} [MeasurableSpace ΩStep] (ops : PolymerOracleAlg P Λ ΩStep)
    (innerSampler : ∀ j : Fin m, ΩStep → RestrictedFamily P (Λ.clique j))
    (steps : ℕ) {i : Fin m} (hne : (selfReducibilityPrefix Λ (i.1 + 1)).Nonempty)
    (ω : ℕ → ΩStep × ΩStep) :
    prefixChainOut P Λ ops innerSampler steps i ω =
      prefixPolymerEquiv P Λ i hne
        (randomizedChain (fun _ ↦ (∅ : PolymerFamily (prefixModel P Λ i hne)))
          (cliqueAlgStep (prefixModel P Λ i hne) (prefixCover P Λ i hne)
            (prefixInnerSampler P Λ innerSampler i hne) ops.drawClique) ω steps) := by
  dsimp only [prefixChainOut]
  simp only [hne, ↓reduceDIte]

private lemma prefixChainOut_of_not_nonempty (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    {ΩStep : Type*} [MeasurableSpace ΩStep] (ops : PolymerOracleAlg P Λ ΩStep)
    (innerSampler : ∀ j : Fin m, ΩStep → RestrictedFamily P (Λ.clique j))
    (steps : ℕ) {i : Fin m} (hne : ¬ (selfReducibilityPrefix Λ (i.1 + 1)).Nonempty)
    (ω : ℕ → ΩStep × ΩStep) :
    prefixChainOut P Λ ops innerSampler steps i ω = ∅ := by
  dsimp only [prefixChainOut]
  simp only [hne, ↓reduceDIte]

/-- Explicit `ProbAlg` implementing `algo:appx_prt` (`algorithmic.tex:148-161`) on tape space
`(Fin m × ℕ) → (ℕ → ΩStep × ΩStep)` using `s = ⌈1 + 125 * max 1 Z * m / ε^2⌉` independent
chain runs of length `cliqueDynamicsStepCount m (max 1 Z) A (ε / (5 * max 1 Z * m))` for
each prefix `i : Fin m`. -/
noncomputable def approxPartitionAlg (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    {ΩStep : Type*} [MeasurableSpace ΩStep] (ops : PolymerOracleAlg P Λ ΩStep)
    (innerSampler : ∀ i : Fin m, ΩStep → RestrictedFamily P (Λ.clique i))
    (stepTime : ℕ) (Z : ℝ) (A : ℕ) :
    Computability.ProbAlg {ε : ℝ // 0 < ε ∧ ε ≤ 1}
      ((Fin m × ℕ) → (ℕ → ΩStep × ΩStep)) ℝ where
  out ε ω :=
    let s := Nat.ceil (1 + 125 * max 1 Z * (m : ℝ) / ε.1 ^ 2)
    let εs := ε.1 / (5 * max 1 Z * (m : ℝ))
    let t := cliqueDynamicsStepCount m (max 1 Z) A εs
    approxPartitionEstimator P Λ
      (fun i (j : Fin s) ω' ↦ prefixChainOut P Λ ops innerSampler t i (ω' (i, j.1))) ω
  time ε _ :=
    let s := Nat.ceil (1 + 125 * max 1 Z * (m : ℝ) / ε.1 ^ 2)
    let εs := ε.1 / (5 * max 1 Z * (m : ℝ))
    let t := cliqueDynamicsStepCount m (max 1 Z) A εs
    m * s * (t * stepTime + (m + 2) * ops.primTime)

lemma approxPartitionAlg_out (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    {ΩStep : Type*} [MeasurableSpace ΩStep] (ops : PolymerOracleAlg P Λ ΩStep)
    (innerSampler : ∀ i : Fin m, ΩStep → RestrictedFamily P (Λ.clique i))
    (stepTime : ℕ) (Z : ℝ) (A : ℕ) (ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1})
    (ω : (Fin m × ℕ) → (ℕ → ΩStep × ΩStep)) :
    (approxPartitionAlg P Λ ops innerSampler stepTime Z A).out ε ω =
      let s := Nat.ceil (1 + 125 * max 1 Z * (m : ℝ) / ε.1 ^ 2)
      let t := cliqueDynamicsStepCount m (max 1 Z) A (ε.1 / (5 * max 1 Z * (m : ℝ)))
      approxPartitionEstimator P Λ
        (fun i (j : Fin s) ω' ↦ prefixChainOut P Λ ops innerSampler t i (ω' (i, j.1))) ω := by rfl

@[simp]
lemma approxPartitionAlg_time (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    {ΩStep : Type*} [MeasurableSpace ΩStep] (ops : PolymerOracleAlg P Λ ΩStep)
    (innerSampler : ∀ i : Fin m, ΩStep → RestrictedFamily P (Λ.clique i))
    (stepTime : ℕ) (Z : ℝ) (A : ℕ) (ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1})
    (ω : (Fin m × ℕ) → (ℕ → ΩStep × ΩStep)) :
    (approxPartitionAlg P Λ ops innerSampler stepTime Z A).time ε ω =
      let s := Nat.ceil (1 + 125 * max 1 Z * (m : ℝ) / ε.1 ^ 2)
      let t := cliqueDynamicsStepCount m (max 1 Z) A (ε.1 / (5 * max 1 Z * (m : ℝ)))
      m * s * (t * stepTime + (m + 2) * ops.primTime) := by rfl

private lemma measurable_prefixChainOut (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    {ΩStep : Type*} [MeasurableSpace ΩStep] (ops : PolymerOracleAlg P Λ ΩStep)
    {innerSampler : ∀ i : Fin m, ΩStep → RestrictedFamily P (Λ.clique i)}
    (hdraw : Measurable ops.drawClique) (hinner : ∀ i, Measurable (innerSampler i))
    (steps : ℕ) (i : Fin m) :
    Measurable (prefixChainOut P Λ ops innerSampler steps i) := by
  let _ : Countable C := P.countable
  by_cases hne : (selfReducibilityPrefix Λ (i.1 + 1)).Nonempty
  · have heq :
        prefixChainOut P Λ ops innerSampler steps i =
          prefixPolymerEquiv P Λ i hne ∘
            (fun ω ↦ randomizedChain (fun _ ↦ (∅ : PolymerFamily (prefixModel P Λ i hne)))
              (cliqueAlgStep (prefixModel P Λ i hne) (prefixCover P Λ i hne)
                (prefixInnerSampler P Λ innerSampler i hne) ops.drawClique) ω steps) := by
      funext ω
      exact prefixChainOut_of_nonempty P Λ ops innerSampler steps hne ω
    rw [heq]
    refine (measurable_of_countable _).comp ?_
    refine (measurable_pi_apply steps).comp ?_
    refine measurable_randomizedChain measurable_const
      (measurable_uncurry_cliqueAlgStep (prefixModel P Λ i hne) (prefixCover P Λ i hne) hdraw ?_)
    intro j
    by_cases hj : j.1 ≤ i.1
    · have hjeq : prefixInnerSampler P Λ innerSampler i hne j =
          prefixCliqueEquiv P Λ i hne j hj ∘ innerSampler j := by
        funext x
        exact prefixInnerSampler_of_le P Λ innerSampler i hne hj x
      rw [hjeq]
      exact (measurable_of_countable _).comp (hinner j)
    · have hjeq : prefixInnerSampler P Λ innerSampler i hne j = fun _ ↦ ∅ := by
        funext x
        exact prefixInnerSampler_of_gt P Λ innerSampler i hne hj x
      rw [hjeq]
      exact measurable_const
  · have heq : prefixChainOut P Λ ops innerSampler steps i = fun _ ↦ ∅ := by
      funext ω
      exact prefixChainOut_of_not_nonempty P Λ ops innerSampler steps hne ω
    rw [heq]
    exact measurable_const

/-- Measurability of `(approxPartitionAlg ...).out ε` when `ops.drawClique` and `innerSampler`
are measurable. -/
theorem measurable_approxPartitionAlg_out (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    {ΩStep : Type*} [MeasurableSpace ΩStep] (ops : PolymerOracleAlg P Λ ΩStep)
    {innerSampler : ∀ i : Fin m, ΩStep → RestrictedFamily P (Λ.clique i)}
    (hdraw : Measurable ops.drawClique) (hinner : ∀ i, Measurable (innerSampler i))
    (stepTime : ℕ) (Z : ℝ) (A : ℕ) (ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1}) :
    Measurable ((approxPartitionAlg P Λ ops innerSampler stepTime Z A).out ε) := by
  have heq :
      (approxPartitionAlg P Λ ops innerSampler stepTime Z A).out ε =
        let s := Nat.ceil (1 + 125 * max 1 Z * (m : ℝ) / ε.1 ^ 2)
        let t := cliqueDynamicsStepCount m (max 1 Z) A (ε.1 / (5 * max 1 Z * (m : ℝ)))
        approxPartitionEstimator P Λ
          (fun i (j : Fin s) ω' ↦ prefixChainOut P Λ ops innerSampler t i (ω' (i, j.1))) := by
    funext ω
    exact approxPartitionAlg_out P Λ ops innerSampler stepTime Z A ε ω
  rw [heq]
  refine measurable_approxPartitionEstimator P Λ fun i j ↦ ?_
  exact (measurable_prefixChainOut P Λ ops hdraw hinner _ i).comp
    (measurable_pi_apply (i, j.1))

/-- Explicit self-reducibility randomized approximation theorem (`thm:appx_partition_function`). -/
theorem appx_partition_function_explicit (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    {f : C → ℝ} (hf : SatisfiesPMC P f) {ΩStep : Type*} [MeasurableSpace ΩStep]
    (ops : PolymerOracleAlg P Λ ΩStep)
    (innerSampler : ∀ i : Fin m, ΩStep → RestrictedFamily P (Λ.clique i))
    (hinner_law : ∀ i, Measure.map (innerSampler i) ops.stepMeasure =
      restrictedGibbsMeasure P (Λ.clique i))
    {Z : ℝ} {A : ℕ} (hz : zMax P Λ ≤ Z)
    (hf_bnd : ∀ γ, Real.exp (-(A : ℝ)) ≤ f γ ∧ f γ ≤ Real.exp (A : ℝ))
    (stepTime : ℕ) (ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1}) :
    let μ := Measure.infinitePi
      (fun _ : Fin m × ℕ ↦ Measure.infinitePi (fun _ : ℕ ↦ ops.stepMeasure.prod ops.stepMeasure))
    IsRandEpsApprox μ
      ((approxPartitionAlg P Λ ops innerSampler stepTime Z A).out ε)
      (partitionFunction P) ε.1 := by
  intro μ
  let _ : Countable C := P.countable
  let _ : IsProbabilityMeasure ops.stepMeasure := ops.stepMeasure_prob
  let μ0 : Measure (ℕ → ΩStep × ΩStep) :=
    Measure.infinitePi (fun _ : ℕ ↦ ops.stepMeasure.prod ops.stepMeasure)
  let s : ℕ := Nat.ceil (1 + 125 * max 1 Z * (m : ℝ) / ε.1 ^ 2)
  let εs : ℝ := ε.1 / (5 * max 1 Z * (m : ℝ))
  let t : ℕ := cliqueDynamicsStepCount m (max 1 Z) A εs
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr Λ.pos
  have hm_ge : (1 : ℝ) ≤ m := by exact_mod_cast Λ.pos
  have hzM_ge := one_le_zMax P Λ
  have hZ1_ge : 1 ≤ max 1 Z := le_max_left _ _
  have hZ_le : zMax P Λ ≤ max 1 Z := hz.trans (le_max_right _ _)
  have hεs_mem : εs ∈ Set.Ioc 0 1 := ⟨div_pos ε.2.1 (by positivity), by
    have hden : 5 ≤ 5 * max 1 Z * (m : ℝ) := by nlinarith
    exact (div_le_one (by positivity)).mpr (ε.2.2.trans (by linarith))⟩
  have hinner_prefix : ∀ (i : Fin m) (hne : (selfReducibilityPrefix Λ (i.1 + 1)).Nonempty)
      (j : Fin m), Measure.map (prefixInnerSampler P Λ innerSampler i hne j) ops.stepMeasure =
        restrictedGibbsMeasure (prefixModel P Λ i hne) ((prefixCover P Λ i hne).clique j) := by
    intro i hne j
    by_cases hj : j.1 ≤ i.1
    · let e := prefixCliqueEquiv P Λ i hne j hj
      have he_meas : Measurable e := measurable_of_countable e
      have hcomp : prefixInnerSampler P Λ innerSampler i hne j = e ∘ innerSampler j := by
        funext x
        exact prefixInnerSampler_of_le P Λ innerSampler i hne hj x
      rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable he_meas.aemeasurable
        (aemeasurable_innerSampler_of_law P (Λ.clique j) (hinner_law j)), hinner_law j,
        restrictedGibbsMeasure_def, restrictedGibbsMeasure_def, PMF.toMeasure_map _ _ he_meas]
      congr 1
      ext Δ
      rw [PMF.map_apply, tsum_eq_single (e.symm Δ)]
      · rw [e.apply_symm_apply]
        simp only [↓reduceIte, restrictedGibbsPMF_apply]
        have hpart :
            restrictedPartitionFunction (prefixModel P Λ i hne)
                ((prefixCover P Λ i hne).clique j) =
              restrictedPartitionFunction P (Λ.clique j) := by
          rw [restrictedPartitionFunction_def, restrictedPartitionFunction_def, ← e.tsum_eq]
          refine tsum_congr fun Γ ↦ ?_
          classical
          simp only [familyWeight_def, RestrictedFamily.toPolymerFamily_val, e, prefixCliqueEquiv,
            Equiv.coe_fn_mk, prefixModel_weight]
          refine prod_subtype_weight_eq P Γ.val _ fun γ hγ ↦ ?_
          rw [selfReducibilityPrefix_def]
          exact Set.mem_iUnion.mpr ⟨j, by
            simp only [Nat.lt_succ_of_le hj, ↓reduceIte]; exact Γ.subset hγ⟩
        have hwt :
            familyWeight P (e.symm Δ).toPolymerFamily =
              familyWeight (prefixModel P Λ i hne) Δ.toPolymerFamily := by
          have hwt0 :
              familyWeight (prefixModel P Λ i hne) (e (e.symm Δ)).toPolymerFamily =
                familyWeight P (e.symm Δ).toPolymerFamily := by
            classical
            simp only [familyWeight_def, RestrictedFamily.toPolymerFamily_val, e, prefixCliqueEquiv,
              Equiv.coe_fn_mk, prefixModel_weight]
            refine prod_subtype_weight_eq P (e.symm Δ).val _ fun γ hγ ↦ ?_
            rw [selfReducibilityPrefix_def]
            exact Set.mem_iUnion.mpr ⟨j, by
              simp only [Nat.lt_succ_of_le hj, ↓reduceIte]; exact (e.symm Δ).subset hγ⟩
          simpa only [e.apply_symm_apply Δ] using hwt0.symm
        rw [hpart, hwt]
      · intro Γ hΓ
        have hneq : Δ ≠ e Γ := fun h ↦ hΓ (e.eq_symm_apply.mpr h.symm)
        simp only [hneq, ↓reduceIte]
    · have hemp : (prefixCover P Λ i hne).clique j = ∅ := by
        rw [prefixCover_clique_def]
        simp only [hj, ↓reduceIte]
      refine Measure.ext_of_singleton fun Γ ↦ ?_
      have huniq : ∀ Δ : RestrictedFamily (prefixModel P Λ i hne)
          ((prefixCover P Λ i hne).clique j), Δ = ∅ := fun Δ ↦ by
        ext1
        have hsub : (Δ.val : Set (selfReducibilityPrefix Λ (i.1 + 1))) ⊆ ∅ :=
          hemp ▸ Δ.subset
        rwa [Set.subset_empty_iff, Finset.coe_eq_empty] at hsub
      have hΓ0 : Γ = ∅ := huniq Γ
      subst hΓ0
      have heq_const : prefixInnerSampler P Λ innerSampler i hne j = fun _ ↦ ∅ := by
        funext x
        exact prefixInnerSampler_of_gt P Λ innerSampler i hne hj x
      have hpre : (prefixInnerSampler P Λ innerSampler i hne j) ⁻¹' {∅} = Set.univ := by
        ext x; simp [heq_const]
      have hs_univ : {(∅ : RestrictedFamily (prefixModel P Λ i hne)
          ((prefixCover P Λ i hne).clique j))} = Set.univ := by
        ext Δ; simp [huniq Δ]
      rw [Measure.map_apply (heq_const ▸ measurable_const) (measurableSet_singleton _),
        hpre, measure_univ, hs_univ, measure_univ]
  have hsingle_tv : ∀ i : Fin m,
      probTvDist (restrictedGibbsMeasure P (selfReducibilityPrefix Λ (i.1 + 1)))
        (Measure.map (prefixChainOut P Λ ops innerSampler t i) μ0) ≤ εs := fun i ↦ by
    classical
    by_cases hne : (selfReducibilityPrefix Λ (i.1 + 1)).Nonempty
    · have hout_eq :
          prefixChainOut P Λ ops innerSampler t i =
            prefixPolymerEquiv P Λ i hne ∘
              (cliqueDynamicsAlg (prefixModel P Λ i hne) (prefixCover P Λ i hne)
                (prefixOracleOps P Λ ops i hne)
                (prefixInnerSampler P Λ innerSampler i hne)
                (fun _ ↦ t) 0).out ε := by
        funext ω
        rw [Function.comp_apply, cliqueDynamicsAlg_out, prefixChainOut_of_nonempty _ _ _ _ _ hne]
        rfl
      have hmap_inner :=
        cliqueDynamicsAlg_map_eq (prefixModel P Λ i hne) (prefixCover P Λ i hne)
          (prefixOracleOps P Λ ops i hne) (prefixInnerSampler P Λ innerSampler i hne)
          (hinner_prefix i hne) (fun _ ↦ t) 0 ε
      have halg_ae :=
        aemeasurable_cliqueDynamicsAlg_out (prefixModel P Λ i hne) (prefixCover P Λ i hne)
          (prefixOracleOps P Λ ops i hne) (prefixInnerSampler P Λ innerSampler i hne)
          (hinner_prefix i hne) (fun _ ↦ t) 0 ε
      have hmap_full :
          Measure.map (prefixChainOut P Λ ops innerSampler t i) μ0 =
            Measure.map (prefixPolymerEquiv P Λ i hne)
              (((cliqueDynamicsKernel (prefixModel P Λ i hne)
                (prefixCover P Λ i hne)) ^ t : Kernel _ _) ∅) := by
        have hμ0 :
            Measure.infinitePi (fun _ : ℕ ↦ (prefixOracleOps P Λ ops i hne).stepMeasure.prod
              (prefixOracleOps P Λ ops i hne).stepMeasure) = μ0 := rfl
        rw [hout_eq, ← AEMeasurable.map_map_of_aemeasurable
          (measurable_of_countable _).aemeasurable (hμ0 ▸ halg_ae), ← hμ0, hmap_inner]
      have htv_pre :
          probTvDist (gibbsMeasure (prefixModel P Λ i hne))
            (((cliqueDynamicsKernel (prefixModel P Λ i hne)
              (prefixCover P Λ i hne)) ^ t : Kernel _ _) ∅) ≤ εs := by
        rw [probTvDist_comm]
        exact isEpsApproxDist_iff.mp
          (markov_chain_mixing_isEpsApproxDist (prefixModel P Λ i hne)
            (prefixCover P Λ i hne) (prefixModel_satisfiesPMC Λ hf i hne)
            (Real.exp_pos (-(A : ℝ))) (fun γ ↦ hf_bnd γ.1) hεs_mem
            (cliqueDynamicsStepCount_ge_mixing_bound _ _
              ((zMax_prefixCover_le P Λ i hne).trans hZ_le) hεs_mem) ∅)
      rw [hmap_full, ← gibbsMeasure_prefixModel_map P Λ i hne]
      rw [probTvDist_eq_iSup_abs_measureReal_sub]
      refine ciSup_le fun E ↦ ?_
      rw [ciSup_pos (MeasurableSet.of_discrete)]
      have he_meas : Measurable (prefixPolymerEquiv P Λ i hne) := measurable_of_countable _
      let _ :
          IsProbabilityMeasure
            ((gibbsMeasure (prefixModel P Λ i hne)).map (prefixPolymerEquiv P Λ i hne)) :=
        (Measure.isProbabilityMeasure_map_iff he_meas.aemeasurable).mpr inferInstance
      let _ :
          IsProbabilityMeasure
            ((((cliqueDynamicsKernel (prefixModel P Λ i hne)
                (prefixCover P Λ i hne)) ^ t : Kernel _ _) ∅).map
              (prefixPolymerEquiv P Λ i hne)) :=
        (Measure.isProbabilityMeasure_map_iff he_meas.aemeasurable).mpr inferInstance
      rw [measureReal_def, Measure.map_apply he_meas MeasurableSet.of_discrete, ← measureReal_def,
        measureReal_def (Measure.map _ _), Measure.map_apply he_meas MeasurableSet.of_discrete,
        ← measureReal_def]
      exact (abs_measureReal_sub_le_probTvDist _ _ MeasurableSet.of_discrete).trans htv_pre
    · have hemp : selfReducibilityPrefix Λ (i.1 + 1) = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp hne
      have hout_eq :
          prefixChainOut P Λ ops innerSampler t i =
            fun _ ↦ (∅ : RestrictedFamily P (selfReducibilityPrefix Λ (i.1 + 1))) := by
        funext ω
        exact prefixChainOut_of_not_nonempty P Λ ops innerSampler t hne ω
      have huniq : ∀ Δ : RestrictedFamily P (selfReducibilityPrefix Λ (i.1 + 1)), Δ = ∅ :=
        fun Δ ↦ by
          ext1
          have hsub : (Δ.val : Set C) ⊆ ∅ := hemp ▸ Δ.subset
          rwa [Set.subset_empty_iff, Finset.coe_eq_empty] at hsub
      have hmeas_eq :
          Measure.map (prefixChainOut P Λ ops innerSampler t i) μ0 =
            restrictedGibbsMeasure P (selfReducibilityPrefix Λ (i.1 + 1)) := by
        refine Measure.ext_of_singleton fun Γ ↦ ?_
        have hΓ0 : Γ = ∅ := huniq Γ
        subst hΓ0
        have hpre : (prefixChainOut P Λ ops innerSampler t i) ⁻¹' {∅} = Set.univ := by
          ext ω; simp [hout_eq]
        have hs_univ : {(∅ : RestrictedFamily P (selfReducibilityPrefix Λ (i.1 + 1)))} =
            Set.univ := by
          ext Δ; simp [huniq Δ]
        rw [Measure.map_apply (hout_eq ▸ measurable_const) (measurableSet_singleton _), hpre,
          measure_univ, hs_univ, measure_univ]
      rw [hmeas_eq, probTvDist_self]
      exact div_nonneg ε.2.1.le (by positivity)
  let X : ∀ i : Fin m, Fin s →
      ((Fin m × ℕ) → (ℕ → ΩStep × ΩStep)) →
        RestrictedFamily P (selfReducibilityPrefix Λ (i.1 + 1)) :=
    fun i j ω ↦ prefixChainOut P Λ ops innerSampler t i (ω (i, j.1))
  have hsingle_ae : ∀ i : Fin m,
      AEMeasurable (prefixChainOut P Λ ops innerSampler t i) μ0 := by
    intro i
    by_cases hne : (selfReducibilityPrefix Λ (i.1 + 1)).Nonempty
    · have hout_eq :
          prefixChainOut P Λ ops innerSampler t i =
            prefixPolymerEquiv P Λ i hne ∘
              (cliqueDynamicsAlg (prefixModel P Λ i hne) (prefixCover P Λ i hne)
                (prefixOracleOps P Λ ops i hne)
                (prefixInnerSampler P Λ innerSampler i hne)
                (fun _ ↦ t) 0).out ε := by
        funext ω
        rw [Function.comp_apply, cliqueDynamicsAlg_out, prefixChainOut_of_nonempty _ _ _ _ _ hne]
        rfl
      rw [hout_eq]
      exact (measurable_of_countable _).comp_aemeasurable
        (aemeasurable_cliqueDynamicsAlg_out _ _ _ _ (hinner_prefix i hne) (fun _ ↦ t) 0 ε)
    · have hout_eq : prefixChainOut P Λ ops innerSampler t i = fun _ ↦ ∅ := by
        funext ω
        exact prefixChainOut_of_not_nonempty P Λ ops innerSampler t hne ω
      rw [hout_eq]
      exact measurable_const.aemeasurable
  have hX_meas : ∀ i j, AEMeasurable (X i j) μ := fun i j ↦
    (hsingle_ae i).comp_quasiMeasurePreserving
      (measurePreserving_eval_infinitePi _ (i, j.1)).quasiMeasurePreserving
  have hX_indep : iIndepFun (fun p : Fin m × Fin s ↦ X p.1 p.2) μ := by
    let emb : Fin m × Fin s → Fin m × ℕ := fun p ↦ (p.1, p.2.1)
    have hemb : Function.Injective emb := by
      rintro ⟨a1, ⟨a2, ha2⟩⟩ ⟨b1, ⟨b2, hb2⟩⟩ h
      simp only [emb, Prod.mk.injEq] at h
      exact Prod.ext h.1 (Fin.ext h.2)
    have hcoord : iIndepFun (fun q : Fin m × ℕ ↦ fun ω : (Fin m × ℕ) → _ ↦ ω q) μ :=
      iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
    have hpre := hcoord.precomp hemb
    refine hpre.comp₀ (fun p ↦ prefixChainOut P Λ ops innerSampler t p.1)
      (fun p ↦ (measurable_pi_apply (emb p)).aemeasurable) fun p ↦ ?_
    rw [Measure.infinitePi_map_eval]
    exact hsingle_ae p.1
  have hX_tv : ∀ i j,
      probTvDist (restrictedGibbsMeasure P (selfReducibilityPrefix Λ (i.1 + 1)))
        (Measure.map (X i j) μ) ≤ ε.1 / (5 * zMax P Λ * (m : ℝ)) := fun i j ↦ by
    have hmap_eq : Measure.map (X i j) μ =
        Measure.map (prefixChainOut P Λ ops innerSampler t i) μ0 := by
      have hmp : MeasurePreserving (Function.eval (i, j.1)) μ μ0 :=
        measurePreserving_eval_infinitePi (fun _ : Fin m × ℕ ↦ μ0) (i, j.1)
      have hcomp : X i j = prefixChainOut P Λ ops innerSampler t i ∘ Function.eval (i, j.1) := rfl
      rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable
        (by rw [hmp.map_eq]; exact hsingle_ae i) hmp.measurable.aemeasurable, hmp.map_eq]
    rw [hmap_eq]
    have hεs_le : εs ≤ ε.1 / (5 * zMax P Λ * (m : ℝ)) :=
      div_le_div_of_nonneg_left ε.2.1.le (by positivity)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ_le (by norm_num)) hm_pos.le)
    exact (hsingle_tv i).trans hεs_le
  have hs_le : 1 + 125 * zMax P Λ * (m : ℝ) / ε.1 ^ 2 ≤ (s : ℝ) := by
    have hle1 : 1 + 125 * zMax P Λ * (m : ℝ) / ε.1 ^ 2 ≤
        1 + 125 * max 1 Z * (m : ℝ) / ε.1 ^ 2 := by
      gcongr
    exact hle1.trans (Nat.le_ceil _)
  exact appx_algo P Λ ε.2 hs_le X hX_meas hX_indep hX_tv

/-- Shared uniform polynomial time bound for `approxPartitionAlg` and `truncApproxPartitionAlg`:
given polynomial bounds `pz`, `pf`, `pi`, `po`, yields a single polynomial in `m * ⌈1 / ε⌉`
bounding `m * ⌈1 + 125 * max 1 Z * m / ε^2⌉ * (cliqueDynamicsStepCount ... * stepTime +
(m + 2) * primTime)` uniformly across all instances. -/
lemma approxPartitionAlg_time_le_poly (pz pf pi po : Polynomial ℕ) :
    ∃ p : Polynomial ℕ, ∀ {m : ℕ}, 0 < m → ∀ {Z : ℝ} {A stepTime primTime : ℕ},
      Z ≤ ((pz.eval m : ℕ) : ℝ) → A ≤ pf.eval m →
      stepTime ≤ pi.eval m → primTime ≤ po.eval m →
      ∀ ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1},
        let s := Nat.ceil (1 + 125 * max 1 Z * (m : ℝ) / ε.1 ^ 2)
        let t := cliqueDynamicsStepCount m (max 1 Z) A (ε.1 / (5 * max 1 Z * (m : ℝ)))
        m * s * (t * stepTime + (m + 2) * primTime) ≤ p.eval (m * Nat.ceil (1 / ε.1)) := by
  let pz' : Polynomial ℕ := 1 + pz
  let p_s : Polynomial ℕ := Polynomial.C 2 + Polynomial.C 125 * pz' * Polynomial.X ^ 3
  let p_epsInv : Polynomial ℕ := Polynomial.C 5 * pz' * Polynomial.X ^ 2
  let p_base : Polynomial ℕ :=
    Polynomial.C 27 * Polynomial.X ^ 3 * pz' *
      (Polynomial.C 2 * Polynomial.X ^ 2 * pz' ^ 2 + Polynomial.C 2 * pf + Polynomial.C 2) ^ 2
  let p_t : Polynomial ℕ := p_base * p_epsInv
  let p_tot : Polynomial ℕ :=
    Polynomial.X * p_s * (p_t * pi + (Polynomial.X + Polynomial.C 2) * po)
  refine ⟨p_tot, fun {m} hm {Z A stepTime primTime} hz hA hstep hprim ε ↦ ?_⟩
  let K : ℕ := m * Nat.ceil (1 / ε.1)
  have ⟨hmK, hεK⟩ := le_mul_ceil_inv hm ε.2.1
  have hZ_nat : Nat.ceil (max 1 Z) ≤ pz'.eval K := by
    have h1 : Nat.ceil (max 1 Z) ≤ 1 + pz.eval m := by
      refine Nat.ceil_le.mpr ?_
      push_cast
      exact max_le (by exact_mod_cast Nat.le_add_right 1 (pz.eval m))
        (hz.trans (by exact_mod_cast Nat.le_add_left (pz.eval m) 1))
    exact h1.trans (by
      rw [show 1 + pz.eval m = pz'.eval m by simp [pz']]
      exact nat_poly_eval_mono pz' hmK)
  have hs_le : Nat.ceil (1 + 125 * max 1 Z * (m : ℝ) / ε.1 ^ 2) ≤ p_s.eval K := by
    have h1 :
        1 + 125 * max 1 Z * (m : ℝ) / ε.1 ^ 2 ≤
          ((2 + 125 * Nat.ceil (max 1 Z) * m * Nat.ceil (1 / ε.1) ^ 2 : ℕ) : ℝ) := by
      have hceil_Z : max 1 Z ≤ (Nat.ceil (max 1 Z) : ℝ) := Nat.le_ceil _
      have hceil_eps : 1 / ε.1 ≤ (Nat.ceil (1 / ε.1) : ℝ) := Nat.le_ceil _
      have hceil_sq : 1 / ε.1 ^ 2 ≤ (Nat.ceil (1 / ε.1) : ℝ) ^ 2 := by
        rw [one_div, ← inv_pow, ← one_div]
        exact pow_le_pow_left₀ (one_div_nonneg.mpr ε.2.1.le) hceil_eps 2
      push_cast
      have hmul :
          125 * max 1 Z * (m : ℝ) / ε.1 ^ 2 ≤
            125 * (Nat.ceil (max 1 Z) : ℝ) * (m : ℝ) * (Nat.ceil (1 / ε.1) : ℝ) ^ 2 := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hceil_Z (by norm_num)) (Nat.cast_nonneg _))
          hceil_sq (by positivity) (by positivity)
      linarith
    refine (Nat.ceil_le.mpr h1).trans ?_
    simp only [p_s, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X]
    have hpow : m * Nat.ceil (1 / ε.1) ^ 2 ≤ K ^ 3 := by
      calc m * Nat.ceil (1 / ε.1) ^ 2 ≤ K * K ^ 2 := Nat.mul_le_mul hmK (Nat.pow_le_pow_left hεK 2)
        _ = K ^ 3 := by ring
    calc 2 + 125 * Nat.ceil (max 1 Z) * m * Nat.ceil (1 / ε.1) ^ 2
        = 2 + 125 * Nat.ceil (max 1 Z) * (m * Nat.ceil (1 / ε.1) ^ 2) := by ring
      _ ≤ 2 + 125 * pz'.eval K * K ^ 3 := by gcongr
  let εs : ℝ := ε.1 / (5 * max 1 Z * (m : ℝ))
  have hceil_eps_s : Nat.ceil (1 / εs) ≤ p_epsInv.eval K := by
    have h1 :
        1 / εs ≤ ((5 * Nat.ceil (max 1 Z) * m * Nat.ceil (1 / ε.1) : ℕ) : ℝ) := by
      have hceil_Z : max 1 Z ≤ (Nat.ceil (max 1 Z) : ℝ) := Nat.le_ceil _
      have hceil_eps : 1 / ε.1 ≤ (Nat.ceil (1 / ε.1) : ℝ) := Nat.le_ceil _
      have heq : 1 / εs = 5 * max 1 Z * (m : ℝ) * (1 / ε.1) := by
        simp only [εs]
        rw [one_div_div]
        ring
      rw [heq]
      push_cast
      exact mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hceil_Z (by norm_num)) (Nat.cast_nonneg _))
        hceil_eps (one_div_nonneg.mpr ε.2.1.le) (by positivity)
    refine (Nat.ceil_le.mpr h1).trans ?_
    simp only [p_epsInv, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    have hK_sq : K ≤ K ^ 2 := Nat.le_self_pow (by norm_num) K
    calc 5 * Nat.ceil (max 1 Z) * m * Nat.ceil (1 / ε.1)
        = 5 * Nat.ceil (max 1 Z) * (m * Nat.ceil (1 / ε.1)) := by ring
      _ ≤ 5 * pz'.eval K * K ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 5 hZ_nat) hK_sq
  have ht_le : cliqueDynamicsStepCount m (max 1 Z) A εs ≤ p_t.eval K := by
    have hZ1 : max 1 (max 1 Z) = max 1 Z := max_eq_right (le_max_left 1 Z)
    have hpfK : A ≤ pf.eval K := hA.trans (nat_poly_eval_mono pf hmK)
    rw [cliqueDynamicsStepCount_def, hZ1]
    have hbase :
        27 * m ^ 3 * Nat.ceil (max 1 Z) *
            (2 * m ^ 2 * Nat.ceil (max 1 Z) ^ 2 + 2 * A + 2) ^ 2 ≤ p_base.eval K := by
      simp only [p_base, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_add]
      gcongr
    rw [show p_t.eval K = p_base.eval K * p_epsInv.eval K by simp [p_t, Polynomial.eval_mul]]
    exact Nat.mul_le_mul hbase hceil_eps_s
  have hstepK : stepTime ≤ pi.eval K := hstep.trans (nat_poly_eval_mono pi hmK)
  have hprimK : primTime ≤ po.eval K := hprim.trans (nat_poly_eval_mono po hmK)
  simp only [p_tot, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  gcongr

/-- Approximation of the partition function (`thm:appx_partition_function`): given polynomial
bounds `pf`, `pz`, `pi`, `po` on the PMC test function, `zMax`, inner-sampler runtime, and
primitive-oracle runtime, there exists a single uniform polynomial `q` such that
`approxPartitionAlg` gives a randomized `ε`-approximation of `partitionFunction P` with runtime
at most `q(m * ⌈1 / ε⌉)` across all instances. -/
theorem appx_partition_function (pf pz pi po : Polynomial ℕ) :
    ∃ q : Polynomial ℕ, ∀ {C : Type*} (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
      {f : C → ℝ},
      SatisfiesPMC P f →
      (∀ γ, Real.exp (-((pf.eval m : ℕ) : ℝ)) ≤ f γ ∧ f γ ≤ Real.exp ((pf.eval m : ℕ) : ℝ)) →
      zMax P Λ ≤ ((pz.eval m : ℕ) : ℝ) →
      ∀ {ΩStep : Type*} [MeasurableSpace ΩStep] (ops : PolymerOracleAlg P Λ ΩStep),
        ops.primTime ≤ po.eval m →
        ∀ (innerSampler : ∀ i : Fin m, ΩStep → RestrictedFamily P (Λ.clique i)),
          (∀ i, Measure.map (innerSampler i) ops.stepMeasure =
            restrictedGibbsMeasure P (Λ.clique i)) →
          ∀ (innerTime : ℕ), innerTime ≤ pi.eval m →
            let μ := Measure.infinitePi (fun _ : Fin m × ℕ ↦
              Measure.infinitePi (fun _ : ℕ ↦ ops.stepMeasure.prod ops.stepMeasure))
            let alg := approxPartitionAlg P Λ ops innerSampler
              (innerTime + (m + 3) * ops.primTime) ((pz.eval m : ℕ) : ℝ) (pf.eval m)
            (∀ ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1},
              IsRandEpsApprox μ (alg.out ε) (partitionFunction P) ε.1) ∧
            (∀ (ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1})
              (ω : (Fin m × ℕ) → (ℕ → ΩStep × ΩStep)),
              alg.time ε ω ≤ q.eval (m * Nat.ceil (1 / ε.1))) := by
  let p_step : Polynomial ℕ := pi + (Polynomial.X + Polynomial.C 3) * po
  obtain ⟨p_tot, hp_tot⟩ := approxPartitionAlg_time_le_poly pz pf p_step po
  refine ⟨p_tot, fun {C} P {m} Λ {f} hf hpf hpz {ΩStep} _ ops hpo innerSampler hinner_law
    innerTime hpi ↦ ?_⟩
  let stepTime : ℕ := innerTime + (m + 3) * ops.primTime
  have hstep_poly : stepTime ≤ p_step.eval m := by
    simp only [stepTime, p_step, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C]
    exact Nat.add_le_add hpi (Nat.mul_le_mul_left _ hpo)
  refine ⟨fun ε ↦ appx_partition_function_explicit P Λ hf ops innerSampler hinner_law
    hpz hpf stepTime ε, fun ε ω ↦ ?_⟩
  rw [approxPartitionAlg_time]
  exact hp_tot Λ.pos (Z := ((pz.eval m : ℕ) : ℝ)) le_rfl le_rfl hstep_poly hpo ε

end ApproxPartitionFunction

end Papers.arxiv_2007_08293
