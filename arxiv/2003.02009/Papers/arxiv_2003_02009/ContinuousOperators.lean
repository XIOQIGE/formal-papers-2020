module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amjad Hussain, Naqash Sarfraz, "Boundedness
   of weighted multilinear $p$-adic Hardy operator on Herz type spaces", arXiv:2003.02009 (v1),
   https://arxiv.org/abs/2003.02009. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Papers.arxiv_2003_02009.Operators

import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Norm Upper Bounds for Multilinear $p$-Adic Hardy Operators on Herz and Morrey-Herz Spaces

This module defines the four sharp weight integrals from `arXiv:2003.02009v1` (Sections 2–3) and
proves the global Herz and Morrey-Herz norm upper bounds and space-membership theorems for the
weighted multilinear $p$-adic Hardy operator $H^{p, m}_\psi$ and its dual operator
$H^{p, m, *}_\psi$.

## Main declarations

* `Papers.arxiv_2003_02009.padicMultilinearHardyHomWeight`,
  `Papers.arxiv_2003_02009.padicMultilinearHardyDualHomWeight`,
  `Papers.arxiv_2003_02009.padicMultilinearHardyMorreyWeight`,
  `Papers.arxiv_2003_02009.padicMultilinearHardyDualMorreyWeight`: the sharp weight integrals in
  Eqs. (2.1), (2.3), (3.1), and (3.3).
* `Papers.arxiv_2003_02009.padicHomHerzENorm_padicMultilinearHardyENorm_le`,
  `Papers.arxiv_2003_02009.padicHomHerzENorm_padicMultilinearHardyDualENorm_le`,
  `Papers.arxiv_2003_02009.padicMorreyHerzENorm_padicMultilinearHardyENorm_le`,
  `Papers.arxiv_2003_02009.padicMorreyHerzENorm_padicMultilinearHardyDualENorm_le`: extended
  norm bounds for $H^{p, m}_\psi$ and $H^{p, m, *}_\psi$.
* `Papers.arxiv_2003_02009.padicHomHerzENorm_padicMultilinearHardy_le`,
  `Papers.arxiv_2003_02009.padicHomHerzENorm_padicMultilinearHardyDual_le`,
  `Papers.arxiv_2003_02009.padicMorreyHerzENorm_padicMultilinearHardy_le`,
  `Papers.arxiv_2003_02009.padicMorreyHerzENorm_padicMultilinearHardyDual_le`: Bochner norm
  upper bounds and Herz / Morrey-Herz membership theorems.

## Source correspondence

* `main.tex`:
  - Section 2, Eqs. (2.1)–(2.6) & Theorem 2.2 (Eq. (2.3))
  - Section 3, Eqs. (3.1), (3.3), and (3.5)
-/

@[expose] public section

open Filter MeasureTheory Measure Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2003_02009

section WeightIntegralsAndUnitMeasurability

variable (p : ℕ) [Fact p.Prime] (n m : ℕ) [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

/-- Measurability of `padicUnitExponent p : ℚ_[p] → ℕ`. -/
theorem measurable_padicUnitExponent : Measurable (padicUnitExponent p) := by
  refine measurable_to_countable fun y ↦ ?_
  obtain ⟨j, hj_eq⟩ : ∃ j : ℕ, padicUnitExponent p y = j := ⟨_, rfl⟩
  rw [hj_eq]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hfiber : padicUnitExponent p ⁻¹' {j} =
      if j = 0 then (padicUnitsSet p)ᶜ ∪
        (padicUnitsSet p ∩ {t : ℚ_[p] | ‖t‖ = (p : ℝ) ^ (-(j : ℤ))})
      else padicUnitsSet p ∩ {t : ℚ_[p] | ‖t‖ = (p : ℝ) ^ (-(j : ℤ))} := by
    split_ifs with hj
    · subst hj
      ext t
      simp only [mem_preimage, mem_singleton_iff, mem_union, mem_compl_iff, mem_inter_iff,
        mem_ofPred_eq]
      by_cases ht : t ∈ padicUnitsSet p
      · simp only [ht, not_true_eq_false, false_or, true_and]
        refine ⟨fun h0 ↦ ?_, fun hn ↦ ?_⟩
        · have hspec := norm_eq_zpow_neg_padicUnitExponent p ht
          rw [h0] at hspec
          exact hspec
        · have hspec := norm_eq_zpow_neg_padicUnitExponent p ht
          have heq : (p : ℝ) ^ (-(padicUnitExponent p t : ℤ)) = (p : ℝ) ^ (-(0 : ℤ)) :=
            hspec.symm.trans hn
          exact Nat.cast_injective (neg_inj.mp (zpow_right_injective₀ (by positivity) hp1.ne' heq))
      · simp [padicUnitExponent_def, ht]
    · ext t
      simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_ofPred_eq]
      by_cases ht : t ∈ padicUnitsSet p
      · simp only [ht, true_and]
        refine ⟨fun h0 ↦ ?_, fun hn ↦ ?_⟩
        · have hspec := norm_eq_zpow_neg_padicUnitExponent p ht
          rw [h0] at hspec
          exact hspec
        · have hspec := norm_eq_zpow_neg_padicUnitExponent p ht
          have heq : (p : ℝ) ^ (-(padicUnitExponent p t : ℤ)) = (p : ℝ) ^ (-(j : ℤ)) :=
            hspec.symm.trans hn
          exact Nat.cast_injective (neg_inj.mp (zpow_right_injective₀ (by positivity) hp1.ne' heq))
      · have h0 : padicUnitExponent p t = 0 := by simp [padicUnitExponent_def, ht]
        simp only [ht, false_and, h0, eq_comm, hj]
  rw [hfiber]
  have hnorm_meas : MeasurableSet {t : ℚ_[p] | ‖t‖ = (p : ℝ) ^ (-(j : ℤ))} :=
    continuous_norm.measurable (measurableSet_singleton _)
  split_ifs
  · exact (measurableSet_padicUnitsSet p).compl.union
      ((measurableSet_padicUnitsSet p).inter hnorm_meas)
  · exact (measurableSet_padicUnitsSet p).inter hnorm_meas

/-- The homogeneous Herz weight integral for $H^{p, m}_\psi$ (`main.tex`, Eq. (2.1)):
$$W_\psi^{\mathrm{Hom}} = \int_{(\mathbb{Z}_p^*)^m}
\left(\prod_{i=1}^m |t_i|_p^{-(\alpha_i + n / q_i)}\right) \psi(t) \, dt.$$ -/
noncomputable def padicMultilinearHardyHomWeight
    (α Q : Fin m → ℝ) (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ t : Fin m → ℚ_[p],
    (∏ i : Fin m, (‖t i‖₊ : ℝ≥0∞) ^ (-(α i + (n : ℝ) / Q i))) * ψ t
      ∂(padicUnitsPowMeasure p m)

theorem padicMultilinearHardyHomWeight_def
    (α Q : Fin m → ℝ) (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) :
    padicMultilinearHardyHomWeight p n m α Q ψ =
      ∫⁻ t : Fin m → ℚ_[p],
        (∏ i : Fin m, (‖t i‖₊ : ℝ≥0∞) ^ (-(α i + (n : ℝ) / Q i))) * ψ t
          ∂(padicUnitsPowMeasure p m) := rfl

/-- The homogeneous Herz weight integral for $H^{p, m, *}_\psi$ (`main.tex`, Eq. (2.3)):
$$W_\psi^{\mathrm{Hom}, *} = \int_{(\mathbb{Z}_p^*)^m}
\left(\prod_{i=1}^m |t_i|_p^{\alpha_i - n (1 - 1 / q_i)}\right) \psi(t) \, dt.$$ -/
noncomputable def padicMultilinearHardyDualHomWeight
    (α Q : Fin m → ℝ) (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ t : Fin m → ℚ_[p],
    (∏ i : Fin m, (‖t i‖₊ : ℝ≥0∞) ^ (α i - (n : ℝ) * (1 - 1 / Q i))) * ψ t
      ∂(padicUnitsPowMeasure p m)

theorem padicMultilinearHardyDualHomWeight_def
    (α Q : Fin m → ℝ) (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) :
    padicMultilinearHardyDualHomWeight p n m α Q ψ =
      ∫⁻ t : Fin m → ℚ_[p],
        (∏ i : Fin m, (‖t i‖₊ : ℝ≥0∞) ^ (α i - (n : ℝ) * (1 - 1 / Q i))) * ψ t
          ∂(padicUnitsPowMeasure p m) := rfl

/-- The homogeneous Morrey-Herz weight integral for $H^{p, m}_\psi$ (`main.tex`, Eq. (3.1)):
$$W_\psi^{\mathrm{MH}} = \int_{(\mathbb{Z}_p^*)^m}
\left(\prod_{i=1}^m |t_i|_p^{-(\alpha_i + n / q_i - \lambda_i)}\right) \psi(t) \, dt.$$ -/
noncomputable def padicMultilinearHardyMorreyWeight
    (α Q lam : Fin m → ℝ) (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ t : Fin m → ℚ_[p],
    (∏ i : Fin m, (‖t i‖₊ : ℝ≥0∞) ^ (-(α i + (n : ℝ) / Q i - lam i))) * ψ t
      ∂(padicUnitsPowMeasure p m)

theorem padicMultilinearHardyMorreyWeight_def
    (α Q lam : Fin m → ℝ) (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) :
    padicMultilinearHardyMorreyWeight p n m α Q lam ψ =
      ∫⁻ t : Fin m → ℚ_[p],
        (∏ i : Fin m, (‖t i‖₊ : ℝ≥0∞) ^ (-(α i + (n : ℝ) / Q i - lam i))) * ψ t
          ∂(padicUnitsPowMeasure p m) := rfl

/-- The homogeneous Morrey-Herz weight integral for $H^{p, m, *}_\psi$ (`main.tex`, Eq. (3.3)):
$$W_\psi^{\mathrm{MH}, *} = \int_{(\mathbb{Z}_p^*)^m}
\left(\prod_{i=1}^m |t_i|_p^{\alpha_i - \lambda_i - n (1 - 1 / q_i)}\right) \psi(t) \, dt.$$ -/
noncomputable def padicMultilinearHardyDualMorreyWeight
    (α Q lam : Fin m → ℝ) (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ t : Fin m → ℚ_[p],
    (∏ i : Fin m, (‖t i‖₊ : ℝ≥0∞) ^ (α i - lam i - (n : ℝ) * (1 - 1 / Q i))) * ψ t
      ∂(padicUnitsPowMeasure p m)

theorem padicMultilinearHardyDualMorreyWeight_def
    (α Q lam : Fin m → ℝ) (ψ : (Fin m → ℚ_[p]) → ℝ≥0∞) :
    padicMultilinearHardyDualMorreyWeight p n m α Q lam ψ =
      ∫⁻ t : Fin m → ℚ_[p],
        (∏ i : Fin m, (‖t i‖₊ : ℝ≥0∞) ^ (α i - lam i - (n : ℝ) * (1 - 1 / Q i))) * ψ t
          ∂(padicUnitsPowMeasure p m) := rfl

end WeightIntegralsAndUnitMeasurability

section ExtendedNormBoundednessEstimates

private lemma rpow_sum_eq_prod {ι : Type*} (s : Finset ι) {a : ℝ} (ha : 0 < a) (g : ι → ℝ) :
    a ^ (∑ i ∈ s, g i) = ∏ i ∈ s, a ^ g i := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih => rw [Finset.sum_cons, Finset.prod_cons, Real.rpow_add ha, ih]

/-- Multilinear Hölder + integer shift invariance on $\ell^P(\mathbb{Z})$. -/
private lemma eFamLpNorm_prod_shift_le (m : ℕ)
    {P₀ : ℝ} (hP₀ : 0 < P₀) {P : Fin m → ℝ} (hP : ∀ i, 0 < P i)
    (hsumP : ∑ i : Fin m, 1 / P i = 1 / P₀)
    (u : Fin m → ℤ → ℝ≥0∞) (σ : Fin m → ℤ) :
    eFamLpNorm (ENNReal.ofReal P₀) (fun k : ℤ ↦ ∏ i : Fin m, u i (k + σ i)) ≤
      ∏ i : Fin m, eFamLpNorm (ENNReal.ofReal (P i)) (u i) := by
  have hP₀_ne : ENNReal.ofReal P₀ ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hP₀
  have hP₀_top : ENNReal.ofReal P₀ ≠ ∞ := ENNReal.ofReal_ne_top
  rw [eFamLpNorm_eq_eLpNorm_count, eLpNorm_eq_lintegral_rpow_eNorm_toReal hP₀_ne hP₀_top
      Measurable.of_discrete.aestronglyMeasurable, ENNReal.toReal_ofReal hP₀.le]
  have hw_sum : ∑ i : Fin m, P₀ / P i = 1 := by
    have hdiv : ∀ i : Fin m, P₀ / P i = P₀ * (1 / P i) := fun i ↦ div_eq_mul_one_div P₀ (P i)
    simp_rw [hdiv, ← Finset.mul_sum, hsumP, mul_one_div_cancel hP₀.ne']
  have hw_nn : ∀ i : Fin m, 0 ≤ P₀ / P i := fun i ↦ div_nonneg hP₀.le (hP i).le
  have hprod_eq : ∀ k : ℤ, (‖∏ i : Fin m, u i (k + σ i)‖ₑ) ^ P₀ =
      ∏ i : Fin m, (u i (k + σ i) ^ P i) ^ (P₀ / P i) := by
    intro k
    rw [eNorm_eq_self, ← ENNReal.prod_rpow_of_nonneg hP₀.le]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ (hP i).ne']
  simp_rw [hprod_eq]
  have hholder := ENNReal.lintegral_prod_norm_pow_le (μ := (Measure.count : Measure ℤ))
    Finset.univ (f := fun i k ↦ u i (k + σ i) ^ P i)
    (fun i _ ↦ Measurable.of_discrete.aemeasurable) hw_sum (fun i _ ↦ hw_nn i)
  calc (∫⁻ k : ℤ, ∏ i : Fin m, (u i (k + σ i) ^ P i) ^ (P₀ / P i) ∂Measure.count) ^ (1 / P₀)
    _ ≤ (∏ i : Fin m, (∫⁻ k : ℤ, u i (k + σ i) ^ P i ∂Measure.count) ^ (P₀ / P i)) ^ (1 / P₀) :=
        ENNReal.rpow_le_rpow hholder (one_div_nonneg.mpr hP₀.le)
    _ = ∏ i : Fin m, (∫⁻ k : ℤ, u i (k + σ i) ^ P i ∂Measure.count) ^ (1 / P i) := by
        rw [← ENNReal.prod_rpow_of_nonneg (one_div_nonneg.mpr hP₀.le)]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← ENNReal.rpow_mul, div_mul_eq_mul_div, mul_one_div_cancel hP₀.ne', one_div]
    _ = ∏ i : Fin m, eFamLpNorm (ENNReal.ofReal (P i)) (u i) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hPi_ne : ENNReal.ofReal (P i) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (hP i)
        have hPi_top : ENNReal.ofReal (P i) ≠ ∞ := ENNReal.ofReal_ne_top
        rw [eFamLpNorm_eq_eLpNorm_count,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal hPi_ne hPi_top
            Measurable.of_discrete.aestronglyMeasurable, ENNReal.toReal_ofReal (hP i).le]
        congr 1
        simp_rw [lintegral_count, eNorm_eq_self]
        exact (Equiv.addRight (σ i)).tsum_eq fun k : ℤ ↦ u i k ^ P i

/-- Exponential weight factorization identity for homogeneous Herz norms under coordinate shifts
$k \mapsto k + \sigma_i$. -/
private lemma homHerz_weight_factor (p : ℕ) [Fact p.Prime] (m : ℕ)
    {α₀ : ℝ} {α : Fin m → ℝ} (hα : ∑ i : Fin m, α i = α₀)
    (σ : Fin m → ℤ) (k : ℤ) :
    ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α₀)) =
      (∏ i : Fin m, ENNReal.ofReal ((p : ℝ) ^ (-(σ i : ℝ) * α i))) *
        ∏ i : Fin m, ENNReal.ofReal ((p : ℝ) ^ (((k + σ i : ℤ) : ℝ) * α i)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hexp : (k : ℝ) * α₀ =
      ∑ i : Fin m, (-(σ i : ℝ) * α i + ((k + σ i : ℤ) : ℝ) * α i) := by
    rw [← hα, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring
  rw [hexp, rpow_sum_eq_prod Finset.univ hp_pos, ENNReal.ofReal_prod_of_nonneg fun i _ ↦
    (Real.rpow_pos_of_pos hp_pos _).le, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hp_pos _).le, ← Real.rpow_add hp_pos]

/-- Exponential weight and truncation factorization identity for Morrey-Herz norms under
coordinate shifts $k \mapsto k + \sigma_i$. -/
private lemma morreyHerz_weight_factor (p : ℕ) [Fact p.Prime] (m : ℕ)
    {α₀ : ℝ} {α : Fin m → ℝ} (hα : ∑ i : Fin m, α i = α₀)
    {lam₀ : ℝ} {lam : Fin m → ℝ} (hlam : ∑ i : Fin m, lam i = lam₀)
    {P₀ : ℝ} (hP₀ : 0 < P₀) {P : Fin m → ℝ} (hsumP : ∑ i : Fin m, 1 / P i = 1 / P₀)
    (σ : Fin m → ℤ) (k₀ k : ℤ) :
    (if k ≤ k₀ then
      ENNReal.ofReal ((p : ℝ) ^ (-(k₀ : ℝ) * lam₀)) *
        ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α₀)) else 0) =
      (∏ i : Fin m, ENNReal.ofReal ((p : ℝ) ^ ((σ i : ℝ) * (lam i - α i)))) *
        ∏ i : Fin m,
          if k + σ i ≤ k₀ + σ i then
            ENNReal.ofReal ((p : ℝ) ^ (-((k₀ + σ i : ℤ) : ℝ) * lam i)) *
              ENNReal.ofReal ((p : ℝ) ^ (((k + σ i : ℤ) : ℝ) * α i))
          else 0 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  by_cases hk : k ≤ k₀
  · have hki : ∀ i : Fin m, k + σ i ≤ k₀ + σ i := fun i ↦ add_le_add_left hk (σ i)
    simp only [hk, ↓reduceIte, hki]
    have hexp : -(k₀ : ℝ) * lam₀ + (k : ℝ) * α₀ =
        ∑ i : Fin m, ((σ i : ℝ) * (lam i - α i) +
          (-((k₀ + σ i : ℤ) : ℝ) * lam i + ((k + σ i : ℤ) : ℝ) * α i)) := by
      rw [← hlam, ← hα, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast
      ring
    rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hp_pos _).le, ← Real.rpow_add hp_pos,
      hexp, rpow_sum_eq_prod Finset.univ hp_pos, ENNReal.ofReal_prod_of_nonneg fun i _ ↦
        (Real.rpow_pos_of_pos hp_pos _).le, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hp_pos _).le,
      ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hp_pos _).le,
      ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm ↦ by
      subst hm
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsumP
      have hpos : 0 < 1 / P₀ := one_div_pos.mpr hP₀
      linarith
    let i₀ : Fin m := ⟨0, hm_pos⟩
    have hki₀ : ¬(k + σ i₀ ≤ k₀ + σ i₀) := fun h ↦ hk (le_of_add_le_add_right h)
    have hzero : (∏ i : Fin m,
        if k + σ i ≤ k₀ + σ i then
          ENNReal.ofReal ((p : ℝ) ^ (-((k₀ + σ i : ℤ) : ℝ) * lam i)) *
            ENNReal.ofReal ((p : ℝ) ^ (((k + σ i : ℤ) : ℝ) * α i))
        else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right_iff.mpr fun h ↦ absurd h hki₀)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, hzero, mul_zero]

variable (p : ℕ) [Fact p.Prime] (n m : ℕ) [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

/-- Unified homogeneous Herz outer Minkowski + Hölder + translation bound from a sphere-wise
shifted estimate. -/
private lemma padicHomHerzENorm_le_of_sphere_bound
    {α₀ : ℝ} {α : Fin m → ℝ} (hα : ∑ i : Fin m, α i = α₀)
    {P₀ : ℝ} (hP₀ : 1 ≤ P₀) {P : Fin m → ℝ} (hP : ∀ i, 0 < P i)
    (hsumP : ∑ i : Fin m, 1 / P i = 1 / P₀)
    {Q₀ : ℝ} {Q : Fin m → ℝ}
    {σ : Fin m → ℚ_[p] → ℤ} (hσ : ∀ i, Measurable (σ i))
    {w_jac w_tot : Fin m → ℚ_[p] → ℝ≥0∞}
    (hw_jac : ∀ i, Measurable (w_jac i)) (hw_tot : ∀ i, Measurable (w_tot i))
    (hw_eq : ∀ i, ∀ t ∈ padicUnitsSet p,
      ENNReal.ofReal ((p : ℝ) ^ (-(σ i t : ℝ) * α i)) * w_jac i t = w_tot i t)
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    (f : Fin m → (Fin n → ℚ_[p]) → ℝ≥0∞)
    (H : (Fin n → ℚ_[p]) → ℝ≥0∞)
    (hsphere : ∀ k : ℤ,
      eLpNorm H (ENNReal.ofReal Q₀) ((padicVecHaar p n).restrict (padicOriginSphere p n k)) ≤
        ∫⁻ t : Fin m → ℚ_[p],
          (∏ i : Fin m, w_jac i (t i) *
            eLpNorm (f i) (ENNReal.ofReal (Q i))
              ((padicVecHaar p n).restrict (padicOriginSphere p n (k + σ i (t i))))) * ψ t
            ∂(padicUnitsPowMeasure p m)) :
    padicHomHerzENorm p n α₀ P₀ Q₀ H ≤
      (∫⁻ t : Fin m → ℚ_[p], (∏ i : Fin m, w_tot i (t i)) * ψ t ∂(padicUnitsPowMeasure p m)) *
        ∏ i : Fin m, padicHomHerzENorm p n (α i) (P i) (Q i) (f i) := by
  have hP₀_pos : 0 < P₀ := zero_lt_one.trans_le hP₀
  let lp : Fin m → ℤ → ℝ≥0∞ := fun i m' ↦
    eLpNorm (f i) (ENNReal.ofReal (Q i)) ((padicVecHaar p n).restrict (padicOriginSphere p n m'))
  let G : ℤ → (Fin m → ℚ_[p]) → ℝ≥0∞ := fun k t ↦
    ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α₀)) *
      ((∏ i : Fin m, w_jac i (t i) * lp i (k + σ i (t i))) * ψ t)
  have hGk_meas : ∀ k : ℤ, AEMeasurable (G k) (padicUnitsPowMeasure p m) := by
    intro k
    have hprod : AEMeasurable (fun t : Fin m → ℚ_[p] ↦
        ∏ i : Fin m, w_jac i (t i) * lp i (k + σ i (t i))) (padicUnitsPowMeasure p m) := by
      refine Finset.aemeasurable_fun_prod Finset.univ fun i _ ↦ ?_
      have h1 : Measurable (fun t : Fin m → ℚ_[p] ↦ w_jac i (t i)) :=
        (hw_jac i).comp (measurable_pi_apply i)
      have h2 : Measurable (fun t : Fin m → ℚ_[p] ↦ lp i (k + σ i (t i))) :=
        ((Measurable.of_discrete (f := lp i)).comp
          (measurable_const.add (hσ i))).comp (measurable_pi_apply i)
      exact (h1.mul h2).aemeasurable
    exact aemeasurable_const.mul (hprod.mul hψ)
  have hmink :
      padicHomHerzENorm p n α₀ P₀ Q₀ H ≤
        ∫⁻ t : Fin m → ℚ_[p],
          eFamLpNorm (ENNReal.ofReal P₀) (fun k : ℤ ↦ G k t)
            ∂(padicUnitsPowMeasure p m) := by
    rw [padicHomHerzENorm_def]
    calc eFamLpNorm (ENNReal.ofReal P₀) (fun k : ℤ ↦
          ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α₀)) *
            eLpNorm H (ENNReal.ofReal Q₀) ((padicVecHaar p n).restrict (padicOriginSphere p n k)))
      _ ≤ eFamLpNorm (ENNReal.ofReal P₀) (fun k : ℤ ↦
            ∫⁻ t : Fin m → ℚ_[p], G k t ∂(padicUnitsPowMeasure p m)) := by
          refine eFamLpNorm_mono fun k ↦ ?_
          calc ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α₀)) *
                eLpNorm H (ENNReal.ofReal Q₀)
                  ((padicVecHaar p n).restrict (padicOriginSphere p n k))
            _ ≤ ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α₀)) *
                  ∫⁻ t : Fin m → ℚ_[p],
                    (∏ i : Fin m, w_jac i (t i) * lp i (k + σ i (t i))) * ψ t
                      ∂(padicUnitsPowMeasure p m) := by gcongr; exact hsphere k
            _ = ∫⁻ t : Fin m → ℚ_[p], G k t ∂(padicUnitsPowMeasure p m) :=
                (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ t : Fin m → ℚ_[p],
            eFamLpNorm (ENNReal.ofReal P₀) (fun k : ℤ ↦ G k t)
              ∂(padicUnitsPowMeasure p m) := by
          simp_rw [eFamLpNorm_eq_eLpNorm_count,
            eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hP₀_pos)
              ENNReal.ofReal_ne_top Measurable.of_discrete.aestronglyMeasurable,
            ENNReal.toReal_ofReal hP₀_pos.le, eNorm_eq_self]
          exact TauCeti.lintegral_Lp_lintegral_le (μ := (Measure.count : Measure ℤ))
            (ν := padicUnitsPowMeasure p m)
            (aemeasurable_uncurry_int Measure.count (padicUnitsPowMeasure p m) hGk_meas) hP₀
  refine hmink.trans ?_
  have hae : ∀ᵐ t ∂(padicUnitsPowMeasure p m),
      eFamLpNorm (ENNReal.ofReal P₀) (fun k : ℤ ↦ G k t) ≤
        ((∏ i : Fin m, w_tot i (t i)) * ψ t) *
          ∏ i : Fin m, padicHomHerzENorm p n (α i) (P i) (Q i) (f i) := by
    filter_upwards [ae_coord_mem_padicUnitsSet p m] with t ht
    let u : Fin m → ℤ → ℝ≥0∞ := fun i m' ↦
      ENNReal.ofReal ((p : ℝ) ^ ((m' : ℝ) * α i)) * lp i m'
    have hw_prod :
        (∏ i : Fin m, ENNReal.ofReal ((p : ℝ) ^ (-(σ i (t i) : ℝ) * α i))) *
          (∏ i : Fin m, w_jac i (t i)) =
          ∏ i : Fin m, w_tot i (t i) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ hw_eq i (t i) (ht i)
    have hGt : ∀ k : ℤ, G k t =
        ((∏ i : Fin m, w_tot i (t i)) * ψ t) * ∏ i : Fin m, u i (k + σ i (t i)) := by
      intro k
      calc G k t
        _ = ((∏ i : Fin m, ENNReal.ofReal ((p : ℝ) ^ (-(σ i (t i) : ℝ) * α i))) *
              ∏ i : Fin m, ENNReal.ofReal ((p : ℝ) ^ (((k + σ i (t i) : ℤ) : ℝ) * α i))) *
              ((∏ i : Fin m, w_jac i (t i) * lp i (k + σ i (t i))) * ψ t) := by
            dsimp only [G]
            rw [homHerz_weight_factor p m hα (fun i ↦ σ i (t i)) k]
        _ = (((∏ i : Fin m, ENNReal.ofReal ((p : ℝ) ^ (-(σ i (t i) : ℝ) * α i))) *
              (∏ i : Fin m, w_jac i (t i))) * ψ t) *
              ∏ i : Fin m, u i (k + σ i (t i)) := by
            dsimp only [u]
            simp only [Finset.prod_mul_distrib]
            ring
        _ = ((∏ i : Fin m, w_tot i (t i)) * ψ t) * ∏ i : Fin m, u i (k + σ i (t i)) := by
            rw [hw_prod]
    simp_rw [hGt]
    rw [eFamLpNorm_const_mul (ENNReal.ofReal P₀) ((∏ i : Fin m, w_tot i (t i)) * ψ t)
      (fun k : ℤ ↦ ∏ i : Fin m, u i (k + σ i (t i))),
      ite_eq_right (ENNReal.ofReal_ne_zero_iff.mpr hP₀_pos)]
    gcongr
    exact eFamLpNorm_prod_shift_le m hP₀_pos hP hsumP u (fun i ↦ σ i (t i))
  calc ∫⁻ t : Fin m → ℚ_[p],
        eFamLpNorm (ENNReal.ofReal P₀) (fun k : ℤ ↦ G k t) ∂(padicUnitsPowMeasure p m)
    _ ≤ ∫⁻ t : Fin m → ℚ_[p],
          ((∏ i : Fin m, w_tot i (t i)) * ψ t) *
            ∏ i : Fin m, padicHomHerzENorm p n (α i) (P i) (Q i) (f i)
          ∂(padicUnitsPowMeasure p m) := lintegral_mono_ae hae
    _ = (∫⁻ t : Fin m → ℚ_[p], (∏ i : Fin m, w_tot i (t i)) * ψ t ∂(padicUnitsPowMeasure p m)) *
          ∏ i : Fin m, padicHomHerzENorm p n (α i) (P i) (Q i) (f i) := by
        let wfun : (Fin m → ℚ_[p]) → ℝ≥0∞ := fun t ↦ (∏ i : Fin m, w_tot i (t i)) * ψ t
        have hwfun : AEMeasurable wfun (padicUnitsPowMeasure p m) :=
          (Finset.measurable_prod Finset.univ fun i _ ↦
            (hw_tot i).comp (measurable_pi_apply i)).aemeasurable.mul hψ
        exact lintegral_mul_const'' _ hwfun

/-- Unified homogeneous Morrey-Herz outer Minkowski + Hölder + translation bound from a
sphere-wise shifted estimate. -/
private lemma padicMorreyHerzENorm_le_of_sphere_bound
    {α₀ : ℝ} {α : Fin m → ℝ} (hα : ∑ i : Fin m, α i = α₀)
    {P₀ : ℝ} (hP₀ : 1 ≤ P₀) {P : Fin m → ℝ} (hP : ∀ i, 0 < P i)
    (hsumP : ∑ i : Fin m, 1 / P i = 1 / P₀)
    {Q₀ : ℝ} {Q : Fin m → ℝ}
    {lam₀ : ℝ} {lam : Fin m → ℝ} (hlam : ∑ i : Fin m, lam i = lam₀)
    {σ : Fin m → ℚ_[p] → ℤ} (hσ : ∀ i, Measurable (σ i))
    {w_jac w_tot : Fin m → ℚ_[p] → ℝ≥0∞}
    (hw_jac : ∀ i, Measurable (w_jac i)) (hw_tot : ∀ i, Measurable (w_tot i))
    (hw_eq : ∀ i, ∀ t ∈ padicUnitsSet p,
      ENNReal.ofReal ((p : ℝ) ^ ((σ i t : ℝ) * (lam i - α i))) * w_jac i t = w_tot i t)
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    (f : Fin m → (Fin n → ℚ_[p]) → ℝ≥0∞)
    (H : (Fin n → ℚ_[p]) → ℝ≥0∞)
    (hsphere : ∀ k : ℤ,
      eLpNorm H (ENNReal.ofReal Q₀) ((padicVecHaar p n).restrict (padicOriginSphere p n k)) ≤
        ∫⁻ t : Fin m → ℚ_[p],
          (∏ i : Fin m, w_jac i (t i) *
            eLpNorm (f i) (ENNReal.ofReal (Q i))
              ((padicVecHaar p n).restrict (padicOriginSphere p n (k + σ i (t i))))) * ψ t
            ∂(padicUnitsPowMeasure p m)) :
    padicMorreyHerzENorm p n α₀ P₀ Q₀ lam₀ H ≤
      (∫⁻ t : Fin m → ℚ_[p], (∏ i : Fin m, w_tot i (t i)) * ψ t ∂(padicUnitsPowMeasure p m)) *
        ∏ i : Fin m, padicMorreyHerzENorm p n (α i) (P i) (Q i) (lam i) (f i) := by
  have hP₀_pos : 0 < P₀ := zero_lt_one.trans_le hP₀
  rw [padicMorreyHerzENorm_def]
  refine iSup_le fun k₀ ↦ ?_
  let lp : Fin m → ℤ → ℝ≥0∞ := fun i m' ↦
    eLpNorm (f i) (ENNReal.ofReal (Q i)) ((padicVecHaar p n).restrict (padicOriginSphere p n m'))
  let trunc : ℤ → ℝ≥0∞ := fun k ↦
    if k ≤ k₀ then
      ENNReal.ofReal ((p : ℝ) ^ (-(k₀ : ℝ) * lam₀)) *
        ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α₀))
    else 0
  let G : ℤ → (Fin m → ℚ_[p]) → ℝ≥0∞ := fun k t ↦
    trunc k * ((∏ i : Fin m, w_jac i (t i) * lp i (k + σ i (t i))) * ψ t)
  have hGk_meas : ∀ k : ℤ, AEMeasurable (G k) (padicUnitsPowMeasure p m) := by
    intro k
    have hprod : AEMeasurable (fun t : Fin m → ℚ_[p] ↦
        ∏ i : Fin m, w_jac i (t i) * lp i (k + σ i (t i))) (padicUnitsPowMeasure p m) := by
      refine Finset.aemeasurable_fun_prod Finset.univ fun i _ ↦ ?_
      have h1 : Measurable (fun t : Fin m → ℚ_[p] ↦ w_jac i (t i)) :=
        (hw_jac i).comp (measurable_pi_apply i)
      have h2 : Measurable (fun t : Fin m → ℚ_[p] ↦ lp i (k + σ i (t i))) :=
        ((Measurable.of_discrete (f := lp i)).comp
          (measurable_const.add (hσ i))).comp (measurable_pi_apply i)
      exact (h1.mul h2).aemeasurable
    exact aemeasurable_const.mul (hprod.mul hψ)
  have htrunc_eq : padicMorreyHerzTruncENorm p n α₀ P₀ Q₀ lam₀ k₀ H =
      eFamLpNorm (ENNReal.ofReal P₀) (fun k : ℤ ↦
        trunc k * eLpNorm H (ENNReal.ofReal Q₀)
          ((padicVecHaar p n).restrict (padicOriginSphere p n k))) := by
    rw [padicMorreyHerzTruncENorm_def]
    have htr : (fun k : ℤ ↦ trunc k * eLpNorm H (ENNReal.ofReal Q₀)
        ((padicVecHaar p n).restrict (padicOriginSphere p n k))) =
        fun k : ℤ ↦ ENNReal.ofReal ((p : ℝ) ^ (-(k₀ : ℝ) * lam₀)) *
          (if k ≤ k₀ then ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α₀)) *
            eLpNorm H (ENNReal.ofReal Q₀) ((padicVecHaar p n).restrict (padicOriginSphere p n k))
          else 0) := by
      ext k
      dsimp only [trunc]
      split_ifs <;> ring
    rw [htr, eFamLpNorm_const_mul, ite_eq_right (ENNReal.ofReal_ne_zero_iff.mpr hP₀_pos)]
  have hmink :
      padicMorreyHerzTruncENorm p n α₀ P₀ Q₀ lam₀ k₀ H ≤
        ∫⁻ t : Fin m → ℚ_[p],
          eFamLpNorm (ENNReal.ofReal P₀) (fun k : ℤ ↦ G k t)
            ∂(padicUnitsPowMeasure p m) := by
    rw [htrunc_eq]
    calc eFamLpNorm (ENNReal.ofReal P₀) (fun k : ℤ ↦
          trunc k * eLpNorm H (ENNReal.ofReal Q₀)
            ((padicVecHaar p n).restrict (padicOriginSphere p n k)))
      _ ≤ eFamLpNorm (ENNReal.ofReal P₀) (fun k : ℤ ↦
            ∫⁻ t : Fin m → ℚ_[p], G k t ∂(padicUnitsPowMeasure p m)) := by
          refine eFamLpNorm_mono fun k ↦ ?_
          have htr_top : trunc k ≠ ∞ := by
            dsimp only [trunc]
            split_ifs
            · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
            · exact ENNReal.zero_ne_top
          calc trunc k * eLpNorm H (ENNReal.ofReal Q₀)
                ((padicVecHaar p n).restrict (padicOriginSphere p n k))
            _ ≤ trunc k * ∫⁻ t : Fin m → ℚ_[p],
                  (∏ i : Fin m, w_jac i (t i) * lp i (k + σ i (t i))) * ψ t
                    ∂(padicUnitsPowMeasure p m) := by gcongr; exact hsphere k
            _ = ∫⁻ t : Fin m → ℚ_[p], G k t ∂(padicUnitsPowMeasure p m) :=
                (lintegral_const_mul' _ _ htr_top).symm
      _ ≤ ∫⁻ t : Fin m → ℚ_[p],
            eFamLpNorm (ENNReal.ofReal P₀) (fun k : ℤ ↦ G k t)
              ∂(padicUnitsPowMeasure p m) := by
          simp_rw [eFamLpNorm_eq_eLpNorm_count,
            eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hP₀_pos)
              ENNReal.ofReal_ne_top Measurable.of_discrete.aestronglyMeasurable,
            ENNReal.toReal_ofReal hP₀_pos.le, eNorm_eq_self]
          exact TauCeti.lintegral_Lp_lintegral_le (μ := (Measure.count : Measure ℤ))
            (ν := padicUnitsPowMeasure p m)
            (aemeasurable_uncurry_int Measure.count (padicUnitsPowMeasure p m) hGk_meas) hP₀
  refine hmink.trans ?_
  have hae : ∀ᵐ t ∂(padicUnitsPowMeasure p m),
      eFamLpNorm (ENNReal.ofReal P₀) (fun k : ℤ ↦ G k t) ≤
        ((∏ i : Fin m, w_tot i (t i)) * ψ t) *
          ∏ i : Fin m, padicMorreyHerzENorm p n (α i) (P i) (Q i) (lam i) (f i) := by
    filter_upwards [ae_coord_mem_padicUnitsSet p m] with t ht
    let u : Fin m → ℤ → ℝ≥0∞ := fun i m' ↦
      (if m' ≤ k₀ + σ i (t i) then
        ENNReal.ofReal ((p : ℝ) ^ (-((k₀ + σ i (t i) : ℤ) : ℝ) * lam i)) *
          ENNReal.ofReal ((p : ℝ) ^ ((m' : ℝ) * α i))
      else 0) * lp i m'
    have hw_prod :
        (∏ i : Fin m, ENNReal.ofReal ((p : ℝ) ^ ((σ i (t i) : ℝ) * (lam i - α i)))) *
          (∏ i : Fin m, w_jac i (t i)) =
          ∏ i : Fin m, w_tot i (t i) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ hw_eq i (t i) (ht i)
    have hGt : ∀ k : ℤ, G k t =
        ((∏ i : Fin m, w_tot i (t i)) * ψ t) * ∏ i : Fin m, u i (k + σ i (t i)) := by
      intro k
      calc G k t
        _ = ((∏ i : Fin m, ENNReal.ofReal ((p : ℝ) ^ ((σ i (t i) : ℝ) * (lam i - α i)))) *
              ∏ i : Fin m,
                if k + σ i (t i) ≤ k₀ + σ i (t i) then
                  ENNReal.ofReal ((p : ℝ) ^ (-((k₀ + σ i (t i) : ℤ) : ℝ) * lam i)) *
                    ENNReal.ofReal ((p : ℝ) ^ (((k + σ i (t i) : ℤ) : ℝ) * α i))
                else 0) *
              ((∏ i : Fin m, w_jac i (t i) * lp i (k + σ i (t i))) * ψ t) := by
            dsimp only [G, trunc]
            rw [morreyHerz_weight_factor p m hα hlam hP₀_pos hsumP (fun i ↦ σ i (t i)) k₀ k]
        _ = (((∏ i : Fin m, ENNReal.ofReal ((p : ℝ) ^ ((σ i (t i) : ℝ) * (lam i - α i)))) *
              (∏ i : Fin m, w_jac i (t i))) * ψ t) *
              ∏ i : Fin m, u i (k + σ i (t i)) := by
            dsimp only [u]
            simp only [Finset.prod_mul_distrib]
            ring
        _ = ((∏ i : Fin m, w_tot i (t i)) * ψ t) * ∏ i : Fin m, u i (k + σ i (t i)) := by
            rw [hw_prod]
    simp_rw [hGt]
    rw [eFamLpNorm_const_mul (ENNReal.ofReal P₀) ((∏ i : Fin m, w_tot i (t i)) * ψ t)
      (fun k : ℤ ↦ ∏ i : Fin m, u i (k + σ i (t i))),
      ite_eq_right (ENNReal.ofReal_ne_zero_iff.mpr hP₀_pos)]
    gcongr
    refine (eFamLpNorm_prod_shift_le m hP₀_pos hP hsumP u (fun i ↦ σ i (t i))).trans
      (Finset.prod_le_prod fun i _ ↦ ?_)
    have hPi_pos : 0 < P i := hP i
    have htrunc_i :
        eFamLpNorm (ENNReal.ofReal (P i)) (u i) =
          padicMorreyHerzTruncENorm p n (α i) (P i) (Q i) (lam i) (k₀ + σ i (t i)) (f i) := by
      rw [padicMorreyHerzTruncENorm_def]
      have htr_i : u i = fun m' : ℤ ↦
          ENNReal.ofReal ((p : ℝ) ^ (-((k₀ + σ i (t i) : ℤ) : ℝ) * lam i)) *
            (if m' ≤ k₀ + σ i (t i) then ENNReal.ofReal ((p : ℝ) ^ ((m' : ℝ) * α i)) * lp i m'
            else 0) := by
        ext m'
        dsimp only [u]
        split_ifs <;> ring
      rw [htr_i, eFamLpNorm_const_mul, ite_eq_right (ENNReal.ofReal_ne_zero_iff.mpr hPi_pos)]
    rw [htrunc_i]
    exact padicMorreyHerzTruncENorm_le p n (α i) (P i) (Q i) (lam i) (k₀ + σ i (t i)) (f i)
  calc ∫⁻ t : Fin m → ℚ_[p],
        eFamLpNorm (ENNReal.ofReal P₀) (fun k : ℤ ↦ G k t) ∂(padicUnitsPowMeasure p m)
    _ ≤ ∫⁻ t : Fin m → ℚ_[p],
          ((∏ i : Fin m, w_tot i (t i)) * ψ t) *
            ∏ i : Fin m, padicMorreyHerzENorm p n (α i) (P i) (Q i) (lam i) (f i)
          ∂(padicUnitsPowMeasure p m) := lintegral_mono_ae hae
    _ = (∫⁻ t : Fin m → ℚ_[p], (∏ i : Fin m, w_tot i (t i)) * ψ t ∂(padicUnitsPowMeasure p m)) *
          ∏ i : Fin m, padicMorreyHerzENorm p n (α i) (P i) (Q i) (lam i) (f i) := by
        let wfun : (Fin m → ℚ_[p]) → ℝ≥0∞ := fun t ↦ (∏ i : Fin m, w_tot i (t i)) * ψ t
        have hwfun : AEMeasurable wfun (padicUnitsPowMeasure p m) :=
          (Finset.measurable_prod Finset.univ fun i _ ↦
            (hw_tot i).comp (measurable_pi_apply i)).aemeasurable.mul hψ
        exact lintegral_mul_const'' _ hwfun

private lemma measurable_nnnorm_rpow (s : ℝ) :
    Measurable (fun t : ℚ_[p] ↦ (‖t‖₊ : ℝ≥0∞) ^ s) :=
  continuous_nnNorm.measurable.coe_nnreal_ennreal.pow_const s

omit [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] in
private lemma ofReal_rpow_mul_nnnorm_eq {t : ℚ_[p]} (ht : t ∈ padicUnitsSet p)
    (e a b c : ℝ) (h : e * a - (padicUnitExponent p t : ℝ) * b =
      -(padicUnitExponent p t : ℝ) * c) :
    ENNReal.ofReal ((p : ℝ) ^ (e * a)) * (‖t‖₊ : ℝ≥0∞) ^ b = (‖t‖₊ : ℝ≥0∞) ^ c := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  rw [nnnorm_rpow_eq_ofReal_rpow p ht, nnnorm_rpow_eq_ofReal_rpow p ht,
    ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hp_pos _).le, ← Real.rpow_add hp_pos,
    neg_mul, ← sub_eq_add_neg, h]

/-- **Extended Herz norm bound for $H^{p, m}_\psi$** (`main.tex`, Eqs. (2.5)–(2.6)). -/
theorem padicHomHerzENorm_padicMultilinearHardyENorm_le
    {α₀ : ℝ} {α : Fin m → ℝ} (hα : ∑ i : Fin m, α i = α₀)
    {P₀ : ℝ} (hP₀ : 1 ≤ P₀) {P : Fin m → ℝ} (hP : ∀ i, 0 < P i)
    (hsumP : ∑ i : Fin m, 1 / P i = 1 / P₀)
    {Q₀ : ℝ} (hQ₀ : 1 ≤ Q₀) {Q : Fin m → ℝ} (hQ : ∀ i, 0 < Q i)
    (hsumQ : ∑ i : Fin m, 1 / Q i = 1 / Q₀)
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    {f : Fin m → (Fin n → ℚ_[p]) → ℝ≥0∞}
    (hf : ∀ i : Fin m, AEMeasurable (f i) (padicVecHaar p n)) :
    padicHomHerzENorm p n α₀ P₀ Q₀ (padicMultilinearHardyENorm p n m ψ f) ≤
      padicMultilinearHardyHomWeight p n m α Q ψ *
        ∏ i : Fin m, padicHomHerzENorm p n (α i) (P i) (Q i) (f i) :=
  padicHomHerzENorm_le_of_sphere_bound p n m hα hP₀ hP hsumP
    (σ := fun _ t ↦ -(padicUnitExponent p t : ℤ))
    (fun _ ↦ measurable_neg.comp (Measurable.of_discrete.comp (measurable_padicUnitExponent p)))
    (fun i ↦ measurable_nnnorm_rpow p (-(n : ℝ) / Q i))
    (fun i ↦ measurable_nnnorm_rpow p (-(α i + (n : ℝ) / Q i)))
    (fun i t ht ↦ ofReal_rpow_mul_nnnorm_eq p ht _ _ _ _ (by push_cast; ring))
    hψ f (padicMultilinearHardyENorm p n m ψ f)
    (fun k ↦ by
      simpa only [sub_eq_add_neg] using
        eLpNorm_padicMultilinearHardyENorm_sphere_le p n m hQ₀ hQ hsumQ hψ hf k)

/-- **Extended Herz norm bound for $H^{p, m, *}_\psi$** (`main.tex` Theorem 2.2). -/
theorem padicHomHerzENorm_padicMultilinearHardyDualENorm_le
    {α₀ : ℝ} {α : Fin m → ℝ} (hα : ∑ i : Fin m, α i = α₀)
    {P₀ : ℝ} (hP₀ : 1 ≤ P₀) {P : Fin m → ℝ} (hP : ∀ i, 0 < P i)
    (hsumP : ∑ i : Fin m, 1 / P i = 1 / P₀)
    {Q₀ : ℝ} (hQ₀ : 1 ≤ Q₀) {Q : Fin m → ℝ} (hQ : ∀ i, 0 < Q i)
    (hsumQ : ∑ i : Fin m, 1 / Q i = 1 / Q₀)
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    {f : Fin m → (Fin n → ℚ_[p]) → ℝ≥0∞}
    (hf : ∀ i : Fin m, AEMeasurable (f i) (padicVecHaar p n)) :
    padicHomHerzENorm p n α₀ P₀ Q₀ (padicMultilinearHardyDualENorm p n m ψ f) ≤
      padicMultilinearHardyDualHomWeight p n m α Q ψ *
        ∏ i : Fin m, padicHomHerzENorm p n (α i) (P i) (Q i) (f i) :=
  padicHomHerzENorm_le_of_sphere_bound p n m hα hP₀ hP hsumP
    (σ := fun _ t ↦ (padicUnitExponent p t : ℤ))
    (fun _ ↦ Measurable.of_discrete.comp (measurable_padicUnitExponent p))
    (fun i ↦ measurable_nnnorm_rpow p (-(n : ℝ) * (1 - 1 / Q i)))
    (fun i ↦ measurable_nnnorm_rpow p (α i - (n : ℝ) * (1 - 1 / Q i)))
    (fun i t ht ↦ ofReal_rpow_mul_nnnorm_eq p ht _ _ _ _ (by push_cast; ring))
    hψ f (padicMultilinearHardyDualENorm p n m ψ f)
    (eLpNorm_padicMultilinearHardyDualENorm_sphere_le p n m hQ₀ hQ hsumQ hψ hf)

/-- **Extended Morrey-Herz norm bound for $H^{p, m}_\psi$** (`main.tex`, Eq. (3.5)). -/
theorem padicMorreyHerzENorm_padicMultilinearHardyENorm_le
    {α₀ : ℝ} {α : Fin m → ℝ} (hα : ∑ i : Fin m, α i = α₀)
    {P₀ : ℝ} (hP₀ : 1 ≤ P₀) {P : Fin m → ℝ} (hP : ∀ i, 0 < P i)
    (hsumP : ∑ i : Fin m, 1 / P i = 1 / P₀)
    {Q₀ : ℝ} (hQ₀ : 1 ≤ Q₀) {Q : Fin m → ℝ} (hQ : ∀ i, 0 < Q i)
    (hsumQ : ∑ i : Fin m, 1 / Q i = 1 / Q₀)
    {lam₀ : ℝ} {lam : Fin m → ℝ} (hlam : ∑ i : Fin m, lam i = lam₀)
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    {f : Fin m → (Fin n → ℚ_[p]) → ℝ≥0∞}
    (hf : ∀ i : Fin m, AEMeasurable (f i) (padicVecHaar p n)) :
    padicMorreyHerzENorm p n α₀ P₀ Q₀ lam₀ (padicMultilinearHardyENorm p n m ψ f) ≤
      padicMultilinearHardyMorreyWeight p n m α Q lam ψ *
        ∏ i : Fin m, padicMorreyHerzENorm p n (α i) (P i) (Q i) (lam i) (f i) :=
  padicMorreyHerzENorm_le_of_sphere_bound p n m hα hP₀ hP hsumP hlam
    (σ := fun _ t ↦ -(padicUnitExponent p t : ℤ))
    (fun _ ↦ measurable_neg.comp (Measurable.of_discrete.comp (measurable_padicUnitExponent p)))
    (fun i ↦ measurable_nnnorm_rpow p (-(n : ℝ) / Q i))
    (fun i ↦ measurable_nnnorm_rpow p (-(α i + (n : ℝ) / Q i - lam i)))
    (fun i t ht ↦ ofReal_rpow_mul_nnnorm_eq p ht _ _ _ _ (by push_cast; ring))
    hψ f (padicMultilinearHardyENorm p n m ψ f)
    (fun k ↦ by
      simpa only [sub_eq_add_neg] using
        eLpNorm_padicMultilinearHardyENorm_sphere_le p n m hQ₀ hQ hsumQ hψ hf k)

/-- **Extended Morrey-Herz norm bound for $H^{p, m, *}_\psi$** (`main.tex` Theorem 3.2). -/
theorem padicMorreyHerzENorm_padicMultilinearHardyDualENorm_le
    {α₀ : ℝ} {α : Fin m → ℝ} (hα : ∑ i : Fin m, α i = α₀)
    {P₀ : ℝ} (hP₀ : 1 ≤ P₀) {P : Fin m → ℝ} (hP : ∀ i, 0 < P i)
    (hsumP : ∑ i : Fin m, 1 / P i = 1 / P₀)
    {Q₀ : ℝ} (hQ₀ : 1 ≤ Q₀) {Q : Fin m → ℝ} (hQ : ∀ i, 0 < Q i)
    (hsumQ : ∑ i : Fin m, 1 / Q i = 1 / Q₀)
    {lam₀ : ℝ} {lam : Fin m → ℝ} (hlam : ∑ i : Fin m, lam i = lam₀)
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    {f : Fin m → (Fin n → ℚ_[p]) → ℝ≥0∞}
    (hf : ∀ i : Fin m, AEMeasurable (f i) (padicVecHaar p n)) :
    padicMorreyHerzENorm p n α₀ P₀ Q₀ lam₀ (padicMultilinearHardyDualENorm p n m ψ f) ≤
      padicMultilinearHardyDualMorreyWeight p n m α Q lam ψ *
        ∏ i : Fin m, padicMorreyHerzENorm p n (α i) (P i) (Q i) (lam i) (f i) :=
  padicMorreyHerzENorm_le_of_sphere_bound p n m hα hP₀ hP hsumP hlam
    (σ := fun _ t ↦ (padicUnitExponent p t : ℤ))
    (fun _ ↦ Measurable.of_discrete.comp (measurable_padicUnitExponent p))
    (fun i ↦ measurable_nnnorm_rpow p (-(n : ℝ) * (1 - 1 / Q i)))
    (fun i ↦ measurable_nnnorm_rpow p (α i - lam i - (n : ℝ) * (1 - 1 / Q i)))
    (fun i t ht ↦ ofReal_rpow_mul_nnnorm_eq p ht _ _ _ _ (by push_cast; ring))
    hψ f (padicMultilinearHardyDualENorm p n m ψ f)
    (eLpNorm_padicMultilinearHardyDualENorm_sphere_le p n m hQ₀ hQ hsumQ hψ hf)

end ExtendedNormBoundednessEstimates

section BochnerHerzAndMorreyHerzBounds

variable (p : ℕ) [Fact p.Prime] (n m : ℕ) [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

theorem padicHomHerzENorm_enorm {α P Q : ℝ} {f : (Fin n → ℚ_[p]) → ℝ}
    (hf : AEStronglyMeasurable f (padicVecHaar p n)) :
    padicHomHerzENorm p n α P Q (fun y ↦ (‖f y‖ₑ : ℝ≥0∞)) = padicHomHerzENorm p n α P Q f := by
  simp_rw [padicHomHerzENorm_def]
  congr 1
  ext k
  rw [eLpNorm_eNorm f hf.restrict]

theorem padicMorreyHerzENorm_enorm {α P Q lam : ℝ} {f : (Fin n → ℚ_[p]) → ℝ}
    (hf : AEStronglyMeasurable f (padicVecHaar p n)) :
    padicMorreyHerzENorm p n α P Q lam (fun y ↦ (‖f y‖ₑ : ℝ≥0∞)) =
      padicMorreyHerzENorm p n α P Q lam f := by
  simp_rw [padicMorreyHerzENorm_def, padicMorreyHerzTruncENorm_def]
  congr 1
  ext k₀
  congr 2
  ext k
  split_ifs
  · rw [eLpNorm_eNorm f hf.restrict]
  · rfl

/-- Extended Herz norm bound for the Bochner operator `padicMultilinearHardy`. -/
theorem padicHomHerzENorm_padicMultilinearHardy_le
    {α₀ : ℝ} {α : Fin m → ℝ} (hα : ∑ i : Fin m, α i = α₀)
    {P₀ : ℝ} (hP₀ : 1 ≤ P₀) {P : Fin m → ℝ} (hP : ∀ i, 0 < P i)
    (hsumP : ∑ i : Fin m, 1 / P i = 1 / P₀)
    {Q₀ : ℝ} (hQ₀ : 1 ≤ Q₀) {Q : Fin m → ℝ} (hQ : ∀ i, 0 < Q i)
    (hsumQ : ∑ i : Fin m, 1 / Q i = 1 / Q₀)
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    {f : Fin m → (Fin n → ℚ_[p]) → ℝ}
    (hf : ∀ i : Fin m, AEStronglyMeasurable (f i) (padicVecHaar p n)) :
    padicHomHerzENorm p n α₀ P₀ Q₀ (padicMultilinearHardy p n m ψ f) ≤
      padicMultilinearHardyHomWeight p n m α Q ψ *
        ∏ i : Fin m, padicHomHerzENorm p n (α i) (P i) (Q i) (f i) := by
  have hmeas_hardy :
      AEStronglyMeasurable (padicMultilinearHardy p n m ψ f) (padicVecHaar p n) :=
    aestronglyMeasurable_padicMultilinearHardy p n m hψ hf
  have hmono :
      padicHomHerzENorm p n α₀ P₀ Q₀ (padicMultilinearHardy p n m ψ f) ≤
        padicHomHerzENorm p n α₀ P₀ Q₀
          (padicMultilinearHardyENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ)) :=
    padicHomHerzENorm_mono_ae p n α₀ P₀ Q₀ hmeas_hardy
      (ae_of_all _ fun x ↦ by
        rw [eNorm_eq_self]
        exact enorm_padicMultilinearHardy_le p n m ψ f x)
  have hbound := padicHomHerzENorm_padicMultilinearHardyENorm_le p n m hα hP₀ hP hsumP hQ₀ hQ
    hsumQ hψ (f := fun i y ↦ ‖f i y‖ₑ) (fun i ↦ (hf i).eNorm)
  have heq :
      (∏ i : Fin m,
        padicHomHerzENorm p n (α i) (P i) (Q i) (fun y ↦ (‖f i y‖ₑ : ℝ≥0∞))) =
        ∏ i : Fin m, padicHomHerzENorm p n (α i) (P i) (Q i) (f i) :=
    Finset.prod_congr rfl fun i _ ↦ padicHomHerzENorm_enorm p n (hf i)
  exact hmono.trans (hbound.trans_eq (by rw [heq]))

/-- Extended Herz norm bound for the dual Bochner operator `padicMultilinearHardyDual`. -/
theorem padicHomHerzENorm_padicMultilinearHardyDual_le
    {α₀ : ℝ} {α : Fin m → ℝ} (hα : ∑ i : Fin m, α i = α₀)
    {P₀ : ℝ} (hP₀ : 1 ≤ P₀) {P : Fin m → ℝ} (hP : ∀ i, 0 < P i)
    (hsumP : ∑ i : Fin m, 1 / P i = 1 / P₀)
    {Q₀ : ℝ} (hQ₀ : 1 ≤ Q₀) {Q : Fin m → ℝ} (hQ : ∀ i, 0 < Q i)
    (hsumQ : ∑ i : Fin m, 1 / Q i = 1 / Q₀)
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    {f : Fin m → (Fin n → ℚ_[p]) → ℝ}
    (hf : ∀ i : Fin m, AEStronglyMeasurable (f i) (padicVecHaar p n)) :
    padicHomHerzENorm p n α₀ P₀ Q₀ (padicMultilinearHardyDual p n m ψ f) ≤
      padicMultilinearHardyDualHomWeight p n m α Q ψ *
        ∏ i : Fin m, padicHomHerzENorm p n (α i) (P i) (Q i) (f i) := by
  have hmeas_hardy :
      AEStronglyMeasurable (padicMultilinearHardyDual p n m ψ f) (padicVecHaar p n) :=
    aestronglyMeasurable_padicMultilinearHardyDual p n m hψ hf
  have hmono :
      padicHomHerzENorm p n α₀ P₀ Q₀ (padicMultilinearHardyDual p n m ψ f) ≤
        padicHomHerzENorm p n α₀ P₀ Q₀
          (padicMultilinearHardyDualENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ)) :=
    padicHomHerzENorm_mono_ae p n α₀ P₀ Q₀ hmeas_hardy
      (ae_of_all _ fun x ↦ by
        rw [eNorm_eq_self]
        exact enorm_padicMultilinearHardyDual_le p n m ψ f x)
  have hbound := padicHomHerzENorm_padicMultilinearHardyDualENorm_le p n m hα hP₀ hP hsumP hQ₀
    hQ hsumQ hψ (f := fun i y ↦ ‖f i y‖ₑ) (fun i ↦ (hf i).eNorm)
  have heq :
      (∏ i : Fin m,
        padicHomHerzENorm p n (α i) (P i) (Q i) (fun y ↦ (‖f i y‖ₑ : ℝ≥0∞))) =
        ∏ i : Fin m, padicHomHerzENorm p n (α i) (P i) (Q i) (f i) :=
    Finset.prod_congr rfl fun i _ ↦ padicHomHerzENorm_enorm p n (hf i)
  exact hmono.trans (hbound.trans_eq (by rw [heq]))

/-- Extended Morrey-Herz norm bound for the Bochner operator `padicMultilinearHardy`. -/
theorem padicMorreyHerzENorm_padicMultilinearHardy_le
    {α₀ : ℝ} {α : Fin m → ℝ} (hα : ∑ i : Fin m, α i = α₀)
    {P₀ : ℝ} (hP₀ : 1 ≤ P₀) {P : Fin m → ℝ} (hP : ∀ i, 0 < P i)
    (hsumP : ∑ i : Fin m, 1 / P i = 1 / P₀)
    {Q₀ : ℝ} (hQ₀ : 1 ≤ Q₀) {Q : Fin m → ℝ} (hQ : ∀ i, 0 < Q i)
    (hsumQ : ∑ i : Fin m, 1 / Q i = 1 / Q₀)
    {lam₀ : ℝ} {lam : Fin m → ℝ} (hlam : ∑ i : Fin m, lam i = lam₀)
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    {f : Fin m → (Fin n → ℚ_[p]) → ℝ}
    (hf : ∀ i : Fin m, AEStronglyMeasurable (f i) (padicVecHaar p n)) :
    padicMorreyHerzENorm p n α₀ P₀ Q₀ lam₀ (padicMultilinearHardy p n m ψ f) ≤
      padicMultilinearHardyMorreyWeight p n m α Q lam ψ *
        ∏ i : Fin m, padicMorreyHerzENorm p n (α i) (P i) (Q i) (lam i) (f i) := by
  have hmeas_hardy :
      AEStronglyMeasurable (padicMultilinearHardy p n m ψ f) (padicVecHaar p n) :=
    aestronglyMeasurable_padicMultilinearHardy p n m hψ hf
  have hmono :
      padicMorreyHerzENorm p n α₀ P₀ Q₀ lam₀ (padicMultilinearHardy p n m ψ f) ≤
        padicMorreyHerzENorm p n α₀ P₀ Q₀ lam₀
          (padicMultilinearHardyENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ)) :=
    padicMorreyHerzENorm_mono_ae p n α₀ P₀ Q₀ lam₀ hmeas_hardy
      (ae_of_all _ fun x ↦ by
        rw [eNorm_eq_self]
        exact enorm_padicMultilinearHardy_le p n m ψ f x)
  have hbound := padicMorreyHerzENorm_padicMultilinearHardyENorm_le p n m hα hP₀ hP hsumP hQ₀
    hQ hsumQ hlam hψ (f := fun i y ↦ ‖f i y‖ₑ) (fun i ↦ (hf i).eNorm)
  have heq :
      (∏ i : Fin m,
        padicMorreyHerzENorm p n (α i) (P i) (Q i) (lam i) (fun y ↦ (‖f i y‖ₑ : ℝ≥0∞))) =
        ∏ i : Fin m, padicMorreyHerzENorm p n (α i) (P i) (Q i) (lam i) (f i) :=
    Finset.prod_congr rfl fun i _ ↦ padicMorreyHerzENorm_enorm p n (hf i)
  exact hmono.trans (hbound.trans_eq (by rw [heq]))

/-- Extended Morrey-Herz norm bound for the dual Bochner operator `padicMultilinearHardyDual`. -/
theorem padicMorreyHerzENorm_padicMultilinearHardyDual_le
    {α₀ : ℝ} {α : Fin m → ℝ} (hα : ∑ i : Fin m, α i = α₀)
    {P₀ : ℝ} (hP₀ : 1 ≤ P₀) {P : Fin m → ℝ} (hP : ∀ i, 0 < P i)
    (hsumP : ∑ i : Fin m, 1 / P i = 1 / P₀)
    {Q₀ : ℝ} (hQ₀ : 1 ≤ Q₀) {Q : Fin m → ℝ} (hQ : ∀ i, 0 < Q i)
    (hsumQ : ∑ i : Fin m, 1 / Q i = 1 / Q₀)
    {lam₀ : ℝ} {lam : Fin m → ℝ} (hlam : ∑ i : Fin m, lam i = lam₀)
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    {f : Fin m → (Fin n → ℚ_[p]) → ℝ}
    (hf : ∀ i : Fin m, AEStronglyMeasurable (f i) (padicVecHaar p n)) :
    padicMorreyHerzENorm p n α₀ P₀ Q₀ lam₀ (padicMultilinearHardyDual p n m ψ f) ≤
      padicMultilinearHardyDualMorreyWeight p n m α Q lam ψ *
        ∏ i : Fin m, padicMorreyHerzENorm p n (α i) (P i) (Q i) (lam i) (f i) := by
  have hmeas_hardy :
      AEStronglyMeasurable (padicMultilinearHardyDual p n m ψ f) (padicVecHaar p n) :=
    aestronglyMeasurable_padicMultilinearHardyDual p n m hψ hf
  have hmono :
      padicMorreyHerzENorm p n α₀ P₀ Q₀ lam₀ (padicMultilinearHardyDual p n m ψ f) ≤
        padicMorreyHerzENorm p n α₀ P₀ Q₀ lam₀
          (padicMultilinearHardyDualENorm p n m ψ (fun i y ↦ ‖f i y‖ₑ)) :=
    padicMorreyHerzENorm_mono_ae p n α₀ P₀ Q₀ lam₀ hmeas_hardy
      (ae_of_all _ fun x ↦ by
        rw [eNorm_eq_self]
        exact enorm_padicMultilinearHardyDual_le p n m ψ f x)
  have hbound := padicMorreyHerzENorm_padicMultilinearHardyDualENorm_le p n m hα hP₀ hP hsumP
    hQ₀ hQ hsumQ hlam hψ (f := fun i y ↦ ‖f i y‖ₑ) (fun i ↦ (hf i).eNorm)
  have heq :
      (∏ i : Fin m,
        padicMorreyHerzENorm p n (α i) (P i) (Q i) (lam i) (fun y ↦ (‖f i y‖ₑ : ℝ≥0∞))) =
        ∏ i : Fin m, padicMorreyHerzENorm p n (α i) (P i) (Q i) (lam i) (f i) :=
    Finset.prod_congr rfl fun i _ ↦ padicMorreyHerzENorm_enorm p n (hf i)
  exact hmono.trans (hbound.trans_eq (by rw [heq]))

/-- Membership of $H^{p, m}_\psi(f_1, \dots, f_m)$ in
$\dot{K}^{\alpha_0, P_0}_{Q_0}(\mathbb{Q}_p^n)$ when $W_\psi^{\mathrm{Hom}} < \infty$
(`main.tex` Theorem 2.1, sufficiency). -/
theorem memPadicHomHerz_padicMultilinearHardy [NeZero n]
    {α₀ : ℝ} {α : Fin m → ℝ} (hα : ∑ i : Fin m, α i = α₀)
    {P₀ : ℝ} (hP₀ : 1 ≤ P₀) {P : Fin m → ℝ} (hP : ∀ i, 0 < P i)
    (hsumP : ∑ i : Fin m, 1 / P i = 1 / P₀)
    {Q₀ : ℝ} (hQ₀ : 1 ≤ Q₀) {Q : Fin m → ℝ} (hQ : ∀ i, 0 < Q i)
    (hsumQ : ∑ i : Fin m, 1 / Q i = 1 / Q₀)
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    (hW : padicMultilinearHardyHomWeight p n m α Q ψ < ∞)
    {f : Fin m → (Fin n → ℚ_[p]) → ℝ}
    (hf : ∀ i : Fin m, MemPadicHomHerz p n (α i) (P i) (Q i) (f i)) :
    MemPadicHomHerz p n α₀ P₀ Q₀ (padicMultilinearHardy p n m ψ f) := by
  have hP₀_pos : 0 < P₀ := zero_lt_one.trans_le hP₀
  have hQ₀_pos : 0 < Q₀ := zero_lt_one.trans_le hQ₀
  rw [memPadicHomHerz_iff p n hP₀_pos hQ₀_pos]
  refine ⟨aestronglyMeasurable_padicMultilinearHardy p n m hψ
    (fun i ↦ (hf i).aestronglyMeasurable p n), ?_⟩
  refine lt_of_le_of_lt (padicHomHerzENorm_padicMultilinearHardy_le p n m hα hP₀ hP hsumP hQ₀
    hQ hsumQ hψ (fun i ↦ (hf i).aestronglyMeasurable p n)) ?_
  exact ENNReal.mul_lt_top hW (ENNReal.prod_lt_top fun i _ ↦ (hf i).2)

/-- Membership of $H^{p, m, *}_\psi(f_1, \dots, f_m)$ in
$\dot{K}^{\alpha_0, P_0}_{Q_0}(\mathbb{Q}_p^n)$ when $W_\psi^{\mathrm{Hom}, *} < \infty$
(`main.tex` Theorem 2.2, sufficiency). -/
theorem memPadicHomHerz_padicMultilinearHardyDual [NeZero n]
    {α₀ : ℝ} {α : Fin m → ℝ} (hα : ∑ i : Fin m, α i = α₀)
    {P₀ : ℝ} (hP₀ : 1 ≤ P₀) {P : Fin m → ℝ} (hP : ∀ i, 0 < P i)
    (hsumP : ∑ i : Fin m, 1 / P i = 1 / P₀)
    {Q₀ : ℝ} (hQ₀ : 1 ≤ Q₀) {Q : Fin m → ℝ} (hQ : ∀ i, 0 < Q i)
    (hsumQ : ∑ i : Fin m, 1 / Q i = 1 / Q₀)
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    (hW : padicMultilinearHardyDualHomWeight p n m α Q ψ < ∞)
    {f : Fin m → (Fin n → ℚ_[p]) → ℝ}
    (hf : ∀ i : Fin m, MemPadicHomHerz p n (α i) (P i) (Q i) (f i)) :
    MemPadicHomHerz p n α₀ P₀ Q₀ (padicMultilinearHardyDual p n m ψ f) := by
  have hP₀_pos : 0 < P₀ := zero_lt_one.trans_le hP₀
  have hQ₀_pos : 0 < Q₀ := zero_lt_one.trans_le hQ₀
  rw [memPadicHomHerz_iff p n hP₀_pos hQ₀_pos]
  refine ⟨aestronglyMeasurable_padicMultilinearHardyDual p n m hψ
    (fun i ↦ (hf i).aestronglyMeasurable p n), ?_⟩
  refine lt_of_le_of_lt (padicHomHerzENorm_padicMultilinearHardyDual_le p n m hα hP₀ hP hsumP
    hQ₀ hQ hsumQ hψ (fun i ↦ (hf i).aestronglyMeasurable p n)) ?_
  exact ENNReal.mul_lt_top hW (ENNReal.prod_lt_top fun i _ ↦ (hf i).2)

/-- Membership of $H^{p, m}_\psi(f_1, \dots, f_m)$ in
$M\dot{K}^{\alpha_0, \lambda_0}_{P_0, Q_0}(\mathbb{Q}_p^n)$ when $W_\psi^{\mathrm{MH}} < \infty$
(`main.tex` Theorem 3.1, sufficiency). -/
theorem memPadicMorreyHerz_padicMultilinearHardy [NeZero n]
    {α₀ : ℝ} {α : Fin m → ℝ} (hα : ∑ i : Fin m, α i = α₀)
    {P₀ : ℝ} (hP₀ : 1 ≤ P₀) {P : Fin m → ℝ} (hP : ∀ i, 0 < P i)
    (hsumP : ∑ i : Fin m, 1 / P i = 1 / P₀)
    {Q₀ : ℝ} (hQ₀ : 1 ≤ Q₀) {Q : Fin m → ℝ} (hQ : ∀ i, 0 < Q i)
    (hsumQ : ∑ i : Fin m, 1 / Q i = 1 / Q₀)
    {lam₀ : ℝ} {lam : Fin m → ℝ} (hlam : ∑ i : Fin m, lam i = lam₀)
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    (hW : padicMultilinearHardyMorreyWeight p n m α Q lam ψ < ∞)
    {f : Fin m → (Fin n → ℚ_[p]) → ℝ}
    (hf : ∀ i : Fin m, MemPadicMorreyHerz p n (α i) (P i) (Q i) (lam i) (f i)) :
    MemPadicMorreyHerz p n α₀ P₀ Q₀ lam₀ (padicMultilinearHardy p n m ψ f) := by
  have hP₀_pos : 0 < P₀ := zero_lt_one.trans_le hP₀
  have hQ₀_pos : 0 < Q₀ := zero_lt_one.trans_le hQ₀
  rw [memPadicMorreyHerz_iff p n hP₀_pos hQ₀_pos]
  refine ⟨aestronglyMeasurable_padicMultilinearHardy p n m hψ
    (fun i ↦ (hf i).aestronglyMeasurable p n), ?_⟩
  refine lt_of_le_of_lt (padicMorreyHerzENorm_padicMultilinearHardy_le p n m hα hP₀ hP hsumP
    hQ₀ hQ hsumQ hlam hψ (fun i ↦ (hf i).aestronglyMeasurable p n)) ?_
  exact ENNReal.mul_lt_top hW (ENNReal.prod_lt_top fun i _ ↦ (hf i).2)

/-- Membership of $H^{p, m, *}_\psi(f_1, \dots, f_m)$ in
$M\dot{K}^{\alpha_0, \lambda_0}_{P_0, Q_0}(\mathbb{Q}_p^n)$ when $W_\psi^{\mathrm{MH}, *} < \infty$
(`main.tex` Theorem 3.2, sufficiency). -/
theorem memPadicMorreyHerz_padicMultilinearHardyDual [NeZero n]
    {α₀ : ℝ} {α : Fin m → ℝ} (hα : ∑ i : Fin m, α i = α₀)
    {P₀ : ℝ} (hP₀ : 1 ≤ P₀) {P : Fin m → ℝ} (hP : ∀ i, 0 < P i)
    (hsumP : ∑ i : Fin m, 1 / P i = 1 / P₀)
    {Q₀ : ℝ} (hQ₀ : 1 ≤ Q₀) {Q : Fin m → ℝ} (hQ : ∀ i, 0 < Q i)
    (hsumQ : ∑ i : Fin m, 1 / Q i = 1 / Q₀)
    {lam₀ : ℝ} {lam : Fin m → ℝ} (hlam : ∑ i : Fin m, lam i = lam₀)
    {ψ : (Fin m → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p m))
    (hW : padicMultilinearHardyDualMorreyWeight p n m α Q lam ψ < ∞)
    {f : Fin m → (Fin n → ℚ_[p]) → ℝ}
    (hf : ∀ i : Fin m, MemPadicMorreyHerz p n (α i) (P i) (Q i) (lam i) (f i)) :
    MemPadicMorreyHerz p n α₀ P₀ Q₀ lam₀ (padicMultilinearHardyDual p n m ψ f) := by
  have hP₀_pos : 0 < P₀ := zero_lt_one.trans_le hP₀
  have hQ₀_pos : 0 < Q₀ := zero_lt_one.trans_le hQ₀
  rw [memPadicMorreyHerz_iff p n hP₀_pos hQ₀_pos]
  refine ⟨aestronglyMeasurable_padicMultilinearHardyDual p n m hψ
    (fun i ↦ (hf i).aestronglyMeasurable p n), ?_⟩
  refine lt_of_le_of_lt (padicMorreyHerzENorm_padicMultilinearHardyDual_le p n m hα hP₀ hP hsumP
    hQ₀ hQ hsumQ hlam hψ (fun i ↦ (hf i).aestronglyMeasurable p n)) ?_
  exact ENNReal.mul_lt_top hW (ENNReal.prod_lt_top fun i _ ↦ (hf i).2)

end BochnerHerzAndMorreyHerzBounds

end Papers.arxiv_2003_02009
