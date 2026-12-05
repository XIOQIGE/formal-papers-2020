module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Julia Brandes and Igor E. Shparlinski, "Two-dimensional Weyl sums failing square-root
cancellation along lines", arXiv:2012.08877v1 (https://arxiv.org/abs/2012.08877v1; Arkiv för
Matematik 61 (2023), no. 2, Art. 1, DOI: https://doi.org/10.4310/arkiv.2023.v61.n2.a1). Original
paper copyright (c) 2020, 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2012_08877.RationalApprox
public import Papers.arxiv_2012_08877.SecondMoment

import PaperLib.NumberTheory.DiophantineApproximation.Metric.DenseScaleSieve
import Mathlib.Tactic.NormNum.Prime

/-!
# Prime-Denominator Diophantine Approximation and Main Lower-Bound Theorem

This module constructs the full-measure unit-torus set
`Papers.«arxiv_2012_08877».primeApproxTorusSet` of
points well-approximated infinitely often by fractions with prime denominators, proves the
prime-denominator metric approximation lemma on `UnitAddCircle`, establishes the main lower bound
showing that `Papers.«arxiv_2012_08877».twoDimWeylSumTorus` fails square-root cancellation along
almost all
linear slices of the unit torus, and verifies joint non-vacuity on concrete higher-degree
polynomials.

## Main declarations

- `Papers.«arxiv_2012_08877».primeApproxTorusSet`,
  `Papers.«arxiv_2012_08877».primeApproxTorusSet_def`,
  `Papers.«arxiv_2012_08877».mem_primeApproxTorusSet_iff`,
  `Papers.«arxiv_2012_08877».measurableSet_primeApproxTorusSet`,
  `Papers.«arxiv_2012_08877».volume_primeApproxTorusSet_compl_eq_zero`,
  `Papers.«arxiv_2012_08877».volume_primeApproxTorusSet_eq_one`,
  `Papers.«arxiv_2012_08877».primeApproxTorusSet_nonempty`,
  `Papers.«arxiv_2012_08877».zero_notMem_primeApproxTorusSet`:
  full-measure prime-denominator $\mu = 2$ approximable set on `UnitAddCircle` and basic API.
- `Papers.«arxiv_2012_08877».exists_fullMeasure_prime_approx_torus`:
  full-measure existence of infinitely many prime-denominator approximations
  $\|\alpha - a/p\|_{\mathbb{T}} < p^{-2}$.
- `Papers.«arxiv_2012_08877».exists_fullMeasure_twoDimWeylSumTorus_large`:
  main lower bound $\sup_{\alpha_1 \in \mathbb{T}} |f(\alpha_1, \alpha_2)| \ge c P^{3/4 - \tau}$
  for arbitrarily large $P$ on a full-measure set of slices $\alpha_2 \in \mathbb{T}$.

## Source correspondence

- `main.tex` (`arXiv:2012.08877v1`):
  - Lemma 3 (Section 3): `Papers.«arxiv_2012_08877».primeApproxTorusSet`,
    `Papers.«arxiv_2012_08877».exists_fullMeasure_prime_approx_torus`.
  - Theorem 1 (Section 1 and Section 3):
    `Papers.«arxiv_2012_08877».exists_fullMeasure_twoDimWeylSumTorus_large`.
-/

public section

open scoped Polynomial
open CircleMethod

namespace Papers.«arxiv_2012_08877»

/-! ### Prime-denominator Diophantine approximation on the unit torus -/

/-- The subset $\mathscr{C} \subseteq \mathbb{T}$ of torus points $\alpha \in \mathbb{R}/\mathbb{Z}$
approximable within $p^{-2}$ by reduced rationals $a/p$ for infinitely many odd primes $p > 2$. -/
noncomputable def primeApproxTorusSet : Set UnitAddCircle :=
  Filter.blimsup
    (fun p : ℕ ↦ ⋃ a : ℤ, if IsCoprime a (p : ℤ) then
      Metric.ball (((a : ℝ) / p : ℝ) : UnitAddCircle) (1 / (p : ℝ) ^ 2) else ∅)
    Filter.atTop (fun p ↦ p.Prime ∧ 2 < p)

/-- Definitional equality for `CircleMethod.primeApproxTorusSet`. -/
theorem primeApproxTorusSet_def :
    primeApproxTorusSet =
      Filter.blimsup
        (fun p : ℕ ↦ ⋃ a : ℤ, if IsCoprime a (p : ℤ) then
          Metric.ball (((a : ℝ) / p : ℝ) : UnitAddCircle) (1 / (p : ℝ) ^ 2) else ∅)
        Filter.atTop (fun p ↦ p.Prime ∧ 2 < p) := by
  rfl

/-- Membership characterization for `CircleMethod.primeApproxTorusSet`. -/
@[simp, grind =]
theorem mem_primeApproxTorusSet_iff {α : UnitAddCircle} :
    α ∈ primeApproxTorusSet ↔
      ∃ᶠ p : ℕ in Filter.atTop, p.Prime ∧ 2 < p ∧ ∃ a : ℤ,
        IsCoprime a (p : ℤ) ∧ ‖α - (((a : ℝ) / p : ℝ) : UnitAddCircle)‖ < 1 / (p : ℝ) ^ 2 := by
  rw [primeApproxTorusSet_def, Filter.blimsup_eq_limsup, Filter.mem_limsup_iff_frequently_mem,
    Filter.frequently_inf_principal]
  refine Filter.frequently_congr (Filter.Eventually.of_forall fun p ↦ ?_)
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨a, ha⟩
    by_cases hcop : IsCoprime a (p : ℤ)
    · simp only [hcop, ↓reduceIte, Metric.mem_ball, dist_eq_norm] at ha
      exact ⟨a, hcop, ha⟩
    · simp only [hcop, ↓reduceIte, Set.mem_empty_iff_false] at ha
  · rintro ⟨a, hcop, ha⟩
    refine ⟨a, ?_⟩
    simp only [hcop, ↓reduceIte, Metric.mem_ball, dist_eq_norm]
    exact ha

/-- Measurability of `CircleMethod.primeApproxTorusSet`. -/
theorem measurableSet_primeApproxTorusSet : MeasurableSet primeApproxTorusSet := by
  rw [primeApproxTorusSet_def]
  refine MeasurableSet.measurableSet_blimsup fun p _ ↦ ?_
  refine MeasurableSet.iUnion fun a ↦ ?_
  split_ifs
  · exact Metric.isOpen_ball.measurableSet
  · exact MeasurableSet.empty

private lemma preimage_primeApproxTorusSet_eq :
    ((↑) : ℝ → UnitAddCircle) ⁻¹' primeApproxTorusSet = TauCeti.primeMulApproxSet 1 1 2 := by
  ext x
  rw [Set.mem_preimage, mem_primeApproxTorusSet_iff, TauCeti.mem_primeMulApproxSet]
  refine Filter.frequently_congr (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [show max 1 2 = 2 by decide, one_mul, Real.rpow_two]
  refine and_congr_right fun _ ↦ and_congr_right fun hp_gt ↦ ⟨?_, ?_⟩
  · rintro ⟨a, ha_cop, hnorm⟩
    rw [← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq] at hnorm
    let k : ℤ := round (x - (a : ℝ) / p)
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine ⟨a + (p : ℤ) * k, ?_, ?_⟩
    · simpa [mul_comm (p : ℤ) k] using ha_cop.add_mul_left_left k
    · have heq : x - ((a + (p : ℤ) * k : ℤ) : ℝ) / (p : ℝ) = x - (a : ℝ) / p - (k : ℝ) := by
        push_cast
        field_simp [hp_ne]
        ring
      rwa [heq]
  · rintro ⟨a, ha_cop, hlt⟩
    refine ⟨a, ha_cop, ?_⟩
    rw [← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq]
    have hle : |x - (a : ℝ) / p - (round (x - (a : ℝ) / p) : ℝ)| ≤
        |x - (a : ℝ) / p - ((0 : ℤ) : ℝ)| :=
      round_le (x - (a : ℝ) / p) 0
    rw [Int.cast_zero, sub_zero] at hle
    exact hle.trans_lt hlt

/-- The complement of `CircleMethod.primeApproxTorusSet` has Haar measure zero on
`UnitAddCircle`. -/
theorem volume_primeApproxTorusSet_compl_eq_zero :
    MeasureTheory.volume primeApproxTorusSetᶜ = 0 := by
  have hnull : MeasureTheory.volume (TauCeti.primeMulApproxSet 1 1 2)ᶜ = 0 :=
    MeasureTheory.ae_iff.mp (TauCeti.ae_mem_primeMulApproxSet_two le_rfl zero_lt_one)
  have hpre :
      ((↑) : ℝ → UnitAddCircle) ⁻¹' primeApproxTorusSetᶜ = (TauCeti.primeMulApproxSet 1 1 2)ᶜ := by
    rw [Set.preimage_compl, preimage_primeApproxTorusSet_eq]
  have hmp := UnitAddCircle.measurePreserving_mk 0
  have hmeas : MeasurableSet (((↑) : ℝ → UnitAddCircle) ⁻¹' primeApproxTorusSetᶜ) :=
    measurableSet_primeApproxTorusSet.compl.preimage AddCircle.measurable_mk'
  rw [← hmp.measure_preimage measurableSet_primeApproxTorusSet.compl.nullMeasurableSet,
    MeasureTheory.Measure.restrict_apply hmeas, hpre]
  exact MeasureTheory.measure_mono_null Set.inter_subset_left hnull

/-- `CircleMethod.primeApproxTorusSet` has full Haar measure $1$ on `UnitAddCircle`. -/
theorem volume_primeApproxTorusSet_eq_one :
    MeasureTheory.volume primeApproxTorusSet = 1 := by
  have hdiff : primeApproxTorusSet = Set.univ \ primeApproxTorusSetᶜ := by
    ext α
    simp
  rw [hdiff, MeasureTheory.measure_sdiff_null volume_primeApproxTorusSet_compl_eq_zero]
  exact UnitAddCircle.measure_univ

private lemma nonempty_of_volume_compl_eq_zero {C : Set UnitAddCircle}
    (hC : MeasureTheory.volume Cᶜ = 0) : C.Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  intro hemp
  rw [hemp, Set.compl_empty, UnitAddCircle.measure_univ] at hC
  exact one_ne_zero hC

/-- `CircleMethod.primeApproxTorusSet` is nonempty. -/
theorem primeApproxTorusSet_nonempty : primeApproxTorusSet.Nonempty :=
  nonempty_of_volume_compl_eq_zero volume_primeApproxTorusSet_compl_eq_zero

/-- Negative non-vacuity witness: $0 \notin \mathrm{primeApproxTorusSet}$. -/
theorem zero_notMem_primeApproxTorusSet : (0 : UnitAddCircle) ∉ primeApproxTorusSet := by
  intro h0
  have hx : (0 : ℝ) ∈ ((↑) : ℝ → UnitAddCircle) ⁻¹' primeApproxTorusSet := h0
  rw [preimage_primeApproxTorusSet_eq] at hx
  exact TauCeti.zero_notMem_primeMulApproxSet le_rfl le_rfl (by norm_num) hx

/-- **Prime-denominator Diophantine approximation on the unit torus**: there exists a
measurable subset $C \subseteq \mathbb{T}$ of full Haar measure such that every $\alpha \in C$
admits infinitely many primes $p$ and integers $a \in \mathbb{Z}$ with
$\|\alpha - a/p\|_{\mathbb{T}} < p^{-2}$. -/
theorem exists_fullMeasure_prime_approx_torus :
    ∃ C : Set UnitAddCircle, MeasurableSet C ∧ MeasureTheory.volume Cᶜ = 0 ∧
      ∀ α ∈ C, Set.Infinite {p : ℕ | p.Prime ∧ ∃ a : ℤ,
        ‖α - (((a : ℝ) / p : ℝ) : UnitAddCircle)‖ < 1 / (p : ℝ) ^ 2} := by
  refine ⟨primeApproxTorusSet, measurableSet_primeApproxTorusSet,
    volume_primeApproxTorusSet_compl_eq_zero, fun α hα ↦ ?_⟩
  rw [mem_primeApproxTorusSet_iff, Filter.frequently_atTop] at hα
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨p, hpN, hp, _, a, _, hnorm⟩ := hα (N + 1)
  exact ⟨p, ⟨hp, a, hnorm⟩, by omega⟩

/-! ### Main lower-bound theorem along linear slices -/

private lemma exists_twoDimWeylSumTorus_ge_of_prime_approx
    {φ : ℤ[X]} (hφ : 2 ≤ φ.natDegree) {C₁ : ℝ}
    (hL1 : ∀ (p : ℕ), p.Prime → ∀ (a c : ℤ) (P α : ℝ),
      0 ≤ P → IsCoprime c (p : ℤ) → |α - (a : ℝ) / p| ≤ 1 / (2 * (p : ℝ)) →
      ‖linearPolyWeylSum φ P α ((c : ℝ) / p) -
          (p : ℂ)⁻¹ * completeLinearPolySum φ p a c *
            linearOscIntegral P (α - (a : ℝ) / p)‖ ≤
        C₁ * Real.sqrt p * Real.log p)
    {τ τ' : ℝ} (hτ'_pos : 0 < τ') (hτ'_le : τ' ≤ τ)
    {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hp_gt : (2 * φ.natDegree) ^ 4 < p) (hlc : ¬ (p : ℤ) ∣ φ.leadingCoeff)
    {α₂ : UnitAddCircle} {a₂ : ℤ} (ha₂_cop : IsCoprime a₂ (p : ℤ))
    (hα₂_approx : ‖α₂ - (((a₂ : ℝ) / p : ℝ) : UnitAddCircle)‖ < 1 / (p : ℝ) ^ 2)
    (hlog : C₁ * Real.log p ≤ (1 / (3 * Real.pi)) * (p : ℝ) ^ ((1 - τ') / (1 + τ')))
    (hpi_rpow : Real.pi * (p : ℝ) ^ (-(2 * τ' / (1 + τ'))) ≤ 1) :
    (1 / (3 * Real.pi)) * ((p : ℝ) ^ (2 / (1 + τ'))) ^ ((3 : ℝ) / 4 - τ) ≤
      ⨆ α₁ : UnitAddCircle, ‖twoDimWeylSumTorus φ ((p : ℝ) ^ (2 / (1 + τ'))) α₁ α₂‖ := by
  obtain ⟨x₂, rfl⟩ := QuotientAddGroup.mk_surjective α₂
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp_ge1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  let m : ℤ := round (x₂ - (a₂ : ℝ) / p)
  let a₂' : ℤ := a₂ + (p : ℤ) * m
  let β₂ : ℝ := x₂ - (a₂' : ℝ) / p
  have hβ₂_eq : β₂ = x₂ - (a₂ : ℝ) / p - (m : ℝ) := by
    dsimp [β₂, a₂']
    push_cast
    field_simp [hp_pos.ne']
    ring
  have hβ₂_lt : |β₂| < 1 / (p : ℝ) ^ 2 := by
    rw [hβ₂_eq, ← UnitAddCircle.norm_eq, QuotientAddGroup.mk_sub]
    exact hα₂_approx
  have ha₂'_cop : IsCoprime a₂' (p : ℤ) := by
    simpa [a₂', mul_comm (p : ℤ) m] using ha₂_cop.add_mul_left_left m
  have ha₂'_ndvd : ¬ (p : ℤ) ∣ a₂' := by
    intro hdvd
    have hunit : IsUnit (p : ℤ) := ha₂'_cop.symm.isUnit_of_dvd' (dvd_refl _) hdvd
    have hle : p ≤ 1 := Int.ofNat_le.mp (Int.le_of_dvd one_pos hunit.dvd)
    omega
  obtain ⟨a₁, hc₀_ndvd, hS_ge⟩ :=
    exists_norm_completeLinearPolySum_ge φ hφ hp hp_gt hlc ha₂'_ndvd
  let c₀ : ℤ := a₁ + a₂'
  have hc₀_cop : IsCoprime c₀ (p : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    refine (hp.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_).symm
    exact hc₀_ndvd (Int.ofNat_dvd_left.mpr hdvd)
  let β₁ : ℝ := -β₂
  let x₁ : ℝ := (a₁ : ℝ) / p + β₁
  let P : ℝ := (p : ℝ) ^ (2 / (1 + τ'))
  have hP_nonneg : 0 ≤ P := Real.rpow_nonneg hp_pos.le _
  have hx₁_sub : x₁ - (a₁ : ℝ) / p = β₁ := by dsimp [x₁]; ring
  have hx₁_arc : |x₁ - (a₁ : ℝ) / p| ≤ 1 / (2 * (p : ℝ)) := by
    rw [hx₁_sub, show |β₁| = |β₂| from abs_neg β₂]
    have h2p : 2 * (p : ℝ) ≤ (p : ℝ) ^ 2 := by
      have hp2R : (2 : ℝ) ≤ p := by exact_mod_cast hp2.le
      nlinarith
    exact hβ₂_lt.le.trans (one_div_le_one_div_of_le (by positivity) h2p)
  have hx₁₂ : x₁ + x₂ = (c₀ : ℝ) / p := by
    dsimp [x₁, β₁, β₂, c₀, a₂']
    push_cast
    field_simp [hp_pos.ne']
    ring
  have happrox := hL1 p hp a₁ c₀ P x₁ hP_nonneg hc₀_cop hx₁_arc
  rw [hx₁_sub] at happrox
  have hτ'1_ne : (1 + τ' : ℝ) ≠ 0 := by linarith
  have hpi_mul_le : |Real.pi * β₁ * P| ≤ 1 := by
    have hbeta_rpow : |β₂| ≤ (p : ℝ) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hp_pos.le, Real.rpow_two, ← one_div]
      exact hβ₂_lt.le
    have hexp_eq : (-2 : ℝ) + 2 / (1 + τ') = -(2 * τ' / (1 + τ')) := by
      field_simp [hτ'1_ne]
      ring
    calc |Real.pi * β₁ * P|
        = Real.pi * |β₂| * P := by
          rw [mul_assoc, abs_mul, abs_of_pos Real.pi_pos, abs_mul, abs_neg,
            abs_of_nonneg hP_nonneg, mul_assoc]
      _ ≤ Real.pi * (p : ℝ) ^ (-2 : ℝ) * P := by
          gcongr
      _ = Real.pi * ((p : ℝ) ^ (-2 : ℝ) * (p : ℝ) ^ (2 / (1 + τ'))) := by ring
      _ = Real.pi * (p : ℝ) ^ (-(2 * τ' / (1 + τ'))) := by
          rw [← Real.rpow_add hp_pos, hexp_eq]
      _ ≤ 1 := hpi_rpow
  have hI_ge : (2 / Real.pi) * P ≤ ‖linearOscIntegral P β₁‖ :=
    le_norm_linearOscIntegral_of_abs_pi_mul_le hP_nonneg hpi_mul_le
  have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hmain_ge : (2 / (3 * Real.pi)) * (P / Real.sqrt p) ≤
      ‖(p : ℂ)⁻¹ * completeLinearPolySum φ p a₁ c₀ * linearOscIntegral P β₁‖ := by
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
    have h1 : (2 / (3 * Real.pi)) * (P / Real.sqrt p) =
        (p : ℝ)⁻¹ * ((1 / 3 : ℝ) * Real.sqrt p) * ((2 / Real.pi) * P) := by
      have hsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp_pos.le
      field_simp [hp_pos.ne', hsqrt_pos.ne', Real.pi_ne_zero]
      rw [sq, hsq]
    rw [h1]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left hS_ge (inv_nonneg.mpr hp_pos.le))
      hI_ge (by positivity) (by positivity)
  have herr_le : C₁ * Real.sqrt p * Real.log p ≤ (1 / (3 * Real.pi)) * (P / Real.sqrt p) := by
    have hP_split : (p : ℝ) * (p : ℝ) ^ ((1 - τ') / (1 + τ')) = P := by
      have hexp : (1 : ℝ) + (1 - τ') / (1 + τ') = 2 / (1 + τ') := by
        field_simp [hτ'1_ne]
        ring
      calc (p : ℝ) * (p : ℝ) ^ ((1 - τ') / (1 + τ'))
          = (p : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ ((1 - τ') / (1 + τ')) := by rw [Real.rpow_one]
        _ = (p : ℝ) ^ ((1 : ℝ) + (1 - τ') / (1 + τ')) := (Real.rpow_add hp_pos _ _).symm
        _ = P := by rw [hexp]
    have hsqrt_eq : Real.sqrt p * (p : ℝ) ^ ((1 - τ') / (1 + τ')) = P / Real.sqrt p := by
      rw [← hP_split, eq_div_iff hsqrt_pos.ne']
      calc Real.sqrt p * (p : ℝ) ^ ((1 - τ') / (1 + τ')) * Real.sqrt p
          = (Real.sqrt p * Real.sqrt p) * (p : ℝ) ^ ((1 - τ') / (1 + τ')) := by ring
        _ = (p : ℝ) * (p : ℝ) ^ ((1 - τ') / (1 + τ')) := by rw [Real.mul_self_sqrt hp_pos.le]
    calc C₁ * Real.sqrt p * Real.log p
        = Real.sqrt p * (C₁ * Real.log p) := by ring
      _ ≤ Real.sqrt p * ((1 / (3 * Real.pi)) * (p : ℝ) ^ ((1 - τ') / (1 + τ'))) :=
          mul_le_mul_of_nonneg_left hlog hsqrt_pos.le
      _ = (1 / (3 * Real.pi)) * (P / Real.sqrt p) := by rw [← hsqrt_eq]; ring
  have hg_ge : (1 / (3 * Real.pi)) * (P / Real.sqrt p) ≤
      ‖linearPolyWeylSum φ P x₁ ((c₀ : ℝ) / p)‖ := by
    have hrev := norm_sub_norm_le
      ((p : ℂ)⁻¹ * completeLinearPolySum φ p a₁ c₀ * linearOscIntegral P β₁)
      (linearPolyWeylSum φ P x₁ ((c₀ : ℝ) / p))
    rw [norm_sub_rev] at hrev
    have h2 : (1 / (3 * Real.pi)) * (P / Real.sqrt p) =
        (2 / (3 * Real.pi)) * (P / Real.sqrt p) - (1 / (3 * Real.pi)) * (P / Real.sqrt p) := by
      ring
    linarith [h2]
  have hP_rpow_le : P ^ ((3 : ℝ) / 4 - τ) ≤ P / Real.sqrt p := by
    have hPr : P ^ ((3 : ℝ) / 4 - τ) = (p : ℝ) ^ ((2 / (1 + τ')) * ((3 : ℝ) / 4 - τ)) := by
      dsimp [P]
      rw [← Real.rpow_mul hp_pos.le]
    have hdiv : P / Real.sqrt p = (p : ℝ) ^ (2 / (1 + τ') - 1 / 2) := by
      dsimp [P]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hp_pos]
    have hexp_le : (2 / (1 + τ')) * ((3 : ℝ) / 4 - τ) ≤ 2 / (1 + τ') - 1 / 2 := by
      have hexp_id : (2 / (1 + τ')) * ((3 : ℝ) / 4 - τ' / 4) = 2 / (1 + τ') - 1 / 2 := by
        field_simp [hτ'1_ne]
        ring
      rw [← hexp_id]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [hPr, hdiv]
    exact Real.rpow_le_rpow_of_exponent_le hp_ge1 hexp_le
  have h_final : (1 / (3 * Real.pi)) * P ^ ((3 : ℝ) / 4 - τ) ≤
      ‖twoDimWeylSumTorus φ P (x₁ : UnitAddCircle) (x₂ : UnitAddCircle)‖ := by
    rw [twoDimWeylSumTorus_eq_linearPolyWeylSumTorus, ← AddCircle.coe_add,
      linearPolyWeylSumTorus_coe, hx₁₂]
    exact (mul_le_mul_of_nonneg_left hP_rpow_le (by positivity)).trans hg_ge
  exact h_final.trans
    (le_ciSup (bddAbove_range_norm_twoDimWeylSumTorus φ P (x₂ : UnitAddCircle))
      (x₁ : UnitAddCircle))

/-- **Large two-dimensional Weyl sums along almost all linear slices**: for every integer
polynomial $\varphi \in \mathbb{Z}[X]$ with $\deg \varphi \ge 2$, there exists a measurable
subset $C \subseteq \mathbb{T}$ of full Haar measure such that for every $\tau > 0$ there is a
constant $c > 0$ with the property that for every $\alpha_2 \in C$ and every threshold $X_0$,
there exists $P > \max(X_0, 0)$ satisfying
$\sup_{\alpha_1 \in \mathbb{T}} |f(\alpha_1, \alpha_2)| \ge c P^{3/4 - \tau}$. -/
theorem exists_fullMeasure_twoDimWeylSumTorus_large (φ : ℤ[X]) (hφ : 2 ≤ φ.natDegree) :
    ∃ C : Set UnitAddCircle, MeasurableSet C ∧ MeasureTheory.volume Cᶜ = 0 ∧
      ∀ τ : ℝ, 0 < τ → ∃ c : ℝ, 0 < c ∧
        ∀ α₂ ∈ C, ∀ X₀ : ℝ, ∃ P : ℝ, X₀ < P ∧ 0 < P ∧
          c * P ^ ((3 : ℝ) / 4 - τ) ≤
            ⨆ α₁ : UnitAddCircle, ‖twoDimWeylSumTorus φ P α₁ α₂‖ := by
  refine ⟨primeApproxTorusSet, measurableSet_primeApproxTorusSet,
    volume_primeApproxTorusSet_compl_eq_zero, fun τ hτ ↦ ?_⟩
  obtain ⟨C₁, hC₁_pos, hL1⟩ := exists_const_norm_linearPolyWeylSum_sub_le φ hφ
  let τ' : ℝ := min τ (1 / 2)
  have hτ'_pos : 0 < τ' := lt_min hτ (by norm_num)
  have hτ'_le_half : τ' ≤ 1 / 2 := min_le_right τ (1 / 2)
  have hτ'_le_τ : τ' ≤ τ := min_le_left τ (1 / 2)
  let δ : ℝ := (1 - τ') / (1 + τ')
  have hδ_pos : 0 < δ := div_pos (by linarith) (by linarith)
  have h_log_ev : ∀ᶠ p : ℕ in Filter.atTop,
      C₁ * Real.log p ≤ (1 / (3 * Real.pi)) * (p : ℝ) ^ δ := by
    have hc_pos : 0 < 1 / (3 * Real.pi * C₁) := by positivity
    have hbound := tendsto_natCast_atTop_atTop.eventually
      ((isLittleO_log_rpow_atTop hδ_pos).bound hc_pos)
    filter_upwards [hbound, Filter.eventually_ge_atTop (1 : ℕ)] with p hp_bd hp1
    have hp1R : (1 : ℝ) ≤ p := by exact_mod_cast hp1
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp1R
    have hrpow_nn : 0 ≤ (p : ℝ) ^ δ := Real.rpow_nonneg (zero_le_one.trans hp1R) δ
    rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hrpow_nn] at hp_bd
    have hmul := mul_le_mul_of_nonneg_left hp_bd hC₁_pos.le
    calc C₁ * Real.log p
        ≤ C₁ * ((1 / (3 * Real.pi * C₁)) * (p : ℝ) ^ δ) := hmul
      _ = (1 / (3 * Real.pi)) * (p : ℝ) ^ δ := by
          field_simp [hC₁_pos.ne']
  have h_pi_ev : ∀ᶠ p : ℕ in Filter.atTop,
      Real.pi * (p : ℝ) ^ (-(2 * τ' / (1 + τ'))) ≤ 1 := by
    have hη_pos : 0 < 2 * τ' / (1 + τ') := div_pos (by linarith) (by linarith)
    have htend : Filter.Tendsto (fun p : ℕ ↦ Real.pi * (p : ℝ) ^ (-(2 * τ' / (1 + τ'))))
        Filter.atTop (nhds 0) := by
      simpa using ((tendsto_rpow_neg_atTop hη_pos).comp tendsto_natCast_atTop_atTop).const_mul
        Real.pi
    exact htend.eventually (Iic_mem_nhds zero_lt_one)
  refine ⟨1 / (3 * Real.pi), by positivity, fun α₂ hα₂ X₀ ↦ ?_⟩
  have hfreq := mem_primeApproxTorusSet_iff.mp hα₂
  have hP_ev : ∀ᶠ p : ℕ in Filter.atTop, X₀ < (p : ℝ) ^ (2 / (1 + τ')) := by
    have htend := (tendsto_rpow_atTop (by positivity : 0 < 2 / (1 + τ'))).comp
      tendsto_natCast_atTop_atTop
    exact htend.eventually (Filter.eventually_gt_atTop X₀)
  have hall_ev : ∀ᶠ p : ℕ in Filter.atTop,
      (2 * φ.natDegree) ^ 4 < p ∧ φ.leadingCoeff.natAbs < p ∧
        C₁ * Real.log p ≤ (1 / (3 * Real.pi)) * (p : ℝ) ^ δ ∧
        Real.pi * (p : ℝ) ^ (-(2 * τ' / (1 + τ'))) ≤ 1 ∧
        X₀ < (p : ℝ) ^ (2 / (1 + τ')) :=
    (Filter.eventually_gt_atTop ((2 * φ.natDegree) ^ 4)).and
      ((Filter.eventually_gt_atTop φ.leadingCoeff.natAbs).and
        (h_log_ev.and (h_pi_ev.and hP_ev)))
  obtain ⟨p, ⟨hp, hp2, a₂, ha₂_cop, hα₂_approx⟩,
      hp_gt, hlc_gt, hlog_p, hpi_p, hX₀_p⟩ := (hfreq.and_eventually hall_ev).exists
  have hφ0 : φ ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hlc0 : φ.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hφ0
  have hlc_ndvd : ¬ (p : ℤ) ∣ φ.leadingCoeff := by
    intro hdvd
    have hdvd_nat : p ∣ φ.leadingCoeff.natAbs := Int.ofNat_dvd_left.mp hdvd
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hlc0) hdvd_nat
    omega
  refine ⟨(p : ℝ) ^ (2 / (1 + τ')), hX₀_p,
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) _, ?_⟩
  exact exists_twoDimWeylSumTorus_ge_of_prime_approx hφ hL1 hτ'_pos hτ'_le_τ hp hp2 hp_gt
    hlc_ndvd ha₂_cop hα₂_approx hlog_p hpi_p

/-! ### Concrete higher-degree non-vacuity witnesses -/

/-- Joint non-vacuity witness showing that the complete-sum lower bound, the prime-denominator
metric approximation lemma, and the main theorem apply simultaneously to the concrete higher-degree
polynomials $X^3 + X$ (at $p = 1301$) and $X^4 + 2 X^2 + 1$. -/
private theorem nonvacuity_cubic_lemma2_and_theorem1 :
    let φ : ℤ[X] := Polynomial.X ^ 3 + Polynomial.X
    let ψ : ℤ[X] := Polynomial.X ^ 4 + 2 * Polynomial.X ^ 2 + 1
    φ.natDegree = 3 ∧ ψ.natDegree = 4 ∧
      Nat.Prime 1301 ∧ (2 * φ.natDegree) ^ 4 < 1301 ∧
      ¬ (1301 : ℤ) ∣ φ.leadingCoeff ∧ ¬ (1301 : ℤ) ∣ (1 : ℤ) ∧
      (∃ a : ℤ, ¬ (1301 : ℤ) ∣ (a + 1) ∧
        Real.sqrt 1301 / 3 ≤ ‖completeLinearPolySum φ 1301 a (a + 1)‖) ∧
      primeApproxTorusSet.Nonempty ∧
      (∃ C : Set UnitAddCircle, C.Nonempty ∧ MeasurableSet C ∧
        MeasureTheory.volume Cᶜ = 0 ∧
        ∀ α ∈ C, Set.Infinite {p : ℕ | p.Prime ∧ ∃ a : ℤ,
          ‖α - (((a : ℝ) / p : ℝ) : UnitAddCircle)‖ < 1 / (p : ℝ) ^ 2}) ∧
      (∃ C₁ : Set UnitAddCircle, C₁.Nonempty ∧ MeasurableSet C₁ ∧
        MeasureTheory.volume C₁ᶜ = 0 ∧
        ∀ τ : ℝ, 0 < τ → ∃ c : ℝ, 0 < c ∧
          ∀ α₂ ∈ C₁, ∀ X₀ : ℝ, ∃ P : ℝ, X₀ < P ∧ 0 < P ∧
            c * P ^ ((3 : ℝ) / 4 - τ) ≤
              ⨆ α₁ : UnitAddCircle, ‖twoDimWeylSumTorus φ P α₁ α₂‖) ∧
      (∃ C₂ : Set UnitAddCircle, C₂.Nonempty ∧ MeasurableSet C₂ ∧
        MeasureTheory.volume C₂ᶜ = 0 ∧
        ∀ τ : ℝ, 0 < τ → ∃ c : ℝ, 0 < c ∧
          ∀ α₂ ∈ C₂, ∀ X₀ : ℝ, ∃ P : ℝ, X₀ < P ∧ 0 < P ∧
            c * P ^ ((3 : ℝ) / 4 - τ) ≤
              ⨆ α₁ : UnitAddCircle, ‖twoDimWeylSumTorus ψ P α₁ α₂‖) := by
  intro φ ψ
  have hφ_deg : φ.natDegree = 3 := by
    dsimp [φ]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow 3
    · simp
  have hψ_deg : ψ.natDegree = 4 := by
    dsimp [ψ]
    have h42 : (Polynomial.X ^ 4 + 2 * Polynomial.X ^ 2 : ℤ[X]).natDegree = 4 := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow 4
      · refine (Polynomial.natDegree_C_mul_le _ _).trans_lt ?_
        simp
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact h42
    · simp [h42]
  have hφ_lc : φ.leadingCoeff = 1 := by
    rw [Polynomial.leadingCoeff, hφ_deg]
    simp [φ, Polynomial.coeff_X]
  have hp : Nat.Prime 1301 := by norm_num
  have hgt : (2 * φ.natDegree) ^ 4 < 1301 := by
    rw [hφ_deg]
    norm_num
  have hlc : ¬ (1301 : ℤ) ∣ φ.leadingCoeff := by
    rw [hφ_lc]
    decide
  have hc : ¬ (1301 : ℤ) ∣ (1 : ℤ) := by decide
  obtain ⟨a, ha_ndvd, ha_ge⟩ :=
    exists_norm_completeLinearPolySum_ge φ (by omega) hp hgt hlc hc
  have hL2 : ∃ a : ℤ, ¬ (1301 : ℤ) ∣ (a + 1) ∧
      Real.sqrt 1301 / 3 ≤ ‖completeLinearPolySum φ 1301 a (a + 1)‖ :=
    ⟨a, ha_ndvd, by linarith⟩
  obtain ⟨C, hC_meas, hC_vol, hC_inf⟩ := exists_fullMeasure_prime_approx_torus
  obtain ⟨C₁, hC₁_meas, hC₁_vol, hC₁_thm⟩ :=
    exists_fullMeasure_twoDimWeylSumTorus_large φ (by omega)
  obtain ⟨C₂, hC₂_meas, hC₂_vol, hC₂_thm⟩ :=
    exists_fullMeasure_twoDimWeylSumTorus_large ψ (by omega)
  refine ⟨hφ_deg, hψ_deg, hp, hgt, hlc, hc, hL2, primeApproxTorusSet_nonempty,
    ⟨C, nonempty_of_volume_compl_eq_zero hC_vol, hC_meas, hC_vol, hC_inf⟩,
    ⟨C₁, nonempty_of_volume_compl_eq_zero hC₁_vol, hC₁_meas, hC₁_vol, hC₁_thm⟩,
    ⟨C₂, nonempty_of_volume_compl_eq_zero hC₂_vol, hC₂_meas, hC₂_vol, hC₂_thm⟩⟩

end Papers.«arxiv_2012_08877»
