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

public import Papers.arxiv_2003_02009.MorreyHerzBoundedness

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Concrete Weight Integrals, Non-Vacuity Witnesses, and Discrepancy Counterexamples

This module provides explicit geometric evaluations, intended-domain joint non-vacuity witnesses,
and compiling counterexamples to the source typographical discrepancies for `arXiv:2003.02009v1`:

1. **Exact geometric formula for power weights on $\mathbb{Z}_p^*$ and $(\mathbb{Z}_p^*)^2$**:
   For every prime $p$ and $a \in \mathbb{R}$,
   $$\int_{\mathbb{Z}_p^*} |t|_p^a \, dt = (1 - p^{-1})(1 - p^{-(a+1)})^{-1} \in [0, \infty],$$
   which equals $(1 - p^{-1}) / (1 - p^{-(a+1)}) < \infty$ when $-1 < a$ and $\infty$ when
   $a \le -1$.
2. **Joint intended-domain witnesses for Theorems 2.1, 2.2, 3.1, and 3.2**:
   For every prime $p$, $n = 2$, $m = 2$, $P_0 = Q_0 = 2$, $P_i = Q_i = 4$, $\psi \equiv 1$ (and
   $\lambda_0 = 1$, $\lambda_i = 1/2$), each of the four multilinear operator norms equals
   $p / (p + 1)$ explicitly, witnessed by nonzero Banach-space test tuples with strictly
   positive input and output norms.
3. **Compiling counterexamples for `README.md` (`## Formalization Notes`)**:
   Formal disproofs of the misprints in the dual operator definition (`main.tex` lines 79–80),
   Definition 1.1 (lines 85–86), Definition 1.2 (line 89), Theorem 2.2 converse
   (line 102), and Theorem 3.2 sufficiency, converse, and norm equality (lines 185–188).

## Source correspondence

* `main.tex`:
  - Section 1 (lines 79–90): dual operator, Definition 1.1, Definition 1.2
  - Section 2 (lines 94–104): Theorems 2.1 & 2.2
  - Section 3 (lines 179–189): Theorems 3.1 & 3.2
-/

@[expose] public section

open Filter MeasureTheory Measure Set
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2003_02009

section ExactPowerWeights

variable (p : ℕ) [Fact p.Prime]

private lemma normalizedAbsoluteValue_coe_real' (y : ℚ_[p]) :
    ((TauCeti.normalizedAbsoluteValue ℚ_[p] y : ℚ≥0) : ℝ) = ‖y‖ :=
  (congrArg NNReal.toReal (Padic.normalizedAbsoluteValue_eq_nnnorm p y)).trans (coe_nnNorm y)

private lemma valuationSphere_natCast_eq (k : ℕ) :
    TauCeti.valuationSphere ℚ_[p] (k : ℤ) = {t : ℚ_[p] | ‖t‖ = (p : ℝ) ^ (-(k : ℤ))} := by
  ext t
  simp only [TauCeti.mem_valuationSphere_iff_normalizedAbsoluteValue_eq,
    Padic.natCard_residueField, mem_ofPred_eq]
  rw [← @NNRat.cast_inj ℝ _ _, normalizedAbsoluteValue_coe_real' p t, NNRat.cast_zpow,
    NNRat.cast_natCast]

private lemma one_sub_padic_inv_pos : 0 < (1 : ℝ≥0∞) - (p : ℝ≥0∞)⁻¹ := by
  have hp1 : (1 : ℝ≥0∞) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact tsub_pos_of_lt (ENNReal.inv_lt_one.mpr hp1)

variable [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

private lemma padicHaar_norm_eq_neg_nat (k : ℕ) :
    padicHaar p {t : ℚ_[p] | ‖t‖ = (p : ℝ) ^ (-(k : ℤ))} =
      (1 - (p : ℝ≥0∞)⁻¹) * ENNReal.ofReal ((p : ℝ) ^ (-(k : ℝ))) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  rw [← valuationSphere_natCast_eq p k, padicHaar_def, TauCeti.localAddHaar_valuationSphere,
    Padic.natCard_residueField]
  congr 1
  have hcast : -(k : ℝ) = ((-(k : ℤ) : ℤ) : ℝ) := by
    push_cast
    rfl
  rw [hcast, ← ENNReal.ofReal_rpow_of_pos hp_pos, ENNReal.ofReal_natCast, ENNReal.rpow_intCast]

/-- Exact geometric evaluation of $\int_{\mathbb{Z}_p^*} |t|_p^a \, dt$ in $[0, \infty]$ for
every prime $p$ and $a \in \mathbb{R}$. -/
theorem lintegral_nnnorm_rpow_padicUnitsMeasure (a : ℝ) :
    ∫⁻ t : ℚ_[p], (‖t‖₊ : ℝ≥0∞) ^ a ∂(padicUnitsMeasure p) =
      (1 - (p : ℝ≥0∞)⁻¹) * (1 - ENNReal.ofReal ((p : ℝ) ^ (-(a + 1))))⁻¹ := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  let S : ℕ → Set ℚ_[p] := fun k ↦ {t : ℚ_[p] | ‖t‖ = (p : ℝ) ^ (-(k : ℤ))}
  have hS_meas : ∀ k : ℕ, MeasurableSet (S k) := fun k ↦
    continuous_norm.measurable (measurableSet_singleton _)
  have hS_disj : Pairwise (Function.onFun Disjoint S) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro t ht₁ ht₂
    rw [mem_ofPred_eq] at ht₁ ht₂
    exact hne (by
      have heq := (zpow_right_inj₀ hp_pos hp1.ne').mp (ht₁.symm.trans ht₂)
      omega)
  rw [padicUnitsMeasure_def]
  change ∫⁻ t in padicUnitsSet p, (‖t‖₊ : ℝ≥0∞) ^ a ∂(padicHaar p) = _
  rw [padicUnitsSet_eq_iUnion_nat p, lintegral_iUnion hS_meas hS_disj]
  have hterm : ∀ k : ℕ,
      ∫⁻ t in S k, (‖t‖₊ : ℝ≥0∞) ^ a ∂(padicHaar p) =
        (1 - (p : ℝ≥0∞)⁻¹) * (ENNReal.ofReal ((p : ℝ) ^ (-(a + 1)))) ^ k := by
    intro k
    have hcongr : ∫⁻ t in S k, (‖t‖₊ : ℝ≥0∞) ^ a ∂(padicHaar p) =
        ∫⁻ _ in S k, ENNReal.ofReal ((p : ℝ) ^ (-(k : ℝ) * a)) ∂(padicHaar p) := by
      refine setLIntegral_congr_fun (hS_meas k) fun t ht ↦ ?_
      have ht_eq : ‖t‖ = (p : ℝ) ^ (-(k : ℤ)) := ht
      have htn : (‖t‖₊ : ℝ≥0∞) = ENNReal.ofReal ((p : ℝ) ^ (-(k : ℝ))) := by
        rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ht_eq, ← Real.rpow_intCast]
        push_cast
        rfl
      rw [htn, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hp_pos _),
        ← Real.rpow_mul hp_pos.le]
    rw [hcongr, setLIntegral_const, padicHaar_norm_eq_neg_nat p k,
      mul_comm (ENNReal.ofReal _), mul_assoc]
    congr 1
    rw [← ENNReal.ofReal_pow (Real.rpow_pos_of_pos hp_pos _).le,
      ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hp_pos _).le,
      ← Real.rpow_natCast ((p : ℝ) ^ (-(a + 1))), ← Real.rpow_mul hp_pos.le,
      ← Real.rpow_add hp_pos]
    congr 2
    ring
  simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

/-- Finite explicit formula $\int_{\mathbb{Z}_p^*} |t|_p^a \, dt =
\frac{1 - p^{-1}}{1 - p^{-(a + 1)}}$ when $-1 < a$. -/
theorem lintegral_nnnorm_rpow_padicUnitsMeasure_eq_ofReal {a : ℝ} (ha : -1 < a) :
    ∫⁻ t : ℚ_[p], (‖t‖₊ : ℝ≥0∞) ^ a ∂(padicUnitsMeasure p) =
      ENNReal.ofReal ((1 - (p : ℝ)⁻¹) / (1 - (p : ℝ) ^ (-(a + 1)))) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hexp : -(a + 1) < 0 := by linarith
  have hlt1 : (p : ℝ) ^ (-(a + 1)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 hexp
  have hden_pos : 0 < 1 - (p : ℝ) ^ (-(a + 1)) := sub_pos.mpr hlt1
  have hnum_nn : 0 ≤ 1 - (p : ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hp1.le)
  have hden_eq : (1 : ℝ≥0∞) - ENNReal.ofReal ((p : ℝ) ^ (-(a + 1))) =
      ENNReal.ofReal (1 - (p : ℝ) ^ (-(a + 1))) := by
    rw [ENNReal.ofReal_sub 1 (Real.rpow_pos_of_pos hp_pos _).le, ENNReal.ofReal_one]
  rw [lintegral_nnnorm_rpow_padicUnitsMeasure p a, hden_eq, ← ENNReal.ofReal_inv_of_pos hden_pos,
    div_eq_mul_inv, ENNReal.ofReal_mul hnum_nn, ENNReal.ofReal_sub 1 (inv_nonneg.mpr hp_pos.le),
    ENNReal.ofReal_one, ENNReal.ofReal_inv_of_pos hp_pos, ENNReal.ofReal_natCast]

/-- Divergence $\int_{\mathbb{Z}_p^*} |t|_p^a \, dt = \infty$ whenever $a \le -1$. -/
theorem lintegral_nnnorm_rpow_padicUnitsMeasure_eq_top {a : ℝ} (ha : a ≤ -1) :
    ∫⁻ t : ℚ_[p], (‖t‖₊ : ℝ≥0∞) ^ a ∂(padicUnitsMeasure p) = ∞ := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hexp : 0 ≤ -(a + 1) := by linarith
  have hge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((p : ℝ) ^ (-(a + 1))) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow hp1 hexp)
  rw [lintegral_nnnorm_rpow_padicUnitsMeasure p a, tsub_eq_zero_of_le hge1, ENNReal.inv_zero,
    ENNReal.mul_top (one_sub_padic_inv_pos p).ne']

/-- Exact integral of $|t|_p^0 = 1$ over $\mathbb{Z}_p^*$: $\mu(\mathbb{Z}_p^*) = 1$. -/
theorem lintegral_nnnorm_zero_padicUnitsMeasure :
    ∫⁻ t : ℚ_[p], (‖t‖₊ : ℝ≥0∞) ^ (0 : ℝ) ∂(padicUnitsMeasure p) = 1 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hne : 1 - (p : ℝ)⁻¹ ≠ 0 := (sub_pos.mpr (inv_lt_one_of_one_lt₀ hp1)).ne'
  rw [lintegral_nnnorm_rpow_padicUnitsMeasure_eq_ofReal p (by norm_num), zero_add,
    show -(1 : ℝ) = -1 from rfl, Real.rpow_neg hp_pos.le, Real.rpow_one, div_self hne,
    ENNReal.ofReal_one]

/-- Exact integral of $|t|_p^1$ over $\mathbb{Z}_p^*$: $\int_{\mathbb{Z}_p^*} |t|_p \, dt =
p / (p + 1)$. -/
theorem lintegral_nnnorm_one_padicUnitsMeasure :
    ∫⁻ t : ℚ_[p], (‖t‖₊ : ℝ≥0∞) ^ (1 : ℝ) ∂(padicUnitsMeasure p) =
      ENNReal.ofReal ((p : ℝ) / ((p : ℝ) + 1)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [lintegral_nnnorm_rpow_padicUnitsMeasure_eq_ofReal p (by norm_num)]
  congr 1
  have hpow : (p : ℝ) ^ (-(1 + 1 : ℝ)) = ((p : ℝ) ^ 2)⁻¹ := by
    have hexp : -(1 + 1 : ℝ) = ((-2 : ℤ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_intCast, zpow_neg]
    norm_cast
  rw [hpow]
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hsum_ne : (p : ℝ) + 1 ≠ 0 := by linarith
  have hsq_gt : (1 : ℝ) < (p : ℝ) ^ 2 := by nlinarith
  have hden_ne : 1 - ((p : ℝ) ^ 2)⁻¹ ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (inv_lt_one_of_one_lt₀ hsq_gt))
  field_simp
  ring

/-- Product decomposition for 2-variable power weights on $(\mathbb{Z}_p^*)^2$ with
$\psi \equiv 1$. -/
theorem lintegral_finTwo_nnnorm_rpow_padicUnitsPowMeasure (a₀ a₁ : ℝ) :
    ∫⁻ t : Fin 2 → ℚ_[p],
        ((‖t 0‖₊ : ℝ≥0∞) ^ a₀ * (‖t 1‖₊ : ℝ≥0∞) ^ a₁) ∂(padicUnitsPowMeasure p 2) =
      (∫⁻ t : ℚ_[p], (‖t‖₊ : ℝ≥0∞) ^ a₀ ∂(padicUnitsMeasure p)) *
        (∫⁻ t : ℚ_[p], (‖t‖₊ : ℝ≥0∞) ^ a₁ ∂(padicUnitsMeasure p)) := by
  let e : (Fin 2 → ℚ_[p]) ≃ᵐ ℚ_[p] × ℚ_[p] := MeasurableEquiv.finTwoArrow
  let g : ℚ_[p] × ℚ_[p] → ℝ≥0∞ := fun z ↦ (‖z.1‖₊ : ℝ≥0∞) ^ a₀ * (‖z.2‖₊ : ℝ≥0∞) ^ a₁
  have hm0 : Measurable fun y : ℚ_[p] ↦ (‖y‖₊ : ℝ≥0∞) ^ a₀ :=
    continuous_nnNorm.measurable.coe_nnreal_ennreal.pow_const a₀
  have hm1 : Measurable fun y : ℚ_[p] ↦ (‖y‖₊ : ℝ≥0∞) ^ a₁ :=
    continuous_nnNorm.measurable.coe_nnreal_ennreal.pow_const a₁
  rw [padicUnitsPowMeasure_def]
  have hcomp : ∫⁻ t : Fin 2 → ℚ_[p], g (e t) ∂(Measure.pi fun _ ↦ padicUnitsMeasure p) =
      ∫⁻ z : ℚ_[p] × ℚ_[p], g z ∂((padicUnitsMeasure p).prod (padicUnitsMeasure p)) :=
    (measurePreserving_finTwoArrow (padicUnitsMeasure p)).lintegral_comp_emb
      e.measurableEmbedding g
  change ∫⁻ t : Fin 2 → ℚ_[p], g (e t) ∂(Measure.pi fun _ ↦ padicUnitsMeasure p) = _
  rw [hcomp]
  exact lintegral_prod_mul hm0.aemeasurable hm1.aemeasurable

end ExactPowerWeights

section JointNonVacuityWitnesses

variable (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

local instance instFactOneLeTwo : Fact ((1 : ℝ) ≤ 2) := ⟨by norm_num⟩

local instance instFactOneLeFour : Fact ((1 : ℝ) ≤ 4) := ⟨by norm_num⟩

private lemma trunc_unit_weight_pos (r : Fin 2 → ℝ) :
    0 < ∫⁻ t : Fin 2 → ℚ_[p],
      (∏ i : Fin 2, (‖t i‖₊ : ℝ≥0∞) ^ (r i)) *
        padicTruncWeight p 2 (fun _ ↦ 1) 0 1 t ∂(padicUnitsPowMeasure p 2) := by
  let S₀ : Set ℚ_[p] := {y : ℚ_[p] | ‖y‖ = 1}
  let B₀ : Set (Fin 2 → ℚ_[p]) := Set.univ.pi fun _ ↦ S₀
  have hS₀_meas : MeasurableSet S₀ := continuous_norm.measurable (measurableSet_singleton 1)
  have hB₀_meas : MeasurableSet B₀ := MeasurableSet.univ_pi fun _ ↦ hS₀_meas
  have hS₀_sub : S₀ ⊆ padicUnitsSet p := fun y hy ↦ by
    rw [mem_padicUnitsSet_iff]
    refine ⟨fun h0 ↦ ?_, le_of_eq hy⟩
    have hy' : ‖y‖ = 1 := hy
    rw [h0, norm_zero] at hy'
    linarith
  have hS₀_pos : 0 < padicUnitsMeasure p S₀ := by
    rw [padicUnitsMeasure_def, Measure.restrict_apply hS₀_meas, inter_eq_left.mpr hS₀_sub]
    have hhaar := padicHaar_norm_eq_neg_nat p 0
    simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, ENNReal.ofReal_one, mul_one,
      zpow_zero] at hhaar
    change 0 < padicHaar p S₀
    rw [hhaar]
    exact one_sub_padic_inv_pos p
  have hB₀_pos : 0 < padicUnitsPowMeasure p 2 B₀ := by
    rw [padicUnitsPowMeasure_def, Measure.pi_pi, Fin.prod_univ_two]
    exact ENNReal.mul_pos hS₀_pos.ne' hS₀_pos.ne'
  refine hB₀_pos.trans_le ?_
  calc padicUnitsPowMeasure p 2 B₀
    _ = ∫⁻ _ in B₀, (1 : ℝ≥0∞) ∂(padicUnitsPowMeasure p 2) := by rw [setLIntegral_one]
    _ = ∫⁻ t in B₀, (∏ i : Fin 2, (‖t i‖₊ : ℝ≥0∞) ^ (r i)) *
          padicTruncWeight p 2 (fun _ ↦ 1) 0 1 t ∂(padicUnitsPowMeasure p 2) := by
        refine setLIntegral_congr_fun hB₀_meas fun t ht ↦ ?_
        have hbox : t ∈ padicUnitsBox p 2 0 := fun i ↦ by
          have hi : ‖t i‖ = 1 := ht i trivial
          simp [hi]
        have hnorm : ∀ i : Fin 2, (‖t i‖₊ : ℝ≥0∞) = 1 := fun i ↦ by
          have hi : ‖t i‖ = 1 := ht i trivial
          rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, hi, ENNReal.ofReal_one]
        rw [padicTruncWeight_def]
        simp [hbox, hnorm]
    _ ≤ ∫⁻ t, (∏ i : Fin 2, (‖t i‖₊ : ℝ≥0∞) ^ (r i)) *
          padicTruncWeight p 2 (fun _ ↦ 1) 0 1 t ∂(padicUnitsPowMeasure p 2) :=
        setLIntegral_le_lintegral B₀ _

private lemma weight_exponents_one_zero (r : Fin 2 → ℝ) (hr0 : r 0 = 1) (hr1 : r 1 = 0) :
    ∫⁻ t : Fin 2 → ℚ_[p], (∏ i : Fin 2, (‖t i‖₊ : ℝ≥0∞) ^ (r i)) * (1 : ℝ≥0∞)
        ∂(padicUnitsPowMeasure p 2) = ENNReal.ofReal ((p : ℝ) / ((p : ℝ) + 1)) := by
  simp_rw [mul_one, Fin.prod_univ_two, hr0, hr1]
  rw [lintegral_finTwo_nnnorm_rpow_padicUnitsPowMeasure,
    lintegral_nnnorm_one_padicUnitsMeasure,
    lintegral_nnnorm_zero_padicUnitsMeasure, mul_one]

private lemma weight_exponents_zero_one (r : Fin 2 → ℝ) (hr0 : r 0 = 0) (hr1 : r 1 = 1) :
    ∫⁻ t : Fin 2 → ℚ_[p], (∏ i : Fin 2, (‖t i‖₊ : ℝ≥0∞) ^ (r i)) * (1 : ℝ≥0∞)
        ∂(padicUnitsPowMeasure p 2) = ENNReal.ofReal ((p : ℝ) / ((p : ℝ) + 1)) := by
  simp_rw [mul_one, Fin.prod_univ_two, hr0, hr1]
  rw [lintegral_finTwo_nnnorm_rpow_padicUnitsPowMeasure,
    lintegral_nnnorm_zero_padicUnitsMeasure,
    lintegral_nnnorm_one_padicUnitsMeasure, one_mul]

private lemma weight_exponents_zero_zero (r : Fin 2 → ℝ) (hr0 : r 0 = 0) (hr1 : r 1 = 0) :
    ∫⁻ t : Fin 2 → ℚ_[p], (∏ i : Fin 2, (‖t i‖₊ : ℝ≥0∞) ^ (r i)) * (1 : ℝ≥0∞)
        ∂(padicUnitsPowMeasure p 2) = 1 := by
  simp_rw [mul_one, Fin.prod_univ_two, hr0, hr1]
  rw [lintegral_finTwo_nnnorm_rpow_padicUnitsPowMeasure,
    lintegral_nnnorm_zero_padicUnitsMeasure, mul_one]

private lemma weight_exponents_eq_top_left (r : Fin 2 → ℝ) (hr0 : r 0 ≤ -1) :
    ∫⁻ t : Fin 2 → ℚ_[p], (∏ i : Fin 2, (‖t i‖₊ : ℝ≥0∞) ^ (r i)) * (1 : ℝ≥0∞)
        ∂(padicUnitsPowMeasure p 2) = ∞ := by
  simp_rw [mul_one, Fin.prod_univ_two]
  rw [lintegral_finTwo_nnnorm_rpow_padicUnitsPowMeasure,
    lintegral_nnnorm_rpow_padicUnitsMeasure_eq_top p hr0]
  have hpos : 0 < ∫⁻ t : ℚ_[p], (‖t‖₊ : ℝ≥0∞) ^ (r 1) ∂(padicUnitsMeasure p) := by
    have hle := trunc_unit_weight_pos p ![0, r 1]
    have hl : ∫⁻ t : Fin 2 → ℚ_[p],
          (∏ i : Fin 2, (‖t i‖₊ : ℝ≥0∞) ^ ((![0, r 1] : Fin 2 → ℝ) i)) *
            padicTruncWeight p 2 (fun _ ↦ 1) 0 1 t ∂(padicUnitsPowMeasure p 2) ≤
        ∫⁻ t : ℚ_[p], (‖t‖₊ : ℝ≥0∞) ^ (r 1) ∂(padicUnitsMeasure p) := by
      calc _ ≤ ∫⁻ t : Fin 2 → ℚ_[p],
            (∏ i : Fin 2, (‖t i‖₊ : ℝ≥0∞) ^ ((![0, r 1] : Fin 2 → ℝ) i)) * (1 : ℝ≥0∞)
              ∂(padicUnitsPowMeasure p 2) :=
          lintegral_mono fun t ↦ mul_le_mul_right (padicTruncWeight_le p 2 (fun _ ↦ 1) 0 1 t) _
        _ = ∫⁻ t : ℚ_[p], (‖t‖₊ : ℝ≥0∞) ^ (r 1) ∂(padicUnitsMeasure p) := by
          simp only [mul_one, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          rw [lintegral_finTwo_nnnorm_rpow_padicUnitsPowMeasure,
            lintegral_nnnorm_zero_padicUnitsMeasure, one_mul]
    exact hle.trans_le hl
  exact ENNReal.top_mul hpos.ne'

omit p in
private lemma pos_of_enorm_ge_pos {W B E : ℝ≥0∞} (hW : 0 < W) (hB : 0 < B)
    (hle : W * B ≤ E) : 0 < E :=
  (ENNReal.mul_pos hW.ne' hB.ne').trans_le hle

omit p in
theorem four_eq_two_mul_two (i : Fin 2) :
    (fun _ : Fin 2 ↦ (4 : ℝ)) i = (2 : ℕ) * (2 : ℝ) := by norm_num

omit p in
theorem sum_one_div_four : ∑ _ : Fin 2, (1 : ℝ) / 4 = 1 / (2 : ℝ) := by norm_num

omit p in
theorem sum_one_half : ∑ _ : Fin 2, (1 / 2 : ℝ) = (1 : ℝ) := by norm_num

omit p in
theorem one_half_eq (i : Fin 2) :
    (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) i = (1 : ℝ) / (2 : ℕ) := by norm_num

private lemma padicHomHerzENorm_four_eq (α : ℝ) (f : (Fin 2 → ℚ_[p]) → ℝ) :
    padicHomHerzENorm p 2 α ((2 : ℕ) * (2 : ℝ)) ((2 : ℕ) * (2 : ℝ)) f =
      padicHomHerzENorm p 2 α 4 4 f := by
  have h4 : (2 : ℕ) * (2 : ℝ) = 4 := by norm_num
  rw [h4]

private lemma padicMorreyHerzENorm_four_half_eq (α : ℝ) (f : (Fin 2 → ℚ_[p]) → ℝ) :
    padicMorreyHerzENorm p 2 α ((2 : ℕ) * (2 : ℝ)) ((2 : ℕ) * (2 : ℝ)) ((1 : ℝ) / (2 : ℕ)) f =
      padicMorreyHerzENorm p 2 α 4 4 (1 / 2) f := by
  have h4 : (2 : ℕ) * (2 : ℝ) = 4 := by norm_num
  have hhalf : (1 : ℝ) / (2 : ℕ) = 1 / 2 := by norm_num
  rw [h4, hhalf]

private lemma memPadicHomHerz_four_of_two_mul {α : ℝ} {g : (Fin 2 → ℚ_[p]) → ℝ}
    (h : MemPadicHomHerz p 2 α (((2 : ℕ) : ℝ) * (2 : ℝ)) (((2 : ℕ) : ℝ) * (2 : ℝ)) g) :
    MemPadicHomHerz p 2 α 4 4 g := by
  have h4 : ((2 : ℕ) : ℝ) * (2 : ℝ) = 4 := by norm_num
  rwa [h4] at h

private lemma memPadicMorreyHerz_four_of_two_mul {α : ℝ} {g : (Fin 2 → ℚ_[p]) → ℝ}
    (h : MemPadicMorreyHerz p 2 α (((2 : ℕ) : ℝ) * (2 : ℝ)) (((2 : ℕ) : ℝ) * (2 : ℝ))
      (1 / ((2 : ℕ) : ℝ)) g) :
    MemPadicMorreyHerz p 2 α 4 4 (1 / 2) g := by
  have h4 : ((2 : ℕ) : ℝ) * (2 : ℝ) = 4 := by norm_num
  have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rwa [h4, h2] at h

private lemma hom_tail_image_pos {α₀ : ℝ} {α : Fin 2 → ℝ} (hα : ∑ i : Fin 2, α i = α₀)
    {ψ : (Fin 2 → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p 2))
    (hW : padicMultilinearHardyHomWeight p 2 2 α (fun _ ↦ 4) ψ < ∞)
    (hW_trunc : 0 < padicMultilinearHardyHomWeight p 2 2 α (fun _ ↦ 4)
      (padicTruncWeight p 2 ψ 0 1)) :
    ∃ F : Π i : Fin 2, PadicHomHerzSpace p 2 (α i) 4 4,
      (∀ i, 0 < ‖F i‖) ∧
        0 < ‖padicMultilinearHardyHomOp (P₀ := 2) (P := fun _ ↦ 4)
          (Q₀ := 2) (Q := fun _ ↦ 4) p 2 2 α₀ α hα
          sum_one_div_four sum_one_div_four ψ hψ hW F‖ := by
  let f : Fin 2 → (Fin 2 → ℚ_[p]) → ℝ :=
    fun i ↦ padicPowerTail p 2 (α i + ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) * (2 : ℝ)) + 1)
  have hf_mem : ∀ i : Fin 2, MemPadicHomHerz p 2 (α i) 4 4 (f i) := fun i ↦
    memPadicHomHerz_four_of_two_mul p (memPadicHomHerz_padicPowerTail p 2 2 α
      (by norm_num) (by norm_num) (by norm_num) i)
  let F : Π i : Fin 2, PadicHomHerzSpace p 2 (α i) 4 4 := fun i ↦
    PadicHomHerzSpace.ofMem (by norm_num) (by norm_num) (f i) (hf_mem i)
  obtain ⟨hB_pos, _⟩ := prod_padicHomHerzENorm_padicPowerTail_pos_and_lt_top p 2 2 α
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1)
  have hF_pos : ∀ i, 0 < ‖F i‖ := fun i ↦ by
    rw [PadicHomHerzSpace.norm_ofMem (by norm_num) (by norm_num) (f i) (hf_mem i)]
    have hi_pos : 0 < padicHomHerzENorm p 2 (α i) 4 4 (f i) := by
      by_contra h0
      have he0 : padicHomHerzENorm p 2 (α i) 4 4 (f i) = 0 :=
        nonpos_iff_eq_zero.mp (not_lt.mp h0)
      have hprod0 : (∏ j : Fin 2,
          padicHomHerzENorm p 2 (α j) ((2 : ℕ) * (2 : ℝ)) ((2 : ℕ) * (2 : ℝ)) (f j)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        rw [padicHomHerzENorm_four_eq]
        exact he0
      exact hB_pos.ne' hprod0
    exact ENNReal.toReal_pos hi_pos.ne' (hf_mem i).2.ne
  refine ⟨F, hF_pos, ?_⟩
  let T := padicMultilinearHardyHomOp (P₀ := 2) (P := fun _ ↦ 4)
    (Q₀ := 2) (Q := fun _ ↦ 4) p 2 2 α₀ α hα
    sum_one_div_four sum_one_div_four ψ hψ hW
  have hge := padicHomHerzENorm_padicMultilinearHardy_trunc_ge p 2 2 hα
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1) hψ 0 1
  have hcongr : ∀ i : Fin 2, (F i : (Fin 2 → ℚ_[p]) → ℝ) =ᵐ[padicVecHaar p 2] f i :=
    fun i ↦ PadicHomHerzSpace.coeFn_ofMem (by norm_num) (by norm_num) (f i) (hf_mem i)
  have hbox : ∀ k : ℕ, ∫⁻ t in padicUnitsBox p 2 k, ψ t ∂(padicUnitsPowMeasure p 2) < ∞ :=
    forall_box_lintegral_lt_top_of_homWeight p 2 2 hW
  have hae_fin := ae_padicMultilinearHardyENorm_padicPowerTail_lt_top p 2 2 hbox
    (fun i ↦ α i + ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) * (2 : ℝ)) + 1)
  have hf_nn : ∀ i x, 0 ≤ f i x := fun i x ↦ padicPowerTail_nonneg p 2 _ x
  have hf_meas : ∀ i, AEStronglyMeasurable (f i) (padicVecHaar p 2) :=
    fun i ↦ aestronglyMeasurable_padicPowerTail p 2 _
  have hae_le : ∀ᵐ x ∂(padicVecHaar p 2),
      ‖padicMultilinearHardy p 2 2 (padicTruncWeight p 2 ψ 0 1) f x‖ₑ ≤
        ‖((T F : PadicHomHerzSpace p 2 α₀ 2 2) : (Fin 2 → ℚ_[p]) → ℝ) x‖ₑ := by
    filter_upwards [ae_enorm_padicMultilinearHardy_trunc_le_of_ae_lt_top p 2 2 hψ hf_meas hf_nn
        hae_fin 0 1,
      padicMultilinearHardy_congr_ae p 2 2 EventuallyEq.rfl hcongr,
      coeFn_padicMultilinearHardyHomOp (P₀ := 2) (P := fun _ ↦ 4)
        (Q₀ := 2) (Q := fun _ ↦ 4) p 2 2 α₀ α hα
        sum_one_div_four sum_one_div_four ψ hψ hW F] with x h1 h2 h3
    dsimp only [T]
    rwa [h3, h2]
  have hmeas_trunc : AEStronglyMeasurable
      (padicMultilinearHardy p 2 2 (padicTruncWeight p 2 ψ 0 1) f) (padicVecHaar p 2) :=
    aestronglyMeasurable_padicMultilinearHardy p 2 2 (aemeasurable_padicTruncWeight p 2 hψ 0 1)
      hf_meas
  have hWT_pos : 0 < padicMultilinearHardyHomWeight p 2 2 α (fun _ ↦ (2 : ℝ) * 2)
      (padicTruncWeight p 2 ψ 0 1) := by
    have hfun : (fun _ : Fin 2 ↦ (2 : ℝ) * 2) = fun _ ↦ (4 : ℝ) := funext fun _ ↦ by norm_num
    rwa [hfun]
  have heps_pos : 0 < ENNReal.ofReal ((p : ℝ) ^ (-(0 : ℕ) * ((2 : ℕ) * (1 : ℝ)))) := by simp
  have hnorm_pos : 0 < ENNReal.ofReal ‖T F‖ := by
    rw [PadicHomHerzSpace.enorm_eq_padicHomHerzENorm (T F)]
    exact pos_of_enorm_ge_pos (ENNReal.mul_pos hWT_pos.ne' heps_pos.ne') hB_pos
      (hge.trans (padicHomHerzENorm_mono_ae p 2 α₀ 2 2 hmeas_trunc hae_le))
  exact ENNReal.ofReal_pos.mp hnorm_pos

private lemma hom_head_image_pos {α₀ : ℝ} {α : Fin 2 → ℝ} (hα : ∑ i : Fin 2, α i = α₀)
    {ψ : (Fin 2 → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p 2))
    (hW : padicMultilinearHardyDualHomWeight p 2 2 α (fun _ ↦ 4) ψ < ∞)
    (hW_trunc : 0 < padicMultilinearHardyDualHomWeight p 2 2 α (fun _ ↦ 4)
      (padicTruncWeight p 2 ψ 0 1)) :
    ∃ F : Π i : Fin 2, PadicHomHerzSpace p 2 (α i) 4 4,
      (∀ i, 0 < ‖F i‖) ∧
        0 < ‖padicMultilinearHardyDualHomOp (P₀ := 2) (P := fun _ ↦ 4)
          (Q₀ := 2) (Q := fun _ ↦ 4) p 2 2 α₀ α hα
          sum_one_div_four sum_one_div_four ψ hψ hW F‖ := by
  let f : Fin 2 → (Fin 2 → ℚ_[p]) → ℝ :=
    fun i ↦ padicPowerHead p 2 (α i + ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) * (2 : ℝ)) - 1)
  have hf_mem : ∀ i : Fin 2, MemPadicHomHerz p 2 (α i) 4 4 (f i) := fun i ↦
    memPadicHomHerz_four_of_two_mul p (memPadicHomHerz_padicPowerHead p 2 2 α
      (by norm_num) (by norm_num) (by norm_num) i)
  let F : Π i : Fin 2, PadicHomHerzSpace p 2 (α i) 4 4 := fun i ↦
    PadicHomHerzSpace.ofMem (by norm_num) (by norm_num) (f i) (hf_mem i)
  obtain ⟨hB_pos, _⟩ := prod_padicHomHerzENorm_padicPowerHead_pos_and_lt_top p 2 2 α
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1)
  have hF_pos : ∀ i, 0 < ‖F i‖ := fun i ↦ by
    rw [PadicHomHerzSpace.norm_ofMem (by norm_num) (by norm_num) (f i) (hf_mem i)]
    have hi_pos : 0 < padicHomHerzENorm p 2 (α i) 4 4 (f i) := by
      by_contra h0
      have he0 : padicHomHerzENorm p 2 (α i) 4 4 (f i) = 0 :=
        nonpos_iff_eq_zero.mp (not_lt.mp h0)
      have hprod0 : (∏ j : Fin 2,
          padicHomHerzENorm p 2 (α j) ((2 : ℕ) * (2 : ℝ)) ((2 : ℕ) * (2 : ℝ)) (f j)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        rw [padicHomHerzENorm_four_eq]
        exact he0
      exact hB_pos.ne' hprod0
    exact ENNReal.toReal_pos hi_pos.ne' (hf_mem i).2.ne
  refine ⟨F, hF_pos, ?_⟩
  let T := padicMultilinearHardyDualHomOp (P₀ := 2) (P := fun _ ↦ 4)
    (Q₀ := 2) (Q := fun _ ↦ 4) p 2 2 α₀ α hα
    sum_one_div_four sum_one_div_four ψ hψ hW
  have hge := padicHomHerzENorm_padicMultilinearHardyDual_trunc_ge p 2 2 hα
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1) hψ 0 1
  have hcongr : ∀ i : Fin 2, (F i : (Fin 2 → ℚ_[p]) → ℝ) =ᵐ[padicVecHaar p 2] f i :=
    fun i ↦ PadicHomHerzSpace.coeFn_ofMem (by norm_num) (by norm_num) (f i) (hf_mem i)
  have hbox : ∀ k : ℕ, ∫⁻ t in padicUnitsBox p 2 k, ψ t ∂(padicUnitsPowMeasure p 2) < ∞ :=
    forall_box_lintegral_lt_top_of_dualHomWeight p 2 2 hW
  have hae_fin := ae_padicMultilinearHardyDualENorm_padicPowerHead_lt_top p 2 2 hbox
    (fun i ↦ α i + ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) * (2 : ℝ)) - 1)
  have hf_nn : ∀ i x, 0 ≤ f i x := fun i x ↦ padicPowerHead_nonneg p 2 _ x
  have hf_meas : ∀ i, AEStronglyMeasurable (f i) (padicVecHaar p 2) :=
    fun i ↦ aestronglyMeasurable_padicPowerHead p 2 _
  have hae_le : ∀ᵐ x ∂(padicVecHaar p 2),
      ‖padicMultilinearHardyDual p 2 2 (padicTruncWeight p 2 ψ 0 1) f x‖ₑ ≤
        ‖((T F : PadicHomHerzSpace p 2 α₀ 2 2) : (Fin 2 → ℚ_[p]) → ℝ) x‖ₑ := by
    filter_upwards [ae_enorm_padicMultilinearHardyDual_trunc_le_of_ae_lt_top p 2 2 hψ hf_meas hf_nn
        hae_fin 0 1,
      padicMultilinearHardyDual_congr_ae p 2 2 EventuallyEq.rfl hcongr,
      coeFn_padicMultilinearHardyDualHomOp (P₀ := 2) (P := fun _ ↦ 4)
        (Q₀ := 2) (Q := fun _ ↦ 4) p 2 2 α₀ α hα
        sum_one_div_four sum_one_div_four ψ hψ hW F] with x h1 h2 h3
    dsimp only [T]
    rwa [h3, h2]
  have hmeas_trunc : AEStronglyMeasurable
      (padicMultilinearHardyDual p 2 2 (padicTruncWeight p 2 ψ 0 1) f) (padicVecHaar p 2) :=
    aestronglyMeasurable_padicMultilinearHardyDual p 2 2 (aemeasurable_padicTruncWeight p 2 hψ 0 1)
      hf_meas
  have hWT_pos : 0 < padicMultilinearHardyDualHomWeight p 2 2 α (fun _ ↦ (2 : ℝ) * 2)
      (padicTruncWeight p 2 ψ 0 1) := by
    have hfun : (fun _ : Fin 2 ↦ (2 : ℝ) * 2) = fun _ ↦ (4 : ℝ) := funext fun _ ↦ by norm_num
    rwa [hfun]
  have heps_pos : 0 < ENNReal.ofReal ((p : ℝ) ^ (-(0 : ℕ) * ((2 : ℕ) * (1 : ℝ)))) := by simp
  have hnorm_pos : 0 < ENNReal.ofReal ‖T F‖ := by
    rw [PadicHomHerzSpace.enorm_eq_padicHomHerzENorm (T F)]
    exact pos_of_enorm_ge_pos (ENNReal.mul_pos hWT_pos.ne' heps_pos.ne') hB_pos
      (hge.trans (padicHomHerzENorm_mono_ae p 2 α₀ 2 2 hmeas_trunc hae_le))
  exact ENNReal.ofReal_pos.mp hnorm_pos

omit [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] in
private lemma one_sub_prime_rpow_neg_two_pos : 0 < 1 - (p : ℝ) ^ (-((2 : ℕ) : ℝ)) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlt1 : (p : ℝ) ^ (-((2 : ℕ) : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hp1 (by norm_num : -((2 : ℕ) : ℝ) < 0)
  linarith

private lemma morrey_tail_image_pos {α₀ : ℝ} {α : Fin 2 → ℝ} (hα : ∑ i : Fin 2, α i = α₀)
    {ψ : (Fin 2 → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p 2))
    (hW : padicMultilinearHardyMorreyWeight p 2 2 α (fun _ ↦ 4) (fun _ ↦ 1 / 2) ψ < ∞)
    (hW_trunc : 0 < padicMultilinearHardyMorreyWeight p 2 2 α (fun _ ↦ 4) (fun _ ↦ 1 / 2)
      (padicTruncWeight p 2 ψ 0 1)) :
    ∃ F : Π i : Fin 2, PadicMorreyHerzSpace p 2 (α i) 4 4 (1 / 2),
      (∀ i, 0 < ‖F i‖) ∧
        0 < ‖padicMultilinearHardyMorreyOp (P₀ := 2) (P := fun _ ↦ 4)
          (Q₀ := 2) (Q := fun _ ↦ 4) p 2 2 α₀ α hα
          sum_one_div_four sum_one_div_four 1 (fun _ ↦ 1 / 2)
          sum_one_half ψ hψ hW F‖ := by
  let f : Fin 2 → (Fin 2 → ℚ_[p]) → ℝ :=
    fun i ↦ padicPowerTail p 2
      (α i + ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) * (2 : ℝ)) - 1 / ((2 : ℕ) : ℝ))
  have hf_mem : ∀ i : Fin 2, MemPadicMorreyHerz p 2 (α i) 4 4 (1 / 2) (f i) := fun i ↦
    memPadicMorreyHerz_four_of_two_mul p (memPadicMorreyHerz_padicPowerTail p 2 2 α
      (by norm_num) (by norm_num) (by norm_num) i)
  let F : Π i : Fin 2, PadicMorreyHerzSpace p 2 (α i) 4 4 (1 / 2) := fun i ↦
    PadicMorreyHerzSpace.ofMem (by norm_num) (by norm_num) (f i) (hf_mem i)
  obtain ⟨hB_pos, _⟩ := prod_padicMorreyHerzENorm_padicPowerFn_pos_and_lt_top p 2 2 α
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1)
  have hF_pos : ∀ i, 0 < ‖F i‖ := fun i ↦ by
    rw [PadicMorreyHerzSpace.norm_ofMem (by norm_num) (by norm_num) (f i) (hf_mem i)]
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    have hsub_pos := one_sub_prime_rpow_neg_two_pos p
    have hi_pos : 0 < padicMorreyHerzENorm p 2 (α i) 4 4 (1 / 2) (f i) := by
      refine lt_of_lt_of_le ?_ (le_padicMorreyHerzENorm p 2 (α i) (by norm_num) 4 (1 / 2) (f i) 0)
      dsimp only [f]
      rw [eLpNorm_padicPowerTail_sphere p 2 (by norm_num)
        (α i + ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) * (2 : ℝ)) - 1 / ((2 : ℕ) : ℝ)) 0]
      simp only [le_refl, ↓reduceIte]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hp_pos _)).ne'
        (ne_of_gt (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hp_pos _)).ne'
          (ENNReal.ofReal_pos.mpr (mul_pos (Real.rpow_pos_of_pos hsub_pos _)
            (Real.rpow_pos_of_pos hp_pos _))).ne'))
    exact ENNReal.toReal_pos hi_pos.ne' (hf_mem i).2.ne
  refine ⟨F, hF_pos, ?_⟩
  let T := padicMultilinearHardyMorreyOp (P₀ := 2) (P := fun _ ↦ 4)
    (Q₀ := 2) (Q := fun _ ↦ 4) p 2 2 α₀ α hα
    sum_one_div_four sum_one_div_four 1 (fun _ ↦ 1 / 2)
    sum_one_half ψ hψ hW
  have hge := padicMorreyHerzENorm_padicMultilinearHardy_trunc_ge p 2 2 hα 1
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2) hψ 0 1
  have hcongr : ∀ i : Fin 2, (F i : (Fin 2 → ℚ_[p]) → ℝ) =ᵐ[padicVecHaar p 2] f i :=
    fun i ↦ PadicMorreyHerzSpace.coeFn_ofMem (by norm_num) (by norm_num) (f i) (hf_mem i)
  have hbox : ∀ k : ℕ, ∫⁻ t in padicUnitsBox p 2 k, ψ t ∂(padicUnitsPowMeasure p 2) < ∞ :=
    forall_box_lintegral_lt_top_of_morreyWeight p 2 2 hW
  have hae_fin := ae_padicMultilinearHardyENorm_padicPowerTail_lt_top p 2 2 hbox
    (fun i ↦ α i + ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) * (2 : ℝ)) - 1 / ((2 : ℕ) : ℝ))
  have hf_nn : ∀ i x, 0 ≤ f i x := fun i x ↦ padicPowerTail_nonneg p 2 _ x
  have hf_meas : ∀ i, AEStronglyMeasurable (f i) (padicVecHaar p 2) :=
    fun i ↦ aestronglyMeasurable_padicPowerTail p 2 _
  have hae_le : ∀ᵐ x ∂(padicVecHaar p 2),
      ‖padicMultilinearHardy p 2 2 (padicTruncWeight p 2 ψ 0 1) f x‖ₑ ≤
        ‖((T F : PadicMorreyHerzSpace p 2 α₀ 2 2 1) : (Fin 2 → ℚ_[p]) → ℝ) x‖ₑ := by
    filter_upwards [ae_enorm_padicMultilinearHardy_trunc_le_of_ae_lt_top p 2 2 hψ hf_meas hf_nn
        hae_fin 0 1,
      padicMultilinearHardy_congr_ae p 2 2 EventuallyEq.rfl hcongr,
      coeFn_padicMultilinearHardyMorreyOp (P₀ := 2) (P := fun _ ↦ 4)
        (Q₀ := 2) (Q := fun _ ↦ 4) p 2 2 α₀ α hα
        sum_one_div_four sum_one_div_four 1 (fun _ ↦ 1 / 2)
        sum_one_half ψ hψ hW F] with x h1 h2 h3
    dsimp only [T]
    rwa [h3, h2]
  have hmeas_trunc : AEStronglyMeasurable
      (padicMultilinearHardy p 2 2 (padicTruncWeight p 2 ψ 0 1) f) (padicVecHaar p 2) :=
    aestronglyMeasurable_padicMultilinearHardy p 2 2 (aemeasurable_padicTruncWeight p 2 hψ 0 1)
      hf_meas
  have hWT_pos : 0 < padicMultilinearHardyMorreyWeight p 2 2 α (fun _ ↦ (2 : ℝ) * 2)
      (fun _ ↦ 1 / (2 : ℕ)) (padicTruncWeight p 2 ψ 0 1) := by
    have hfun1 : (fun _ : Fin 2 ↦ (2 : ℝ) * 2) = fun _ ↦ (4 : ℝ) := funext fun _ ↦ by norm_num
    have hfun2 : (fun _ : Fin 2 ↦ (1 : ℝ) / (2 : ℕ)) = fun _ ↦ (1 / 2 : ℝ) :=
      funext fun _ ↦ by norm_num
    rwa [hfun1, hfun2]
  have hnorm_pos : 0 < ENNReal.ofReal ‖T F‖ := by
    rw [PadicMorreyHerzSpace.enorm_eq_padicMorreyHerzENorm (T F)]
    exact pos_of_enorm_ge_pos hWT_pos hB_pos
      (hge.trans (padicMorreyHerzENorm_mono_ae p 2 α₀ 2 2 1 hmeas_trunc hae_le))
  exact ENNReal.ofReal_pos.mp hnorm_pos

private lemma morrey_head_image_pos {α₀ : ℝ} {α : Fin 2 → ℝ} (hα : ∑ i : Fin 2, α i = α₀)
    {ψ : (Fin 2 → ℚ_[p]) → ℝ≥0∞} (hψ : AEMeasurable ψ (padicUnitsPowMeasure p 2))
    (hW : padicMultilinearHardyDualMorreyWeight p 2 2 α (fun _ ↦ 4) (fun _ ↦ 1 / 2) ψ < ∞)
    (hW_trunc : 0 < padicMultilinearHardyDualMorreyWeight p 2 2 α (fun _ ↦ 4) (fun _ ↦ 1 / 2)
      (padicTruncWeight p 2 ψ 0 1)) :
    ∃ F : Π i : Fin 2, PadicMorreyHerzSpace p 2 (α i) 4 4 (1 / 2),
      (∀ i, 0 < ‖F i‖) ∧
        0 < ‖padicMultilinearHardyDualMorreyOp (P₀ := 2) (P := fun _ ↦ 4)
          (Q₀ := 2) (Q := fun _ ↦ 4) p 2 2 α₀ α hα
          sum_one_div_four sum_one_div_four 1 (fun _ ↦ 1 / 2)
          sum_one_half ψ hψ hW F‖ := by
  let f : Fin 2 → (Fin 2 → ℚ_[p]) → ℝ :=
    fun i ↦ padicPowerHead p 2
      (α i + ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) * (2 : ℝ)) - 1 / ((2 : ℕ) : ℝ))
  have hf_mem : ∀ i : Fin 2, MemPadicMorreyHerz p 2 (α i) 4 4 (1 / 2) (f i) := fun i ↦
    memPadicMorreyHerz_four_of_two_mul p (memPadicMorreyHerz_padicPowerHead p 2 2 α
      (by norm_num) (by norm_num) (by norm_num) i)
  let F : Π i : Fin 2, PadicMorreyHerzSpace p 2 (α i) 4 4 (1 / 2) := fun i ↦
    PadicMorreyHerzSpace.ofMem (by norm_num) (by norm_num) (f i) (hf_mem i)
  obtain ⟨hB_pos, _⟩ := prod_padicMorreyHerzENorm_padicPowerFn_pos_and_lt_top p 2 2 α
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1)
  have hF_pos : ∀ i, 0 < ‖F i‖ := fun i ↦ by
    rw [PadicMorreyHerzSpace.norm_ofMem (by norm_num) (by norm_num) (f i) (hf_mem i)]
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    have hsub_pos := one_sub_prime_rpow_neg_two_pos p
    have hi_pos : 0 < padicMorreyHerzENorm p 2 (α i) 4 4 (1 / 2) (f i) := by
      refine lt_of_lt_of_le ?_ (le_padicMorreyHerzENorm p 2 (α i) (by norm_num) 4 (1 / 2) (f i) 0)
      dsimp only [f]
      rw [eLpNorm_padicPowerHead_sphere p 2 (by norm_num)
        (α i + ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) * (2 : ℝ)) - 1 / ((2 : ℕ) : ℝ)) 0]
      simp only [le_refl, ↓reduceIte]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hp_pos _)).ne'
        (ne_of_gt (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hp_pos _)).ne'
          (ENNReal.ofReal_pos.mpr (mul_pos (Real.rpow_pos_of_pos hsub_pos _)
            (Real.rpow_pos_of_pos hp_pos _))).ne'))
    exact ENNReal.toReal_pos hi_pos.ne' (hf_mem i).2.ne
  refine ⟨F, hF_pos, ?_⟩
  let T := padicMultilinearHardyDualMorreyOp (P₀ := 2) (P := fun _ ↦ 4)
    (Q₀ := 2) (Q := fun _ ↦ 4) p 2 2 α₀ α hα
    sum_one_div_four sum_one_div_four 1 (fun _ ↦ 1 / 2)
    sum_one_half ψ hψ hW
  have hge := padicMorreyHerzENorm_padicMultilinearHardyDual_trunc_ge p 2 2 hα 1
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2) hψ 0 1
  have hcongr : ∀ i : Fin 2, (F i : (Fin 2 → ℚ_[p]) → ℝ) =ᵐ[padicVecHaar p 2] f i :=
    fun i ↦ PadicMorreyHerzSpace.coeFn_ofMem (by norm_num) (by norm_num) (f i) (hf_mem i)
  have hbox : ∀ k : ℕ, ∫⁻ t in padicUnitsBox p 2 k, ψ t ∂(padicUnitsPowMeasure p 2) < ∞ :=
    forall_box_lintegral_lt_top_of_dualMorreyWeight p 2 2 hW
  have hae_fin := ae_padicMultilinearHardyDualENorm_padicPowerHead_lt_top p 2 2 hbox
    (fun i ↦ α i + ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) * (2 : ℝ)) - 1 / ((2 : ℕ) : ℝ))
  have hf_nn : ∀ i x, 0 ≤ f i x := fun i x ↦ padicPowerHead_nonneg p 2 _ x
  have hf_meas : ∀ i, AEStronglyMeasurable (f i) (padicVecHaar p 2) :=
    fun i ↦ aestronglyMeasurable_padicPowerHead p 2 _
  have hae_le : ∀ᵐ x ∂(padicVecHaar p 2),
      ‖padicMultilinearHardyDual p 2 2 (padicTruncWeight p 2 ψ 0 1) f x‖ₑ ≤
        ‖((T F : PadicMorreyHerzSpace p 2 α₀ 2 2 1) : (Fin 2 → ℚ_[p]) → ℝ) x‖ₑ := by
    filter_upwards [ae_enorm_padicMultilinearHardyDual_trunc_le_of_ae_lt_top p 2 2 hψ hf_meas hf_nn
        hae_fin 0 1,
      padicMultilinearHardyDual_congr_ae p 2 2 EventuallyEq.rfl hcongr,
      coeFn_padicMultilinearHardyDualMorreyOp (P₀ := 2) (P := fun _ ↦ 4)
        (Q₀ := 2) (Q := fun _ ↦ 4) p 2 2 α₀ α hα
        sum_one_div_four sum_one_div_four 1 (fun _ ↦ 1 / 2)
        sum_one_half ψ hψ hW F] with x h1 h2 h3
    dsimp only [T]
    rwa [h3, h2]
  have hmeas_trunc : AEStronglyMeasurable
      (padicMultilinearHardyDual p 2 2 (padicTruncWeight p 2 ψ 0 1) f) (padicVecHaar p 2) :=
    aestronglyMeasurable_padicMultilinearHardyDual p 2 2 (aemeasurable_padicTruncWeight p 2 hψ 0 1)
      hf_meas
  have hWT_pos : 0 < padicMultilinearHardyDualMorreyWeight p 2 2 α (fun _ ↦ (2 : ℝ) * 2)
      (fun _ ↦ 1 / (2 : ℕ)) (padicTruncWeight p 2 ψ 0 1) := by
    have hfun1 : (fun _ : Fin 2 ↦ (2 : ℝ) * 2) = fun _ ↦ (4 : ℝ) := funext fun _ ↦ by norm_num
    have hfun2 : (fun _ : Fin 2 ↦ (1 : ℝ) / (2 : ℕ)) = fun _ ↦ (1 / 2 : ℝ) :=
      funext fun _ ↦ by norm_num
    rwa [hfun1, hfun2]
  have hnorm_pos : 0 < ENNReal.ofReal ‖T F‖ := by
    rw [PadicMorreyHerzSpace.enorm_eq_padicMorreyHerzENorm (T F)]
    exact pos_of_enorm_ge_pos hWT_pos hB_pos
      (hge.trans (padicMorreyHerzENorm_mono_ae p 2 α₀ 2 2 1 hmeas_trunc hae_le))
  exact ENNReal.ofReal_pos.mp hnorm_pos

omit [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] in
/-- Constant unit weight $\psi \equiv 1$ on $(\mathbb{Z}_p^*)^2$. -/
noncomputable def unitWeightTwo : (Fin 2 → ℚ_[p]) → ℝ≥0∞ := fun _ ↦ 1

omit [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] in
/-- Equation lemma for `unitWeightTwo`. -/
lemma unitWeightTwo_eq : unitWeightTwo p = fun _ ↦ 1 := rfl

/-- Measurability of the constant unit weight on $(\mathbb{Z}_p^*)^2$. -/
lemma aemeasurable_unitWeightTwo :
    AEMeasurable (unitWeightTwo p) (padicUnitsPowMeasure p 2) :=
  aemeasurable_const

omit [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] in
private lemma toReal_ofReal_prime_div_add_one :
    (ENNReal.ofReal ((p : ℝ) / ((p : ℝ) + 1))).toReal = (p : ℝ) / ((p : ℝ) + 1) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  exact ENNReal.toReal_ofReal (by positivity)

/-- **Theorem 2.1 Joint Intended-Domain Non-Vacuity Witness**:
For every prime $p$, $n = 2$, $m = 2$, $P_0 = Q_0 = 2$, $P_i = Q_i = 4$, $\alpha = (-3/2, -1/2)$,
$\alpha_0 = -2$, and $\psi \equiv 1$, all hypotheses of Theorem 2.1 hold simultaneously, the
exact weight and Banach operator norm equal $p / (p + 1)$, and nontrivial inputs produce a
strictly positive output norm. -/
theorem witness_theorem21_nonvacuous :
    let α : Fin 2 → ℝ := ![-3 / 2, -1 / 2]
    let α₀ : ℝ := -2
    let hα : ∑ i : Fin 2, α i = α₀ := by
      simp only [α, α₀, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      norm_num
    let hW : padicMultilinearHardyHomWeight p 2 2 α (fun _ ↦ 4) (unitWeightTwo p) < ∞ := by
      rw [padicMultilinearHardyHomWeight_def, unitWeightTwo_eq]
      dsimp only
      rw [weight_exponents_one_zero p (fun i ↦ -(α i + ((2 : ℕ) : ℝ) / (4 : ℝ)))
        (by norm_num [α]) (by norm_num [α])]
      exact ENNReal.ofReal_lt_top
    (padicMultilinearHardyHomWeight p 2 2 α (fun _ ↦ 4) (unitWeightTwo p) =
        ENNReal.ofReal ((p : ℝ) / ((p : ℝ) + 1))) ∧
    (‖padicMultilinearHardyHomOp (P₀ := 2) (P := fun _ ↦ 4)
        (Q₀ := 2) (Q := fun _ ↦ 4) p 2 2 α₀ α hα
        sum_one_div_four sum_one_div_four (unitWeightTwo p) (aemeasurable_unitWeightTwo p) hW‖ =
      (p : ℝ) / ((p : ℝ) + 1)) ∧
    (∃ F : Π i : Fin 2, PadicHomHerzSpace p 2 (α i) 4 4,
      (∀ i, 0 < ‖F i‖) ∧
        0 < ‖padicMultilinearHardyHomOp (P₀ := 2) (P := fun _ ↦ 4)
          (Q₀ := 2) (Q := fun _ ↦ 4) p 2 2 α₀ α hα
          sum_one_div_four sum_one_div_four (unitWeightTwo p)
          (aemeasurable_unitWeightTwo p) hW F‖) := by
  intro α α₀ hα hW
  have hW_eq : padicMultilinearHardyHomWeight p 2 2 α (fun _ ↦ 4) (unitWeightTwo p) =
      ENNReal.ofReal ((p : ℝ) / ((p : ℝ) + 1)) := by
    rw [padicMultilinearHardyHomWeight_def, unitWeightTwo_eq]
    dsimp only
    exact weight_exponents_one_zero p (fun i ↦ -(α i + ((2 : ℕ) : ℝ) / (4 : ℝ)))
      (by norm_num [α]) (by norm_num [α])
  refine ⟨hW_eq, ?_, hom_tail_image_pos p hα (aemeasurable_unitWeightTwo p) hW ?_⟩
  · rw [opNorm_padicMultilinearHardyHomOp_eq (P₀ := 2) (P := fun _ ↦ 4)
        (Q₀ := 2) (Q := fun _ ↦ 4) p 2 2 α₀ α hα
        four_eq_two_mul_two sum_one_div_four four_eq_two_mul_two
        sum_one_div_four (unitWeightTwo p) (aemeasurable_unitWeightTwo p) hW,
      hW_eq, toReal_ofReal_prime_div_add_one p]
  · rw [padicMultilinearHardyHomWeight_def, unitWeightTwo_eq]
    exact trunc_unit_weight_pos p _

/-- **Theorem 2.2 Joint Intended-Domain Non-Vacuity Witness**:
For every prime $p$, $n = 2$, $m = 2$, $P_0 = Q_0 = 2$, $P_i = Q_i = 4$, $\alpha = (3/2, 5/2)$,
$\alpha_0 = 4$, and $\psi \equiv 1$, all hypotheses of Theorem 2.2 hold simultaneously, the
exact dual weight and Banach operator norm equal $p / (p + 1)$, and nontrivial inputs produce a
strictly positive output norm. -/
theorem witness_theorem22_nonvacuous :
    let α : Fin 2 → ℝ := ![3 / 2, 5 / 2]
    let α₀ : ℝ := 4
    let hα : ∑ i : Fin 2, α i = α₀ := by
      simp only [α, α₀, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      norm_num
    let hW : padicMultilinearHardyDualHomWeight p 2 2 α (fun _ ↦ 4) (unitWeightTwo p) < ∞ := by
      rw [padicMultilinearHardyDualHomWeight_def, unitWeightTwo_eq]
      dsimp only
      rw [weight_exponents_zero_one p (fun i ↦ α i - ((2 : ℕ) : ℝ) * (1 - 1 / (4 : ℝ)))
        (by norm_num [α]) (by norm_num [α])]
      exact ENNReal.ofReal_lt_top
    (padicMultilinearHardyDualHomWeight p 2 2 α (fun _ ↦ 4) (unitWeightTwo p) =
        ENNReal.ofReal ((p : ℝ) / ((p : ℝ) + 1))) ∧
    (‖padicMultilinearHardyDualHomOp (P₀ := 2) (P := fun _ ↦ 4)
        (Q₀ := 2) (Q := fun _ ↦ 4) p 2 2 α₀ α hα
        sum_one_div_four sum_one_div_four (unitWeightTwo p) (aemeasurable_unitWeightTwo p) hW‖ =
      (p : ℝ) / ((p : ℝ) + 1)) ∧
    (∃ F : Π i : Fin 2, PadicHomHerzSpace p 2 (α i) 4 4,
      (∀ i, 0 < ‖F i‖) ∧
        0 < ‖padicMultilinearHardyDualHomOp (P₀ := 2) (P := fun _ ↦ 4)
          (Q₀ := 2) (Q := fun _ ↦ 4) p 2 2 α₀ α hα
          sum_one_div_four sum_one_div_four (unitWeightTwo p)
          (aemeasurable_unitWeightTwo p) hW F‖) := by
  intro α α₀ hα hW
  have hW_eq : padicMultilinearHardyDualHomWeight p 2 2 α (fun _ ↦ 4) (unitWeightTwo p) =
      ENNReal.ofReal ((p : ℝ) / ((p : ℝ) + 1)) := by
    rw [padicMultilinearHardyDualHomWeight_def, unitWeightTwo_eq]
    dsimp only
    exact weight_exponents_zero_one p (fun i ↦ α i - ((2 : ℕ) : ℝ) * (1 - 1 / (4 : ℝ)))
      (by norm_num [α]) (by norm_num [α])
  refine ⟨hW_eq, ?_, hom_head_image_pos p hα (aemeasurable_unitWeightTwo p) hW ?_⟩
  · rw [opNorm_padicMultilinearHardyDualHomOp_eq (P₀ := 2) (P := fun _ ↦ 4)
        (Q₀ := 2) (Q := fun _ ↦ 4) p 2 2 α₀ α hα
        four_eq_two_mul_two sum_one_div_four four_eq_two_mul_two
        sum_one_div_four (unitWeightTwo p) (aemeasurable_unitWeightTwo p) hW,
      hW_eq, toReal_ofReal_prime_div_add_one p]
  · rw [padicMultilinearHardyDualHomWeight_def, unitWeightTwo_eq]
    exact trunc_unit_weight_pos p _

/-- **Theorem 3.1 Joint Intended-Domain Non-Vacuity Witness**:
For every prime $p$, $n = 2$, $m = 2$, $P_0 = Q_0 = 2$, $P_i = Q_i = 4$, $\lambda_0 = 1$,
$\lambda_i = 1/2$, $\alpha = (0, -1)$, $\alpha_0 = -1$, and $\psi \equiv 1$, all hypotheses of
Theorem 3.1 hold simultaneously, the exact Morrey-Herz weight and Banach operator norm equal
$p / (p + 1)$, and nontrivial inputs produce a strictly positive output norm. -/
theorem witness_theorem31_nonvacuous :
    let α : Fin 2 → ℝ := ![0, -1]
    let α₀ : ℝ := -1
    let hα : ∑ i : Fin 2, α i = α₀ := by
      simp only [α, α₀, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      norm_num
    let hW : padicMultilinearHardyMorreyWeight p 2 2 α (fun _ ↦ 4)
        (fun _ ↦ 1 / 2) (unitWeightTwo p) < ∞ := by
      rw [padicMultilinearHardyMorreyWeight_def, unitWeightTwo_eq]
      dsimp only
      rw [weight_exponents_zero_one p (fun i ↦ -(α i + ((2 : ℕ) : ℝ) / (4 : ℝ) - (1 / 2 : ℝ)))
        (by norm_num [α]) (by norm_num [α])]
      exact ENNReal.ofReal_lt_top
    (padicMultilinearHardyMorreyWeight p 2 2 α (fun _ ↦ 4) (fun _ ↦ 1 / 2) (unitWeightTwo p) =
        ENNReal.ofReal ((p : ℝ) / ((p : ℝ) + 1))) ∧
    (‖padicMultilinearHardyMorreyOp (P₀ := 2) (P := fun _ ↦ 4)
        (Q₀ := 2) (Q := fun _ ↦ 4) p 2 2 α₀ α hα
        sum_one_div_four sum_one_div_four 1 (fun _ ↦ 1 / 2)
        sum_one_half (unitWeightTwo p) (aemeasurable_unitWeightTwo p) hW‖ =
      (p : ℝ) / ((p : ℝ) + 1)) ∧
    (∃ F : Π i : Fin 2, PadicMorreyHerzSpace p 2 (α i) 4 4 (1 / 2),
      (∀ i, 0 < ‖F i‖) ∧
        0 < ‖padicMultilinearHardyMorreyOp (P₀ := 2) (P := fun _ ↦ 4)
          (Q₀ := 2) (Q := fun _ ↦ 4) p 2 2 α₀ α hα
          sum_one_div_four sum_one_div_four 1 (fun _ ↦ 1 / 2)
          sum_one_half (unitWeightTwo p) (aemeasurable_unitWeightTwo p) hW F‖) := by
  intro α α₀ hα hW
  have hW_eq : padicMultilinearHardyMorreyWeight p 2 2 α (fun _ ↦ 4)
      (fun _ ↦ 1 / 2) (unitWeightTwo p) =
      ENNReal.ofReal ((p : ℝ) / ((p : ℝ) + 1)) := by
    rw [padicMultilinearHardyMorreyWeight_def, unitWeightTwo_eq]
    dsimp only
    exact weight_exponents_zero_one p (fun i ↦ -(α i + ((2 : ℕ) : ℝ) / (4 : ℝ) - (1 / 2 : ℝ)))
      (by norm_num [α]) (by norm_num [α])
  refine ⟨hW_eq, ?_, morrey_tail_image_pos p hα (aemeasurable_unitWeightTwo p) hW ?_⟩
  · rw [opNorm_padicMultilinearHardyMorreyOp_eq (P₀ := 2) (P := fun _ ↦ 4)
        (Q₀ := 2) (Q := fun _ ↦ 4) p 2 2 α₀ α hα
        four_eq_two_mul_two sum_one_div_four four_eq_two_mul_two
        sum_one_div_four 1 (fun _ ↦ 1 / 2) (by norm_num) one_half_eq sum_one_half
        (unitWeightTwo p) (aemeasurable_unitWeightTwo p) hW,
      hW_eq, toReal_ofReal_prime_div_add_one p]
  · rw [padicMultilinearHardyMorreyWeight_def, unitWeightTwo_eq]
    exact trunc_unit_weight_pos p _

/-- **Theorem 3.2 Joint Intended-Domain Non-Vacuity Witness**:
For every prime $p$, $n = 2$, $m = 2$, $P_0 = Q_0 = 2$, $P_i = Q_i = 4$, $\lambda_0 = 1$,
$\lambda_i = 1/2$, $\alpha = (2, 3)$, $\alpha_0 = 5$, and $\psi \equiv 1$, all hypotheses of
Theorem 3.2 hold simultaneously, the exact dual Morrey-Herz weight and Banach operator norm equal
$p / (p + 1)$, and nontrivial inputs produce a strictly positive output norm. -/
theorem witness_theorem32_nonvacuous :
    let α : Fin 2 → ℝ := ![2, 3]
    let α₀ : ℝ := 5
    let hα : ∑ i : Fin 2, α i = α₀ := by
      simp only [α, α₀, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      norm_num
    let hW : padicMultilinearHardyDualMorreyWeight p 2 2 α (fun _ ↦ 4)
        (fun _ ↦ 1 / 2) (unitWeightTwo p) < ∞ := by
      rw [padicMultilinearHardyDualMorreyWeight_def, unitWeightTwo_eq]
      dsimp only
      rw [weight_exponents_zero_one p
        (fun i ↦ α i - (1 / 2 : ℝ) - ((2 : ℕ) : ℝ) * (1 - 1 / (4 : ℝ)))
        (by norm_num [α]) (by norm_num [α])]
      exact ENNReal.ofReal_lt_top
    (padicMultilinearHardyDualMorreyWeight p 2 2 α (fun _ ↦ 4) (fun _ ↦ 1 / 2) (unitWeightTwo p) =
        ENNReal.ofReal ((p : ℝ) / ((p : ℝ) + 1))) ∧
    (‖padicMultilinearHardyDualMorreyOp (P₀ := 2) (P := fun _ ↦ 4)
        (Q₀ := 2) (Q := fun _ ↦ 4) p 2 2 α₀ α hα
        sum_one_div_four sum_one_div_four 1 (fun _ ↦ 1 / 2)
        sum_one_half (unitWeightTwo p) (aemeasurable_unitWeightTwo p) hW‖ =
      (p : ℝ) / ((p : ℝ) + 1)) ∧
    (∃ F : Π i : Fin 2, PadicMorreyHerzSpace p 2 (α i) 4 4 (1 / 2),
      (∀ i, 0 < ‖F i‖) ∧
        0 < ‖padicMultilinearHardyDualMorreyOp (P₀ := 2) (P := fun _ ↦ 4)
          (Q₀ := 2) (Q := fun _ ↦ 4) p 2 2 α₀ α hα
          sum_one_div_four sum_one_div_four 1 (fun _ ↦ 1 / 2)
          sum_one_half (unitWeightTwo p) (aemeasurable_unitWeightTwo p) hW F‖) := by
  intro α α₀ hα hW
  have hW_eq : padicMultilinearHardyDualMorreyWeight p 2 2 α (fun _ ↦ 4)
      (fun _ ↦ 1 / 2) (unitWeightTwo p) =
      ENNReal.ofReal ((p : ℝ) / ((p : ℝ) + 1)) := by
    rw [padicMultilinearHardyDualMorreyWeight_def, unitWeightTwo_eq]
    dsimp only
    exact weight_exponents_zero_one p
      (fun i ↦ α i - (1 / 2 : ℝ) - ((2 : ℕ) : ℝ) * (1 - 1 / (4 : ℝ)))
      (by norm_num [α]) (by norm_num [α])
  refine ⟨hW_eq, ?_, morrey_head_image_pos p hα (aemeasurable_unitWeightTwo p) hW ?_⟩
  · rw [opNorm_padicMultilinearHardyDualMorreyOp_eq (P₀ := 2) (P := fun _ ↦ 4)
        (Q₀ := 2) (Q := fun _ ↦ 4) p 2 2 α₀ α hα
        four_eq_two_mul_two sum_one_div_four four_eq_two_mul_two
        sum_one_div_four 1 (fun _ ↦ 1 / 2) (by norm_num) one_half_eq sum_one_half
        (unitWeightTwo p) (aemeasurable_unitWeightTwo p) hW,
      hW_eq, toReal_ofReal_prime_div_add_one p]
  · rw [padicMultilinearHardyDualMorreyWeight_def, unitWeightTwo_eq]
    exact trunc_unit_weight_pos p _

end JointNonVacuityWitnesses

section ErrataCounterexamples

variable (p : ℕ) [Fact p.Prime]

/-- **Errata Counterexample 1 (`main.tex` lines 79–80)**:
In the dual operator formula $f_i(\mathbf{x} / |\mathbf{t}_i|_p)$, dividing by the scalar norm
$|t|_p = p^{-1}$ embedded as $p^{-1} \in \mathbb{Q}_p$ instead of $t = p \in \mathbb{Z}_p^*$
reverses the scaling at $\mathbf{x} = (1, 1) \in \mathbb{Q}_p^2$:
$|t^{-1} \mathbf{x}|_p = p \ne p^{-1} = |(p^{-1})^{-1} \mathbf{x}|_p$. -/
theorem counterexample_dual_scalar_norm_division :
    let t : ℚ_[p] := (p : ℚ_[p])
    let normAsPadic : ℚ_[p] := (p : ℚ_[p])⁻¹
    let x : Fin 2 → ℚ_[p] := fun _ ↦ (1 : ℚ_[p])
    t ∈ padicUnitsSet p ∧
      ‖t‖ = (p : ℝ)⁻¹ ∧
      ‖normAsPadic‖ = (p : ℝ) ∧
      ‖t⁻¹ • x‖ ≠ ‖normAsPadic⁻¹ • x‖ := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp_ne_padic : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  intro t normAsPadic x
  have ht_norm : ‖t‖ = (p : ℝ)⁻¹ := Padic.norm_p
  have hnorm_p : ‖normAsPadic‖ = (p : ℝ) := by
    dsimp only [normAsPadic]
    rw [norm_inv, ht_norm, inv_inv]
  refine ⟨⟨hp_ne_padic, ht_norm ▸ inv_le_one_of_one_le₀ hp1.le⟩, ht_norm, hnorm_p, ?_⟩
  have hx_norm : ‖x‖ = 1 := by
    simp [x, Pi.norm_def, Finset.sup_const Finset.univ_nonempty]
  have h1 : ‖t⁻¹ • x‖ = (p : ℝ) := by
    rw [norm_smul, norm_inv, ht_norm, inv_inv, hx_norm, mul_one]
  have h2 : ‖normAsPadic⁻¹ • x‖ = (p : ℝ)⁻¹ := by
    dsimp only [normAsPadic]
    rw [inv_inv, norm_smul, ht_norm, hx_norm, mul_one]
  rw [h1, h2]
  intro heq
  have hsq : (p : ℝ) ^ 2 = 1 := by
    calc (p : ℝ) ^ 2 = (p : ℝ) * (p : ℝ) := sq _
      _ = (p : ℝ) * (p : ℝ)⁻¹ := by rw [← heq]
      _ = 1 := mul_inv_cancel₀ hp_pos.ne'
  nlinarith

variable [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

/-- **Errata Counterexample 2 (`main.tex` line 85, Definition 1.1 ambient space)**:
With $\alpha = -1$, $r = 2$, $q = 2$, $n = 2$, the exterior radial power function
$f(\mathbf{x}) = \mathbf{1}_{|\mathbf{x}|_p \ge 1} |\mathbf{x}|_p^{-1/4}$ belongs to
$\dot{K}^{-1, 2}_2(\mathbb{Q}_p^2)$ yet has infinite global $L^2(\mathbb{Q}_p^2)$ norm. -/
theorem counterexample_def11_not_in_global_Lp :
    let f : (Fin 2 → ℚ_[p]) → ℝ := padicPowerTail p 2 (1 / 4)
    MemPadicHomHerz p 2 (-1) 2 2 f ∧ eLpNorm f (ENNReal.ofReal 2) (padicVecHaar p 2) = ∞ := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hsub_pos := one_sub_prime_rpow_neg_two_pos p
  intro f
  have hexp : (-1 : ℝ) + (2 : ℝ) / 2 + (1 / 4 : ℝ) = 1 / 4 := by norm_num
  refine ⟨?_, ?_⟩
  · have hmem := memPadicHomHerz_padicPowerTail p 2 1 (fun _ ↦ (-1 : ℝ))
      (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 4) 0
    simpa [f, hexp] using hmem
  · have hdiag := padicHomHerzENorm_zero_diag_eq_eLpNorm p 2 (by norm_num : (0 : ℝ) < 2)
      (aestronglyMeasurable_padicPowerTail p 2 (1 / 4))
    rw [← hdiag, padicHomHerzENorm_eq_tsum p 2 0 (by norm_num : (0 : ℝ) < 2) 2]
    suffices htsum : (∑' k : ℤ,
        (ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * 0)) *
          eLpNorm f (ENNReal.ofReal 2) ((padicVecHaar p 2).restrict (padicOriginSphere p 2 k))) ^
          (2 : ℝ)) = ∞ by
      rw [htsum, ENNReal.top_rpow_of_pos (by norm_num)]
    rw [tsum_int_of_nonneg_support _ (fun k hk ↦ by
      rw [eLpNorm_padicPowerTail_sphere p 2 (by norm_num)]
      simp [not_le.mpr hk])]
    have hterm : ∀ k : ℕ,
        (ENNReal.ofReal ((p : ℝ) ^ (((k : ℤ) : ℝ) * 0)) *
          eLpNorm f (ENNReal.ofReal 2)
            ((padicVecHaar p 2).restrict (padicOriginSphere p 2 k))) ^ (2 : ℝ) =
        ENNReal.ofReal (1 - (p : ℝ) ^ (-((2 : ℕ) : ℝ))) *
          (ENNReal.ofReal ((p : ℝ) ^ ((3 : ℝ) / 2))) ^ k := by
      intro k
      rw [eLpNorm_padicPowerTail_sphere p 2 (by norm_num)]
      have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
      simp only [hk0, ↓reduceIte, mul_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
        Int.cast_natCast]
      have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
      rw [h2, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (by positivity),
        mul_pow, ← Real.rpow_mul_natCast hsub_pos.le, ← Real.rpow_mul_natCast hp_pos.le,
        ENNReal.ofReal_mul (Real.rpow_nonneg hsub_pos.le _),
        ← ENNReal.ofReal_pow (Real.rpow_nonneg hp_pos.le _)]
      congr 2
      · norm_num
      · rw [← Real.rpow_natCast ((p : ℝ) ^ ((3 : ℝ) / ((2 : ℕ) : ℝ))),
          ← Real.rpow_mul hp_pos.le ((3 : ℝ) / ((2 : ℕ) : ℝ))]
        congr 1
        ring
    simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have hge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((p : ℝ) ^ ((3 : ℝ) / 2)) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow hp1.le (by norm_num))
    rw [tsub_eq_zero_of_le hge1, ENNReal.inv_zero,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hsub_pos).ne']

/-- Literal printed expression of Definition 1.1 (`main.tex` line 86) with erroneous outer
exponent $1/q$ instead of $1/r$. -/
noncomputable def printedHomHerzENorm (α r q : ℝ) (f : (Fin 2 → ℚ_[p]) → ℝ) : ℝ≥0∞ :=
  eFamLpNorm (ENNReal.ofReal r) (fun k : ℤ ↦
    ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * α)) *
      eLpNorm f (ENNReal.ofReal q) ((padicVecHaar p 2).restrict (padicOriginSphere p 2 k))) ^
    (r / q)

/-- **Errata Counterexample 3 (`main.tex` line 86, Definition 1.1 outer exponent $1/q$)**:
When $r = 2 \ne 4 = q$, the printed formula with outer exponent $1/q$ fails positive homogeneity:
$\|2 \mathbf{1}_{S_0}\|_{\mathrm{printed}} \ne 2 \|\mathbf{1}_{S_0}\|_{\mathrm{printed}}$. -/
theorem counterexample_def11_outer_exponent_not_homogeneous :
    let f : (Fin 2 → ℚ_[p]) → ℝ := (padicOriginSphere p 2 0).indicator (fun _ ↦ (1 : ℝ))
    printedHomHerzENorm p 0 2 4 ((2 : ℝ) • f) ≠ 2 * printedHomHerzENorm p 0 2 4 f := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hsub_pos : 0 < 1 - (p : ℝ) ^ (-(2 : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hp1 (by norm_num))
  intro f
  have hsph0 : eLpNorm f (ENNReal.ofReal 4)
      ((padicVecHaar p 2).restrict (padicOriginSphere p 2 0)) =
      ENNReal.ofReal ((1 - (p : ℝ) ^ (-(2 : ℝ))) ^ (1 / (4 : ℝ))) := by
    rw [eLpNorm_sphere_of_eq_const p 2 (q := 4) (by norm_num) 0 zero_le_one
      (aestronglyMeasurable_const.indicator (measurableSet_padicOriginSphere p 2 0))
      (fun x hx ↦ Set.indicator_of_mem hx _)]
    simp
  have hsph_ne : ∀ k : ℤ, k ≠ 0 →
      eLpNorm f (ENNReal.ofReal 4)
        ((padicVecHaar p 2).restrict (padicOriginSphere p 2 k)) = 0 := by
    intro k hk
    rw [eLpNorm_sphere_of_eq_const p 2 (q := 4) (by norm_num) k le_rfl
      (aestronglyMeasurable_const.indicator (measurableSet_padicOriginSphere p 2 0))
      (fun x hx ↦ Set.indicator_of_notMem (fun hx0 ↦
        Set.disjoint_left.mp (pairwiseDisjoint_padicOriginSphere p 2 hk) hx hx0) _)]
    simp
  have hbase : printedHomHerzENorm p 0 2 4 f =
      ENNReal.ofReal ((1 - (p : ℝ) ^ (-(2 : ℝ))) ^ (1 / (4 : ℝ))) ^ ((1 : ℝ) / 2) := by
    rw [printedHomHerzENorm, eFamLpNorm_eq_tsum (by norm_num) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by norm_num),
      tsum_eq_single (0 : ℤ) (fun k hk ↦ by rw [hsph_ne k hk]; simp)]
    simp only [Int.cast_zero, zero_mul, Real.rpow_zero, ENNReal.ofReal_one, one_mul, hsph0,
      ← ENNReal.rpow_mul]
    congr 1
    norm_num
  have hsmul : printedHomHerzENorm p 0 2 4 ((2 : ℝ) • f) =
      (2 : ℝ≥0∞) ^ ((1 : ℝ) / 2) * printedHomHerzENorm p 0 2 4 f := by
    have hfun : (fun k : ℤ ↦
        ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * 0)) *
          eLpNorm ((2 : ℝ) • f) (ENNReal.ofReal 4)
            ((padicVecHaar p 2).restrict (padicOriginSphere p 2 k))) =
        fun k : ℤ ↦ (2 : ℝ≥0∞) *
          (ENNReal.ofReal ((p : ℝ) ^ ((k : ℝ) * 0)) *
            eLpNorm f (ENNReal.ofReal 4)
              ((padicVecHaar p 2).restrict (padicOriginSphere p 2 k))) := by
      ext k
      rw [eLpNorm_const_smul]
      have h2 : ‖(2 : ℝ)‖ₑ = 2 := by
        rw [Real.eNorm_eq_ofReal_abs]
        norm_num
      rw [h2, mul_left_comm]
    rw [printedHomHerzENorm, hfun, eFamLpNorm_const_mul,
      ite_eq_right_iff.mpr (fun h ↦ by simp at h),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), printedHomHerzENorm]
    congr 2
    norm_num
  rw [hsmul, hbase]
  set c : ℝ≥0∞ :=
    ENNReal.ofReal ((1 - (p : ℝ) ^ (-(2 : ℝ))) ^ (1 / (4 : ℝ))) ^ ((1 : ℝ) / 2)
  have hc_pos : 0 < c := ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr
    (Real.rpow_pos_of_pos hsub_pos _)) ENNReal.ofReal_ne_top
  have hc_top : c ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  intro heq
  have hcancel : (2 : ℝ≥0∞) ^ ((1 : ℝ) / 2) = 2 :=
    (ENNReal.mul_left_inj hc_pos.ne' hc_top).mp heq
  have hlt : (2 : ℝ≥0∞) ^ ((1 : ℝ) / 2) < (2 : ℝ≥0∞) ^ (1 : ℝ) :=
    ENNReal.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ≥0∞) < 2)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (by norm_num : ((1 : ℝ) / 2 : ℝ) < 1)
  rw [ENNReal.rpow_one] at hlt
  exact hlt.ne hcancel

/-- Literal printed expression of Definition 1.2 (`main.tex` line 89) with inner sum
over all $k \in \mathbb{Z}$ instead of $k \le k_0$. -/
noncomputable def printedMorreyHerzENorm (α r q lam : ℝ) (f : (Fin 2 → ℚ_[p]) → ℝ) : ℝ≥0∞ :=
  ⨆ k₀ : ℤ, ENNReal.ofReal ((p : ℝ) ^ (-(k₀ : ℝ) * lam)) *
    padicHomHerzENorm p 2 α r q f

/-- **Errata Counterexample 4 (`main.tex` line 89, Definition 1.2)**:
Summing over all $k \in \mathbb{Z}$ instead of $k \le k_0$ makes the supremum over
$k_0 \in \mathbb{Z}$ equal $\infty$ for every $\lambda > 0$ and every function not vanishing a.e.,
collapsing the printed space to $\{0\}$. -/
theorem counterexample_def12_full_sum_collapses_to_zero
    (α : ℝ) {r q lam : ℝ} (hr : 0 < r) (hq : 0 < q) (hlam : 0 < lam)
    {f : (Fin 2 → ℚ_[p]) → ℝ} (hf : ¬ f =ᵐ[padicVecHaar p 2] 0) :
    printedMorreyHerzENorm p α r q lam f = ∞ := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hne0 : padicHomHerzENorm p 2 α r q f ≠ 0 :=
    mt (padicHomHerzENorm_eq_zero_iff p 2 α hr hq f).mp hf
  rw [printedMorreyHerzENorm, ← ENNReal.iSup_mul]
  suffices hsup : (⨆ k₀ : ℤ, ENNReal.ofReal ((p : ℝ) ^ (-(k₀ : ℝ) * lam))) = ∞ by
    rw [hsup, ENNReal.top_mul hne0]
  rw [eq_top_iff]
  refine le_of_forall_lt fun b hb ↦ ?_
  obtain ⟨K, hK⟩ := exists_nat_gt b.toReal
  obtain ⟨N, hN⟩ := exists_nat_gt ((K : ℝ) / lam)
  let k₀ : ℤ := -(N : ℤ)
  have hlt : b < ENNReal.ofReal ((p : ℝ) ^ (-(k₀ : ℝ) * lam)) := by
    rw [← ENNReal.ofReal_toReal hb.ne]
    refine (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos hp_pos _)).mpr ?_
    have hexp : -(k₀ : ℝ) * lam = (N : ℝ) * lam := by
      dsimp only [k₀]
      push_cast
      ring
    rw [hexp]
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    have hK_le : (K : ℝ) ≤ (N : ℝ) * lam := ((div_lt_iff₀ hlam).mp hN).le
    calc b.toReal < (K : ℝ) := hK
      _ ≤ 1 + (K : ℝ) * ((p : ℝ) - 1) := by nlinarith
      _ ≤ (1 + ((p : ℝ) - 1)) ^ K := one_add_mul_le_pow (by linarith) K
      _ = (p : ℝ) ^ K := by ring_nf
      _ = (p : ℝ) ^ (K : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (p : ℝ) ^ ((N : ℝ) * lam) := Real.rpow_le_rpow_of_exponent_le hp1.le hK_le
  exact hlt.trans_le (le_iSup (fun k : ℤ ↦ ENNReal.ofReal ((p : ℝ) ^ (-(k : ℝ) * lam))) k₀)

/-- **Errata Counterexample 5 (`main.tex` line 102, Theorem 2.2 converse)**:
At $p$, $n = 2$, $m = 2$, $P_0 = Q_0 = 2$, $P_i = Q_i = 4$, $\alpha = (-1/2, -1/2)$,
$\alpha_0 = -1$, and $\psi \equiv 1$, the primal operator $H^{p, 2}_\psi$ is bounded
($W_\psi^{\mathrm{Hom}} = 1 < \infty$), whereas the dual weight integral diverges
($W_\psi^{\mathrm{Hom}, *} = \infty$). -/
theorem counterexample_theorem22_converse_primal_vs_dual :
    let α : Fin 2 → ℝ := ![-1 / 2, -1 / 2]
    let ψ : (Fin 2 → ℚ_[p]) → ℝ≥0∞ := fun _ ↦ 1
    padicMultilinearHardyHomWeight p 2 2 α (fun _ ↦ 4) ψ = 1 ∧
      padicMultilinearHardyDualHomWeight p 2 2 α (fun _ ↦ 4) ψ = ∞ := by
  intro α ψ
  refine ⟨?_, ?_⟩
  · rw [padicMultilinearHardyHomWeight_def]
    exact weight_exponents_zero_zero p (fun i ↦ -(α i + (2 : ℝ) / (4 : ℝ)))
      (by norm_num [α]) (by norm_num [α])
  · rw [padicMultilinearHardyDualHomWeight_def]
    exact weight_exponents_eq_top_left p (fun i ↦ α i - (2 : ℝ) * (1 - 1 / (4 : ℝ)))
      (by norm_num [α])

/-- **Errata Counterexample 6 (`main.tex` lines 185–188, Theorem 3.2 primal vs. dual)**:
At $p$, $n = 2$, $m = 2$, $P_0 = Q_0 = 2$, $P_i = Q_i = 4$, $\lambda_0 = 1$, $\lambda_i = 1/2$,
and $\psi \equiv 1$:
- For $\alpha = (2, 2)$, $W_\psi^{\mathrm{MH}, *} = 1 < \infty$ (dual bounded) while
  $W_\psi^{\mathrm{MH}} = \infty$ (primal unbounded), disproving sufficiency & norm equality for
  $H^{p, 2}_\psi$.
- For $\alpha = (0, 0)$, $W_\psi^{\mathrm{MH}} = 1 < \infty$ (primal bounded) while
  $W_\psi^{\mathrm{MH}, *} = \infty$, disproving the printed converse for $H^{p, 2}_\psi$. -/
theorem counterexample_theorem32_primal_vs_dual :
    let ψ : (Fin 2 → ℚ_[p]) → ℝ≥0∞ := fun _ ↦ 1
    (padicMultilinearHardyDualMorreyWeight p 2 2 ![2, 2] (fun _ ↦ 4) (fun _ ↦ 1 / 2) ψ = 1 ∧
      padicMultilinearHardyMorreyWeight p 2 2 ![2, 2] (fun _ ↦ 4) (fun _ ↦ 1 / 2) ψ = ∞) ∧
    (padicMultilinearHardyMorreyWeight p 2 2 ![0, 0] (fun _ ↦ 4) (fun _ ↦ 1 / 2) ψ = 1 ∧
      padicMultilinearHardyDualMorreyWeight p 2 2 ![0, 0] (fun _ ↦ 4) (fun _ ↦ 1 / 2) ψ = ∞) := by
  intro ψ
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [padicMultilinearHardyDualMorreyWeight_def]
    exact weight_exponents_zero_zero p
      (fun i ↦ (![2, 2] : Fin 2 → ℝ) i - (1 / 2 : ℝ) - (2 : ℝ) * (1 - 1 / (4 : ℝ)))
      (by norm_num) (by norm_num)
  · rw [padicMultilinearHardyMorreyWeight_def]
    exact weight_exponents_eq_top_left p
      (fun i ↦ -((![2, 2] : Fin 2 → ℝ) i + (2 : ℝ) / (4 : ℝ) - (1 / 2 : ℝ)))
      (by norm_num)
  · rw [padicMultilinearHardyMorreyWeight_def]
    exact weight_exponents_zero_zero p
      (fun i ↦ -((![0, 0] : Fin 2 → ℝ) i + (2 : ℝ) / (4 : ℝ) - (1 / 2 : ℝ)))
      (by norm_num) (by norm_num)
  · rw [padicMultilinearHardyDualMorreyWeight_def]
    exact weight_exponents_eq_top_left p
      (fun i ↦ (![0, 0] : Fin 2 → ℝ) i - (1 / 2 : ℝ) - (2 : ℝ) * (1 - 1 / (4 : ℝ)))
      (by norm_num)

end ErrataCounterexamples

end Papers.arxiv_2003_02009
