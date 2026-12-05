module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Varchenko, "Determinant of
   $\mathbb F_p$-hypergeometric solutions under ample reduction", arXiv:2010.11275,
   https://arxiv.org/abs/2010.11275. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SimplexBeta.VarchenkoDeterminant
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Trace
public import Papers.arxiv_2010_11275.Defs
public import Papers.arxiv_2010_11275.FpGammaBeta
public import Papers.arxiv_2010_11275.HypergeomSolutions
public import Papers.arxiv_2010_11275.LeadingTerm
public import Papers.arxiv_2010_11275.Sl2Representation

import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complex Hypergeometric Determinant, Basis of $\mathrm{Sing}\,V[-2]$, and Determinant ODEs

This module formalizes Sections 7.1, 7.2 (setup and factorial-gamma identity), and 7.4 of
Alexander Varchenko, *Determinant of $\mathbb{F}_p$-hypergeometric solutions under ample
reduction* (`main.tex`, `arXiv:2010.11275v1`). Every declaration in
this module — including the complex determinant theorems `complex_hypergeom_det_repaired`,
`complex_hypergeom_det_nonresonant` (via `Complex.varchenko_arrangement_beta_determinant`), and
`thm_det_C_paper_sign_counterexample` in Section 7.1, as well as all $\mathbb{F}_p$ declarations
in Sections 7.2 and 7.4 — is proved unconditionally under standard Lean axioms.

## Main declarations

- `complex_hypergeom_det_repaired`, `complex_hypergeom_det_nonresonant`,
  `thm_det_C_paper_sign_counterexample`: repaired Section 7.1 complex hypergeometric determinant
  formula (Theorem 7.1, Eq. (7.1)), non-resonant nonvanishing, and $n = 2$ sign
  counterexample.
- `singBasisCoord`, `singBasisVec`, `singBasis`: the basis
  $w_j = f^{(j)}v / M_j - f^{(j+1)}v / M_{j+1}$ of $\mathrm{Sing}\,V[-2]$ (Eq. (7.2)).
- `hypergeomCoordMatrix`, `hypergeomSol_eq_sum_hypergeomCoordMatrix`: the $(n-1)\times(n-1)$
  coordinate matrix $c(z)$ expanding $I^{[l]}(z)$ in $(w_j)$ (Eq. (7.3)) and homogeneity.
- `fpGamma_prod_div_eq_factorial`, `ga_fact_paper_sign_counterexample`: repaired factorial-gamma
  identity Eq. (7.5) and counterexample to the $(-1)^{n-1}$ sign at $n = 2, p = 7, q = 3$.
- `IsScalarDetDiffEq`, `IsFracScalarDetDiffEq`, `isFracScalarDetDiffEq_iff_isScalarDetDiffEq`,
  `omegaMatMSingEnd`, `trace_omegaMatM_sing`, `det_hypergeomCoordMatrix_isScalarDetDiffEq`:
  trace identity Eq. (7.11) and proof that $\det c(z)$ solves Eq. (7.10)
  (Lemma 7.4).
- `yZeroPoly`, `yZeroPoly_isScalarDetDiffEq`, `sub_pow_dvd_of_isScalarDetDiffEq`: reference
  polynomial $y^0(z)$ solving Eq. (7.10) (Lemma 7.5) and conditional divisibility of
  nonzero solutions by $(z_i - z_j)^{M_i + M_j - p}$ and their product (Lemma 7.6).

## Source correspondence & errata

- Section 7.1 (Theorem 7.1, Eq. (7.1)): `complex_hypergeom_det_repaired`,
  `complex_hypergeom_det_nonresonant`, `thm_det_C_paper_sign_counterexample`. Indexing columns by
  $l + 1 \in \{2, \dots, n\}$ rather than $l \in \{1, \dots, n - 1\}$ introduces $(-1)^{n - 1}$.
- Section 7.2 (Eq. (7.2), Eq. (7.3), Eq. (7.5)): `singBasisCoord`,
  `singBasisVec`, `singBasis`, `hypergeomCoordMatrix`, `hypergeomSol_eq_sum_hypergeomCoordMatrix`,
  `fpGamma_prod_div_eq_factorial`, `ga_fact_paper_sign_counterexample`. For odd prime $p$ and ample
  reduction, $(-1)^{(\sum M_k + n) - (\sum M_k - (n - 1)p + 1)} = (-1)^{(n - 1)(p + 1)} = +1$.
- Section 7.4 (Eq. (7.11), Lemma 7.4, Eq. (7.10), Lemma 7.5,
  Lemma 7.6): `IsScalarDetDiffEq`, `IsFracScalarDetDiffEq`,
  `isFracScalarDetDiffEq_iff_isScalarDetDiffEq`, `omegaMatMSingEnd`, `trace_omegaMatM_sing`,
  `det_hypergeomCoordMatrix_isScalarDetDiffEq`, `yZeroPoly`, `yZeroPoly_isScalarDetDiffEq`,
  `sub_pow_dvd_of_isScalarDetDiffEq`.
-/

public section

namespace Papers.arxiv_2010_11275

open MvPolynomial Finset Matrix
open scoped TensorProduct

/-! ### Section 7.1: Determinant Over $\mathbb{C}$ -/

private theorem neg_div_re_gt_neg_one {q : ℕ} (hq : 0 < q) {m : ℕ} (hmq : m < q) :
    -1 < (-(m : ℂ) / (q : ℂ)).re := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hc : -(m : ℂ) / (q : ℂ) = ((-(m : ℝ) / (q : ℝ) : ℝ) : ℂ) := by push_cast; ring
  rw [hc, Complex.ofReal_re, neg_div, neg_lt_neg_iff, div_lt_one hq_pos]
  exact Nat.cast_lt.mpr hmq

/-- Repaired determinant formula over $\mathbb{C}$ for the $(n - 1) \times (n - 1)$ matrix of
chamber hypergeometric integrals with columns indexed by $l + 1$ ($0 \le j, l < n - 1$),
including the column-shift factor $(-1)^{n - 1}$. -/
theorem complex_hypergeom_det_repaired {n q : ℕ} (hn : 2 ≤ n) (hq : 0 < q)
    {m : Fin n → ℕ} (hm₀ : ∀ k, 0 < m k) (hmq : ∀ k, m k < q)
    {z : Fin n → ℝ} (hz : StrictMono z) (cNeg cPos : Fin n → ℂ) :
    let α : Fin n → ℂ := fun k ↦ -(m k : ℂ) / (q : ℂ)
    (∀ k : Fin n, α k ≠ 0 ∧ -1 < (α k).re) ∧
    (Matrix.of fun j l : Fin (n - 1) ↦
      Complex.regArrangementBetaEntry z α cNeg cPos j ⟨l.1 + 1, by omega⟩).det =
      (-1 : ℂ) ^ (n - 1) * (∏ k : Fin n, Complex.Gamma (α k + 1)) *
        Complex.reciprocalGamma ((∑ k : Fin n, α k) + 1) *
        ∏ j : Fin n, ∏ l ∈ Finset.univ.erase j,
          Complex.rayPowerBranch (α l) (cNeg l) (cPos l) (z j - z l) := by
  intro α
  have hq_cne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hα_ne : ∀ k : Fin n, α k ≠ 0 := fun k ↦
    div_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (hm₀ k).ne')) hq_cne
  have hα_re : ∀ k : Fin n, -1 < (α k).re := fun k ↦ neg_div_re_gt_neg_one hq (hmq k)
  exact ⟨fun k ↦ ⟨hα_ne k, hα_re k⟩,
    Complex.varchenko_arrangement_beta_determinant_succ hn hz hα_re⟩

/-- Under the non-resonance condition $q \nmid \sum_{k=1}^n m_k$ and nonzero ray branch choices,
$\Gamma\!\left(\sum_{k=1}^n (-m_k/q) + 1\right) \ne 0$ and the $(n - 1) \times (n - 1)$ complex
hypergeometric integral determinant is nonzero. -/
theorem complex_hypergeom_det_nonresonant {n q : ℕ} (hn : 2 ≤ n) (hq : 0 < q)
    {m : Fin n → ℕ} (hm₀ : ∀ k, 0 < m k) (hmq : ∀ k, m k < q)
    (hnonres : ¬ (q ∣ ∑ k : Fin n, m k))
    {z : Fin n → ℝ} (hz : StrictMono z)
    {cNeg cPos : Fin n → ℂ} (hcNeg : ∀ k, cNeg k ≠ 0) (hcPos : ∀ k, cPos k ≠ 0) :
    let α : Fin n → ℂ := fun k ↦ -(m k : ℂ) / (q : ℂ)
    Complex.Gamma ((∑ k : Fin n, α k) + 1) ≠ 0 ∧
    Complex.reciprocalGamma ((∑ k : Fin n, α k) + 1) =
      (Complex.Gamma ((∑ k : Fin n, α k) + 1))⁻¹ ∧
    (Matrix.of fun j l : Fin (n - 1) ↦
      Complex.regArrangementBetaEntry z α cNeg cPos j ⟨l.1 + 1, by omega⟩).det ≠ 0 := by
  intro α
  have hq_cne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hnot_neg_nat : ∀ r : ℕ, (∑ k : Fin n, α k) + 1 ≠ -(r : ℂ) := by
    intro r hr
    have hmul := congr_arg ((q : ℂ) * ·) hr
    have hsum_mul : (q : ℂ) * ∑ k : Fin n, α k = -∑ k : Fin n, (m k : ℂ) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [α]; field_simp [hq_cne]
    rw [mul_add, hsum_mul, mul_one] at hmul
    have hcast : (((∑ k : Fin n, m k : ℕ)) : ℂ) = ((q * (r + 1) : ℕ) : ℂ) := by
      push_cast; linear_combination -hmul
    exact hnonres ⟨r + 1, Nat.cast_injective hcast⟩
  obtain ⟨hα, hdet⟩ := complex_hypergeom_det_repaired hn hq hm₀ hmq hz cNeg cPos
  refine ⟨Complex.Gamma_ne_zero hnot_neg_nat,
    Complex.reciprocalGamma_of_ne_neg_nat hnot_neg_nat, ?_⟩
  rw [hdet]
  have hsign : (-1 : ℂ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hgam_prod : ∏ k : Fin n, Complex.Gamma (α k + 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ Complex.Gamma_ne_zero_of_re_pos <| by
      have hk := (hα k).2; simp only [Complex.add_re, Complex.one_re]; linarith
  have hrec : Complex.reciprocalGamma ((∑ k : Fin n, α k) + 1) ≠ 0 :=
    Complex.reciprocalGamma_ne_zero hnot_neg_nat
  have hray : (∏ j : Fin n, ∏ l ∈ Finset.univ.erase j,
      Complex.rayPowerBranch (α l) (cNeg l) (cPos l) (z j - z l)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Finset.prod_ne_zero_iff.mpr fun l hl ↦
      Complex.rayPowerBranch_ne_zero (hcNeg l) (hcPos l)
        (sub_ne_zero.mpr (hz.injective.ne (Finset.ne_of_mem_erase hl).symm))
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hsign hgam_prod) hrec) hray

/-- Counterexample at $n = 2, q = 3, m = (1, 1), z = (0, 1), c_- = (1, 1), c_+ = (1, 1)$ showing
that omitting $(-1)^{n - 1}$ when indexing columns by $l + 1$ yields the opposite nonzero value. -/
theorem thm_det_C_paper_sign_counterexample :
    let m : Fin 2 → ℕ := ![1, 1]
    let z : Fin 2 → ℝ := ![0, 1]
    let cNeg : Fin 2 → ℂ := ![1, 1]
    let cPos : Fin 2 → ℂ := ![1, 1]
    let α : Fin 2 → ℂ := fun k ↦ -(m k : ℂ) / (3 : ℂ)
    StrictMono z ∧
    (Matrix.of fun j l : Fin 1 ↦
      Complex.regArrangementBetaEntry z α cNeg cPos j ⟨l.1 + 1, by omega⟩).det ≠
      (∏ k : Fin 2, Complex.Gamma (α k + 1)) *
        Complex.reciprocalGamma ((∑ k : Fin 2, α k) + 1) *
        ∏ j : Fin 2, ∏ l ∈ Finset.univ.erase j,
          Complex.rayPowerBranch (α l) (cNeg l) (cPos l) (z j - z l) := by
  let m : Fin 2 → ℕ := ![1, 1]
  let z : Fin 2 → ℝ := ![0, 1]
  let cNeg : Fin 2 → ℂ := ![1, 1]
  let cPos : Fin 2 → ℂ := ![1, 1]
  let α : Fin 2 → ℂ := fun k ↦ -(m k : ℂ) / (3 : ℂ)
  have hz : StrictMono z := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [z]
  have hα : ∀ k : Fin 2, -1 < (α k).re := fun k ↦
    neg_div_re_gt_neg_one (by decide : 0 < 3) (by fin_cases k <;> decide)
  refine ⟨hz, ?_⟩
  have hdet_cast := Complex.det_regArrangementBetaEntry_two hz hα cNeg cPos
  rw [Matrix.det_fin_one, Matrix.of_apply] at hdet_cast ⊢
  change Complex.regArrangementBetaEntry z α cNeg cPos 0 1 ≠ _
  change Complex.regArrangementBetaEntry z α cNeg cPos 0 0 = _ at hdet_cast
  rw [Complex.regArrangementBetaEntry_two_one hz hα cNeg cPos, hdet_cast]
  set R : ℂ := (∏ k : Fin 2, Complex.Gamma (α k + 1)) *
    Complex.reciprocalGamma ((∑ k : Fin 2, α k) + 1) *
    ∏ j : Fin 2, ∏ l ∈ Finset.univ.erase j,
      Complex.rayPowerBranch (α l) (cNeg l) (cPos l) (z j - z l)
  have hsum_re : 0 < ((∑ k : Fin 2, α k) + 1).re := by
    rw [Fin.sum_univ_two]; dsimp only [α, m]; norm_num [Complex.add_re, Complex.div_ofNat_re]
  have hR_ne : R ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ Complex.Gamma_ne_zero_of_re_pos <| by
        have hk := hα k; simp only [Complex.add_re, Complex.one_re]; linarith
    · rw [Complex.reciprocalGamma_of_re_pos hsum_re]
      exact inv_ne_zero (Complex.Gamma_ne_zero_of_re_pos hsum_re)
    · exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ Finset.prod_ne_zero_iff.mpr fun l hl ↦
        Complex.rayPowerBranch_ne_zero (by fin_cases l <;> simp [cNeg])
          (by fin_cases l <;> simp [cPos])
          (sub_ne_zero.mpr (hz.injective.ne (Finset.ne_of_mem_erase hl).symm))
  exact fun heq ↦ hR_ne (by linear_combination -heq / 2)

/-! ### Section 7.2: Basis of $\mathrm{Sing}\,V[-2]$, Matrix $c(z)$, and Gamma-Factorial Ratio -/

private theorem exponentM_cast_ne_zero {p q n : ℕ} [Fact p.Prime] (hq : 0 < q) (hqp : q < p)
    {m : Fin n → ℕ} (hm₀ : ∀ k, 0 < m k) (hmq : ∀ k, m k < q) (k : Fin n) :
    (exponentM p q m k : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (exponentM_pos hq hqp (hm₀ k) (hmq k)) (exponentM_lt m k)

private theorem q_cast_ne_zero {p q : ℕ} [Fact p.Prime] (hq : 0 < q) (hqp : q < p) :
    (q : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hq hqp

private theorem m_cast_ne_zero {p q n : ℕ} [Fact p.Prime] (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ k, 0 < m k) (hmq : ∀ k, m k < q) (k : Fin n) : (m k : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (hm₀ k) ((hmq k).trans hqp)

private theorem sum_m_eq_zero_iff_sum_exponentM_eq_zero {p q n : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) (m : Fin n → ℕ) (v : Fin n → ZMod p) :
    (∑ k : Fin n, v k * (m k : ZMod p) = 0) ↔
      (∑ k : Fin n, (exponentM p q m k : ZMod p) * v k = 0) := by
  have hq0 : (q : ZMod p) ≠ 0 := q_cast_ne_zero hq hqp
  have hterm : ∀ k : Fin n,
      (exponentM p q m k : ZMod p) * v k = -((q : ZMod p)⁻¹ * (v k * (m k : ZMod p))) :=
    fun k ↦ by rw [exponentM_cast]; ring
  simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.mul_sum, neg_eq_zero, mul_eq_zero,
    inv_eq_zero, hq0, false_or]

/-- Coordinate vector in $\mathbb{F}_p^n$ of the $j$-th singular basis element
$w_j = f^{(j)}v / M_j - f^{(j+1)}v / M_{j+1}$ ($0 \le j < n - 1$). -/
def singBasisCoord (p q : ℕ) [Fact p.Prime] {n : ℕ} (m : Fin n → ℕ)
    (j : Fin (n - 1)) : Fin n → ZMod p :=
  (exponentM p q m ⟨j.1, by omega⟩ : ZMod p)⁻¹ • Pi.single ⟨j.1, by omega⟩ 1 -
    (exponentM p q m ⟨j.1 + 1, by omega⟩ : ZMod p)⁻¹ • Pi.single ⟨j.1 + 1, by omega⟩ 1

theorem singBasisCoord_def (p q : ℕ) [Fact p.Prime] {n : ℕ} (m : Fin n → ℕ)
    (j : Fin (n - 1)) :
    singBasisCoord p q m j =
      (exponentM p q m ⟨j.1, by omega⟩ : ZMod p)⁻¹ • Pi.single ⟨j.1, by omega⟩ 1 -
        (exponentM p q m ⟨j.1 + 1, by omega⟩ : ZMod p)⁻¹ • Pi.single ⟨j.1 + 1, by omega⟩ 1 := by
  rfl

@[simp]
theorem singBasisCoord_apply (p q : ℕ) [Fact p.Prime] {n : ℕ} (m : Fin n → ℕ)
    (j : Fin (n - 1)) (a : Fin n) :
    singBasisCoord p q m j a =
      (if a = ⟨j.1, by omega⟩ then (exponentM p q m ⟨j.1, by omega⟩ : ZMod p)⁻¹ else 0) -
        (if a = ⟨j.1 + 1, by omega⟩ then
          (exponentM p q m ⟨j.1 + 1, by omega⟩ : ZMod p)⁻¹ else 0) := by
  simp [singBasisCoord, Pi.single_apply]

theorem sum_exponentM_mul_singBasisCoord {p q n : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ k, 0 < m k) (hmq : ∀ k, m k < q) (j : Fin (n - 1)) :
    ∑ a : Fin n, (exponentM p q m a : ZMod p) * singBasisCoord p q m j a = 0 := by
  let j₀ : Fin n := ⟨j.1, by omega⟩
  let j₁ : Fin n := ⟨j.1 + 1, by omega⟩
  have hterm : ∀ a : Fin n,
      (exponentM p q m a : ZMod p) * singBasisCoord p q m j a =
        (if a = j₀ then 1 else 0) - (if a = j₁ then 1 else 0) := by
    intro a
    rw [singBasisCoord_apply, mul_sub]
    congr 1
    · split_ifs with ha
      · subst ha; exact mul_inv_cancel₀ (exponentM_cast_ne_zero hq hqp hm₀ hmq j₀)
      · simp
    · split_ifs with ha
      · subst ha; exact mul_inv_cancel₀ (exponentM_cast_ne_zero hq hqp hm₀ hmq j₁)
      · simp
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp

theorem coordToWeightMinusTwo_singBasisCoord_mem {p q n : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ k, 0 < m k) (hmq : ∀ k, m k < q) (j : Fin (n - 1)) :
    coordToWeightMinusTwo p m (singBasisCoord p q m j) ∈ singWeightMinusTwoSubspace p m := by
  rw [mem_singWeightMinusTwoSubspace_iff, sum_m_eq_zero_iff_sum_exponentM_eq_zero hq hqp]
  exact sum_exponentM_mul_singBasisCoord hq hqp hm₀ hmq j

/-- The $j$-th singular basis vector $w_j = f^{(j)}v / M_j - f^{(j+1)}v / M_{j+1}$ in
$\mathrm{Sing}\,V[-2]$ ($0 \le j < n - 1$). -/
noncomputable def singBasisVec (p q : ℕ) [Fact p.Prime] {n : ℕ}
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ k, 0 < m k) (hmq : ∀ k, m k < q) (j : Fin (n - 1)) :
    singWeightMinusTwoSubspace p m :=
  ⟨coordToWeightMinusTwo p m (singBasisCoord p q m j),
    coordToWeightMinusTwo_singBasisCoord_mem hq hqp hm₀ hmq j⟩

@[simp]
theorem singBasisVec_coe (p q : ℕ) [Fact p.Prime] {n : ℕ}
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ k, 0 < m k) (hmq : ∀ k, m k < q) (j : Fin (n - 1)) :
    (singBasisVec p q hq hqp hm₀ hmq j : sl2TensorSpace p m) =
      coordToWeightMinusTwo p m (singBasisCoord p q m j) := by
  rfl

theorem singBasisVec_coe_eq (p q : ℕ) [Fact p.Prime] {n : ℕ}
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ k, 0 < m k) (hmq : ∀ k, m k < q) (j : Fin (n - 1)) :
    (singBasisVec p q hq hqp hm₀ hmq j : sl2TensorSpace p m) =
      (exponentM p q m ⟨j.1, by omega⟩ : ZMod p)⁻¹ • tensorBasisVec p m ⟨j.1, by omega⟩ -
        (exponentM p q m ⟨j.1 + 1, by omega⟩ : ZMod p)⁻¹ •
          tensorBasisVec p m ⟨j.1 + 1, by omega⟩ := by
  rw [singBasisVec_coe, singBasisCoord_def, map_sub, map_smul, map_smul,
    coordToWeightMinusTwo_single, coordToWeightMinusTwo_single]

private theorem sum_prefix_singBasisCoord {p q n : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ k, 0 < m k) (hmq : ∀ k, m k < q) (r j : Fin (n - 1)) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 ≤ j.1),
      (exponentM p q m k : ZMod p) * singBasisCoord p q m r k) =
      if r = j then 1 else 0 := by
  let r₀ : Fin n := ⟨r.1, by omega⟩
  let r₁ : Fin n := ⟨r.1 + 1, by omega⟩
  have hterm : ∀ k : Fin n,
      (exponentM p q m k : ZMod p) * singBasisCoord p q m r k =
        (if k = r₀ then 1 else 0) - (if k = r₁ then 1 else 0) := fun k ↦ by
    rw [singBasisCoord_apply, mul_sub]
    congr 1 <;> split_ifs with hk
    · subst hk; exact mul_inv_cancel₀ (exponentM_cast_ne_zero hq hqp hm₀ hmq r₀)
    · simp
    · subst hk; exact mul_inv_cancel₀ (exponentM_cast_ne_zero hq hqp hm₀ hmq r₁)
    · simp
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_filter,
    Finset.mem_univ, true_and]
  change (if r.1 ≤ j.1 then (1 : ZMod p) else 0) -
    (if r.1 + 1 ≤ j.1 then (1 : ZMod p) else 0) = if r = j then 1 else 0
  by_cases hrj : r = j
  · subst hrj; simp
  · rcases lt_or_gt_of_ne (fun h : r.1 = j.1 ↦ hrj (Fin.ext h)) with hlt | hgt
    · simp [hrj, le_of_lt hlt, show r.1 + 1 ≤ j.1 from hlt]
    · simp [hrj, not_le.mpr hgt, show ¬ r.1 + 1 ≤ j.1 by omega]

private theorem sum_fin_ite_val {m : ℕ} {A : Type*} [AddCommMonoid A] (α : Fin m → A) (r : ℕ) :
    (∑ j : Fin m, if j.1 = r then α j else 0) = if hr : r < m then α ⟨r, hr⟩ else 0 := by
  split_ifs with hr
  · rw [Finset.sum_eq_single ⟨r, hr⟩]
    · simp
    · intro j _ hj; simp [show j.1 ≠ r from fun h ↦ hj (Fin.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ j.2) hr

private theorem sum_prefix_mul_singBasisCoord_eq {p q n : ℕ} [Fact p.Prime]
    (hn : 2 ≤ n) (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ k, 0 < m k) (hmq : ∀ k, m k < q) {A : Type*} [CommRing A] (φ : ZMod p →+* A)
    {v : Fin n → A} (hv : ∑ k : Fin n, φ (exponentM p q m k : ZMod p) * v k = 0) (a : Fin n) :
    (∑ j : Fin (n - 1),
      (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 ≤ j.1),
        φ (exponentM p q m k : ZMod p) * v k) * φ (singBasisCoord p q m j a)) = v a := by
  let α : Fin (n - 1) → A := fun j ↦
    ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 ≤ j.1), φ (exponentM p q m k : ZMod p) * v k
  have hMa_inv : φ (exponentM p q m a : ZMod p) * φ ((exponentM p q m a : ZMod p)⁻¹) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ (exponentM_cast_ne_zero hq hqp hm₀ hmq a), map_one]
  have haux : ∀ b : Fin n, φ (if a = b then (exponentM p q m b : ZMod p)⁻¹ else 0) =
      (if b.1 = a.1 then (1 : A) else 0) * φ ((exponentM p q m a : ZMod p)⁻¹) := fun b ↦ by
    by_cases hba : b.1 = a.1
    · have ha : a = b := Fin.ext hba.symm
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h,
        ite_eq_left_iff.mpr fun h ↦ absurd hba h, ← ha, one_mul]
    · simp [hba, show a ≠ b from fun h ↦ hba (congr_arg Fin.val h).symm]
  have hsing : ∀ j : Fin (n - 1), φ (singBasisCoord p q m j a) =
      ((if j.1 = a.1 then (1 : A) else 0) - (if j.1 + 1 = a.1 then (1 : A) else 0)) *
        φ ((exponentM p q m a : ZMod p)⁻¹) := fun j ↦ by
    rw [singBasisCoord_apply, map_sub, haux ⟨j.1, by omega⟩, haux ⟨j.1 + 1, by omega⟩, sub_mul]
  change ∑ j : Fin (n - 1), α j * φ (singBasisCoord p q m j a) = v a
  simp_rw [hsing, ← mul_assoc]; rw [← Finset.sum_mul]
  suffices hdiff : (∑ j : Fin (n - 1), α j * ((if j.1 = a.1 then (1 : A) else 0) -
      (if j.1 + 1 = a.1 then (1 : A) else 0))) = φ (exponentM p q m a : ZMod p) * v a by
    rw [hdiff, mul_right_comm, hMa_inv, one_mul]
  simp_rw [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
  rw [sum_fin_ite_val α a.1]
  by_cases ha0 : a.1 = 0
  · have hs2 : (∑ j : Fin (n - 1), if j.1 + 1 = a.1 then α j else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
    have halt : a.1 < n - 1 := by omega
    simp only [halt, ↓reduceDIte, hs2, sub_zero]
    have hfilt : Finset.univ.filter (fun k : Fin n ↦ k.1 ≤ a.1) = {a} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]; omega
    dsimp only [α]; rw [hfilt, Finset.sum_singleton]
  · have hshift : ∀ j : Fin (n - 1), (j.1 + 1 = a.1) ↔ (j.1 = a.1 - 1) := fun _ ↦ by omega
    simp_rw [hshift]; rw [sum_fin_ite_val α (a.1 - 1)]
    have hpred_lt : a.1 - 1 < n - 1 := by have := a.2; omega
    simp only [hpred_lt, ↓reduceDIte]
    by_cases halt : a.1 < n - 1
    · simp only [halt, ↓reduceDIte]
      have hfilt : Finset.univ.filter (fun k : Fin n ↦ k.1 ≤ a.1) =
          insert a (Finset.univ.filter (fun k : Fin n ↦ k.1 ≤ a.1 - 1)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnotmem : a ∉ Finset.univ.filter (fun k : Fin n ↦ k.1 ≤ a.1 - 1) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      dsimp only [α]; rw [hfilt, Finset.sum_insert hnotmem]; ring
    · simp only [halt, ↓reduceDIte, zero_sub]
      have hfilt : Finset.univ.filter (fun k : Fin n ↦ k.1 ≤ a.1 - 1) = Finset.univ.erase a := by
        ext k
        have hka : k.1 ≤ a.1 := by have := k.2; have := a.2; omega
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true,
          ne_eq, Fin.ext_iff]; omega
      dsimp only [α]; rw [hfilt]
      have htot := Finset.add_sum_erase Finset.univ
        (fun k : Fin n ↦ φ (exponentM p q m k : ZMod p) * v k) (Finset.mem_univ a)
      rw [hv] at htot; linear_combination -htot

private noncomputable def singCoordsLinearEquiv (p q : ℕ) [Fact p.Prime] {n : ℕ}
    (hn : 2 ≤ n) (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ k, 0 < m k) (hmq : ∀ k, m k < q) :
    singWeightMinusTwoSubspace p m ≃ₗ[ZMod p] (Fin (n - 1) → ZMod p) where
  toFun u j :=
    ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 ≤ j.1),
      (exponentM p q m k : ZMod p) *
        (coordToWeightMinusTwoEquiv p hm₀ (m_cast_ne_zero hqp hm₀ hmq)).symm
          ⟨u.1, singWeightMinusTwoSubspace_le p m u.2⟩ k
  map_add' u₁ u₂ := by
    funext j
    have hadd : (⟨(u₁ + u₂).1, singWeightMinusTwoSubspace_le p m (u₁ + u₂).2⟩ :
        weightMinusTwoSubspace p m) =
      ⟨u₁.1, singWeightMinusTwoSubspace_le p m u₁.2⟩ +
        ⟨u₂.1, singWeightMinusTwoSubspace_le p m u₂.2⟩ := rfl
    simp only [Pi.add_apply, hadd, map_add, mul_add, Finset.sum_add_distrib]
  map_smul' r u := by
    funext j
    have hsmul : (⟨(r • u).1, singWeightMinusTwoSubspace_le p m (r • u).2⟩ :
        weightMinusTwoSubspace p m) = r • ⟨u.1, singWeightMinusTwoSubspace_le p m u.2⟩ := rfl
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hsmul, map_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  invFun α := ∑ j : Fin (n - 1), α j • singBasisVec p q hq hqp hm₀ hmq j
  left_inv u := by
    ext : 1
    let e := coordToWeightMinusTwoEquiv p hm₀ (m_cast_ne_zero hqp hm₀ hmq)
    let v : Fin n → ZMod p := e.symm ⟨u.1, singWeightMinusTwoSubspace_le p m u.2⟩
    have hu_eq : coordToWeightMinusTwo p m v = u.1 :=
      congr_arg Subtype.val (e.apply_symm_apply ⟨u.1, singWeightMinusTwoSubspace_le p m u.2⟩)
    have hv_sum : ∑ k : Fin n, (exponentM p q m k : ZMod p) * v k = 0 :=
      (sum_m_eq_zero_iff_sum_exponentM_eq_zero hq hqp m v).mp
        ((mem_singWeightMinusTwoSubspace_iff m v).mp (hu_eq.symm ▸ u.2))
    rw [Submodule.coe_sum]
    simp_rw [Submodule.coe_smul, singBasisVec_coe, ← map_smul, ← map_sum]
    refine Eq.trans (congr_arg (coordToWeightMinusTwo p m) (funext fun a ↦ ?_)) hu_eq
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact sum_prefix_mul_singBasisCoord_eq hn hq hqp hm₀ hmq (RingHom.id (ZMod p)) hv_sum a
  right_inv α := by
    funext j
    dsimp only
    let e := coordToWeightMinusTwoEquiv p hm₀ (m_cast_ne_zero hqp hm₀ hmq)
    have hcoe : (⟨(∑ r : Fin (n - 1), α r • singBasisVec p q hq hqp hm₀ hmq r).1,
        singWeightMinusTwoSubspace_le p m
          (∑ r : Fin (n - 1), α r • singBasisVec p q hq hqp hm₀ hmq r).2⟩ :
        weightMinusTwoSubspace p m) =
        e (∑ r : Fin (n - 1), α r • singBasisCoord p q m r) := by
      ext : 1
      rw [coordToWeightMinusTwoEquiv_coe, Submodule.coe_sum, map_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [Submodule.coe_smul, singBasisVec_coe, map_smul]
    change (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 ≤ j.1),
      (exponentM p q m k : ZMod p) *
        e.symm ⟨(∑ r : Fin (n - 1), α r • singBasisVec p q hq hqp hm₀ hmq r).1, _⟩ k) = α j
    rw [hcoe, LinearEquiv.symm_apply_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ r : Fin (n - 1),
        (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 ≤ j.1),
          (exponentM p q m k : ZMod p) * (α r * singBasisCoord p q m r k)) =
        α r * if r = j then 1 else 0 := fun r ↦ by
      rw [← sum_prefix_singBasisCoord hq hqp hm₀ hmq r j, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hinner, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
    simp

/-- The basis $(w_0, \dots, w_{n-2})$ of $\mathrm{Sing}\,V[-2]$ over $\mathbb{F}_p$, where
$w_j = f^{(j)}v / M_j - f^{(j+1)}v / M_{j+1}$. -/
noncomputable def singBasis (p q : ℕ) [Fact p.Prime] {n : ℕ}
    (hn : 2 ≤ n) (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ k, 0 < m k) (hmq : ∀ k, m k < q) :
    Module.Basis (Fin (n - 1)) (ZMod p) (singWeightMinusTwoSubspace p m) :=
  Module.Basis.ofRepr
    ((singCoordsLinearEquiv p q hn hq hqp hm₀ hmq).trans
      (Finsupp.linearEquivFunOnFinite (ZMod p) (ZMod p) (Fin (n - 1))).symm)

@[simp]
theorem singBasis_apply (p q : ℕ) [Fact p.Prime] {n : ℕ}
    (hn : 2 ≤ n) (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ k, 0 < m k) (hmq : ∀ k, m k < q) (j : Fin (n - 1)) :
    singBasis p q hn hq hqp hm₀ hmq j = singBasisVec p q hq hqp hm₀ hmq j := by
  dsimp only [singBasis]
  rw [Module.Basis.coe_ofRepr]
  dsimp only [LinearEquiv.trans_symm, LinearEquiv.symm_symm, LinearEquiv.trans_apply]
  change ∑ r : Fin (n - 1),
    (Finsupp.linearEquivFunOnFinite (ZMod p) (ZMod p) (Fin (n - 1))
      (Finsupp.single j 1) r) • singBasisVec p q hq hqp hm₀ hmq r = _
  rw [Finset.sum_eq_single j]
  · change (Finsupp.single j (1 : ZMod p) j) • _ = _
    rw [Finsupp.single_eq_same, one_smul]
  · intro r _ hrj
    change (Finsupp.single j (1 : ZMod p) r) • _ = 0
    rw [Finsupp.single_eq_of_ne hrj, zero_smul]
  · intro hj; exact absurd (Finset.mem_univ j) hj

@[simp]
theorem singBasis_repr_coordToWeightMinusTwo (p q : ℕ) [Fact p.Prime] {n : ℕ}
    (hn : 2 ≤ n) (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ k, 0 < m k) (hmq : ∀ k, m k < q) (v : Fin n → ZMod p)
    (hv : coordToWeightMinusTwo p m v ∈ singWeightMinusTwoSubspace p m)
    (j : Fin (n - 1)) :
    (singBasis p q hn hq hqp hm₀ hmq).repr ⟨coordToWeightMinusTwo p m v, hv⟩ j =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 ≤ j.1),
        (exponentM p q m k : ZMod p) * v k := by
  change singCoordsLinearEquiv p q hn hq hqp hm₀ hmq ⟨coordToWeightMinusTwo p m v, hv⟩ j = _
  dsimp only [singCoordsLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  have heq : (⟨coordToWeightMinusTwo p m v, singWeightMinusTwoSubspace_le p m hv⟩ :
      weightMinusTwoSubspace p m) =
      coordToWeightMinusTwoEquiv p hm₀ (m_cast_ne_zero hqp hm₀ hmq) v := rfl
  rw [heq, LinearEquiv.symm_apply_apply]

/-- The $(n - 1) \times (n - 1)$ polynomial matrix $c(z) = (c^l_j(z))$ expanding the
$\mathbb{F}_p$-hypergeometric solutions $I^{[1]}(z), \dots, I^{[n-1]}(z)$ in the basis
$w_0, \dots, w_{n-2}$ of $\mathrm{Sing}\,V[-2]$. -/
noncomputable def hypergeomCoordMatrix (p q : ℕ) [Fact p.Prime] {n : ℕ} (m : Fin n → ℕ) :
    Matrix (Fin (n - 1)) (Fin (n - 1)) (MvPolynomial (Fin n) (ZMod p)) :=
  Matrix.of fun l j : Fin (n - 1) ↦
    ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 ≤ j.1),
      C (exponentM p q m k : ZMod p) * hypergeomSol p q m (l.1 + 1) k

theorem hypergeomCoordMatrix_def (p q : ℕ) [Fact p.Prime] {n : ℕ} (m : Fin n → ℕ) :
    hypergeomCoordMatrix p q m =
      Matrix.of fun l j : Fin (n - 1) ↦
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 ≤ j.1),
          C (exponentM p q m k : ZMod p) * hypergeomSol p q m (l.1 + 1) k := by
  rfl

@[simp]
theorem hypergeomCoordMatrix_apply (p q : ℕ) [Fact p.Prime] {n : ℕ} (m : Fin n → ℕ)
    (l j : Fin (n - 1)) :
    hypergeomCoordMatrix p q m l j =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 ≤ j.1),
        C (exponentM p q m k : ZMod p) * hypergeomSol p q m (l.1 + 1) k := by
  rfl

private theorem isHomogeneous_finset_sum {ι : Type*} (s : Finset ι)
    {R σ : Type*} [CommSemiring R] {d : ℕ} {f : ι → MvPolynomial σ R}
    (hf : ∀ i ∈ s, (f i).IsHomogeneous d) :
    (∑ i ∈ s, f i).IsHomogeneous d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.isHomogeneous_zero]
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Expansion of each $\mathbb{F}_p$-hypergeometric solution $I^{[l+1]}(z)$ ($0 \le l < n - 1$)
with respect to the basis $(w_j)$ of $\mathrm{Sing}\,V[-2]$ (both coordinatewise in
$(\mathbb{F}_p[z])^n$ and in $\mathrm{Sing}\,V[-2] \otimes_{\mathbb{F}_p} \mathbb{F}_p[z]$),
together with homogeneity of $c^{l+1}_j(z)$ of degree $\sum_{k=1}^n M_k - (l + 1)p$ whenever
$l + 1 \le r$. -/
theorem hypergeomSol_eq_sum_hypergeomCoordMatrix {p q n : ℕ} [Fact p.Prime]
    (hn : 2 ≤ n) (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ k, 0 < m k) (hmq : ∀ k, m k < q) (l : Fin (n - 1)) :
    (∀ a : Fin n,
      hypergeomSol p q m (l.1 + 1) a =
        ∑ j : Fin (n - 1),
          hypergeomCoordMatrix p q m l j * C (singBasisCoord p q m j a)) ∧
    (iotaTensorPoly p m (hypergeomSol p q m (l.1 + 1)) =
      ∑ j : Fin (n - 1),
        (singBasisVec p q hq hqp hm₀ hmq j : sl2TensorSpace p m) ⊗ₜ[ZMod p]
          hypergeomCoordMatrix p q m l j) ∧
    (l.1 + 1 ≤ hypergeomRank p q m →
      ∀ j : Fin (n - 1),
        (hypergeomCoordMatrix p q m l j).IsHomogeneous (hypergeomSolDeg p q m (l.1 + 1))) := by
  have hw := (hypergeomSol_isKZSolution hq hqp hm₀ hmq (Nat.succ_pos l.1)).2
  have hsum_M : ∑ k : Fin n,
      C (exponentM p q m k : ZMod p) * hypergeomSol p q m (l.1 + 1) k = 0 := by
    have hterm : ∀ k : Fin n,
        C (exponentM p q m k : ZMod p) * hypergeomSol p q m (l.1 + 1) k =
          -(C (q : ZMod p)⁻¹ * (C (m k : ZMod p) * hypergeomSol p q m (l.1 + 1) k)) := fun k ↦ by
      have hc : (exponentM p q m k : ZMod p) = -((q : ZMod p)⁻¹ * (m k : ZMod p)) := by
        rw [exponentM_cast]; ring
      rw [hc, map_neg, map_mul]; ring
    simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.mul_sum]
    change -(C (q : ZMod p)⁻¹ * ∑ k : Fin n, C (m k : ZMod p) * hypergeomSol p q m (l.1 + 1) k) = 0
    rw [hw, mul_zero, neg_zero]
  have hcoord : ∀ a : Fin n,
      hypergeomSol p q m (l.1 + 1) a =
        ∑ j : Fin (n - 1), hypergeomCoordMatrix p q m l j * C (singBasisCoord p q m j a) := by
    intro a
    symm
    simpa only [hypergeomCoordMatrix_apply] using
      sum_prefix_mul_singBasisCoord_eq hn hq hqp hm₀ hmq
        (C : ZMod p →+* MvPolynomial (Fin n) (ZMod p)) hsum_M a
  refine ⟨hcoord, ?_, ?_⟩
  · rw [iotaTensorPoly_apply]
    conv_lhs => arg 2; ext a; rw [hcoord a, TensorProduct.tmul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [singBasisVec_coe, coordToWeightMinusTwo_apply, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hsmul : hypergeomCoordMatrix p q m l j * C (singBasisCoord p q m j a) =
        singBasisCoord p q m j a • hypergeomCoordMatrix p q m l j := by
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_comm]
    rw [hsmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  · intro hl j
    rw [hypergeomCoordMatrix_apply]
    refine isHomogeneous_finset_sum _ fun k _ ↦ ?_
    simpa only [zero_add] using (MvPolynomial.isHomogeneous_C _ _).mul
      (hypergeomSol_isHomogeneous hq hqp hm₀ hmq (Nat.succ_pos l.1) hl k)

private theorem factorial_zmod_ne_zero {p k : ℕ} [Fact p.Prime] (hk : k < p) :
    (k.factorial : ZMod p) ≠ 0 := by
  induction k with
  | zero => simp
  | succ r ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    refine mul_ne_zero ?_ (ih (Nat.lt_of_succ_lt hk))
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos r) hk

/-- Repaired factorial evaluation of the $\Gamma_{\mathbb{F}_p}$-quotient under ample reduction:
$$\frac{\Gamma_{\mathbb{F}_p}(M_1 + 1) \cdots \Gamma_{\mathbb{F}_p}(M_n + 1)}
  {\Gamma_{\mathbb{F}_p}(M_1 + \dots + M_n - (n - 1)p + 1)} =
  \frac{M_1! \cdots M_n!}{(M_1 + \dots + M_n - (n - 1)p)!} \ne 0.$$ -/
theorem fpGamma_prod_div_eq_factorial {p q n : ℕ} [Fact p.Prime]
    (hn : 2 ≤ n) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ k, 0 < m k) (hmq : ∀ k, m k < q) (hamp : HasAmpleReduction p q m) :
    (∏ k : Fin n, fpGamma p ((exponentM p q m k + 1 : ℕ) : ℤ)) /
        fpGamma p (((∑ k : Fin n, exponentM p q m k) - (n - 1) * p + 1 : ℕ) : ℤ) =
      (∏ k : Fin n, ((exponentM p q m k).factorial : ZMod p)) /
        (((∑ k : Fin n, exponentM p q m k) - (n - 1) * p).factorial : ZMod p) ∧
    ((∏ k : Fin n, ((exponentM p q m k).factorial : ZMod p)) /
        (((∑ k : Fin n, exponentM p q m k) - (n - 1) * p).factorial : ZMod p)) ≠ 0 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_odd : Odd p := by
    have hk0 := hm₀ ⟨0, by omega⟩; have hkq := hmq ⟨0, by omega⟩
    exact (Fact.out : p.Prime).odd_of_ne_two (by omega)
  set S : ℕ := ∑ k : Fin n, exponentM p q m k
  have hrank : S / p = n - 1 := hamp
  have hS_ge : (n - 1) * p ≤ S := hrank ▸ Nat.div_mul_le_self S p
  have hS_lt : S < n * p := (Nat.div_lt_iff_lt_mul hp_pos).mp (by omega)
  set D : ℕ := S - (n - 1) * p
  have hDp : D < p := by
    have hn_mul : n * p = (n - 1) * p + p := by
      calc n * p = ((n - 1) + 1) * p := by rw [show (n - 1) + 1 = n by omega]
        _ = (n - 1) * p + p := by ring
    omega
  have hnum : ∏ k : Fin n, fpGamma p ((exponentM p q m k + 1 : ℕ) : ℤ) =
      (-1 : ZMod p) ^ (S + n) * ∏ k : Fin n, ((exponentM p q m k).factorial : ZMod p) := by
    have hterm : ∀ k : Fin n,
        fpGamma p ((exponentM p q m k + 1 : ℕ) : ℤ) =
          (-1 : ZMod p) ^ (exponentM p q m k + 1) *
            ((exponentM p q m k).factorial : ZMod p) :=
      fun k ↦ fpGamma_nat_succ hp_odd (exponentM_lt m k)
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 2
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
  have hden : fpGamma p ((D + 1 : ℕ) : ℤ) = (-1 : ZMod p) ^ (D + 1) * (D.factorial : ZMod p) :=
    fpGamma_nat_succ hp_odd hDp
  have hpow : (-1 : ZMod p) ^ (S + n) = (-1 : ZMod p) ^ (D + 1) := by
    have heven : (-1 : ZMod p) ^ (p + 1) = 1 := (hp_odd.add_odd odd_one).neg_one_pow
    have hexp : S + n = (n - 1) * (p + 1) + (D + 1) := by
      have hSD : S = D + (n - 1) * p := (Nat.sub_add_cancel hS_ge).symm
      zify [show 1 ≤ n by omega] at hSD ⊢; linarith
    rw [hexp, pow_add, mul_comm (n - 1) (p + 1), pow_mul, heven, one_pow, one_mul]
  have hsign_ne : (-1 : ZMod p) ^ (D + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact ⟨by rw [hnum, hden, hpow, mul_div_mul_left _ _ hsign_ne],
    div_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ factorial_zmod_ne_zero (exponentM_lt m k))
      (factorial_zmod_ne_zero hDp)⟩

/-- Counterexample at $n = 2, p = 7, q = 3, m = (2, 2)$ showing that ample reduction holds and
including $(-1)^{n - 1}$ before the factorial ratio in $\mathbb{F}_7$ yields $5 \ne 2$. -/
theorem ga_fact_paper_sign_counterexample :
    let _inst : Fact (Nat.Prime 7) := ⟨by decide⟩
    let m : Fin 2 → ℕ := ![2, 2]
    HasAmpleReduction 7 3 m ∧
    (∏ k : Fin 2, fpGamma 7 ((exponentM 7 3 m k + 1 : ℕ) : ℤ)) /
        fpGamma 7 (((∑ k : Fin 2, exponentM 7 3 m k) - (2 - 1) * 7 + 1 : ℕ) : ℤ) ≠
      (-1 : ZMod 7) ^ (2 - 1) *
        ((∏ k : Fin 2, ((exponentM 7 3 m k).factorial : ZMod 7)) /
          (((∑ k : Fin 2, exponentM 7 3 m k) - (2 - 1) * 7).factorial : ZMod 7)) := by
  let _inst : Fact (Nat.Prime 7) := ⟨by decide⟩
  let m : Fin 2 → ℕ := ![2, 2]
  have h3 : (3 : ZMod 7) ≠ 0 := by decide
  have hM : ∀ k : Fin 2, exponentM 7 3 m k = 4 := fun k ↦
    (exponentM_unique m k (by decide) <| by
      fin_cases k <;>
        (change (4 : ZMod 7) = -((2 : ZMod 7) / (3 : ZMod 7)); field_simp [h3]; decide)).symm
  have hamp : HasAmpleReduction 7 3 m := by
    change (∑ k : Fin 2, exponentM 7 3 m k) / 7 = 2 - 1
    rw [Fin.sum_univ_two, hM 0, hM 1]; decide
  refine ⟨hamp, ?_⟩
  obtain ⟨heq, _⟩ := fpGamma_prod_div_eq_factorial (p := 7) (q := 3) (n := 2)
    (by decide) (by decide) (fun k ↦ by fin_cases k <;> decide)
    (fun k ↦ by fin_cases k <;> decide) hamp
  rw [heq, Fin.prod_univ_two, Fin.sum_univ_two, hM 0, hM 1]
  have h4 : Nat.factorial 4 = 24 := by decide
  have h1 : (4 + 4 - (2 - 1) * 7).factorial = 1 := by decide
  rw [h4, h1, Nat.cast_one, div_one]; decide

/-! ### Section 7.4: Trace of $\Omega_{ij}^M$, Differential System, and Divisibility -/

/-- Cleared-denominator polynomial form of the scalar determinant differential system
$\frac{\partial y}{\partial z_i} = \sum_{j \ne i} \frac{M_i + M_j}{z_i - z_j}\,y$. -/
def IsScalarDetDiffEq (p q : ℕ) [Fact p.Prime] {n : ℕ} (m : Fin n → ℕ)
    (y : MvPolynomial (Fin n) (ZMod p)) : Prop :=
  ∀ i : Fin n,
    (∏ k ∈ Finset.univ.erase i, (X i - X k)) * pderiv i y =
      (∑ j ∈ Finset.univ.erase i,
        C ((exponentM p q m i + exponentM p q m j : ℕ) : ZMod p) *
          ∏ k ∈ (Finset.univ.erase i).erase j, (X i - X k)) * y

@[simp]
theorem isScalarDetDiffEq_iff (p q : ℕ) [Fact p.Prime] {n : ℕ} (m : Fin n → ℕ)
    (y : MvPolynomial (Fin n) (ZMod p)) :
    IsScalarDetDiffEq p q m y ↔
      ∀ i : Fin n,
        (∏ k ∈ Finset.univ.erase i, (X i - X k)) * pderiv i y =
          (∑ j ∈ Finset.univ.erase i,
            C ((exponentM p q m i + exponentM p q m j : ℕ) : ZMod p) *
              ∏ k ∈ (Finset.univ.erase i).erase j, (X i - X k)) * y := by
  rfl

/-- Fraction-ring form of the scalar determinant differential system
$\frac{\partial y}{\partial z_i} = \sum_{j \ne i} \frac{M_i + M_j}{z_i - z_j}\,y$ in
$\mathrm{Frac}(\mathbb{F}_p[z_1, \dots, z_n])$. -/
def IsFracScalarDetDiffEq (p q : ℕ) [Fact p.Prime] {n : ℕ} (m : Fin n → ℕ)
    (y : MvPolynomial (Fin n) (ZMod p)) : Prop :=
  ∀ i : Fin n,
    algebraMap (MvPolynomial (Fin n) (ZMod p)) (FractionRing (MvPolynomial (Fin n) (ZMod p)))
        (pderiv i y) =
      (∑ j ∈ Finset.univ.erase i,
        algebraMap (MvPolynomial (Fin n) (ZMod p))
          (FractionRing (MvPolynomial (Fin n) (ZMod p)))
          (C ((exponentM p q m i + exponentM p q m j : ℕ) : ZMod p)) *
          (algebraMap (MvPolynomial (Fin n) (ZMod p))
            (FractionRing (MvPolynomial (Fin n) (ZMod p))) (X i - X j))⁻¹) *
        algebraMap (MvPolynomial (Fin n) (ZMod p))
          (FractionRing (MvPolynomial (Fin n) (ZMod p))) y

@[simp]
theorem isFracScalarDetDiffEq_iff (p q : ℕ) [Fact p.Prime] {n : ℕ} (m : Fin n → ℕ)
    (y : MvPolynomial (Fin n) (ZMod p)) :
    IsFracScalarDetDiffEq p q m y ↔
      ∀ i : Fin n,
        algebraMap (MvPolynomial (Fin n) (ZMod p)) (FractionRing (MvPolynomial (Fin n) (ZMod p)))
            (pderiv i y) =
          (∑ j ∈ Finset.univ.erase i,
            algebraMap (MvPolynomial (Fin n) (ZMod p))
              (FractionRing (MvPolynomial (Fin n) (ZMod p)))
              (C ((exponentM p q m i + exponentM p q m j : ℕ) : ZMod p)) *
              (algebraMap (MvPolynomial (Fin n) (ZMod p))
                (FractionRing (MvPolynomial (Fin n) (ZMod p))) (X i - X j))⁻¹) *
            algebraMap (MvPolynomial (Fin n) (ZMod p))
              (FractionRing (MvPolynomial (Fin n) (ZMod p))) y := by
  rfl

/-- Equivalence between the fraction-ring and cleared-denominator polynomial forms of the scalar
determinant differential system. -/
theorem isFracScalarDetDiffEq_iff_isScalarDetDiffEq (p q : ℕ) [Fact p.Prime] {n : ℕ}
    (m : Fin n → ℕ) (y : MvPolynomial (Fin n) (ZMod p)) :
    IsFracScalarDetDiffEq p q m y ↔ IsScalarDetDiffEq p q m y := by
  let R := MvPolynomial (Fin n) (ZMod p)
  let K := FractionRing R
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have hlin_ne : ∀ i j : Fin n, i ≠ j → algebraMap R K (X i - X j) ≠ 0 := fun i j hij h0 ↦ by
    have hX : (X i - X j : R) = 0 := hinj (h0.trans (map_zero _).symm)
    have hcoeff := congr_arg (eval (Pi.single i (1 : ZMod p))) (sub_eq_zero.mp hX)
    simp [hij] at hcoeff
  have hRHS_eq : ∀ i : Fin n,
      algebraMap R K (∏ k ∈ Finset.univ.erase i, (X i - X k)) *
          ((∑ j ∈ Finset.univ.erase i,
            algebraMap R K (C ((exponentM p q m i + exponentM p q m j : ℕ) : ZMod p)) *
              (algebraMap R K (X i - X j))⁻¹) * algebraMap R K y) =
        algebraMap R K ((∑ j ∈ Finset.univ.erase i,
          C ((exponentM p q m i + exponentM p q m j : ℕ) : ZMod p) *
            ∏ k ∈ (Finset.univ.erase i).erase j, (X i - X k)) * y) := by
    intro i
    rw [← mul_assoc, Finset.mul_sum, map_mul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
    have hsplit : ∏ k ∈ Finset.univ.erase i, (X i - X k : R) =
        (X i - X j) * ∏ k ∈ (Finset.univ.erase i).erase j, (X i - X k) :=
      (Finset.mul_prod_erase (Finset.univ.erase i) (fun k ↦ X i - X k) hj).symm
    rw [hsplit, map_mul, map_mul]
    have hinv : algebraMap R K (X i - X j) * (algebraMap R K (X i - X j))⁻¹ = 1 :=
      mul_inv_cancel₀ (hlin_ne i j hij)
    calc
      (algebraMap R K (X i - X j) *
          algebraMap R K (∏ k ∈ (Finset.univ.erase i).erase j, (X i - X k))) *
          (algebraMap R K (C ((exponentM p q m i + exponentM p q m j : ℕ) : ZMod p)) *
            (algebraMap R K (X i - X j))⁻¹)
        = (algebraMap R K (X i - X j) * (algebraMap R K (X i - X j))⁻¹) *
            (algebraMap R K (C ((exponentM p q m i + exponentM p q m j : ℕ) : ZMod p)) *
              algebraMap R K (∏ k ∈ (Finset.univ.erase i).erase j, (X i - X k))) := by ring
      _ = _ := by rw [hinv, one_mul]
  rw [isFracScalarDetDiffEq_iff, isScalarDetDiffEq_iff]
  refine ⟨fun hfrac i ↦ hinj (by rw [map_mul, hfrac i, ← hRHS_eq i]), fun hpoly i ↦ ?_⟩
  have hprod_ne : algebraMap R K (∏ k ∈ Finset.univ.erase i, (X i - X k)) ≠ 0 := by
    rw [map_prod, Finset.prod_ne_zero_iff]
    exact fun k hk ↦ hlin_ne i k (Ne.symm (Finset.ne_of_mem_erase hk))
  exact mul_left_cancel₀ hprod_ne (by rw [← map_mul, hRHS_eq i, hpoly i])

private theorem omegaMatM_symm (p q : ℕ) [Fact p.Prime] {n : ℕ} (m : Fin n → ℕ) (i j : Fin n) :
    omegaMatM p q m j i = omegaMatM p q m i j := by
  rw [omegaMatM_eq_inv_q_smul_omegaMat, omegaMatM_eq_inv_q_smul_omegaMat, omegaMat_symm]

private theorem coordToWeightMinusTwo_omegaMatM_mem {p q n : ℕ} [Fact p.Prime]
    {m : Fin n → ℕ} (i j : Fin n) (v : Fin n → ZMod p) :
    coordToWeightMinusTwo p m (omegaMatM p q m i j *ᵥ v) ∈ singWeightMinusTwoSubspace p m := by
  rw [mem_singWeightMinusTwoSubspace_iff, omegaMatM_eq_inv_q_smul_omegaMat, Matrix.smul_mulVec]
  have hsum : ∑ a : Fin n,
      ((q : ZMod p)⁻¹ • (omegaMat p m i j *ᵥ v)) a * (m a : ZMod p) =
      (q : ZMod p)⁻¹ * ∑ a : Fin n, (m a : ZMod p) * (omegaMat p m i j *ᵥ v) a := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hsum, sum_m_mul_omegaMat_mulVec, mul_zero]

/-- The $\mathbb{F}_p$-linear endomorphism of $\mathrm{Sing}\,V[-2]$ induced by the rescaled
KZ matrix $\Omega_{ij}^M$ via $\iota : \mathbb{F}_p^n \xrightarrow{\sim} V[-2]$. -/
noncomputable def omegaMatMSingEnd (p q : ℕ) [Fact p.Prime] {n : ℕ}
    {m : Fin n → ℕ} (hm₀ : ∀ k, 0 < m k) (hm_nz : ∀ k, (m k : ZMod p) ≠ 0) (i j : Fin n) :
    Module.End (ZMod p) (singWeightMinusTwoSubspace p m) :=
  LinearMap.codRestrict (singWeightMinusTwoSubspace p m)
    ((coordToWeightMinusTwo p m).comp
      ((Matrix.mulVecLin (omegaMatM p q m i j)).comp
        ((coordToWeightMinusTwoEquiv p hm₀ hm_nz).symm.toLinearMap.comp
          (Submodule.inclusion (singWeightMinusTwoSubspace_le p m)))))
    (fun _ ↦ coordToWeightMinusTwo_omegaMatM_mem i j _)

@[simp]
theorem omegaMatMSingEnd_coe_coordToWeightMinusTwo (p q : ℕ) [Fact p.Prime] {n : ℕ}
    {m : Fin n → ℕ} (hm₀ : ∀ k, 0 < m k) (hm_nz : ∀ k, (m k : ZMod p) ≠ 0)
    (i j : Fin n) (v : Fin n → ZMod p)
    (hv : coordToWeightMinusTwo p m v ∈ singWeightMinusTwoSubspace p m) :
    (omegaMatMSingEnd p q hm₀ hm_nz i j ⟨coordToWeightMinusTwo p m v, hv⟩ :
        sl2TensorSpace p m) =
      coordToWeightMinusTwo p m (omegaMatM p q m i j *ᵥ v) := by
  change coordToWeightMinusTwo p m (omegaMatM p q m i j *ᵥ
    (coordToWeightMinusTwoEquiv p hm₀ hm_nz).symm
      ⟨coordToWeightMinusTwo p m v, singWeightMinusTwoSubspace_le p m hv⟩) = _
  have heq : (⟨coordToWeightMinusTwo p m v, singWeightMinusTwoSubspace_le p m hv⟩ :
      weightMinusTwoSubspace p m) = coordToWeightMinusTwoEquiv p hm₀ hm_nz v := rfl
  rw [heq, LinearEquiv.symm_apply_apply]

theorem omegaMatMSingEnd_eq_inv_q_smul_casimirSl2Op {p q n : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) {m : Fin n → ℕ} (hm₀ : ∀ k, 0 < m k) (hm_nz : ∀ k, (m k : ZMod p) ≠ 0)
    (i j : Fin n) (u : singWeightMinusTwoSubspace p m) :
    (omegaMatMSingEnd p q hm₀ hm_nz i j u : sl2TensorSpace p m) =
      (q : ZMod p)⁻¹ • casimirSl2Op p m i j u.1 := by
  let v : Fin n → ZMod p :=
    (coordToWeightMinusTwoEquiv p hm₀ hm_nz).symm ⟨u.1, singWeightMinusTwoSubspace_le p m u.2⟩
  have hu : u.1 = coordToWeightMinusTwo p m v :=
    (congr_arg Subtype.val ((coordToWeightMinusTwoEquiv p hm₀ hm_nz).apply_symm_apply
      ⟨u.1, singWeightMinusTwoSubspace_le p m u.2⟩)).symm
  have hv : coordToWeightMinusTwo p m v ∈ singWeightMinusTwoSubspace p m := hu ▸ u.2
  rw [show u = ⟨coordToWeightMinusTwo p m v, hv⟩ from Subtype.ext hu,
    omegaMatMSingEnd_coe_coordToWeightMinusTwo, omegaMatM_eq_inv_q_smul_omegaMat,
    Matrix.smul_mulVec, map_smul, casimirSl2Op_intertwines_omegaMat hp2 m i j v]

private theorem sum_prefix_omegaMatM_of_lt {p q n : ℕ} [Fact p.Prime] (m : Fin n → ℕ)
    {i j : Fin n} (hij : i < j) (v : Fin n → ZMod p) (a : Fin (n - 1)) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 ≤ a.1),
      (exponentM p q m k : ZMod p) * (omegaMatM p q m i j *ᵥ v) k) =
      if i.1 ≤ a.1 ∧ a.1 < j.1 then
        (exponentM p q m i : ZMod p) * (exponentM p q m j : ZMod p) * (v i - v j)
      else 0 := by
  have hne : i ≠ j := ne_of_lt hij
  let S : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ k.1 ≤ a.1)
  by_cases hia : i.1 ≤ a.1
  · by_cases haj : a.1 < j.1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hia, haj⟩ h,
        ← Finset.add_sum_erase S _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hia⟩)]
      have hrest : ∑ k ∈ S.erase i,
          (exponentM p q m k : ZMod p) * (omegaMatM p q m i j *ᵥ v) k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hka := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hk)).2
          rw [omegaMatM_mulVec_of_ne m (Finset.ne_of_mem_erase hk)
            (fun h ↦ by subst h; omega) v, mul_zero]
      rw [hrest, add_zero, omegaMatM_mulVec_left m hne v, mul_assoc]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 haj]
      have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hia⟩
      have hjS : j ∈ S.erase i :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_lt.mp haj⟩⟩
      rw [← Finset.add_sum_erase S _ hiS, ← Finset.add_sum_erase (S.erase i) _ hjS]
      have hrest : ∑ k ∈ (S.erase i).erase j,
          (exponentM p q m k : ZMod p) * (omegaMatM p q m i j *ᵥ v) k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [Finset.mem_erase, Finset.mem_erase] at hk
          rw [omegaMatM_mulVec_of_ne m hk.2.1 hk.1 v, mul_zero]
      rw [hrest, add_zero, omegaMatM_mulVec_left m hne v, omegaMatM_mulVec_right m hne v]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hia]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hka := (Finset.mem_filter.mp hk).2
    rw [omegaMatM_mulVec_of_ne m (fun h ↦ by subst h; omega)
      (fun h ↦ by subst h; have := hij; omega) v, mul_zero]

/-- Trace formula $\mathrm{Tr}|_{\mathrm{Sing}\,V[-2]}\,\Omega_{ij}^M = M_i + M_j$ in
$\mathbb{F}_p$ for $i \ne j$. -/
theorem trace_omegaMatM_sing {p q n : ℕ} [Fact p.Prime]
    (hn : 2 ≤ n) (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ k, 0 < m k) (hmq : ∀ k, m k < q) (hm_nz : ∀ k, (m k : ZMod p) ≠ 0)
    {i j : Fin n} (hij : i ≠ j) :
    LinearMap.trace (ZMod p) (singWeightMinusTwoSubspace p m)
        (omegaMatMSingEnd p q hm₀ hm_nz i j) =
      ((exponentM p q m i + exponentM p q m j : ℕ) : ZMod p) := by
  suffices hlt : ∀ {i j : Fin n}, i < j →
      LinearMap.trace (ZMod p) (singWeightMinusTwoSubspace p m)
          (omegaMatMSingEnd p q hm₀ hm_nz i j) =
        ((exponentM p q m i + exponentM p q m j : ℕ) : ZMod p) by
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt h
    · have hsymm : omegaMatMSingEnd p q hm₀ hm_nz i j =
          omegaMatMSingEnd p q hm₀ hm_nz j i := by
        ext u : 1; apply Subtype.ext
        change coordToWeightMinusTwo p m (omegaMatM p q m i j *ᵥ _) =
          coordToWeightMinusTwo p m (omegaMatM p q m j i *ᵥ _)
        rw [omegaMatM_symm]
      rw [hsymm, hlt h, add_comm]
  intro i j hij_lt
  let b := singBasis p q hn hq hqp hm₀ hmq
  rw [LinearMap.trace_eq_matrix_trace (ZMod p) b
    (omegaMatMSingEnd p q hm₀ hm_nz i j)]
  dsimp only [Matrix.trace, Matrix.diag]
  have hdiag : ∀ a : Fin (n - 1),
      LinearMap.toMatrix b b
          (omegaMatMSingEnd p q hm₀ hm_nz i j) a a =
        (if a.1 = i.1 then (exponentM p q m j : ZMod p) else 0) +
          (if a.1 + 1 = j.1 then (exponentM p q m i : ZMod p) else 0) := fun a ↦ by
    rw [LinearMap.toMatrix_apply, singBasis_apply]
    have hcoe : omegaMatMSingEnd p q hm₀ hm_nz i j
          (singBasisVec p q hq hqp hm₀ hmq a) =
        ⟨coordToWeightMinusTwo p m (omegaMatM p q m i j *ᵥ singBasisCoord p q m a),
          coordToWeightMinusTwo_omegaMatM_mem i j _⟩ :=
      Subtype.ext (omegaMatMSingEnd_coe_coordToWeightMinusTwo p q hm₀ hm_nz i j
        (singBasisCoord p q m a) (coordToWeightMinusTwo_singBasisCoord_mem hq hqp hm₀ hmq a))
    rw [hcoe, singBasis_repr_coordToWeightMinusTwo,
      sum_prefix_omegaMatM_of_lt m hij_lt (singBasisCoord p q m a) a]
    by_cases hcond : i.1 ≤ a.1 ∧ a.1 < j.1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h, singBasisCoord_apply, singBasisCoord_apply]
      have hi1 : i ≠ ⟨a.1 + 1, by omega⟩ := fun h ↦ by
        have := congr_arg Fin.val h; dsimp at this; omega
      have hj0 : j ≠ ⟨a.1, by omega⟩ := fun h ↦ by
        have := congr_arg Fin.val h; dsimp at this; omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi1, sub_zero,
        ite_eq_right_iff.mpr fun h ↦ absurd h hj0, zero_sub, sub_neg_eq_add, mul_add]
      congr 1
      · by_cases hai : a.1 = i.1
        · have hia : i = ⟨a.1, by omega⟩ := Fin.ext hai.symm
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hai h,
            ite_eq_left_iff.mpr fun h ↦ absurd hia h, ← hia]
          have hMi := exponentM_cast_ne_zero hq hqp hm₀ hmq i; field_simp [hMi]
        · simp [hai, show i ≠ ⟨a.1, by omega⟩ from fun h ↦ hai (congr_arg Fin.val h).symm]
      · by_cases haj1 : a.1 + 1 = j.1
        · have hja : j = ⟨a.1 + 1, by omega⟩ := Fin.ext haj1.symm
          rw [ite_eq_left_iff.mpr fun h ↦ absurd haj1 h,
            ite_eq_left_iff.mpr fun h ↦ absurd hja h, ← hja]
          have hMj := exponentM_cast_ne_zero hq hqp hm₀ hmq j; field_simp [hMj]
        · simp [haj1, show j ≠ ⟨a.1 + 1, by omega⟩ from fun h ↦ haj1 (congr_arg Fin.val h).symm]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
      simp [show a.1 ≠ i.1 from fun h ↦ hcond ⟨by omega, by have := hij_lt; omega⟩,
        show a.1 + 1 ≠ j.1 from fun h ↦ hcond ⟨by have := hij_lt; omega, by omega⟩]
  simp_rw [hdiag, Finset.sum_add_distrib]
  have hi_lt : i.1 < n - 1 := by have := j.2; have : i.1 < j.1 := hij_lt; omega
  have hj_lt : j.1 - 1 < n - 1 := by have := j.2; have : i.1 < j.1 := hij_lt; omega
  have hshift : ∀ a : Fin (n - 1), (a.1 + 1 = j.1) ↔ (a.1 = j.1 - 1) :=
    fun _ ↦ by have : i.1 < j.1 := hij_lt; omega
  simp_rw [hshift]
  rw [sum_fin_ite_val, sum_fin_ite_val]
  simp only [hi_lt, hj_lt, ↓reduceDIte, Nat.cast_add, add_comm]

private theorem pderiv_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {n : ℕ} {R : Type*} [CommRing R] (i : Fin n) (f : ι → MvPolynomial (Fin n) R) :
    pderiv i (∏ a ∈ s, f a) = ∑ a ∈ s, pderiv i (f a) * ∏ b ∈ s.erase a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    rw [Finset.prod_insert hxs, pderiv_mul, ih, Finset.mul_sum, Finset.sum_insert hxs,
      Finset.erase_insert hxs]
    congr 1; refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.erase_insert_of_ne (fun h : x = a ↦ hxs (h ▸ ha)),
      Finset.prod_insert (by simp [hxs])]
    ring

private theorem pderiv_det {k n : ℕ} {R : Type*} [CommRing R] (i : Fin n)
    (M : Matrix (Fin k) (Fin k) (MvPolynomial (Fin n) R)) :
    pderiv i M.det = ∑ r : Fin k, (M.updateRow r fun c ↦ pderiv i (M r c)).det := by
  rw [Matrix.det_apply, map_sum]
  have hterm : ∀ σ : Equiv.Perm (Fin k),
      pderiv i (Equiv.Perm.sign σ • ∏ c : Fin k, M (σ c) c) =
      ∑ r : Fin k, Equiv.Perm.sign σ •
        ∏ c' : Fin k, (M.updateRow r (fun c ↦ pderiv i (M r c))) (σ c') c' := fun σ ↦ by
    let g : Fin k → MvPolynomial (Fin n) R := fun c ↦ M (σ c) c
    change pderiv i (Equiv.Perm.sign σ • ∏ c : Fin k, g c) = _
    rw [Units.smul_def, map_zsmul, pderiv_finset_prod Finset.univ i g,
      ← Units.smul_def, Finset.smul_sum, ← Equiv.sum_comp σ.symm]
    refine Finset.sum_congr rfl fun r _ ↦ congr_arg (Equiv.Perm.sign σ • ·) ?_
    rw [← Finset.mul_prod_erase Finset.univ
      (fun c' : Fin k ↦ (M.updateRow r (fun c ↦ pderiv i (M r c))) (σ c') c')
      (Finset.mem_univ (σ.symm r))]
    have hhead : (M.updateRow r (fun c ↦ pderiv i (M r c))) (σ (σ.symm r)) (σ.symm r) =
        pderiv i (g (σ.symm r)) := by
      dsimp only [g]; rw [Equiv.apply_symm_apply, Matrix.updateRow_self]
    rw [hhead]; congr 1
    refine Finset.prod_congr rfl fun c' hc' ↦ ?_
    have hne : σ c' ≠ r := fun h ↦ (Finset.ne_of_mem_erase hc') (by rw [← h, σ.symm_apply_apply])
    dsimp only [g]; rw [Matrix.updateRow_ne hne]
  rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ, Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ (Matrix.det_apply _).symm

private theorem det_updateRow_finset_sum {ι k : Type*} [Fintype k] [DecidableEq k]
    {R : Type*} [CommRing R] (s : Finset ι) (M : Matrix k k R) (a : k) (u : ι → k → R) :
    (M.updateRow a (∑ j ∈ s, u j)).det = ∑ j ∈ s, (M.updateRow a (u j)).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact Matrix.det_eq_zero_of_row_eq_zero a fun _ ↦ by simp
  | @insert x s hxs ih =>
    rw [Finset.sum_insert hxs, Matrix.det_updateRow_add, ih, Finset.sum_insert hxs]

/-- The determinant $\det c(z)$ of the coordinate matrix of $\mathbb{F}_p$-hypergeometric
solutions satisfies the scalar differential system
$\frac{\partial y}{\partial z_i} = \sum_{j \ne i} \frac{M_i + M_j}{z_i - z_j}\,y$. -/
theorem det_hypergeomCoordMatrix_isScalarDetDiffEq {p q n : ℕ} [Fact p.Prime]
    (hn : 2 ≤ n) (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ k, 0 < m k) (hmq : ∀ k, m k < q) :
    IsScalarDetDiffEq p q m (hypergeomCoordMatrix p q m).det ∧
      IsFracScalarDetDiffEq p q m (hypergeomCoordMatrix p q m).det := by
  suffices hpoly : IsScalarDetDiffEq p q m (hypergeomCoordMatrix p q m).det by
    exact ⟨hpoly, (isFracScalarDetDiffEq_iff_isScalarDetDiffEq p q m _).mpr hpoly⟩
  rw [isScalarDetDiffEq_iff]; intro i
  let b := singBasis p q hn hq hqp hm₀ hmq
  let A : Fin n → Matrix (Fin (n - 1)) (Fin (n - 1)) (ZMod p) :=
    fun j ↦ LinearMap.toMatrix b b (omegaMatMSingEnd p q hm₀ (m_cast_ne_zero hqp hm₀ hmq) i j)
  let M : Matrix (Fin (n - 1)) (Fin (n - 1)) (MvPolynomial (Fin n) (ZMod p)) :=
    (hypergeomCoordMatrix p q m)ᵀ
  let P : MvPolynomial (Fin n) (ZMod p) := ∏ k ∈ Finset.univ.erase i, (X i - X k)
  let Pj : Fin n → MvPolynomial (Fin n) (ZMod p) :=
    fun j ↦ ∏ k ∈ (Finset.univ.erase i).erase j, (X i - X k)
  have hq0 : (q : ZMod p) ≠ 0 := q_cast_ne_zero hq hqp
  have hentry_diffeq : ∀ a l : Fin (n - 1),
      P * pderiv i (M a l) =
        ∑ j ∈ Finset.univ.erase i, Pj j * ∑ r : Fin (n - 1), C (A j a r) * M r l := fun a l ↦ by
    have hkz := (hypergeomSol_isKZSolution hq hqp hm₀ hmq (Nat.succ_pos l.1)).1 i
    have hexp := (hypergeomSol_eq_sum_hypergeomCoordMatrix hn hq hqp hm₀ hmq l).1
    have hkz_M : ∀ s : Fin n,
        P * pderiv i (hypergeomSol p q m (l.1 + 1) s) =
          ∑ j ∈ Finset.univ.erase i, Pj j *
            ∑ t : Fin n, C (omegaMatM p q m i j s t) * hypergeomSol p q m (l.1 + 1) t := fun s ↦ by
      have hs := congr_arg ((q : ZMod p)⁻¹ • ·) (hkz s)
      rw [smul_smul, inv_mul_cancel₀ hq0, one_smul, Finset.smul_sum] at hs
      refine hs.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
      change C (q : ZMod p)⁻¹ * (Pj j * ∑ t : Fin n,
        C (omegaMat p m i j s t) * hypergeomSol p q m (l.1 + 1) t) = _
      rw [mul_left_comm (C (q : ZMod p)⁻¹), Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [omegaMatM_eq_inv_q_smul_omegaMat]
      simp only [Matrix.smul_apply, smul_eq_mul, map_mul]; ring
    have hM_def : M a l = ∑ s ∈ Finset.univ.filter (fun s : Fin n ↦ s.1 ≤ a.1),
        C (exponentM p q m s : ZMod p) * hypergeomSol p q m (l.1 + 1) s := by
      dsimp only [M, Matrix.transpose_apply]; rw [hypergeomCoordMatrix_apply]
    have hA_apply : ∀ j : Fin n, ∀ r : Fin (n - 1),
        A j a r = ∑ s ∈ Finset.univ.filter (fun s : Fin n ↦ s.1 ≤ a.1),
          (exponentM p q m s : ZMod p) *
            ∑ t : Fin n, omegaMatM p q m i j s t * singBasisCoord p q m r t := fun j r ↦ by
      dsimp only [A]; rw [LinearMap.toMatrix_apply, singBasis_apply]
      have hcoe : omegaMatMSingEnd p q hm₀ (m_cast_ne_zero hqp hm₀ hmq) i j
          (singBasisVec p q hq hqp hm₀ hmq r) =
          ⟨coordToWeightMinusTwo p m (omegaMatM p q m i j *ᵥ singBasisCoord p q m r),
            coordToWeightMinusTwo_omegaMatM_mem i j _⟩ :=
        Subtype.ext (omegaMatMSingEnd_coe_coordToWeightMinusTwo p q hm₀
          (m_cast_ne_zero hqp hm₀ hmq) i j (singBasisCoord p q m r)
          (coordToWeightMinusTwo_singBasisCoord_mem hq hqp hm₀ hmq r))
      rw [hcoe, singBasis_repr_coordToWeightMinusTwo]; rfl
    rw [hM_def, map_sum, Finset.mul_sum]
    have hlhs : ∀ s ∈ Finset.univ.filter (fun s : Fin n ↦ s.1 ≤ a.1),
        P * pderiv i (C (exponentM p q m s : ZMod p) * hypergeomSol p q m (l.1 + 1) s) =
          ∑ j ∈ Finset.univ.erase i, Pj j * (C (exponentM p q m s : ZMod p) *
            ∑ t : Fin n, C (omegaMatM p q m i j s t) * hypergeomSol p q m (l.1 + 1) t) := by
      intro s _; rw [pderiv_C_mul, mul_left_comm P, hkz_M s, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [Finset.sum_congr rfl hlhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum]; congr 1
    simp_rw [hA_apply j, map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    conv_lhs => arg 2; arg 2; ext t; rw [hexp t, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ ↦ by dsimp only [M, Matrix.transpose_apply]; ring
  have hdet_M : (hypergeomCoordMatrix p q m).det = M.det := (Matrix.det_transpose _).symm
  rw [hdet_M, pderiv_det, Finset.mul_sum]
  have hrow_det : ∀ a : Fin (n - 1),
      P * (M.updateRow a fun l ↦ pderiv i (M a l)).det =
        ∑ j ∈ Finset.univ.erase i, Pj j * (C (A j a a) * M.det) := fun a ↦ by
    have hsmul : P * (M.updateRow a fun l ↦ pderiv i (M a l)).det =
        (M.updateRow a fun l ↦ P * pderiv i (M a l)).det := by
      have hp_smul : (fun l ↦ P * pderiv i (M a l)) = P • (fun l ↦ pderiv i (M a l)) := rfl
      rw [hp_smul, Matrix.det_updateRow_smul]
    have hfun_eq : (fun l : Fin (n - 1) ↦ P * pderiv i (M a l)) =
        ∑ j ∈ Finset.univ.erase i, fun l : Fin (n - 1) ↦
          Pj j * ∑ r : Fin (n - 1), C (A j a r) * M r l := by funext l; simp [hentry_diffeq a l]
    rw [hsmul, hfun_eq, det_updateRow_finset_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_smul : (fun l : Fin (n - 1) ↦ Pj j * ∑ r : Fin (n - 1), C (A j a r) * M r l) =
        Pj j • ∑ r : Fin (n - 1), (C (A j a r) : MvPolynomial (Fin n) (ZMod p)) • M r := by
      funext l; simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [hj_smul, Matrix.det_updateRow_smul, Matrix.det_updateRow_sum, smul_eq_mul]
  rw [Finset.sum_congr rfl fun a _ ↦ hrow_det a, Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
  have htr : ∑ a : Fin (n - 1), A j a a =
      ((exponentM p q m i + exponentM p q m j : ℕ) : ZMod p) :=
    (LinearMap.trace_eq_matrix_trace (ZMod p) b
        (omegaMatMSingEnd p q hm₀ (m_cast_ne_zero hqp hm₀ hmq) i j)).symm.trans
      (trace_omegaMatM_sing hn hq hqp hm₀ hmq (m_cast_ne_zero hqp hm₀ hmq) hij)
  simp only [← htr, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

/-! ### Reference Solution $y^0(z)$ and Conditional Divisibility -/

/-- Under ample reduction, $p \le M_i + M_j$ for every distinct pair $i \ne j$. -/
theorem prime_le_add_exponentM_of_ampleReduction {p q n : ℕ} [Fact p.Prime]
    {m : Fin n → ℕ} (hamp : HasAmpleReduction p q m) {i j : Fin n} (hij : i ≠ j) :
    p ≤ exponentM p q m i + exponentM p q m j := by
  have hn2 : 2 ≤ n := by
    have := i.2; have := j.2; have : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h); omega
  by_cases h2 : n = 2
  · have huniv : ({i, j} : Finset (Fin n)) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_univ, Fintype.card_fin, Finset.card_pair hij, h2])
    have hsum : ∑ k : Fin n, exponentM p q m k = exponentM p q m i + exponentM p q m j := by
      rw [← huniv, Finset.sum_pair hij]
    have hrank : (∑ k : Fin n, exponentM p q m k) / p = 1 := by
      have hr : (∑ k : Fin n, exponentM p q m k) / p = n - 1 := hamp; omega
    have hle := Nat.div_mul_le_self (∑ k : Fin n, exponentM p q m k) p
    rwa [hrank, one_mul, hsum] at hle
  · have h1 := (ampleReduction_subset_sum_bounds hamp (I := {i, j})
      (by rw [Finset.card_pair hij]; omega) (by rw [Finset.card_pair hij]; omega)).1
    rw [Finset.card_pair hij, Finset.sum_pair hij] at h1; omega

private theorem prod_upper_pairs {n : ℕ} {M : Type*} [CommMonoid M] (f : Fin n → Fin n → M) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), f i j) =
      ∏ u ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun u ↦ u.1 < u.2), f u.1 u.2 := by
  symm; rw [Finset.prod_filter, Fintype.prod_prod_type]; simp_rw [Finset.prod_filter]

/-- The reference polynomial $y^0(z) = \prod_{1 \le i < j \le n} (z_i - z_j)^{M_i + M_j - p}$. -/
noncomputable def yZeroPoly (p q : ℕ) [Fact p.Prime] {n : ℕ} (m : Fin n → ℕ) :
    MvPolynomial (Fin n) (ZMod p) :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
    (X i - X j) ^ (exponentM p q m i + exponentM p q m j - p)

theorem yZeroPoly_def (p q : ℕ) [Fact p.Prime] {n : ℕ} (m : Fin n → ℕ) :
    yZeroPoly p q m = ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
      (X i - X j) ^ (exponentM p q m i + exponentM p q m j - p) := by rfl

private theorem mul_pderiv_pow {n : ℕ} {R : Type*} [CommRing R] (k : Fin n)
    (f : MvPolynomial (Fin n) R) (d : ℕ) :
    f * pderiv k (f ^ d) = (d : MvPolynomial (Fin n) R) * f ^ d * pderiv k f := by
  rcases d with _ | d
  · simp
  · rw [pderiv_pow]; simp only [Nat.add_sub_cancel, pow_succ']; push_cast; ring

/-- Under ample reduction, $y^0(z) = \prod_{1 \le i < j \le n} (z_i - z_j)^{M_i + M_j - p}$
satisfies the scalar determinant differential system. -/
theorem yZeroPoly_isScalarDetDiffEq {p q n : ℕ} [Fact p.Prime] {m : Fin n → ℕ}
    (hamp : HasAmpleReduction p q m) :
    IsScalarDetDiffEq p q m (yZeroPoly p q m) ∧
      IsFracScalarDetDiffEq p q m (yZeroPoly p q m) := by
  suffices hpoly : IsScalarDetDiffEq p q m (yZeroPoly p q m) by
    exact ⟨hpoly, (isFracScalarDetDiffEq_iff_isScalarDetDiffEq p q m _).mpr hpoly⟩
  rw [isScalarDetDiffEq_iff]; intro k
  let U : Finset (Fin n × Fin n) := Finset.univ.filter (fun u ↦ u.1 < u.2)
  let F : Fin n × Fin n → MvPolynomial (Fin n) (ZMod p) :=
    fun u ↦ (X u.1 - X u.2) ^ (exponentM p q m u.1 + exponentM p q m u.2 - p)
  have hy0_eq : yZeroPoly p q m = ∏ u ∈ U, F u := (yZeroPoly_def p q m).trans (prod_upper_pairs _)
  let Pk : MvPolynomial (Fin n) (ZMod p) := ∏ r ∈ Finset.univ.erase k, (X k - X r)
  change Pk * pderiv k (yZeroPoly p q m) = _
  rw [hy0_eq, pderiv_finset_prod, Finset.mul_sum]
  let Uk : Finset (Fin n × Fin n) := U.filter (fun u ↦ u.1 = k ∨ u.2 = k)
  have hvanish : ∀ u ∈ U, u ∉ Uk → Pk * (pderiv k (F u) * ∏ v ∈ U.erase u, F v) = 0 := by
    intro u hu huk
    have hnot : ¬ u.1 = k ∧ ¬ u.2 = k := not_or.mp fun h ↦ huk (Finset.mem_filter.mpr ⟨hu, h⟩)
    have hpd : pderiv k (F u) = 0 := by
      dsimp only [F]; rw [pderiv_pow, map_sub, pderiv_X, pderiv_X, Pi.single_eq_of_ne hnot.1,
        Pi.single_eq_of_ne hnot.2, sub_self, mul_zero]
    rw [hpd, zero_mul, mul_zero]
  rw [← Finset.sum_subset (Finset.filter_subset _ _) hvanish, Finset.sum_mul]
  symm; refine Finset.sum_bij (fun j _ ↦ (min k j, max k j)) ?_ ?_ ?_ ?_
  · intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      (le_total k j).imp min_eq_left max_eq_left⟩
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with h | h
    · simp [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h), h]
    · simp [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h), h]
  · intro j₁ hj₁ j₂ hj₂ heq
    have hmin := congr_arg Prod.fst heq; have hmax := congr_arg Prod.snd heq; dsimp at hmin hmax
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj₁) with hlt₁ | hgt₁ <;>
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj₂) with hlt₂ | hgt₂
    · simpa [min_eq_right (le_of_lt hlt₁), min_eq_right (le_of_lt hlt₂)] using hmin
    · rw [min_eq_right (le_of_lt hlt₁), min_eq_left (le_of_lt hgt₂)] at hmin
      exact absurd hmin (ne_of_lt hlt₁)
    · rw [min_eq_left (le_of_lt hgt₁), min_eq_right (le_of_lt hlt₂)] at hmin
      exact absurd hmin (ne_of_gt hlt₂)
    · simpa [max_eq_right (le_of_lt hgt₁), max_eq_right (le_of_lt hgt₂)] using hmax
  · intro u hu
    obtain ⟨huU, hk_or⟩ := Finset.mem_filter.mp hu
    have hlt : u.1 < u.2 := (Finset.mem_filter.mp huU).2
    rcases hk_or with rfl | rfl
    · exact ⟨u.2, Finset.mem_erase.mpr ⟨ne_of_gt hlt, Finset.mem_univ _⟩,
        by ext <;> simp [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]⟩
    · exact ⟨u.1, Finset.mem_erase.mpr ⟨ne_of_lt hlt, Finset.mem_univ _⟩,
        by ext <;> simp [min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)]⟩
  · intro j hj
    have hjk : j ≠ k := Finset.ne_of_mem_erase hj
    have hkj : k ≠ j := hjk.symm
    have hPk : Pk = (X k - X j) * ∏ r ∈ (Finset.univ.erase k).erase j, (X k - X r) :=
      (Finset.mul_prod_erase (Finset.univ.erase k) (fun r ↦ X k - X r) hj).symm
    have hcast_d : (((exponentM p q m k + exponentM p q m j - p : ℕ) :
        MvPolynomial (Fin n) (ZMod p))) =
        C ((exponentM p q m k + exponentM p q m j : ℕ) : ZMod p) := by
      rw [← map_natCast C, Nat.cast_sub (prime_le_add_exponentM_of_ampleReduction hamp hkj),
        ZMod.natCast_self, sub_zero]
    let u₀ : Fin n × Fin n := (min k j, max k j)
    have hu₀_mem : u₀ ∈ U ∧ (X k - X j) * pderiv k (F u₀) =
        C ((exponentM p q m k + exponentM p q m j : ℕ) : ZMod p) * F u₀ := by
      rcases lt_or_gt_of_ne hkj with hlt | hgt
      · have hp0 : u₀ = (k, j) := by
          ext <;> simp [u₀, min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
        rw [hp0]; refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ?_⟩; dsimp only [F]
        rw [mul_pderiv_pow, show pderiv k (X k - X j : MvPolynomial (Fin n) (ZMod p)) = 1 by
          simp [hjk], mul_one, hcast_d]
      · have hp0 : u₀ = (j, k) := by
          ext <;> simp [u₀, min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]
        rw [hp0]; refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, ?_⟩; dsimp only [F]
        rw [show (X k - X j : MvPolynomial (Fin n) (ZMod p)) = -(X j - X k) by ring, neg_mul,
          mul_pderiv_pow, show pderiv k (X j - X k : MvPolynomial (Fin n) (ZMod p)) = -1 by
            simp [hkj], add_comm (exponentM p q m j), hcast_d]; ring
    change _ = Pk * (pderiv k (F u₀) * ∏ v ∈ U.erase u₀, F v)
    rw [hPk, ← Finset.mul_prod_erase U F hu₀_mem.1]
    linear_combination (∏ r ∈ (Finset.univ.erase k).erase j, (X k - X r)) *
      (∏ v ∈ U.erase u₀, F v) * (-hu₀_mem.2)

private theorem prime_X_sub_X {p n : ℕ} [Fact p.Prime] {i j : Fin n} (hij : i ≠ j) :
    Prime (X i - X j : MvPolynomial (Fin n) (ZMod p)) := by
  let φ : MvPolynomial (Fin n) (ZMod p) →ₐ[ZMod p] MvPolynomial (Fin n) (ZMod p) :=
    aeval (Function.update X i (X i - X j))
  let ψ : MvPolynomial (Fin n) (ZMod p) →ₐ[ZMod p] MvPolynomial (Fin n) (ZMod p) :=
    aeval (Function.update X i (X i + X j))
  have hφψ : φ.comp ψ = AlgHom.id (ZMod p) (MvPolynomial (Fin n) (ZMod p)) :=
    MvPolynomial.algHom_ext fun k ↦ by
      by_cases hki : k = i
      · subst hki; simp [φ, ψ, Function.update_self, Function.update_of_ne hij.symm]
      · simp [φ, ψ, Function.update_of_ne hki]
  have hψφ : ψ.comp φ = AlgHom.id (ZMod p) (MvPolynomial (Fin n) (ZMod p)) :=
    MvPolynomial.algHom_ext fun k ↦ by
      by_cases hki : k = i
      · subst hki; simp [φ, ψ, Function.update_self, Function.update_of_ne hij.symm]
      · simp [φ, ψ, Function.update_of_ne hki]
  let e : MvPolynomial (Fin n) (ZMod p) ≃ₐ[ZMod p] MvPolynomial (Fin n) (ZMod p) :=
    AlgEquiv.ofAlgHom φ ψ hφψ hψφ
  have heX : e (X i) = X i - X j := by change φ (X i) = X i - X j; simp [φ]
  rw [← heX]
  have hx : Prime (X i : MvPolynomial (Fin n) (ZMod p)) := MvPolynomial.prime_X
  refine ⟨fun h0 ↦ hx.ne_zero (e.injective (h0.trans (map_zero e).symm)),
    fun ⟨u, hu⟩ ↦ hx.not_isUnit ⟨Units.map e.symm.toRingEquiv.toRingHom.toMonoidHom u,
      by simpa using congr_arg e.symm hu⟩, fun a b ⟨c, hc⟩ ↦ ?_⟩
  have hc' : (X i : MvPolynomial (Fin n) (ZMod p)) ∣ e.symm a * e.symm b :=
    ⟨e.symm c, by simpa [map_mul] using congr_arg e.symm hc⟩
  exact (hx.dvd_or_dvd hc').imp
    (fun ⟨q, hq⟩ ↦ ⟨e q, by simpa [map_mul] using congr_arg e hq⟩)
    (fun ⟨q, hq⟩ ↦ ⟨e q, by simpa [map_mul] using congr_arg e hq⟩)

private theorem not_X_sub_X_dvd_X_sub_X {p n : ℕ} [Fact p.Prime] {i j a b : Fin n}
    (hab : a ≠ b) (hpair : ¬ ((i = a ∧ j = b) ∨ (i = b ∧ j = a))) :
    ¬ ((X i - X j : MvPolynomial (Fin n) (ZMod p)) ∣ (X a - X b)) := by
  rintro ⟨Q, hQ⟩
  by_cases ha : a ≠ i ∧ a ≠ j
  · have hev := congr_arg (eval (Pi.single a (1 : ZMod p))) hQ
    simp [Pi.single_eq_of_ne ha.1.symm, Pi.single_eq_of_ne ha.2.symm,
      Pi.single_eq_of_ne hab.symm] at hev
  · have hb : b ≠ i ∧ b ≠ j :=
      ⟨fun hbi ↦ if hai : a = i then hab (hai.trans hbi.symm)
        else hpair (Or.inr ⟨hbi.symm, (show a = j by tauto).symm⟩),
       fun hbj ↦ if haj : a = j then hab (haj.trans hbj.symm)
        else hpair (Or.inl ⟨(show a = i by tauto).symm, hbj.symm⟩)⟩
    have hev := congr_arg (eval (Pi.single b (1 : ZMod p))) hQ
    simp [Pi.single_eq_of_ne hb.1.symm, Pi.single_eq_of_ne hb.2.symm,
      Pi.single_eq_of_ne hab] at hev

private theorem not_X_sub_X_dvd_C_ne_zero {p n : ℕ} {i j : Fin n} {c : ZMod p} (hc : c ≠ 0) :
    ¬ ((X i - X j : MvPolynomial (Fin n) (ZMod p)) ∣ C c) := by
  rintro ⟨Q, hQ⟩; apply hc; simpa using congr_arg (eval (0 : Fin n → ZMod p)) hQ

private theorem prime_dvd_finset_prod {ι : Type*} {R : Type*} [CommMonoidWithZero R]
    {q : R} (hq : Prime q) {s : Finset ι} {f : ι → R}
    (hdvd : q ∣ ∏ a ∈ s, f a) : ∃ a ∈ s, q ∣ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty] at hdvd; exact absurd (isUnit_of_dvd_one hdvd) hq.not_isUnit
  | @insert x s hxs ih =>
    rw [Finset.prod_insert hxs] at hdvd
    exact (hq.dvd_or_dvd hdvd).elim (fun hqx ↦ ⟨x, Finset.mem_insert_self x s, hqx⟩)
      fun hqs ↦ let ⟨a, ha, hqa⟩ := ih hqs; ⟨a, Finset.mem_insert_of_mem ha, hqa⟩

private theorem exists_pow_X_sub_X_mul_not_dvd {p n : ℕ} [Fact p.Prime]
    {i j : Fin n} (hij : i ≠ j) {y : MvPolynomial (Fin n) (ZMod p)} (hy : y ≠ 0) :
    ∃ (d : ℕ) (g : MvPolynomial (Fin n) (ZMod p)),
      y = (X i - X j) ^ d * g ∧ ¬ ((X i - X j) ∣ g) := by
  let t : MvPolynomial (Fin n) (ZMod p) := X i - X j
  have ht_ne : t ≠ 0 := (prime_X_sub_X hij).ne_zero
  have ht_deg : 1 ≤ t.totalDegree := by
    have hcoeff : t.coeff (Finsupp.single i 1) = 1 := by
      have hne_single : (Finsupp.single j 1 : Fin n →₀ ℕ) ≠ Finsupp.single i 1 := fun h ↦ by
        have hc := congr_arg (fun f : Fin n →₀ ℕ ↦ f j) h
        simp [Finsupp.single_eq_of_ne hij.symm] at hc
      change (X i : MvPolynomial (Fin n) (ZMod p)).coeff (Finsupp.single i 1) -
        (X j : MvPolynomial (Fin n) (ZMod p)).coeff (Finsupp.single i 1) = 1
      rw [MvPolynomial.coeff_X, MvPolynomial.coeff_X]; simp [hne_single]
    have hdeg := MvPolynomial.le_totalDegree
      (MvPolynomial.mem_support_iff.mpr (hcoeff ▸ one_ne_zero))
    rwa [Finsupp.sum_single_index rfl] at hdeg
  suffices hgen : ∀ D : ℕ, ∀ z : MvPolynomial (Fin n) (ZMod p), z ≠ 0 → z.totalDegree ≤ D →
      ∃ (d : ℕ) (g : MvPolynomial (Fin n) (ZMod p)), z = t ^ d * g ∧ ¬ (t ∣ g) from
    hgen y.totalDegree y hy le_rfl
  intro D; induction D with
  | zero =>
    intro z hz0 hzD; by_cases hdvd : t ∣ z
    · rcases hdvd with ⟨w, rfl⟩
      rw [MvPolynomial.totalDegree_mul_of_isDomain ht_ne (right_ne_zero_of_mul hz0)] at hzD; omega
    · exact ⟨0, z, by simp, hdvd⟩
  | succ D ih =>
    intro z hz0 hzD; by_cases hdvd : t ∣ z
    · rcases hdvd with ⟨w, rfl⟩
      have hw0 := right_ne_zero_of_mul hz0
      rw [MvPolynomial.totalDegree_mul_of_isDomain ht_ne hw0] at hzD
      obtain ⟨d₁, g, rfl, hng⟩ := ih w hw0 (by omega)
      exact ⟨d₁ + 1, g, by rw [pow_succ', mul_assoc], hng⟩
    · exact ⟨0, z, by simp, hdvd⟩

private theorem dvd_neg_one_pow_mul {R : Type*} [CommRing R] (k : ℕ) (d a : R) :
    d ∣ (-1 : R) ^ k * a ↔ d ∣ a := by
  have hsq : (-1 : R) ^ k * (-1 : R) ^ k = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨(-1 : R) ^ k * q, ?_⟩, fun ⟨q, hq⟩ ↦ ⟨(-1 : R) ^ k * q, by rw [hq]; ring⟩⟩
  linear_combination (-1 : R) ^ k * hq - a * hsq

private theorem neg_one_pow_mul_dvd {R : Type*} [CommRing R] (k : ℕ) (a b : R) :
    (-1 : R) ^ k * a ∣ b ↔ a ∣ b := by
  have hsq : (-1 : R) ^ k * (-1 : R) ^ k = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨(-1 : R) ^ k * q, by rw [hq]; ring⟩, fun ⟨q, hq⟩ ↦ ⟨(-1 : R) ^ k * q, ?_⟩⟩
  linear_combination hq - a * q * hsq

/-- Under ample reduction, any nonzero polynomial $y \in \mathbb{F}_p[z_1, \dots, z_n]$ satisfying
the scalar determinant differential system is divisible by $(z_i - z_j)^{M_i + M_j - p}$ for all
$i \ne j$, and hence by $\prod_{1 \le i < j \le n} (-1)^{M_j} (z_j - z_i)^{M_i + M_j - p}$. -/
theorem sub_pow_dvd_of_isScalarDetDiffEq {p q n : ℕ} [Fact p.Prime]
    {m : Fin n → ℕ} (hamp : HasAmpleReduction p q m)
    {y : MvPolynomial (Fin n) (ZMod p)} (hy : IsScalarDetDiffEq p q m y) (hy0 : y ≠ 0) :
    (∀ i j : Fin n, i ≠ j →
      (X i - X j) ^ (exponentM p q m i + exponentM p q m j - p) ∣ y) ∧
    ((∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
      (-1 : MvPolynomial (Fin n) (ZMod p)) ^ exponentM p q m j *
        (X j - X i) ^ (exponentM p q m i + exponentM p q m j - p)) ∣ y) := by
  have hpair : ∀ i j : Fin n, i ≠ j →
      (X i - X j) ^ (exponentM p q m i + exponentM p q m j - p) ∣ y := fun i j hij ↦ by
    let t : MvPolynomial (Fin n) (ZMod p) := X i - X j
    have ht_prime : Prime t := prime_X_sub_X hij
    obtain ⟨d, g, hyg, hndvd_g⟩ := exists_pow_X_sub_X_mul_not_dvd hij hy0
    have ht_pd : pderiv i t = 1 := by simp [t, hij.symm]
    have ht_mul_pderiv :
        t * pderiv i (t ^ d * g) = t ^ d * (C (d : ZMod p) * g + t * pderiv i g) := by
      rw [pderiv_mul, mul_add, ← mul_assoc t (pderiv i (t ^ d)) g, mul_pderiv_pow, ht_pd, mul_one,
        ← map_natCast C]; ring
    let Q : MvPolynomial (Fin n) (ZMod p) := ∏ k ∈ (Finset.univ.erase i).erase j, (X i - X k)
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have hPi : ∏ k ∈ Finset.univ.erase i, (X i - X k) = t * Q :=
      (Finset.mul_prod_erase (Finset.univ.erase i) (fun k ↦ X i - X k) hj_mem).symm
    let S : MvPolynomial (Fin n) (ZMod p) := ∑ s ∈ (Finset.univ.erase i).erase j,
      C ((exponentM p q m i + exponentM p q m s : ℕ) : ZMod p) *
        ∏ k ∈ ((Finset.univ.erase i).erase s).erase j, (X i - X k)
    have hRHS_sum : (∑ s ∈ Finset.univ.erase i,
        C ((exponentM p q m i + exponentM p q m s : ℕ) : ZMod p) *
          ∏ k ∈ (Finset.univ.erase i).erase s, (X i - X k)) =
        C ((exponentM p q m i + exponentM p q m j : ℕ) : ZMod p) * Q + t * S := by
      rw [← Finset.add_sum_erase (Finset.univ.erase i) _ hj_mem]
      congr 1; dsimp only [S]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hj_mem_s : j ∈ (Finset.univ.erase i).erase s :=
        Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hs).symm, hj_mem⟩
      rw [(Finset.mul_prod_erase ((Finset.univ.erase i).erase s)
        (fun k : Fin n ↦ (X i - X k : MvPolynomial (Fin n) (ZMod p))) hj_mem_s).symm]
      dsimp only [t]; ring
    have hyg' : y = t ^ d * g := hyg
    have heq := hy i; rw [hPi, hRHS_sum, hyg'] at heq
    have hcancel : Q * (C (d : ZMod p) * g + t * pderiv i g) =
        C ((exponentM p q m i + exponentM p q m j : ℕ) : ZMod p) * Q * g + t * S * g :=
      mul_left_cancel₀ (pow_ne_zero d ht_prime.ne_zero)
        (by linear_combination -Q * ht_mul_pderiv + heq)
    have hdvd_prod :
        t ∣ (C (((exponentM p q m i + exponentM p q m j : ℕ) : ZMod p) - (d : ZMod p)) * Q) *
          g := ⟨Q * pderiv i g - S * g, by rw [map_sub]; linear_combination -hcancel⟩
    have hdvd_CQ := (ht_prime.dvd_or_dvd hdvd_prod).resolve_right hndvd_g
    have hndvd_Q : ¬ (t ∣ Q) := fun hdQ ↦ by
      obtain ⟨k, hk_mem, htk⟩ := prime_dvd_finset_prod ht_prime hdQ
      have hkj : k ≠ j := Finset.ne_of_mem_erase hk_mem
      have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk_mem)
      exact not_X_sub_X_dvd_X_sub_X hki.symm
        (by rintro (⟨_, hjk⟩ | ⟨hik, _⟩); exacts [hkj hjk.symm, hki hik.symm]) htk
    have hdvd_C := (ht_prime.dvd_or_dvd hdvd_CQ).resolve_right hndvd_Q
    have hdiff_zero :
        (((exponentM p q m i + exponentM p q m j : ℕ) : ZMod p) - (d : ZMod p)) = 0 := by
      by_contra hne; exact not_X_sub_X_dvd_C_ne_zero hne hdvd_C
    have hd_cong : (d : ZMod p) = ((exponentM p q m i + exponentM p q m j : ℕ) : ZMod p) :=
      (sub_eq_zero.mp hdiff_zero).symm
    set e : ℕ := exponentM p q m i + exponentM p q m j - p
    have hle_p := prime_le_add_exponentM_of_ampleReduction hamp hij
    have he_lt : e < p := by
      have := exponentM_lt (p := p) (q := q) m i
      have := exponentM_lt (p := p) (q := q) m j; omega
    have he_cong : (e : ZMod p) = (d : ZMod p) := by
      dsimp only [e]; rw [Nat.cast_sub hle_p, ZMod.natCast_self, sub_zero, hd_cong]
    have he_le_d : e ≤ d := by
      have hval := congr_arg ZMod.val he_cong
      rw [ZMod.val_natCast_of_lt he_lt, ZMod.val_natCast] at hval
      exact hval ▸ Nat.mod_le d p
    rw [hyg]; exact dvd_mul_of_dvd_left (pow_dvd_pow t he_le_d) g
  refine ⟨hpair, ?_⟩
  rw [prod_upper_pairs]
  refine Finset.prod_dvd_of_isRelPrime (fun u hu v hv huv ↦ ?_) fun u hu ↦ ?_
  · have hu_lt : u.1 < u.2 := (Finset.mem_filter.mp hu).2
    have hv_lt : v.1 < v.2 := (Finset.mem_filter.mp hv).2
    have hnot_dvd : ¬ ((X u.2 - X u.1 : MvPolynomial (Fin n) (ZMod p)) ∣ (X v.2 - X v.1)) :=
      not_X_sub_X_dvd_X_sub_X (ne_of_gt hv_lt) fun
        | Or.inl ⟨h2, h1⟩ => huv (Prod.ext h1 h2)
        | Or.inr ⟨h21, h12⟩ => ne_of_lt (lt_trans (lt_of_lt_of_eq hu_lt h21) hv_lt) h12
    have hrel_pow :=
      ((prime_X_sub_X (ne_of_gt hu_lt)).irreducible.isRelPrime_iff_not_dvd.mpr hnot_dvd).pow
        (m := exponentM p q m u.1 + exponentM p q m u.2 - p)
        (n := exponentM p q m v.1 + exponentM p q m v.2 - p)
    exact fun d hdu hdv ↦
      hrel_pow ((dvd_neg_one_pow_mul _ _ _).mp hdu) ((dvd_neg_one_pow_mul _ _ _).mp hdv)
  · rw [neg_one_pow_mul_dvd, add_comm (exponentM p q m u.1)]
    exact hpair u.2 u.1 (ne_of_gt (Finset.mem_filter.mp hu).2)

end Papers.arxiv_2010_11275
end
