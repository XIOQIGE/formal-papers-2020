module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Stilck França, Raul Garcia-Patron,
   "A game of quantum advantage: linking verification and simulation", arXiv:2011.12173,
   https://arxiv.org/abs/2011.12173, DOI: https://doi.org/10.22331/q-2022-06-30-753. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_12173.UnitaryDesigns
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distinguishing from the Uniform Distribution and Fooling XHOG

This module formalizes Section 5, Theorem 2.2, and Appendix B of Daniel Stilck França and
Raul Garcia-Patron, *A game of quantum advantage: linking verification and simulation*
(`arXiv:2011.12173`, `main.tex` L389–396, L784–900, L1052–1093):

## Main definitions

* `Papers.arxiv_2011_12173.linearXEBFidelity`: linear cross-entropy benchmarking fidelity
  `ℱ_XEB(μ) = 2^n 𝔼_ν(μ) - 1` (`main.tex` L797).

## Main results

* `expectVal_circuitProb_eq_linearXEB`: `𝔼_{z ∼ μ}[ν(z)] = (1 + ℱ_XEB(μ)) / 2^n`
  (`main.tex` L801).
* `card_ge_of_renyiTwo_ge` (Lemma 5.1, `lem:highcollisionsmallmass`): high 2-Rényi entropy
  `S₂(ν) ≥ n - log₂(c)` and mass `ν(L) ≥ ε` imply `|L| ≥ ε² c⁻¹ 2^n`.
* `from_distinguishing_to_hog` (Lemma 5.2, `lem:from_dist_tohog`): for a `2^{-(2n+1)}`-approx
  2-design, with probability `≥ 1 - δ`, any binary distinguisher `f` with advantage `≥ ε`
  defines `L = {x | f x = 1}` with `|L| ≥ (1 / 3) ε² δ 2^n` and
  `ν(L) / |L| ≥ 2⁻ⁿ + ε / |L| ≥ (1 + ε) / 2^n`.
* `distinguishing_uniform_fools_xhog` (Theorem 5.1 & Theorem 2.2): rejection sampling from
  `𝒰(L)` using `f` fools XHOG / linear XEB up to `ε` (`ℱ_XEB(𝒰(L)) ≥ ε`) with expected
  evaluations `2^n / |L| ≤ 3 / (δ ε²) ≤ 3 / (δ ε⁴)`.
* `exists_binary_distinguisher_of_unitInterval` (Lemma B.1, `app:hogapp`): any `[0, 1]`-valued
  distinguisher with advantage `ε` yields a binary threshold distinguisher `f'(x) = 1_{f(x) ≥ k/m}`
  with advantage `≥ ε / 2 ≥ ε² / 4`.
-/

public section

namespace Papers.arxiv_2011_12173

open Finset Matrix MeasureTheory Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators

/-! ### Linear cross-entropy benchmarking fidelity (`main.tex` L795–802) -/

/-- Linear cross-entropy benchmarking fidelity `ℱ_XEB(μ) = 2^n 𝔼_ν(μ) - 1` (`main.tex` L797). -/
@[expose] noncomputable def linearXEBFidelity {n : ℕ}
    (ν μ : PMF (BitString n)) : ℝ :=
  (2 : ℝ) ^ n * expectVal ν (fun x ↦ (μ x).toReal) - 1

/-- Expected output probability identity (`main.tex` L801):
`𝔼_{z ∼ μ}[ν(z)] = (1 + ℱ_XEB(μ)) / 2^n`. -/
theorem expectVal_circuitProb_eq_linearXEB {n : ℕ} (ν μ : PMF (BitString n)) :
    expectVal μ (fun x ↦ (ν x).toReal) = (1 + linearXEBFidelity ν μ) / (2 : ℝ) ^ n := by
  have hcomm : expectVal μ (fun x ↦ (ν x).toReal) = expectVal ν (fun x ↦ (μ x).toReal) := by
    simp only [expectVal_eq_sum]
    exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [hcomm, linearXEBFidelity]
  field_simp [h2]
  ring

/-! ### Lemma 5.1 (`lem:highcollisionsmallmass`) and Lemma 5.2 (`lem:from_dist_tohog`) -/

/-- **Lemma 5.1** (`lem:highcollisionsmallmass`, `main.tex` L815–843):
If `ν` is a probability distribution on `{0, 1}^n` with `S₂(ν) ≥ n - log₂(c)` (`c > 0`),
then any subset `L ⊆ {0, 1}^n` with `ν(L) ≥ ε` (`ε > 0`) satisfies `|L| ≥ ε² c⁻¹ 2^n`. -/
theorem card_ge_of_renyiTwo_ge {n : ℕ} (ν : PMF (BitString n)) {c ε : ℝ}
    (hc : 0 < c) (hε : 0 < ε) (hS2 : (n : ℝ) - Real.logb 2 c ≤ renyiTwoEntropy ν)
    (L : Finset (BitString n)) (hL : ε ≤ ∑ x ∈ L, (ν x).toReal) :
    ε ^ 2 * c⁻¹ * (2 : ℝ) ^ n ≤ (L.card : ℝ) := by
  have hcoll : ∑ x : BitString n, (ν x).toReal ^ 2 ≤ c * ((2 : ℝ) ^ n)⁻¹ :=
    (renyiTwoEntropy_ge_iff_sum_sq_le n ν hc).mp hS2
  have hcs : (∑ x ∈ L, (ν x).toReal) ^ 2 ≤ (L.card : ℝ) * ∑ x ∈ L, (ν x).toReal ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hsub : ∑ x ∈ L, (ν x).toReal ^ 2 ≤ ∑ x : BitString n, (ν x).toReal ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hε2 : ε ^ 2 ≤ (∑ x ∈ L, (ν x).toReal) ^ 2 := by
    nlinarith
  have hprod : ε ^ 2 ≤ (L.card : ℝ) * (c * ((2 : ℝ) ^ n)⁻¹) := by
    calc ε ^ 2 ≤ (∑ x ∈ L, (ν x).toReal) ^ 2 := hε2
      _ ≤ (L.card : ℝ) * ∑ x ∈ L, (ν x).toReal ^ 2 := hcs
      _ ≤ (L.card : ℝ) * ∑ x : BitString n, (ν x).toReal ^ 2 :=
          mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)
      _ ≤ (L.card : ℝ) * (c * ((2 : ℝ) ^ n)⁻¹) :=
          mul_le_mul_of_nonneg_left hcoll (Nat.cast_nonneg _)
  have hpos : 0 < c * ((2 : ℝ) ^ n)⁻¹ := by positivity
  have hdiv : ε ^ 2 / (c * ((2 : ℝ) ^ n)⁻¹) ≤ (L.card : ℝ) := (div_le_iff₀ hpos).mpr hprod
  refine le_trans ?_ hdiv
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hc.ne', h2]
  exact le_rfl

/-- **Lemma 5.2** (`lem:from_dist_tohog`, `main.tex` L846–880):
For a `2^{-(2n+1)}`-approximate 2-design `τ` on `n` qubits and `δ > 0`, with probability at least
`1 - δ` over `U ∼ τ`, every binary distinguisher `f : {0, 1}^n → {0, 1}` with
`𝔼_{ν_U}(f) - 𝔼_𝒰(f) ≥ ε` (`ε > 0`) has acceptance set `L = {x | f x = 1}` satisfying:
1. `L.Nonempty`,
2. `|L| ≥ (1 / 3) * ε² * δ * 2^n` (Eq. `equ:Lisbig2`), and
3. `ν_U(L) / |L| ≥ 2⁻ⁿ + ε / |L| ≥ (1 + ε) / 2^n` (Eq. `equ:generateshog2`). -/
theorem from_distinguishing_to_hog {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {τ : Measure (Matrix.unitaryGroup (BitString n) ℂ)}
    (hτ : IsApproxUnitaryDesign n 2 (((2 : ℝ) ^ (2 * n + 1))⁻¹) τ) :
    1 - δ ≤ τ.real {U |
      ∀ (f : BitString n → ℝ) (ε : ℝ), 0 < ε → (∀ x, f x = 0 ∨ f x = 1) →
        ε ≤ expectVal (circuitOutputDist U) f - expectVal (uniformBitString n) f →
        let L : Finset (BitString n) := Finset.univ.filter fun x ↦ f x = 1
        L.Nonempty ∧
        (1 / 3 : ℝ) * ε ^ 2 * δ * (2 : ℝ) ^ n ≤ (L.card : ℝ) ∧
        ((2 : ℝ) ^ n)⁻¹ + ε / (L.card : ℝ) ≤
          (∑ x ∈ L, (circuitOutputDist U x).toReal) / (L.card : ℝ) ∧
        (1 + ε) / (2 : ℝ) ^ n ≤
          (∑ x ∈ L, (circuitOutputDist U x).toReal) / (L.card : ℝ)} := by
  have : IsProbabilityMeasure τ := hτ.isProb
  have hτ' : IsApproxUnitaryDesign n 2 (1 * ((2 : ℝ) ^ (2 * n + 1))⁻¹) τ := by
    simpa only [one_mul] using hτ
  refine (approxTwoDesign_renyiTwo_ge_prob (ε := 1) (by norm_num) hδ hτ').trans ?_
  refine measureReal_mono fun U hU ↦ ?_
  intro f ε hε hbin hgap L
  have hS2 : (n : ℝ) - Real.logb 2 (3 / δ) ≤ renyiTwoEntropy (circuitOutputDist U) := by
    have hlog : Real.logb 2 (3 / δ) = Real.logb 2 3 - Real.logb 2 δ :=
      Real.logb_div (by norm_num) hδ.ne'
    simp only [Set.mem_ofPred_eq] at hU
    have h3 : (2 : ℝ) + 1 = 3 := by norm_num
    rw [h3] at hU
    rw [hlog]
    linarith
  have hf_ind (x : BitString n) : f x = if x ∈ L then (1 : ℝ) else 0 := by
    rcases hbin x with h0 | h1
    · have hnot : x ∉ L := by simp [L, h0]
      simp [h0, hnot]
    · have hmem : x ∈ L := by simp [L, h1]
      simp [h1, hmem]
  have hexp_ν : expectVal (circuitOutputDist U) f = ∑ x ∈ L, (circuitOutputDist U x).toReal := by
    have heq : f = fun x ↦ if x ∈ L then (1 : ℝ) else 0 := funext hf_ind
    rw [heq, expectVal_indicator]
  have hexp_U : expectVal (uniformBitString n) f = (L.card : ℝ) / (2 : ℝ) ^ n := by
    have heq : f = fun x ↦ if x ∈ L then (1 : ℝ) else 0 := funext hf_ind
    rw [heq, expectVal_indicator]
    simp only [uniformBitString_toReal, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hmass_ge : (L.card : ℝ) / (2 : ℝ) ^ n + ε ≤ ∑ x ∈ L, (circuitOutputDist U x).toReal := by
    linarith
  have hmass_ε : ε ≤ ∑ x ∈ L, (circuitOutputDist U x).toReal := by
    have hnn : 0 ≤ (L.card : ℝ) / (2 : ℝ) ^ n :=
      div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) n)
    linarith
  have hcard := card_ge_of_renyiTwo_ge (circuitOutputDist U) (c := 3 / δ) (by positivity) hε
    hS2 L hmass_ε
  have hcard_ge : (1 / 3 : ℝ) * ε ^ 2 * δ * (2 : ℝ) ^ n ≤ (L.card : ℝ) := by
    have hsimp : ε ^ 2 * (3 / δ)⁻¹ * (2 : ℝ) ^ n = (1 / 3 : ℝ) * ε ^ 2 * δ * (2 : ℝ) ^ n := by
      field_simp [hδ.ne']
    linarith
  have hcard_pos : (0 : ℝ) < (L.card : ℝ) :=
    lt_of_lt_of_le (by positivity) hcard_ge
  have hL_ne : L.Nonempty := Finset.card_pos.mp (by exact_mod_cast hcard_pos)
  have hL_le : (L.card : ℝ) ≤ (2 : ℝ) ^ n := by
    have hle : L.card ≤ Fintype.card (BitString n) := Finset.card_le_univ L
    rw [card_bitString] at hle
    exact_mod_cast hle
  have hdiv1 : ((2 : ℝ) ^ n)⁻¹ + ε / (L.card : ℝ) ≤
      (∑ x ∈ L, (circuitOutputDist U x).toReal) / (L.card : ℝ) := by
    have hrew : ((2 : ℝ) ^ n)⁻¹ + ε / (L.card : ℝ) =
        ((L.card : ℝ) / (2 : ℝ) ^ n + ε) / (L.card : ℝ) := by
      rw [add_div, div_right_comm, div_self hcard_pos.ne', one_div]
    rw [hrew]
    exact div_le_div_of_nonneg_right hmass_ge hcard_pos.le
  have hdiv2 : (1 + ε) / (2 : ℝ) ^ n ≤ ((2 : ℝ) ^ n)⁻¹ + ε / (L.card : ℝ) := by
    have hinv : ε / (2 : ℝ) ^ n ≤ ε / (L.card : ℝ) :=
      div_le_div_of_nonneg_left hε.le hcard_pos hL_le
    rw [add_div, one_div]
    linarith
  exact ⟨hL_ne, hcard_ge, hdiv1, hdiv2.trans hdiv1⟩

/-! ### Theorem 5.1 (`From distinguishing to fooling XHOG`) and Theorem 2.2 -/

/-- **Theorem 5.1 & Theorem 2.2** (`main.tex` L389–396, L885–895):
For a `2^{-(2n+1)}`-approximate 2-design `τ` on `n` qubits and `δ > 0`, with probability at least
`1 - δ` over `U ∼ τ`, for any binary distinguisher `f : {0, 1}^n → {0, 1}` satisfying
`𝔼_{ν_U}(f) - 𝔼_𝒰(f) ≥ ε` (`ε > 0`) with acceptance set `L = {x | f x = 1}` (`hL : L.Nonempty`):
1. The uniform distribution `𝒰(L)` fools XHOG / linear XEB up to `ε`:
   `𝔼_{ν_U}(𝒰(L)) ≥ (1 + ε) / 2^n` and `ℱ_XEB(𝒰(L)) ≥ ε`.
2. Rejection sampling from `𝒰(L)` with uniform proposal `𝒰` and `M = 2^n / |L|` uses acceptance
   probability `f(x)` at candidate `x` (1 evaluation of `f` per trial), outputs `𝒰(L)` exactly,
   and requires expected trials `M ≤ 3 / (δ ε²) ≤ 3 / (δ ε⁴)` (`𝒪(ε⁻⁴)`). -/
theorem distinguishing_uniform_fools_xhog {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {τ : Measure (Matrix.unitaryGroup (BitString n) ℂ)}
    (hτ : IsApproxUnitaryDesign n 2 (((2 : ℝ) ^ (2 * n + 1))⁻¹) τ) :
    1 - δ ≤ τ.real {U |
      ∀ (f : BitString n → ℝ) (ε : ℝ), 0 < ε → (∀ x, f x = 0 ∨ f x = 1) →
        ε ≤ expectVal (circuitOutputDist U) f - expectVal (uniformBitString n) f →
        let L : Finset (BitString n) := Finset.univ.filter fun x ↦ f x = 1
        ∃ (hL : L.Nonempty),
          let μL := PMF.uniformOfFinset L hL
          let M : ℝ := (2 : ℝ) ^ n / (L.card : ℝ)
          (1 + ε) / (2 : ℝ) ^ n ≤ expectVal (circuitOutputDist U) (fun x ↦ (μL x).toReal) ∧
          ε ≤ linearXEBFidelity (circuitOutputDist U) μL ∧
          (∀ x, rejectionRatio μL (uniformBitString n) M x = f x) ∧
          M ≤ 3 / (δ * ε ^ 2) ∧
          M ≤ 3 / (δ * ε ^ 4)} := by
  have : IsProbabilityMeasure τ := hτ.isProb
  refine (from_distinguishing_to_hog hδ hτ).trans ?_
  refine measureReal_mono fun U hU ↦ ?_
  intro f ε hε hbin hgap L
  obtain ⟨hL, hcard_ge, _, hhog⟩ := hU f ε hε hbin hgap
  refine ⟨hL, ?_⟩
  intro μL M
  have hcard_pos : (0 : ℝ) < (L.card : ℝ) := by exact_mod_cast hL.card_pos
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hexp_μL : expectVal (circuitOutputDist U) (fun x ↦ (μL x).toReal) =
      (∑ x ∈ L, (circuitOutputDist U x).toReal) / (L.card : ℝ) := by
    rw [expectVal_eq_sum, Finset.sum_div]
    have hterm (x : BitString n) :
        (circuitOutputDist U x).toReal * (μL x).toReal =
        if x ∈ L then (circuitOutputDist U x).toReal / (L.card : ℝ) else 0 := by
      by_cases hx : x ∈ L
      · simp [μL, PMF.uniformOfFinset_apply, hx, div_eq_mul_inv]
      · simp [μL, PMF.uniformOfFinset_apply, hx]
    simp_rw [hterm]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hxeb : ε ≤ linearXEBFidelity (circuitOutputDist U) μL := by
    rw [linearXEBFidelity, hexp_μL]
    have hmul := mul_le_mul_of_nonneg_left hhog h2_pos.le
    rw [mul_div_cancel₀ _ h2_pos.ne'] at hmul
    linarith
  have hratio (x : BitString n) : rejectionRatio μL (uniformBitString n) M x = f x := by
    rw [rejectionRatio_eq_div, uniformBitString_toReal]
    have hdenom : M * ((2 : ℝ) ^ n)⁻¹ = (L.card : ℝ)⁻¹ := by
      simp only [M]
      field_simp [h2_pos.ne', hcard_pos.ne']
    rw [hdenom]
    rcases hbin x with h0 | h1
    · have hnot : x ∉ L := by simp [L, h0]
      simp [μL, PMF.uniformOfFinset_apply, hnot, h0]
    · have hmem : x ∈ L := by simp [L, h1]
      simp only [μL, PMF.uniformOfFinset_apply, hmem, ↓reduceIte, h1, ENNReal.toReal_inv,
        ENNReal.toReal_natCast]
      exact div_self (inv_ne_zero hcard_pos.ne')
  have hM_sq : M ≤ 3 / (δ * ε ^ 2) := by
    simp only [M]
    rw [div_le_div_iff₀ hcard_pos (by positivity)]
    linarith
  have hε_le_one : ε ≤ 1 := by
    have hf01 : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
      rcases hbin x with h0 | h1
      · simp [h0]
      · simp [h1]
    have h1 := (expectVal_mem_Icc (circuitOutputDist U) hf01).2
    have h2 := (expectVal_mem_Icc (uniformBitString n) hf01).1
    linarith
  have hM_fourth : M ≤ 3 / (δ * ε ^ 4) := by
    refine hM_sq.trans ?_
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    have hpow : ε ^ 4 ≤ ε ^ 2 := by
      have hsq : ε ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg ε]
    exact mul_le_mul_of_nonneg_left hpow hδ.le
  exact ⟨hexp_μL ▸ hhog, hxeb, hratio, hM_sq, hM_fourth⟩

/-! ### Appendix B: Lemma B.1 (`app:hogapp`, `main.tex` L1057–1093) -/

/-- Discretization identity: for `m ≥ 1` and `y ∈ [0, 1]`,
`(1 / m) ∑_{k=1}^m 1_{y ≥ k / m} = ⌊m y⌋ / m` lies in `(y - 1 / m, y]`. -/
private theorem sum_threshold_eq_floor_div {m : ℕ} (hm : 0 < m) {y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    let d : ℝ := (∑ k ∈ Finset.Icc 1 m, if (k : ℝ) / m ≤ y then (1 : ℝ) else 0) / m
    y - (m : ℝ)⁻¹ < d ∧ d ≤ y := by
  intro d
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  let r : ℕ := Nat.floor (m * y)
  have hr_le_m : r ≤ m := by
    refine Nat.floor_le_of_le ?_
    calc (m : ℝ) * y ≤ (m : ℝ) * 1 := mul_le_mul_of_nonneg_left hy1 hm_pos.le
      _ = m := mul_one _
  have hfilt : (Finset.Icc 1 m).filter (fun k : ℕ ↦ (k : ℝ) / m ≤ y) = Finset.Icc 1 r := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hk1, _⟩, hky⟩
      refine ⟨hk1, ?_⟩
      exact Nat.le_floor ((div_le_iff₀ hm_pos).mp hky |>.trans_eq (mul_comm y m))
    · rintro ⟨hk1, hkr⟩
      refine ⟨⟨hk1, hkr.trans hr_le_m⟩, ?_⟩
      rw [div_le_iff₀ hm_pos, mul_comm]
      exact (Nat.cast_le.mpr hkr).trans (Nat.floor_le (mul_nonneg hm_pos.le hy0))
  have hd_eq : d = (r : ℝ) / m := by
    simp only [d, Finset.sum_boole, hfilt, Nat.card_Icc, Nat.add_sub_cancel]
  rw [hd_eq]
  constructor
  · have hlt := Nat.lt_floor_add_one (m * y)
    have hdiv : (m * y - 1) / m < (r : ℝ) / m := by
      refine div_lt_div_of_pos_right ?_ hm_pos
      linarith
    have hrew : (m * y - 1) / m = y - (m : ℝ)⁻¹ := by
      field_simp [hm_pos.ne']
    linarith
  · rw [div_le_iff₀ hm_pos, mul_comm]
    exact Nat.floor_le (mul_nonneg hm_pos.le hy0)

/-- **Lemma B.1** (`app:hogapp`, `main.tex` L1057–1093):
Given any `f : {0, 1}^n → [0, 1]` satisfying `𝔼_ν(f) - 𝔼_𝒰(f) ≥ ε` (`ε > 0`), there exists
an integer `1 ≤ k ≤ ⌈2 / ε⌉` such that the binary threshold function
`f'(x) = 1_{f(x) ≥ k / ⌈2 / ε⌉}` (computable with one evaluation of `f` and one comparison)
satisfies `𝔼_ν(f') - 𝔼_𝒰(f') ≥ ε / 2 ≥ ε² / 4`. -/
theorem exists_binary_distinguisher_of_unitInterval {n : ℕ} (ν : PMF (BitString n))
    {f : BitString n → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε)
    (hgap : ε ≤ expectVal ν f - expectVal (uniformBitString n) f) :
    let m : ℕ := Nat.ceil (2 / ε)
    ∃ k ∈ Finset.Icc 1 m,
      let f' : BitString n → ℝ := fun x ↦ if (k : ℝ) / m ≤ f x then 1 else 0
      (∀ x, f' x = 0 ∨ f' x = 1) ∧
      ε / 2 ≤ expectVal ν f' - expectVal (uniformBitString n) f' ∧
      ε ^ 2 / 4 ≤ expectVal ν f' - expectVal (uniformBitString n) f' := by
  intro m
  have hm_pos : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hm_posR : (0 : ℝ) < m := by exact_mod_cast hm_pos
  have hinv_le : (m : ℝ)⁻¹ ≤ ε / 2 := by
    have hceil : 2 / ε ≤ m := Nat.le_ceil (2 / ε)
    rw [inv_le_iff_one_le_mul₀ hm_posR]
    have hmul := (div_le_iff₀ hε).mp hceil
    linarith
  let f₀ : BitString n → ℝ :=
    fun x ↦ (∑ k ∈ Finset.Icc 1 m, if (k : ℝ) / m ≤ f x then (1 : ℝ) else 0) / m
  have hf₀_bounds (x : BitString n) : f x - (m : ℝ)⁻¹ < f₀ x ∧ f₀ x ≤ f x :=
    sum_threshold_eq_floor_div hm_pos (hf x).1 (hf x).2
  have hgap₀ : ε / 2 ≤ expectVal ν f₀ - expectVal (uniformBitString n) f₀ := by
    have hν : expectVal ν f - (m : ℝ)⁻¹ ≤ expectVal ν f₀ := by
      have hmono := expectVal_mono ν fun x ↦ (hf₀_bounds x).1.le
      rw [expectVal_sub, expectVal_const] at hmono
      exact hmono
    have hU : expectVal (uniformBitString n) f₀ ≤ expectVal (uniformBitString n) f :=
      expectVal_mono (uniformBitString n) fun x ↦ (hf₀_bounds x).2
    linarith
  let g (k : ℕ) : BitString n → ℝ := fun x ↦ if (k : ℝ) / m ≤ f x then 1 else 0
  have havg : (∑ k ∈ Finset.Icc 1 m,
      (expectVal ν (g k) - expectVal (uniformBitString n) (g k))) / m =
      expectVal ν f₀ - expectVal (uniformBitString n) f₀ := by
    have hexp (μ : PMF (BitString n)) :
        expectVal μ f₀ = (∑ k ∈ Finset.Icc 1 m, expectVal μ (g k)) / m := by
      simp only [expectVal_eq_sum, f₀, g]
      have hrew : ∑ x : BitString n,
          (μ x).toReal * ((∑ k ∈ Finset.Icc 1 m, if (k : ℝ) / m ≤ f x then (1 : ℝ) else 0) / m) =
          (∑ x : BitString n, ∑ k ∈ Finset.Icc 1 m,
            (μ x).toReal * (if (k : ℝ) / m ≤ f x then (1 : ℝ) else 0)) / m := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← mul_div_assoc, Finset.mul_sum]
      rw [hrew]
      congr 1
      exact Finset.sum_comm
    rw [hexp ν, hexp (uniformBitString n), ← sub_div, ← Finset.sum_sub_distrib]
  have hsum_ge : (m : ℝ) * (ε / 2) ≤
      ∑ k ∈ Finset.Icc 1 m, (expectVal ν (g k) - expectVal (uniformBitString n) (g k)) := by
    rw [← havg, le_div_iff₀ hm_posR, mul_comm] at hgap₀
    exact hgap₀
  have hne : (Finset.Icc 1 m).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm_pos⟩⟩
  by_contra hall
  push Not at hall
  have hε_le_one : ε ≤ 1 := by
    have h1 := (expectVal_mem_Icc ν hf).2
    have h2 := (expectVal_mem_Icc (uniformBitString n) hf).1
    linarith
  have hlt_all : ∀ k ∈ Finset.Icc 1 m,
      expectVal ν (g k) - expectVal (uniformBitString n) (g k) < ε / 2 := by
    intro k hk
    have hbin_k : ∀ x, g k x = 0 ∨ g k x = 1 := fun x ↦ by
      dsimp only [g]; split_ifs <;> simp
    by_contra hge
    push Not at hge
    have hsq : ε ^ 2 / 4 ≤ ε / 2 := by nlinarith
    exact hall k hk ⟨hbin_k, hge, hsq.trans hge⟩
  have hsum_lt :
      ∑ k ∈ Finset.Icc 1 m, (expectVal ν (g k) - expectVal (uniformBitString n) (g k)) <
      ∑ _k ∈ Finset.Icc 1 m, (ε / 2) :=
    Finset.sum_lt_sum_of_nonempty hne hlt_all
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hsum_lt
  linarith

end Papers.arxiv_2011_12173
