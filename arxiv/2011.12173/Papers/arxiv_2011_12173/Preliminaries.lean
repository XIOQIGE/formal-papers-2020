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

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.Concentration
public import CslibFrontier.Probability.Divergence
public import CslibFrontier.Probability.Entropy
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries: Distributions, Entropies, TV Duality, Hoeffding Bounds, and MAXCUT

This module formalizes the foundational notation and Section 2–3.1 results of
Daniel Stilck França and Raul Garcia-Patron, *A game of quantum advantage: linking verification
and simulation* (`arXiv:2011.12173`, `main.tex` L342–348, L436–500):

## Main definitions

* `Papers.arxiv_2011_12173.BitString`: binary strings `{0, 1}^n` modeled as `Fin n → Bool`.
* `Papers.arxiv_2011_12173.uniformBitString`: the uniform distribution `𝒰` on `{0, 1}^n`.
* `Papers.arxiv_2011_12173.expectVal`: finite expectation `𝔼_μ(f) = ∑ x, μ(x) f(x)`.
* `Papers.arxiv_2011_12173.klNats`, `klBits`: classical relative entropy in nats and bits.
* `Papers.arxiv_2011_12173.renyiEntropy`, `renyiTwoEntropy`: α-Rényi and 2-Rényi entropies.
* `Papers.arxiv_2011_12173.maxCutFn`: normalized MAXCUT objective `f_G` (Example 2.1).

## Main results

* `tvDist_eq_indicator_diff`, `tvDist_eq_sSup_expectVal_sub`: dual formulation of total variation
  distance (with the sharp factor `1`, plus `not_tvDist_eq_two_mul_indicator_diff` documenting the
  factor-of-2 typo in `main.tex` L447, L456).
* `hoeffding_distinguish_cert`, `geom_tail_union_bound`: Hoeffding empirical estimation and
  multi-round geometric union bound (`main.tex` L464–485).
* `renyiEntropy_le_shannon`, `renyiTwoEntropy_le_shannon`, `shannon_le_numQubits`: entropy chain
  `S_α(ν) ≤ S(ν) ≤ n` (`main.tex` L499), plus `not_literal_renyi_le_shannon` for the literal
  `-α / (α - 1)` prefactor in `main.tex` L494.
* `maxCutFn_mem_Icc`: normalization `0 ≤ f_G(x) ≤ 1` for Example 2.1 (`main.tex` L345).
-/

public section

namespace Papers.arxiv_2011_12173

open Finset Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators

/-! ### Bitstrings, expectations, and uniform distribution -/

/-- Binary strings `{0, 1}^n` on `n` bits. -/
abbrev BitString (n : ℕ) : Type := Fin n → Bool

/-- The uniform probability distribution `𝒰` on `{0, 1}^n`. -/
@[expose] noncomputable def uniformBitString (n : ℕ) : PMF (BitString n) :=
  PMF.uniformOfFintype (BitString n)

/-- Finite expectation `𝔼_μ(f) = ∑ x, μ(x) * f(x)` for a `PMF` on a finite type. -/
@[expose] noncomputable def expectVal {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ) : ℝ :=
  ∑ x : α, (μ x).toReal * f x

/-- Finite-sum formula for `expectVal`. -/
theorem expectVal_eq_sum {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ) :
    expectVal μ f = ∑ x : α, (μ x).toReal * f x :=
  rfl

/-- The cardinality of `{0, 1}^n` is `2^n`. -/
theorem card_bitString (n : ℕ) : Fintype.card (BitString n) = 2 ^ n := by
  simp [BitString]

/-- Every bitstring has uniform probability `(2^n)⁻¹`. -/
theorem uniformBitString_toReal (n : ℕ) (x : BitString n) :
    (uniformBitString n x).toReal = ((2 : ℝ) ^ n)⁻¹ := by
  simp [uniformBitString, PMF.uniformOfFintype_apply]

/-- Expectation under the uniform distribution on `{0, 1}^n`. -/
theorem expectVal_uniformBitString (n : ℕ) (f : BitString n → ℝ) :
    expectVal (uniformBitString n) f = (∑ x : BitString n, f x) / (2 : ℝ) ^ n := by
  simp only [expectVal, uniformBitString_toReal, ← Finset.mul_sum, div_eq_inv_mul]

/-- Expectation is linear under subtraction. -/
theorem expectVal_sub {α : Type*} [Fintype α] (μ : PMF α) (f g : α → ℝ) :
    expectVal μ (fun x ↦ f x - g x) = expectVal μ f - expectVal μ g := by
  simp only [expectVal, mul_sub, Finset.sum_sub_distrib]

/-- Expectation of a constant function equals that constant. -/
theorem expectVal_const {α : Type*} [Fintype α] (μ : PMF α) (c : ℝ) :
    expectVal μ (fun _ ↦ c) = c := by
  simp only [expectVal, ← Finset.sum_mul, PMF.sum_toReal, one_mul]

/-- Expectation of `1 - f` equals `1 - 𝔼_μ(f)`. -/
theorem expectVal_one_sub {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ) :
    expectVal μ (fun x ↦ 1 - f x) = 1 - expectVal μ f := by
  rw [expectVal_sub, expectVal_const]

/-- Expectation is monotone in the integrand. -/
theorem expectVal_mono {α : Type*} [Fintype α] (μ : PMF α) {f g : α → ℝ}
    (hfg : ∀ x, f x ≤ g x) : expectVal μ f ≤ expectVal μ g :=
  Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hfg x) ENNReal.toReal_nonneg

/-- Expectation of a `[0, 1]`-valued function lies in `[0, 1]`. -/
theorem expectVal_mem_Icc {α : Type*} [Fintype α] (μ : PMF α) {f : α → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) : expectVal μ f ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (hf x).1
  · calc expectVal μ f ≤ expectVal μ (fun _ ↦ 1) := expectVal_mono μ fun x ↦ (hf x).2
      _ = 1 := expectVal_const μ 1

/-- Expectation of the indicator of a finite set `L` equals its total mass `∑ x ∈ L, μ(x)`. -/
theorem expectVal_indicator {α : Type*} [Fintype α] [DecidableEq α] (μ : PMF α) (L : Finset α) :
    expectVal μ (fun x ↦ if x ∈ L then (1 : ℝ) else 0) = ∑ x ∈ L, (μ x).toReal := by
  simp only [expectVal, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]

/-! ### Total variation distance dual formulation (`main.tex` L440–461) -/

/-- For any function `f : α → [0, 1]`, the difference of expectations is bounded by the total
variation distance `dist μ ν = (1/2) ∑ |μ(x) - ν(x)|`. -/
theorem expectVal_sub_le_tvDist {α : Type*} [Fintype α] (μ ν : PMF α) {f : α → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    expectVal μ f - expectVal ν f ≤ dist μ ν := by
  classical
  have hsum_zero : ∑ x : α, ((μ x).toReal - (ν x).toReal) = 0 := by
    rw [Finset.sum_sub_distrib, PMF.sum_toReal, PMF.sum_toReal, sub_self]
  let S : Finset α := Finset.univ.filter fun x ↦ (ν x).toReal ≤ (μ x).toReal
  have hpos_neg : ∑ x ∈ S, ((μ x).toReal - (ν x).toReal) =
      -∑ x ∈ Sᶜ, ((μ x).toReal - (ν x).toReal) := by
    have hsplit := (Finset.sum_add_sum_compl S (fun x ↦ (μ x).toReal - (ν x).toReal)).trans
      hsum_zero
    linarith
  have hdist_eq : dist μ ν = ∑ x ∈ S, ((μ x).toReal - (ν x).toReal) := by
    rw [PMF.dist_eq, ← Finset.sum_add_sum_compl S (fun x ↦ |(μ x).toReal - (ν x).toReal|)]
    have h1 : ∑ x ∈ S, |(μ x).toReal - (ν x).toReal| = ∑ x ∈ S, ((μ x).toReal - (ν x).toReal) :=
      Finset.sum_congr rfl fun x hx ↦
        abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hx).2)
    have h2 : ∑ x ∈ Sᶜ, |(μ x).toReal - (ν x).toReal| =
        -∑ x ∈ Sᶜ, ((μ x).toReal - (ν x).toReal) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hlt : (μ x).toReal < (ν x).toReal := by
        simpa only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
          not_le] using hx
      rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
    rw [h1, h2, ← hpos_neg]
    ring
  rw [hdist_eq]
  have hdiff : expectVal μ f - expectVal ν f = ∑ x : α, ((μ x).toReal - (ν x).toReal) * f x := by
    simp only [expectVal, ← Finset.sum_sub_distrib, sub_mul]
  rw [hdiff, ← Finset.sum_add_sum_compl S]
  have hS : ∑ x ∈ S, ((μ x).toReal - (ν x).toReal) * f x ≤
      ∑ x ∈ S, ((μ x).toReal - (ν x).toReal) := by
    refine Finset.sum_le_sum fun x hx ↦ ?_
    have hnn : 0 ≤ (μ x).toReal - (ν x).toReal := sub_nonneg.mpr (Finset.mem_filter.mp hx).2
    nlinarith [(hf x).2]
  have hSc : ∑ x ∈ Sᶜ, ((μ x).toReal - (ν x).toReal) * f x ≤ 0 := by
    refine Finset.sum_nonpos fun x hx ↦ ?_
    have hlt : (μ x).toReal < (ν x).toReal := by
      simpa only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
        not_le] using hx
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlt.le) (hf x).1
  linarith

/-- Symmetric absolute expectation bound: `|𝔼_μ(f) - 𝔼_ν(f)| ≤ dist μ ν` for `f : α → [0, 1]`. -/
theorem abs_expectVal_sub_le_tvDist {α : Type*} [Fintype α] (μ ν : PMF α) {f : α → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    |expectVal μ f - expectVal ν f| ≤ dist μ ν := by
  rw [abs_le]
  refine ⟨?_, expectVal_sub_le_tvDist μ ν hf⟩
  have h := expectVal_sub_le_tvDist ν μ hf
  rw [dist_comm] at h
  linarith

/-- The optimal distinguishing set `S = {x | ν(x) ≤ μ(x)}` attains the total variation distance
`dist μ ν = 𝔼_μ(χ_S) - 𝔼_ν(χ_S)` (repaired factor `1` vs. factor `2` in `main.tex` L456). -/
theorem tvDist_eq_indicator_diff {α : Type*} [Fintype α] [DecidableEq α] (μ ν : PMF α) :
    let S : Finset α := Finset.univ.filter fun x ↦ (ν x).toReal ≤ (μ x).toReal
    dist μ ν = expectVal μ (fun x ↦ if x ∈ S then (1 : ℝ) else 0) -
      expectVal ν (fun x ↦ if x ∈ S then (1 : ℝ) else 0) := by
  intro S
  rw [expectVal_indicator, expectVal_indicator, ← Finset.sum_sub_distrib]
  have hsum_zero : ∑ x : α, ((μ x).toReal - (ν x).toReal) = 0 := by
    rw [Finset.sum_sub_distrib, PMF.sum_toReal, PMF.sum_toReal, sub_self]
  have hpos_neg : ∑ x ∈ S, ((μ x).toReal - (ν x).toReal) =
      -∑ x ∈ Sᶜ, ((μ x).toReal - (ν x).toReal) := by
    have hsplit := (Finset.sum_add_sum_compl S (fun x ↦ (μ x).toReal - (ν x).toReal)).trans
      hsum_zero
    linarith
  rw [PMF.dist_eq, ← Finset.sum_add_sum_compl S (fun x ↦ |(μ x).toReal - (ν x).toReal|)]
  have h1 : ∑ x ∈ S, |(μ x).toReal - (ν x).toReal| = ∑ x ∈ S, ((μ x).toReal - (ν x).toReal) :=
    Finset.sum_congr rfl fun x hx ↦
      abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hx).2)
  have h2 : ∑ x ∈ Sᶜ, |(μ x).toReal - (ν x).toReal| =
      -∑ x ∈ Sᶜ, ((μ x).toReal - (ν x).toReal) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hlt : (μ x).toReal < (ν x).toReal := by
      simpa only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
        not_le] using hx
    rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
  rw [h1, h2, ← hpos_neg]
  ring

/-- Dual variational characterization of total variation distance (`main.tex` L447 with the sharp
factor `1`): `dist μ ν = sup_{f : α → [0, 1]} (𝔼_μ(f) - 𝔼_ν(f))`. -/
theorem tvDist_eq_sSup_expectVal_sub {α : Type*} [Fintype α] (μ ν : PMF α) :
    dist μ ν = sSup {r : ℝ | ∃ f : α → ℝ, (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧
      r = expectVal μ f - expectVal ν f} := by
  classical
  let S : Finset α := Finset.univ.filter fun x ↦ (ν x).toReal ≤ (μ x).toReal
  let χ : α → ℝ := fun x ↦ if x ∈ S then 1 else 0
  have hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
    by_cases hx : x ∈ S <;> simp [χ, hx]
  have hmem : dist μ ν ∈ {r : ℝ | ∃ f : α → ℝ, (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧
      r = expectVal μ f - expectVal ν f} :=
    ⟨χ, hχ, tvDist_eq_indicator_diff μ ν⟩
  have hbdd : BddAbove {r : ℝ | ∃ f : α → ℝ, (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧
      r = expectVal μ f - expectVal ν f} :=
    ⟨dist μ ν, by rintro r ⟨f, hf, rfl⟩; exact expectVal_sub_le_tvDist μ ν hf⟩
  exact le_antisymm (le_csSup hbdd hmem) (csSup_le ⟨dist μ ν, hmem⟩ fun r ⟨f, hf, hr⟩ ↦
    hr ▸ expectVal_sub_le_tvDist μ ν hf)

/-- If no `[0, 1]`-valued test function distinguishes `μ` from `ν` by at least `ε`, then
`dist μ ν ≤ ε` (`main.tex` L530). -/
theorem tvDist_le_of_forall_expectVal_sub_lt {α : Type*} [Fintype α] (μ ν : PMF α) {ε : ℝ}
    (h : ∀ f : α → ℝ, (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) → expectVal μ f - expectVal ν f < ε) :
    dist μ ν ≤ ε := by
  classical
  let S : Finset α := Finset.univ.filter fun x ↦ (ν x).toReal ≤ (μ x).toReal
  have hχ : ∀ x, (if x ∈ S then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by
    by_cases hx : x ∈ S <;> simp [hx]
  rw [tvDist_eq_indicator_diff μ ν]
  exact (h _ hχ).le

/-- Counterexample to the literal factor-of-2 equations in `main.tex` L447 and L456:
for point masses `δ₀` and `δ₁` on `BitString 1`, `dist δ₀ δ₁ = 1` whereas
`2 * (𝔼_{δ₀}(χ_S) - 𝔼_{δ₁}(χ_S)) = 2 ≠ 1`. -/
theorem not_tvDist_eq_two_mul_indicator_diff :
    ∃ (μ ν : PMF (BitString 1)),
      let S : Finset (BitString 1) := Finset.univ.filter fun x ↦ (ν x).toReal ≤ (μ x).toReal
      dist μ ν ≠ 2 * (expectVal μ (fun x ↦ if x ∈ S then (1 : ℝ) else 0) -
        expectVal ν (fun x ↦ if x ∈ S then (1 : ℝ) else 0)) := by
  let x₀ : BitString 1 := fun _ ↦ false
  let x₁ : BitString 1 := fun _ ↦ true
  refine ⟨PMF.pure x₀, PMF.pure x₁, ?_⟩
  intro S hEq
  have htv := tvDist_eq_indicator_diff (PMF.pure x₀) (PMF.pure x₁)
  have hpos : dist (PMF.pure x₀) (PMF.pure x₁) = 1 := by
    apply PMF.dist_eq_one_of_disjoint_support
    rw [PMF.support_pure, PMF.support_pure, Set.disjoint_singleton]
    intro h
    have h0 := congrFun h 0
    simp [x₀, x₁] at h0
  change dist (PMF.pure x₀) (PMF.pure x₁) =
    expectVal (PMF.pure x₀) (fun x ↦ if x ∈ S then (1 : ℝ) else 0) -
    expectVal (PMF.pure x₁) (fun x ↦ if x ∈ S then (1 : ℝ) else 0) at htv
  linarith

/-! ### Hoeffding sample certification and geometric union bound (`main.tex` L463–485) -/

/-- Empirical average of `f` over `s` samples `ω : Fin s → α`. -/
@[expose] noncomputable def empiricalMean {α : Type*} {s : ℕ} (f : α → ℝ) (ω : Fin s → α) : ℝ :=
  (∑ j : Fin s, f (ω j)) / s

/-- Deterministic triangle-inequality certification step (`main.tex` L472–479):
if empirical means of `f : α → [0, 1]` are within `ε / 2` of true expectations and differ by
at least `2 ε`, then `|𝔼_μ(f) - 𝔼_ν(f)| ≥ ε` and hence `dist μ ν ≥ ε`. -/
theorem tvDist_ge_of_empirical_gap {α : Type*} [Fintype α] {s : ℕ}
    (μ ν : PMF α) {f : α → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    {X Y : Fin s → α} {ε : ℝ}
    (hX : |empiricalMean f X - expectVal μ f| ≤ ε / 2)
    (hY : |empiricalMean f Y - expectVal ν f| ≤ ε / 2)
    (hgap : 2 * ε ≤ |empiricalMean f Y - empiricalMean f X|) :
    ε ≤ |expectVal μ f - expectVal ν f| ∧ ε ≤ dist μ ν := by
  have htri : |empiricalMean f Y - empiricalMean f X| ≤
      |empiricalMean f Y - expectVal ν f| + |expectVal μ f - expectVal ν f| +
      |empiricalMean f X - expectVal μ f| := by
    have h1 : empiricalMean f Y - empiricalMean f X =
        (empiricalMean f Y - expectVal ν f) - (expectVal μ f - expectVal ν f) -
        (empiricalMean f X - expectVal μ f) := by ring
    rw [h1]
    calc |(empiricalMean f Y - expectVal ν f) - (expectVal μ f - expectVal ν f) -
            (empiricalMean f X - expectVal μ f)|
        ≤ |(empiricalMean f Y - expectVal ν f) - (expectVal μ f - expectVal ν f)| +
          |empiricalMean f X - expectVal μ f| := abs_sub _ _
      _ ≤ (|empiricalMean f Y - expectVal ν f| + |expectVal μ f - expectVal ν f|) +
          |empiricalMean f X - expectVal μ f| := by gcongr; exact abs_sub _ _
  have hexp : ε ≤ |expectVal μ f - expectVal ν f| := by linarith
  exact ⟨hexp, hexp.trans (abs_expectVal_sub_le_tvDist μ ν hf)⟩

/-- Hoeffding tail bound for estimating `𝔼_μ(f)` within `ε / 2` using `s` i.i.d. samples of a
`[0, 1]`-valued function `f` (`main.tex` L464–470): if `s ≥ 8 ε⁻² log(4 / δ)`, the deviation
probability is at most `δ / 2`. -/
theorem hoeffding_empiricalMean_le {α : Type*} [Fintype α] (μ : PMF α)
    {f : α → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {s : ℕ}
    (hs : 8 * Real.log (4 / δ) / ε ^ 2 ≤ s) :
    (PMF.pi fun _ : Fin s ↦ μ).toOuterMeasure
      {ω | ε / 2 ≤ |empiricalMean f ω - expectVal μ f|} ≤ ENNReal.ofReal (δ / 2) := by
  have hbound : ∀ x, |f x| ≤ 1 := fun x ↦ abs_le.mpr ⟨by linarith [(hf x).1], (hf x).2⟩
  have hhoeff := PMF.pi_abs_sum_div_sub_sum_mul_ge_le (m := s) μ f hbound (γ := ε / 2)
    (by positivity)
  refine hhoeff.trans (ENNReal.ofReal_le_ofReal ?_)
  have hexp_arg : -(s * (ε / 2) ^ 2) / 2 ≤ Real.log (δ / 4) := by
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    have h1 : 8 * Real.log (4 / δ) ≤ s * ε ^ 2 := (div_le_iff₀ hε2).mp hs
    have hlog : Real.log (δ / 4) = -Real.log (4 / δ) := by
      rw [← Real.log_inv, inv_div]
    linarith
  calc 2 * Real.exp (-(s * (ε / 2) ^ 2) / 2)
      ≤ 2 * Real.exp (Real.log (δ / 4)) := by gcongr
    _ = 2 * (δ / 4) := by rw [Real.exp_log (by positivity)]
    _ = δ / 2 := by ring

/-- Multi-round geometric union bound (`main.tex` L483–485): for `0 ≤ δ < 1`,
`∑_{t=1}^T δ^t ≤ δ / (1 - δ)` (and `≤ (3 / 2) δ` for `δ ≤ 1 / 3`). -/
theorem geom_tail_union_bound {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, δ ^ t ≤ δ / (1 - δ) := by
  have h1m : 0 < 1 - δ := sub_pos.mpr hδ1
  have hsum : ∑ t ∈ Finset.Icc 1 T, δ ^ t = δ * ∑ k ∈ Finset.range T, δ ^ k := by
    induction T with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih, Finset.sum_range_succ, mul_add, pow_succ']
  rw [hsum, geom_sum_eq (ne_of_lt hδ1)]
  have hpow : 0 ≤ δ ^ T := pow_nonneg hδ0 T
  have hneg : (δ ^ T - 1) / (δ - 1) = (1 - δ ^ T) / (1 - δ) := by
    have hne1 : δ - 1 ≠ 0 := by linarith
    have hne2 : 1 - δ ≠ 0 := h1m.ne'
    field_simp [hne1, hne2]
    ring
  rw [hneg, mul_div_assoc', div_le_div_iff_of_pos_right h1m]
  nlinarith

/-! ### Classical relative entropy, Shannon entropy, and Rényi entropies (`main.tex` L487–500) -/

/-- Classical relative entropy (KL divergence) in nats for finite distributions with compatible
supports: `∑ x, ν(x) * log(ν(x) / μ(x))`. -/
@[expose] noncomputable def klNats {α : Type*} [Fintype α] (ν μ : PMF α) : ℝ :=
  ∑ x : α, (ν x).toReal * Real.log ((ν x).toReal / (μ x).toReal)

/-- Finite-sum formula for `klNats`. -/
theorem klNats_eq_sum {α : Type*} [Fintype α] (ν μ : PMF α) :
    klNats ν μ = ∑ x : α, (ν x).toReal * Real.log ((ν x).toReal / (μ x).toReal) :=
  rfl

/-- Classical relative entropy (KL divergence) in bits (`log₂`): `klNats ν μ / log 2`. -/
@[expose] noncomputable def klBits {α : Type*} [Fintype α] (ν μ : PMF α) : ℝ :=
  klNats ν μ / Real.log 2

/-- Change-of-base formula `klBits ν μ = klNats ν μ / Real.log 2`. -/
theorem klBits_eq_div_log_two {α : Type*} [Fintype α] (ν μ : PMF α) :
    klBits ν μ = klNats ν μ / Real.log 2 :=
  rfl

/-- Classical `α`-Rényi entropy in bits for `α > 1`:
`S_α(ν) = -(1 / (α - 1)) * log₂(∑ x, ν(x)^α)` (the standard definition matching `main.tex` L1030
for `α = 2` and `main.tex` L499 `S_α(ν) ≤ S(ν) ≤ n`). -/
@[expose] noncomputable def renyiEntropy {β : Type*} [Fintype β] (α : ℝ) (ν : PMF β) : ℝ :=
  -(1 / (α - 1)) * Real.logb 2 (∑ x : β, (ν x).toReal ^ α)

/-- Classical `2`-Rényi (collision) entropy in bits (`main.tex` L1030):
`S₂(ν) = -log₂(∑ x, ν(x)²)`. -/
@[expose] noncomputable def renyiTwoEntropy {β : Type*} [Fintype β] (ν : PMF β) : ℝ :=
  -Real.logb 2 (∑ x : β, (ν x).toReal ^ 2)

/-- Collision-probability formula `renyiTwoEntropy ν = -log₂(∑ x, ν(x)²)`. -/
theorem renyiTwoEntropy_eq_neg_logb {β : Type*} [Fintype β] (ν : PMF β) :
    renyiTwoEntropy ν = -Real.logb 2 (∑ x : β, (ν x).toReal ^ 2) :=
  rfl

/-- `renyiEntropy 2 ν` agrees with `renyiTwoEntropy ν`. -/
theorem renyiEntropy_two {β : Type*} [Fintype β] (ν : PMF β) :
    renyiEntropy 2 ν = renyiTwoEntropy ν := by
  simp only [renyiEntropy, renyiTwoEntropy]
  have hsq : ∀ x : β, (ν x).toReal ^ (2 : ℝ) = (ν x).toReal ^ (2 : ℕ) := fun x ↦
    Real.rpow_two (ν x).toReal
  simp only [hsq]
  norm_num

/-- Nonnegativity of `klNats` (Gibbs' inequality) when `ν.support ⊆ μ.support`. -/
theorem klNats_nonneg {α : Type*} [Fintype α] {ν μ : PMF α} (h : ν.support ⊆ μ.support) :
    0 ≤ klNats ν μ :=
  PMF.sum_mul_log_div_nonneg h

/-- Nonnegativity of `klBits` when `ν.support ⊆ μ.support`. -/
theorem klBits_nonneg {α : Type*} [Fintype α] {ν μ : PMF α} (h : ν.support ⊆ μ.support) :
    0 ≤ klBits ν μ :=
  div_nonneg (klNats_nonneg h) (Real.log_pos (by norm_num)).le

/-- `klBits ν μ = 0` iff `ν = μ` (when `ν.support ⊆ μ.support`). -/
theorem klBits_eq_zero_iff {α : Type*} [Fintype α] {ν μ : PMF α} (h : ν.support ⊆ μ.support) :
    klBits ν μ = 0 ↔ ν = μ := by
  rw [klBits, div_eq_zero_iff, or_iff_left (Real.log_pos (by norm_num)).ne']
  exact PMF.sum_mul_log_div_eq_zero_iff h

/-- Pinsker's inequality in nats: `2 * (dist ν μ)² ≤ klNats ν μ`. -/
theorem two_mul_tvDist_sq_le_klNats {α : Type*} [Fintype α] {ν μ : PMF α}
    (h : ν.support ⊆ μ.support) : 2 * dist ν μ ^ 2 ≤ klNats ν μ :=
  PMF.two_mul_dist_sq_le_sum_mul_log_div h

/-- Pinsker's inequality in bits (`main.tex` L595): `dist μ ν ≤ √(2 * klBits ν μ)`. -/
theorem tvDist_le_sqrt_two_mul_klBits {α : Type*} [Fintype α] {ν μ : PMF α}
    (h : ν.support ⊆ μ.support) : dist μ ν ≤ Real.sqrt (2 * klBits ν μ) := by
  rw [dist_comm]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2
      _ = 1 := Real.log_exp 1
  have hpin := two_mul_tvDist_sq_le_klNats h
  have hsq : dist ν μ ^ 2 ≤ 2 * klBits ν μ := by
    rw [klBits, mul_div_assoc', le_div_iff₀ hlog2_pos]
    have hnn : 0 ≤ dist ν μ ^ 2 := sq_nonneg _
    nlinarith
  exact Real.le_sqrt_of_sq_le hsq

/-- Relation between Shannon entropy and relative entropy to the uniform distribution on
`{0, 1}^n`: `klBits ν 𝒰 = n - S(ν)`. -/
theorem klBits_uniformBitString (n : ℕ) (ν : PMF (BitString n)) :
    klBits ν (uniformBitString n) = (n : ℝ) - PMF.entropy ν := by
  let : MeasurableSpace (BitString n) := ⊤
  have : MeasurableSingletonClass (BitString n) := ⟨fun _ ↦ trivial⟩
  have h := PMF.entropy_eq_logb_card_sub_klDiv ν
  rw [card_bitString, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one] at h
  have hsupp : ν.support ⊆ (PMF.uniformOfFintype (BitString n)).support := fun x _ ↦ by
    simp [PMF.mem_support_iff]
  have hkl : (InformationTheory.klDiv ν.toMeasure
      (PMF.uniformOfFintype (BitString n)).toMeasure).toReal /
      Real.log 2 = klBits ν (uniformBitString n) := by
    rw [PMF.toReal_klDiv_toMeasure hsupp, klBits, klNats, uniformBitString]
  rw [hkl] at h
  linarith

/-- Upper bound `S(ν) ≤ n` on the Shannon entropy of a distribution on `{0, 1}^n`
(`main.tex` L499). -/
theorem shannon_le_numQubits (n : ℕ) (ν : PMF (BitString n)) :
    PMF.entropy ν ≤ n := by
  have hsupp : ν.support ⊆ (uniformBitString n).support := fun x _ ↦ by
    simp [uniformBitString, PMF.mem_support_iff]
  have hnn := klBits_nonneg hsupp
  rw [klBits_uniformBitString] at hnn
  linarith

/-- Monotonicity `S_α(ν) ≤ S(ν)` for all `α > 1` (`main.tex` L499). -/
theorem renyiEntropy_le_shannon {β : Type*} [Fintype β] {α : ℝ} (hα : 1 < α) (ν : PMF β) :
    renyiEntropy α ν ≤ PMF.entropy ν := by
  have hαm : 0 < α - 1 := sub_pos.mpr hα
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let s : Finset β := Finset.univ.filter fun x ↦ 0 < (ν x).toReal
  have hs_sum : ∑ x ∈ s, (ν x).toReal = 1 := by
    rw [← PMF.sum_toReal ν]
    refine Finset.sum_subset (Finset.subset_univ s) fun x _ hx ↦ ?_
    have hle : (ν x).toReal ≤ 0 := by
      simpa only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using hx
    exact le_antisymm hle ENNReal.toReal_nonneg
  have hsum_eq : ∑ x : β, (ν x).toReal ^ α =
      ∑ x ∈ s, (ν x).toReal * (ν x).toReal ^ (α - 1) := by
    rw [← Finset.sum_subset (Finset.subset_univ s) (fun x _ hx ↦ ?_)]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hpos : 0 < (ν x).toReal := (Finset.mem_filter.mp hx).2
      rw [← Real.rpow_one_add' hpos.le (by linarith : 1 + (α - 1) ≠ 0)]
      ring_nf
    · have hzero : (ν x).toReal = 0 := le_antisymm (by
        simpa only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using hx)
        ENNReal.toReal_nonneg
      rw [hzero, Real.zero_rpow (by linarith)]
  let C : ℝ := ∑ x : β, (ν x).toReal ^ α
  have hC_pos : 0 < C := by
    obtain ⟨x₀, hx₀⟩ := ν.support_nonempty
    have hx₀_pos : 0 < (ν x₀).toReal := ENNReal.toReal_pos hx₀ (PMF.apply_ne_top _ _)
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos hx₀_pos α)
      (Finset.single_le_sum (f := fun x ↦ (ν x).toReal ^ α)
        (fun x _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg α) (Finset.mem_univ x₀))
  have hlog_le : ∑ x ∈ s, (ν x).toReal * Real.log ((ν x).toReal ^ (α - 1) / C) ≤ 0 := by
    calc ∑ x ∈ s, (ν x).toReal * Real.log ((ν x).toReal ^ (α - 1) / C)
        ≤ ∑ x ∈ s, (ν x).toReal * ((ν x).toReal ^ (α - 1) / C - 1) := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          have hpos : 0 < (ν x).toReal := (Finset.mem_filter.mp hx).2
          exact mul_le_mul_of_nonneg_left
            (Real.log_le_sub_one_of_pos (div_pos (Real.rpow_pos_of_pos hpos _) hC_pos)) hpos.le
      _ = (∑ x ∈ s, (ν x).toReal * (ν x).toReal ^ (α - 1)) / C - ∑ x ∈ s, (ν x).toReal := by
          simp only [mul_sub, mul_one, Finset.sum_sub_distrib, mul_div_assoc, Finset.sum_div]
      _ = C / C - 1 := by rw [← hsum_eq, hs_sum]
      _ = 0 := by rw [div_self hC_pos.ne', sub_self]
  have hstep : -Real.log C ≤ (α - 1) * ∑ x : β, Real.negMulLog (ν x).toReal := by
    have hexp : ∑ x ∈ s, (ν x).toReal * Real.log ((ν x).toReal ^ (α - 1) / C) =
        -(α - 1) * (∑ x ∈ s, Real.negMulLog (ν x).toReal) - Real.log C := by
      have hterm (x : β) (hx : x ∈ s) :
          (ν x).toReal * Real.log ((ν x).toReal ^ (α - 1) / C) =
          -(α - 1) * Real.negMulLog (ν x).toReal - (ν x).toReal * Real.log C := by
        have hpos : 0 < (ν x).toReal := (Finset.mem_filter.mp hx).2
        rw [Real.log_div (Real.rpow_pos_of_pos hpos _).ne' hC_pos.ne',
          Real.log_rpow hpos, Real.negMulLog]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, hs_sum, one_mul]
    have hsum_ent : ∑ x ∈ s, Real.negMulLog (ν x).toReal =
        ∑ x : β, Real.negMulLog (ν x).toReal := by
      refine Finset.sum_subset (Finset.subset_univ s) fun x _ hx ↦ ?_
      have hzero : (ν x).toReal = 0 := le_antisymm (by
        simpa only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using hx)
        ENNReal.toReal_nonneg
      simp [hzero]
    rw [hexp, hsum_ent] at hlog_le
    linarith
  rw [renyiEntropy, PMF.entropy_eq_sum, Real.logb]
  have hdiv : -(1 / (α - 1)) * (Real.log C / Real.log 2) =
      (-Real.log C) / ((α - 1) * Real.log 2) := by
    field_simp [hαm.ne', hlog2.ne']
  change -(1 / (α - 1)) * (Real.log C / Real.log 2) ≤ _
  rw [hdiv, div_le_div_iff₀ (mul_pos hαm hlog2) hlog2]
  nlinarith

/-- Specialization to `α = 2`: `S₂(ν) ≤ S(ν)` (`main.tex` L1032). -/
theorem renyiTwoEntropy_le_shannon {β : Type*} [Fintype β] (ν : PMF β) :
    renyiTwoEntropy ν ≤ PMF.entropy ν := by
  rw [← renyiEntropy_two]
  exact renyiEntropy_le_shannon (by norm_num) ν

/-- Equivalence `S₂(ν) ≥ n - log₂(c) ↔ ∑ x, ν(x)² ≤ c * 2⁻ⁿ` (`main.tex` L826–829). -/
theorem renyiTwoEntropy_ge_iff_sum_sq_le (n : ℕ) (ν : PMF (BitString n)) {c : ℝ} (hc : 0 < c) :
    (n : ℝ) - Real.logb 2 c ≤ renyiTwoEntropy ν ↔
      ∑ x : BitString n, (ν x).toReal ^ 2 ≤ c * ((2 : ℝ) ^ n)⁻¹ := by
  have hsum_pos : 0 < ∑ x : BitString n, (ν x).toReal ^ 2 := by
    obtain ⟨x₀, hx₀⟩ := ν.support_nonempty
    have hx₀_pos : 0 < (ν x₀).toReal := ENNReal.toReal_pos hx₀ (PMF.apply_ne_top _ _)
    exact lt_of_lt_of_le (sq_pos_of_pos hx₀_pos)
      (Finset.single_le_sum (f := fun x ↦ (ν x).toReal ^ 2)
        (fun x _ ↦ sq_nonneg _) (Finset.mem_univ x₀))
  have hrhs_pos : 0 < c * ((2 : ℝ) ^ n)⁻¹ := by positivity
  rw [renyiTwoEntropy]
  have hlog_rhs : Real.logb 2 (c * ((2 : ℝ) ^ n)⁻¹) = Real.logb 2 c - (n : ℝ) := by
    rw [Real.logb_mul hc.ne' (by positivity), Real.logb_inv, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one, sub_eq_add_neg]
  have hiff : Real.logb 2 (∑ x : BitString n, (ν x).toReal ^ 2) ≤
      Real.logb 2 (c * ((2 : ℝ) ^ n)⁻¹) ↔
      ∑ x : BitString n, (ν x).toReal ^ 2 ≤ c * ((2 : ℝ) ^ n)⁻¹ :=
    Real.logb_le_logb (by norm_num) hsum_pos hrhs_pos
  rw [← hiff, hlog_rhs]
  constructor <;> intro h <;> linarith

/-- Counterexample to the literal `-(α / (α - 1)) * log₂(∑ ν(x)^α)` formula in `main.tex` L494:
on the uniform distribution on `{0, 1}^1` with `α = 2`, the literal formula evaluates to `2`,
violating the claimed bound `S_α(ν) ≤ S(ν) ≤ n = 1` (`main.tex` L499). -/
theorem not_literal_renyi_le_shannon :
    ∃ (α : ℝ) (ν : PMF (BitString 1)), 1 < α ∧
      -(α / (α - 1)) * Real.logb 2 (∑ x : BitString 1, (ν x).toReal ^ α) > PMF.entropy ν := by
  refine ⟨2, uniformBitString 1, by norm_num, ?_⟩
  have hsum : ∑ x : BitString 1, ((uniformBitString 1 x).toReal) ^ (2 : ℝ) = 1 / 2 := by
    simp only [uniformBitString_toReal, pow_one, Finset.sum_const, Finset.card_univ,
      card_bitString, pow_one, nsmul_eq_mul]
    norm_num
  have hent : PMF.entropy (uniformBitString 1) = 1 := by
    have hkl := klBits_uniformBitString 1 (uniformBitString 1)
    have hzero : klBits (uniformBitString 1) (uniformBitString 1) = 0 :=
      (klBits_eq_zero_iff subset_rfl).mpr rfl
    push_cast at hkl
    linarith
  rw [hsum, hent]
  have hlog : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
  rw [hlog]
  norm_num

/-! ### Example 2.1: Normalized MAXCUT function (`main.tex` L342–348) -/

/-- Normalized MAXCUT objective `f_G(x) = (1 / (n Δ)) ∑_{e ∈ E(G)} (1 - δ(x_i, x_j))`
(written as `(1 / (2 n Δ)) ∑_{i, j} 1_{i ∼ j ∧ x_i ≠ x_j}`) for a simple graph `G` on `Fin n`
with degree bound `Δ` (`main.tex` L345). -/
@[expose] noncomputable def maxCutFn {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Δ : ℕ) (x : BitString n) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n, if G.Adj i j ∧ x i ≠ x j then (1 : ℝ) else 0) /
    (2 * (n * Δ : ℝ))

/-- Every cut value satisfies `0 ≤ f_G(x) ≤ 1` when `G` has maximum degree at most `Δ` and
`0 < n * Δ` (`main.tex` L347). -/
theorem maxCutFn_mem_Icc {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {Δ : ℕ} (hdeg : ∀ v : Fin n, G.degree v ≤ Δ) (hnΔ : 0 < n * Δ) (x : BitString n) :
    maxCutFn G Δ x ∈ Set.Icc (0 : ℝ) 1 := by
  have hpos : (0 : ℝ) < 2 * (n * Δ : ℝ) := by
    have h1 : (0 : ℝ) < (n * Δ : ℝ) := by exact_mod_cast hnΔ
    linarith
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
      split_ifs <;> norm_num) hpos.le
  · rw [maxCutFn, div_le_one hpos]
    have hrow (i : Fin n) :
        (∑ j : Fin n, if G.Adj i j ∧ x i ≠ x j then (1 : ℝ) else 0) ≤ Δ := by
      calc (∑ j : Fin n, if G.Adj i j ∧ x i ≠ x j then (1 : ℝ) else 0)
          ≤ ∑ j : Fin n, if G.Adj i j then (1 : ℝ) else 0 :=
            Finset.sum_le_sum fun j _ ↦ by split_ifs <;> simp_all
        _ = (G.degree i : ℝ) := by
            rw [SimpleGraph.degree, Finset.sum_boole]
            congr 1
            congr 1
            ext j
            simp [SimpleGraph.mem_neighborFinset]
        _ ≤ Δ := by exact_mod_cast hdeg i
    calc (∑ i : Fin n, ∑ j : Fin n, if G.Adj i j ∧ x i ≠ x j then (1 : ℝ) else 0)
        ≤ ∑ _i : Fin n, (Δ : ℝ) := Finset.sum_le_sum fun i _ ↦ hrow i
      _ = (n * Δ : ℝ) := by simp
      _ ≤ 2 * (n * Δ : ℝ) := by linarith [show (0 : ℝ) < (n * Δ : ℝ) by exact_mod_cast hnΔ]

end Papers.arxiv_2011_12173
