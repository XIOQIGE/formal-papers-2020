module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Griffiths, Christoph Koch, Matheus
   Secco, "Deviation probabilities for arithmetic progressions and irregular discrete
   structures", arXiv:2012.09280, https://arxiv.org/abs/2012.09280, DOI:
   https://doi.org/10.1214/23-ejp1012. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2012_09280.ApproximationBase

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximation of `D^H(B_m)` by the Degree Martingale (`sec:approx`, `prop:approx`)

Section 5 (`\label{sec:approx}`) of Griffiths–Koch–Secco (`arXiv:2012.09280`), re-exporting
`Papers.«arxiv-2012.09280».ApproximationBase`:

1. **Predictable truncation and finite-`N` tail bound**: increment bound
   `WeightedUniformHypergraph.abs_centeredIncrement_one_le`, predictable truncation
   `truncatedErrorProcess`, and non-asymptotic inequality `approximation_tail_bound_finite`.
2. **Asymptotic approximation (`prop:approx`) and small-$\alpha$ counterexample**:
   `approximation_tail_bound` (with the corrected lower bound
   `c₀ t^{k - 1/2} N^{r - 1/2} ≤ α_N`) and `exists_prop_approx_counterexample_small_alpha`
   showing necessity of the lower bound via the $2$-regular cycle $C_{12q+4}$.

## Main declarations

- `WeightedUniformHypergraph.abs_centeredIncrement_one_le`
- `approximation_tail_bound_finite`
- `approximation_tail_bound`
- `exists_prop_approx_counterexample_small_alpha`

## Source correspondence

`irreg.tex`:
- Sec. 4 (`\label{sec:ellto1}`, `\label{prop:Ysmall}`): re-exported from `ApproximationBase`.
- Sec. 5 (`\label{sec:approx}`, `\label{prop:approx}`):
  `approximation_tail_bound_finite`, `approximation_tail_bound`.

## Formalization notes

- In `irreg.tex` lines 932–938 (`\label{prop:approx}`), Proposition 5.1 omits a lower bound
  `c₀ t^{k - 1/2} N^{r - 1/2} ≤ α_N`. Without this condition, taking the $2$-regular cycle
  $C_{12q+4}$ (`k = r = 2`, `m = 6q + 1`, `α_N = 1 / 5`) yields $\Lambda \equiv 0$ while
  $|D| \ge 1 / 5$ everywhere, falsifying the exponential bound.
  `approximation_tail_bound` includes this lower bound and
  `exists_prop_approx_counterexample_small_alpha` verifies the counterexample.
-/

public section

namespace Papers.arxiv_2012_09280

open Filter MeasureTheory ProbabilityTheory TauCeti
open scoped ENNReal Finset NNReal

private lemma sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (m : ℕ) (f : ℕ → α) :
    ∑ i ∈ Finset.Icc 1 m, f i = ∑ j ∈ Finset.range m, f (j + 1) := by
  refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
  · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_Icc] at hi₁ hi₂; omega
  · intro j hj; rw [Finset.mem_range] at hj
    exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i hi; rw [Finset.mem_Icc] at hi; rw [Nat.sub_add_cancel hi.1]

private lemma orderingPrefix_eq_of_lt {V : Type*} [Fintype V] (i : ℕ)
    {ω₁ ω₂ : VertexOrdering V}
    (h : ∀ j : Fin (Fintype.card V), j.val < i → ω₁.toEquiv j = ω₂.toEquiv j) :
    orderingPrefix ω₁ i = orderingPrefix ω₂ i := by
  ext x; simp only [mem_orderingPrefix_iff]
  exact ⟨fun ⟨j, hj, hx⟩ ↦ ⟨j, hj, (h j hj).symm.trans hx⟩,
    fun ⟨j, hj, hx⟩ ↦ ⟨j, hj, (h j hj).trans hx⟩⟩

section DegreeApprox

namespace WeightedUniformHypergraph

/-- For `1 ≤ r ≤ k` and `1 ≤ i ≤ |V|`, the degree increment `|X_1^H(B_i)|` is bounded
everywhere by `|V|^{r - 1} Δ_r(H)`. -/
theorem abs_centeredIncrement_one_le {k r : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) (hr : 1 ≤ r) (hrk : r ≤ k) {i : ℕ}
    (hi1 : 1 ≤ i) (hiN : i ≤ Fintype.card V) (ω : VertexOrdering V) :
    |H.centeredIncrement 1 i ω| ≤ (Fintype.card V : ℝ) ^ (r - 1) * H.maxSetDegree r := by
  classical
  set M : ℝ := (Fintype.card V : ℝ) ^ (r - 1) * H.maxSetDegree r
  have hstep : ∀ ω' : VertexOrdering V,
      0 ≤ H.stepIncrement 1 i ω' ∧ H.stepIncrement 1 i ω' ≤ M := fun ω' ↦ by
    rw [H.stepIncrement_one_eq_degree hi1 hiN ω']
    exact ⟨H.degree_nonneg _, H.degree_le_pow_mul_maxSetDegree hr hrk _⟩
  have hfn : H.stepIncrement 1 i = fun ω' ↦ H.degree (ω'.toEquiv ⟨i - 1, by omega⟩) :=
    funext fun ω' ↦ H.stepIncrement_one_eq_degree hi1 hiN ω'
  have hce : (uniformOrderingMeasure V)[H.stepIncrement 1 i | orderingFiltration V (i - 1)] ω =
      (∑ x ∈ Finset.univ \ orderingPrefix ω (i - 1), H.degree x) /
        (Fintype.card V - ((i : ℝ) - 1)) := by
    rw [hfn]
    exact condExp_orderingFiltration_step hi1 hiN (fun _ x ↦ H.degree x) ω
  have hden_eq : (Fintype.card V - ((i : ℝ) - 1)) =
      (#(Finset.univ \ orderingPrefix ω (i - 1)) : ℝ) := by
    have hc : #(Finset.univ \ orderingPrefix ω (i - 1)) = Fintype.card V - (i - 1) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        card_orderingPrefix, Nat.min_eq_left (by omega)]
    rw [hc, Nat.cast_sub (by omega : i - 1 ≤ Fintype.card V), Nat.cast_sub hi1, Nat.cast_one]
  have hden_pos : (0 : ℝ) < Fintype.card V - ((i : ℝ) - 1) := by
    have : ((i - 1 : ℕ) : ℝ) < Fintype.card V := by
      exact_mod_cast (by omega : i - 1 < Fintype.card V)
    rw [Nat.cast_sub hi1, Nat.cast_one] at this; linarith
  have hce0 :
      0 ≤ (uniformOrderingMeasure V)[H.stepIncrement 1 i | orderingFiltration V (i - 1)] ω := by
    rw [hce]; exact div_nonneg (Finset.sum_nonneg fun x _ ↦ H.degree_nonneg x) hden_pos.le
  have hceM :
      (uniformOrderingMeasure V)[H.stepIncrement 1 i | orderingFiltration V (i - 1)] ω ≤ M := by
    rw [hce, div_le_iff₀ hden_pos]
    refine (Finset.sum_le_sum fun x _ ↦ H.degree_le_pow_mul_maxSetDegree hr hrk x).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, hden_eq, mul_comm]
  rw [H.centeredIncrement_def]
  exact abs_sub_le_iff.mpr ⟨by linarith [(hstep ω).2], by linarith [(hstep ω).1]⟩

end WeightedUniformHypergraph

private lemma descFactorial_mul_pow_le {m i N : ℕ} (him : i ≤ m) (hmN : m ≤ N) :
    ∀ d : ℕ, i + d ≤ N → (m - i).descFactorial d * N ^ d ≤ m ^ d * (N - i).descFactorial d
  | 0, _ => by simp
  | d + 1, hid => by
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    have hih := descFactorial_mul_pow_le him hmN d (by omega)
    rcases lt_or_ge (m - i) d with hlt | hle
    · have h0 : m - i - d = 0 := by omega
      simp [h0]
    · have hstep : (m - i - d) * N ≤ m * (N - i - d) := by
        have hm_eq : (m - i - d) + (i + d) = m := by omega
        have hN_eq : (N - i - d) + (i + d) = N := by omega
        have h1 : (m - i - d) * N + (i + d) * N = m * N := by rw [← Nat.add_mul, hm_eq]
        have h2 : m * (N - i - d) + m * (i + d) = m * N := by rw [← Nat.mul_add, hN_eq]
        have h3 : m * (i + d) ≤ (i + d) * N := by
          rw [Nat.mul_comm m]; exact Nat.mul_le_mul_left _ hmN
        linarith
      calc (m - i - d) * (m - i).descFactorial d * (N ^ d * N)
          = ((m - i).descFactorial d * N ^ d) * ((m - i - d) * N) := by ring
        _ ≤ (m ^ d * (N - i).descFactorial d) * (m * (N - i - d)) := Nat.mul_le_mul hih hstep
        _ = m ^ d * m * ((N - i - d) * (N - i).descFactorial d) := by ring

private lemma martCoeff_le_pow {k N i m l : ℕ} (hl1 : 1 ≤ l) (hlk : l ≤ k)
    (him : i ≤ m) (hmk : m + k ≤ N) :
    ((N - m).descFactorial l : ℝ) * ((m - i).descFactorial (k - l) : ℝ) /
      ((N - i).descFactorial k : ℝ) ≤ ((m : ℝ) / N) ^ (k - l) := by
  have hN_pos : 0 < N := by omega
  rcases lt_or_ge (m - i) (k - l) with hlt | hle
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, mul_zero, zero_div]
    positivity
  · have hNm : N - m ≤ N - i - (k - l) := by omega
    have hfac_l : (N - m).descFactorial l ≤ (N - i - (k - l)).descFactorial l :=
      Nat.descFactorial_le l hNm
    have hsplit : (N - i - (k - l)).descFactorial l * (N - i).descFactorial (k - l) =
        (N - i).descFactorial k := by
      have h := Nat.descFactorial_mul_descFactorial (n := N - i) (k := k - l) (m := k)
        (Nat.sub_le _ _)
      rwa [show k - (k - l) = l by omega] at h
    have hpow := descFactorial_mul_pow_le him (by omega : m ≤ N) (k - l) (by omega)
    have hnat : (N - m).descFactorial l * (m - i).descFactorial (k - l) * N ^ (k - l) ≤
        m ^ (k - l) * (N - i).descFactorial k := by
      calc (N - m).descFactorial l * (m - i).descFactorial (k - l) * N ^ (k - l)
          = (N - m).descFactorial l * ((m - i).descFactorial (k - l) * N ^ (k - l)) := by ring
        _ ≤ (N - i - (k - l)).descFactorial l * (m ^ (k - l) * (N - i).descFactorial (k - l)) :=
            Nat.mul_le_mul hfac_l hpow
        _ = m ^ (k - l) *
            ((N - i - (k - l)).descFactorial l * (N - i).descFactorial (k - l)) := by
            ring
        _ = m ^ (k - l) * (N - i).descFactorial k := by rw [hsplit]
    have hden_pos : (0 : ℝ) < ((N - i).descFactorial k : ℝ) :=
      Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
    have hNpow_pos : (0 : ℝ) < (N : ℝ) ^ (k - l) := pow_pos (Nat.cast_pos.mpr hN_pos) _
    rw [div_pow, div_le_div_iff₀ hden_pos hNpow_pos]
    exact_mod_cast hnat

private def approxGoodSet {k : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) (i l : ℕ) (b : ℝ) : Set (VertexOrdering V) :=
  {ω | ∀ ω' : VertexOrdering V,
    (∀ j : Fin (Fintype.card V), j.val < i - 1 → ω'.toEquiv j = ω.toEquiv j) →
      |H.approxErrorTerm l i ω'| ≤ b}

private lemma measurableSet_approxGoodSet {k : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) (i l : ℕ) (b : ℝ) :
    MeasurableSet[orderingFiltration V (i - 1)] (approxGoodSet H i l b) := by
  refine measurableSet_orderingFiltration_iff.mpr fun ω₁ ω₂ h ↦ ?_
  simp only [approxGoodSet, Set.mem_ofPred_eq]
  exact ⟨fun h1 ω' hpre ↦ h1 ω' fun j hj ↦ (hpre j hj).trans (h j hj).symm,
    fun h2 ω' hpre ↦ h2 ω' fun j hj ↦ (hpre j hj).trans (h j hj)⟩

private lemma stronglyMeasurable_approxErrorTerm {k : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) (l i : ℕ) :
    StronglyMeasurable[orderingFiltration V i] (H.approxErrorTerm l i) := by
  have hraw : StronglyMeasurable[orderingFiltration V i] (H.approxRawTerm l i) :=
    stronglyMeasurable_orderingFiltration_iff.mpr fun ω₁ ω₂ h ↦ by
      simp only [H.approxRawTerm_def, H.stepIncrement_def, orderingPrefix_eq_of_lt i h,
        orderingPrefix_eq_of_lt (i - 1) fun j hj ↦ h j (hj.trans_le (Nat.sub_le i 1))]
  have hce : StronglyMeasurable[orderingFiltration V i]
      (uniformOrderingMeasure V)[H.approxRawTerm l i | orderingFiltration V (i - 1)] :=
    stronglyMeasurable_condExp.mono ((orderingFiltration V).mono (Nat.sub_le i 1))
  rw [show H.approxErrorTerm l i = H.approxRawTerm l i -
      (uniformOrderingMeasure V)[H.approxRawTerm l i | orderingFiltration V (i - 1)] from
    funext (H.approxErrorTerm_eq_sub_condExp l i)]
  exact hraw.sub hce

private lemma condExp_approxErrorTerm {k : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) (l i : ℕ) (ω : VertexOrdering V) :
    (uniformOrderingMeasure V)[H.approxErrorTerm l i | orderingFiltration V (i - 1)] ω = 0 := by
  set c : ℝ := ((k - 1).choose (l - 1) : ℝ) *
    (((i - 1).descFactorial (l - 1) : ℝ) / ((Fintype.card V - 1).descFactorial (l - 1) : ℝ))
  have hsub := condExp_sub (μ := uniformOrderingMeasure V) (m := orderingFiltration V (i - 1))
    (Integrable.of_finite (f := H.centeredIncrement l i))
    (Integrable.of_finite (f := c • H.centeredIncrement 1 i))
  have hsmul := condExp_smul (μ := uniformOrderingMeasure V) c (H.centeredIncrement 1 i)
    (orderingFiltration V (i - 1))
  rw [show H.approxErrorTerm l i = H.centeredIncrement l i - c • H.centeredIncrement 1 i from
      funext (H.approxErrorTerm_def l i),
    eq_of_ae_eq_uniformOrderingMeasure hsub ω, Pi.sub_apply,
    eq_of_ae_eq_uniformOrderingMeasure hsmul ω, Pi.smul_apply, smul_eq_mul,
    H.condExp_centeredIncrement l i ω, H.condExp_centeredIncrement 1 i ω, mul_zero, sub_zero]

private noncomputable def truncatedErrorTerm {k : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) (i l : ℕ) (b : ℝ) (ω : VertexOrdering V) : ℝ :=
  (approxGoodSet H i l b).indicator (H.approxErrorTerm l i) ω

private noncomputable def truncatedErrorProcess {k : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) (m : ℕ) (b : ℕ → ℝ) (n : ℕ)
    (ω : VertexOrdering V) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (min n m), ∑ l ∈ Finset.Icc 1 k,
    (((Fintype.card V - m).descFactorial l : ℝ) * ((m - i).descFactorial (k - l) : ℝ) /
      ((Fintype.card V - i).descFactorial k : ℝ)) *
      truncatedErrorTerm H i l (b l) ω

private lemma truncatedErrorProcess_zero {k : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) (m : ℕ) (b : ℕ → ℝ) (ω : VertexOrdering V) :
    truncatedErrorProcess H m b 0 ω = 0 := by
  simp [truncatedErrorProcess]

private lemma truncatedErrorProcess_sub_prev {k : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) (m : ℕ) (b : ℕ → ℝ) (j : ℕ)
    (ω : VertexOrdering V) :
    truncatedErrorProcess H m b (j + 1) ω - truncatedErrorProcess H m b j ω =
      if j < m then
        ∑ l ∈ Finset.Icc 1 k,
          (((Fintype.card V - m).descFactorial l : ℝ) *
              ((m - (j + 1)).descFactorial (k - l) : ℝ) /
            ((Fintype.card V - (j + 1)).descFactorial k : ℝ)) *
            truncatedErrorTerm H (j + 1) l (b l) ω
      else 0 := by
  split_ifs with hjm
  · simp only [truncatedErrorProcess, Nat.min_eq_left hjm, Nat.min_eq_left hjm.le,
      sum_Icc_one_eq_sum_range, Finset.sum_range_succ, add_sub_cancel_left]
  · simp only [truncatedErrorProcess, Nat.min_eq_right (by omega : m ≤ j + 1),
      Nat.min_eq_right (by omega : m ≤ j), sub_self]

private lemma martingale_truncatedErrorProcess {k : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) (m : ℕ) (b : ℕ → ℝ) :
    Martingale (truncatedErrorProcess H m b) (orderingFiltration V)
      (uniformOrderingMeasure V) := by
  classical
  have hadapt : StronglyAdapted (orderingFiltration V) (truncatedErrorProcess H m b) := fun n ↦ by
    change StronglyMeasurable[orderingFiltration V n] (fun ω ↦ truncatedErrorProcess H m b n ω)
    simp only [truncatedErrorProcess]
    refine Finset.stronglyMeasurable_fun_sum _ fun i hi ↦
      Finset.stronglyMeasurable_fun_sum _ fun l _ ↦ ?_
    have him : i ≤ n := (Finset.mem_Icc.mp hi).2.trans (min_le_left n m)
    have hsm_term : StronglyMeasurable[orderingFiltration V i] (truncatedErrorTerm H i l (b l)) :=
      (stronglyMeasurable_approxErrorTerm H l i).indicator
        ((orderingFiltration V).mono (Nat.sub_le i 1) _ (measurableSet_approxGoodSet H i l (b l)))
    exact (hsm_term.mono ((orderingFiltration V).mono him)).const_mul _
  refine martingale_nat hadapt (fun _ ↦ Integrable.of_finite) fun j ↦ ?_
  by_cases hjm : j < m
  · let coeff : ℕ → ℝ := fun l ↦
      ((Fintype.card V - m).descFactorial l : ℝ) * ((m - (j + 1)).descFactorial (k - l) : ℝ) /
        ((Fintype.card V - (j + 1)).descFactorial k : ℝ)
    let g : VertexOrdering V → ℝ := fun ω ↦
      ∑ l ∈ Finset.Icc 1 k, coeff l * truncatedErrorTerm H (j + 1) l (b l) ω
    have hsplit : truncatedErrorProcess H m b (j + 1) = truncatedErrorProcess H m b j + g := by
      ext ω; have h := truncatedErrorProcess_sub_prev H m b j ω
      simp only [hjm, ↓reduceIte] at h; simp only [Pi.add_apply]; linarith
    have hg_ce :
        (uniformOrderingMeasure V)[g | orderingFiltration V j] =ᵐ[uniformOrderingMeasure V]
          0 := by
      have hg_eq : g = ∑ l ∈ Finset.Icc 1 k,
          fun ω ↦ coeff l * truncatedErrorTerm H (j + 1) l (b l) ω := by ext ω; simp [g]
      have hsum := condExp_finsetSum (μ := uniformOrderingMeasure V)
        (m := orderingFiltration V j) (s := Finset.Icc 1 k)
        (f := fun l ω ↦ coeff l * truncatedErrorTerm H (j + 1) l (b l) ω)
        fun _ _ ↦ Integrable.of_finite
      rw [← hg_eq] at hsum
      refine hsum.trans (ae_of_all _ fun ω ↦ ?_)
      simp only [Finset.sum_apply, Pi.zero_apply]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have hsmul := condExp_smul (μ := uniformOrderingMeasure V) (coeff l)
        (truncatedErrorTerm H (j + 1) l (b l)) (orderingFiltration V j)
      have hs_meas : MeasurableSet[orderingFiltration V j]
          (approxGoodSet H (j + 1) l (b l)) := by
        simpa only [Nat.add_sub_cancel] using measurableSet_approxGoodSet H (j + 1) l (b l)
      have hce_ind := condExp_indicator (μ := uniformOrderingMeasure V)
        (Integrable.of_finite (f := H.approxErrorTerm l (j + 1))) hs_meas
      rw [show (fun ω' ↦ coeff l * truncatedErrorTerm H (j + 1) l (b l) ω') =
          coeff l • truncatedErrorTerm H (j + 1) l (b l) from rfl,
        eq_of_ae_eq_uniformOrderingMeasure hsmul ω, Pi.smul_apply, smul_eq_mul,
        show truncatedErrorTerm H (j + 1) l (b l) =
          (approxGoodSet H (j + 1) l (b l)).indicator (H.approxErrorTerm l (j + 1)) from rfl,
        eq_of_ae_eq_uniformOrderingMeasure hce_ind ω, Set.indicator_apply]
      split_ifs with hmem
      · have h0 := condExp_approxErrorTerm H l (j + 1) ω
        simp only [Nat.add_sub_cancel] at h0; rw [h0, mul_zero]
      · rw [mul_zero]
    rw [hsplit]
    refine ((condExp_add Integrable.of_finite Integrable.of_finite _).trans ?_).symm
    filter_upwards [hg_ce] with ω hω
    rw [Pi.add_apply, condExp_of_stronglyMeasurable ((orderingFiltration V).le j) (hadapt j)
      Integrable.of_finite, hω, Pi.zero_apply, add_zero]
  · have heq : truncatedErrorProcess H m b (j + 1) = truncatedErrorProcess H m b j := by
      ext ω; have h := truncatedErrorProcess_sub_prev H m b j ω
      simp only [hjm, ↓reduceIte] at h; linarith
    rw [heq]
    exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable ((orderingFiltration V).le j)
      (hadapt j) Integrable.of_finite).symm

/-- **Finite-`N` degree-process approximation tail bound (`sec:approx`)**: for `2 ≤ r ≤ k`,
`0 < C`, `0 < ε`, and `t = m / |V|`, the ordering probability that `|D^H(B_m) - Λ^H(B_m)| ≥ α`
is bounded by the Hoeffding–Azuma tails for `S^{(1)}` and the truncated `S^{(2),*}` plus the
link-shadow exceptional event probability from `approxErrorTerm_small_event`. -/
theorem approximation_tail_bound_finite {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ c > 0, ∀ {V : Type*} [Fintype V] (H : WeightedUniformHypergraph k V),
      H.maxSetDegree r ≤ C →
      ∀ {m : ℕ},
      ((Fintype.card V : ℝ) ^ (-((r : ℝ) - 1) / ((k : ℝ) - 1)) ≤ (m : ℝ) / Fintype.card V) →
      2 * m ≤ Fintype.card V → m + k ≤ Fintype.card V →
      ∀ {α : ℝ}, 0 ≤ α →
      (uniformOrderingMeasure V).real
        {ω : VertexOrdering V |
          α ≤ |H.uniformDev m (orderingPrefix ω m : Set V) - H.degreeProcess m ω|} ≤
        2 * Real.exp (-α ^ 2 /
          (8 * (kappaDiffConst k * C) ^ 2 * ((m : ℝ) / Fintype.card V) ^ (2 * k - 3) *
            (Fintype.card V : ℝ) ^ (2 * r - 3))) +
        2 * Real.exp (-α ^ 2 /
          (8 * ε ^ 2 * (k : ℝ) ^ 2 * ((m : ℝ) / Fintype.card V) ^ (2 * k - 1) *
            (Fintype.card V : ℝ) ^ (2 * r - 1))) +
        2 * k * (Fintype.card V : ℝ) ^ 3 *
          Real.exp (-c * ((m : ℝ) / Fintype.card V) ^ (((k : ℝ) - 1) / ((r : ℝ) - 1)) *
            Fintype.card V) := by
  obtain ⟨c, hc, hYsmall⟩ := approxErrorTerm_small_event (k := k) hr hrk hC hε
  refine ⟨c, hc, fun {V} _ H hmax {m} ht_lb hmN hmk {α} hα ↦ ?_⟩
  set N : ℝ := (Fintype.card V : ℝ)
  set t : ℝ := (m : ℝ) / N
  have hk2 : 2 ≤ k := hr.trans hrk
  have hV_pos : 0 < Fintype.card V := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hV_pos
  have ht0 : 0 < t := lt_of_lt_of_le (Real.rpow_pos_of_pos hN_pos _) ht_lb
  have ht_half : t ≤ 1 / 2 := by
    rw [div_le_iff₀ hN_pos]
    have h2mN : ((2 * m : ℕ) : ℝ) ≤ N := Nat.cast_le.mpr hmN
    push_cast at h2mN; linarith
  have ht1 : t ≤ 1 := ht_half.trans (by norm_num)
  have hm_eq_tN : (m : ℝ) = t * N := (div_mul_cancel₀ _ hN_pos.ne').symm
  have hm_le_tN : (m : ℝ) ≤ t * N := hm_eq_tN.le
  let a : ℕ → ℕ → ℝ := fun i l ↦
    if l = 1 then
      kappaCoeff k (Fintype.card V) i m - kappaApproxCoeff k (Fintype.card V) i m
    else 0
  let S1 := H.weightedCenteredSum m a
  have hS1_end : ∀ ω : VertexOrdering V, S1 m ω = ∑ i ∈ Finset.Icc 1 m,
      (kappaCoeff k (Fintype.card V) i m - kappaApproxCoeff k (Fintype.card V) i m) *
        H.centeredIncrement 1 i ω := fun ω ↦ by
    dsimp only [S1]
    rw [H.weightedCenteredSum_self]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single 1]
    · simp [a]
    · intro l _ hl1; simp [a, hl1]
    · intro h1; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) h1
  let c₁ : ℝ := kappaDiffConst k * C * t ^ (k - 2) * N ^ (r - 2)
  have hS1_inc : ∀ i ∈ Finset.Icc 1 m, ∀ᵐ ω ∂uniformOrderingMeasure V,
      |S1 i ω - S1 (i - 1) ω| ≤ c₁ := by
    intro i hi
    obtain ⟨hi1, him⟩ := Finset.mem_Icc.mp hi
    refine ae_of_all _ fun ω ↦ ?_
    have hsub : S1 i ω - S1 (i - 1) ω =
        (kappaCoeff k (Fintype.card V) i m - kappaApproxCoeff k (Fintype.card V) i m) *
          H.centeredIncrement 1 i ω := by
      dsimp only [S1]
      have h := H.weightedCenteredSum_sub_prev m a (i - 1) ω
      rw [Nat.sub_add_cancel hi1,
        ite_eq_left_iff.mpr fun hnot ↦ absurd (by omega : i - 1 < m) hnot] at h
      rw [h, Finset.sum_eq_single 1 (fun l _ hl1 ↦ by simp [a, hl1])
        (fun h1 ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) h1)]
      simp [a]
    rw [hsub, abs_mul]
    have hk_bd := abs_kappaCoeff_sub_kappaApproxCoeff_le hk2 hi1 him hmN hmk
    have hx_bd := (H.abs_centeredIncrement_one_le (by omega) hrk hi1 (by omega) ω).trans
      (mul_le_mul_of_nonneg_left hmax (by positivity))
    have hkd0 : 0 ≤ kappaDiffConst k * t ^ (k - 2) / N :=
      div_nonneg (mul_nonneg (kappaDiffConst_pos (by omega)).le (pow_nonneg ht0.le _)) hN_pos.le
    calc |kappaCoeff k (Fintype.card V) i m - kappaApproxCoeff k (Fintype.card V) i m| *
            |H.centeredIncrement 1 i ω|
        ≤ (kappaDiffConst k * t ^ (k - 2) / N) * (N ^ (r - 1) * C) :=
          mul_le_mul hk_bd hx_bd (abs_nonneg _) hkd0
      _ = c₁ := by
          dsimp only [c₁]
          rw [show N ^ (r - 1) = N ^ (r - 2) * N by
            rw [← pow_succ, show r - 2 + 1 = r - 1 by omega]]
          field_simp [hN_pos.ne']
  have hS1_tail := hoeffding_azuma_abs_le (H.martingale_weightedCenteredSum m a) m hS1_inc
    (div_nonneg hα zero_le_two)
  have hS1_exp : -(α / 2) ^ 2 / (2 * ∑ _i ∈ Finset.Icc 1 m, c₁ ^ 2) =
      -α ^ 2 / (8 * (kappaDiffConst k * C) ^ 2 * t ^ (2 * k - 3) * N ^ (2 * r - 3)) := by
    rw [Finset.sum_const, Nat.card_Icc, show m + 1 - 1 = m by omega, nsmul_eq_mul, hm_eq_tN]
    have h1 : t * (t ^ (k - 2)) ^ 2 = t ^ (2 * k - 3) := by
      rw [← pow_mul, ← pow_succ', show (k - 2) * 2 + 1 = 2 * k - 3 by omega]
    have h2 : N * (N ^ (r - 2)) ^ 2 = N ^ (2 * r - 3) := by
      rw [← pow_mul, ← pow_succ', show (r - 2) * 2 + 1 = 2 * r - 3 by omega]
    dsimp only [c₁]
    have hden : 2 * (t * N * (kappaDiffConst k * C * t ^ (k - 2) * N ^ (r - 2)) ^ 2) =
        2 * (kappaDiffConst k * C) ^ 2 * (t * (t ^ (k - 2)) ^ 2) * (N * (N ^ (r - 2)) ^ 2) := by
      ring
    rw [hden, h1, h2]; ring
  have hS1_bd : (uniformOrderingMeasure V).real {ω | α / 2 ≤ |S1 m ω|} ≤
      2 * Real.exp (-α ^ 2 /
        (8 * (kappaDiffConst k * C) ^ 2 * t ^ (2 * k - 3) * N ^ (2 * r - 3))) := by
    simpa only [H.weightedCenteredSum_zero, sub_zero, hS1_exp] using hS1_tail
  let b : ℕ → ℝ := fun l ↦ ε * t ^ (l - 1) * N ^ (r - 1)
  have hb0 : ∀ l, 0 ≤ b l := fun l ↦ by dsimp only [b]; positivity
  let S2star := truncatedErrorProcess H m b
  let c₂ : ℝ := ε * k * t ^ (k - 1) * N ^ (r - 1)
  have hS2_inc : ∀ i ∈ Finset.Icc 1 m, ∀ᵐ ω ∂uniformOrderingMeasure V,
      |S2star i ω - S2star (i - 1) ω| ≤ c₂ := by
    intro i hi
    obtain ⟨hi1, him⟩ := Finset.mem_Icc.mp hi
    refine ae_of_all _ fun ω ↦ ?_
    have hsub := truncatedErrorProcess_sub_prev H m b (i - 1) ω
    rw [Nat.sub_add_cancel hi1, ite_eq_left_iff.mpr fun hnot ↦ absurd (by omega : i - 1 < m) hnot]
      at hsub
    rw [hsub]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm_le : ∀ l ∈ Finset.Icc 1 k,
        |(((Fintype.card V - m).descFactorial l : ℝ) * ((m - i).descFactorial (k - l) : ℝ) /
            ((Fintype.card V - i).descFactorial k : ℝ)) * truncatedErrorTerm H i l (b l) ω| ≤
          ε * t ^ (k - 1) * N ^ (r - 1) := fun l hl ↦ by
      obtain ⟨hl1, hlk⟩ := Finset.mem_Icc.mp hl
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hmc := martCoeff_le_pow hl1 hlk him hmk
      have htr : |truncatedErrorTerm H i l (b l) ω| ≤ b l := by
        by_cases hω : ω ∈ approxGoodSet H i l (b l)
        · rw [truncatedErrorTerm, Set.indicator_of_mem hω]
          exact hω ω fun _ _ ↦ rfl
        · rw [truncatedErrorTerm, Set.indicator_of_notMem hω, abs_zero]
          exact hb0 l
      calc (((Fintype.card V - m).descFactorial l : ℝ) * ((m - i).descFactorial (k - l) : ℝ) /
              ((Fintype.card V - i).descFactorial k : ℝ)) *
              |truncatedErrorTerm H i l (b l) ω|
          ≤ t ^ (k - l) * (ε * t ^ (l - 1) * N ^ (r - 1)) :=
            mul_le_mul hmc htr (abs_nonneg _) (by positivity)
        _ = ε * (t ^ (k - l) * t ^ (l - 1)) * N ^ (r - 1) := by ring
        _ = ε * t ^ (k - 1) * N ^ (r - 1) := by
            rw [← pow_add, show (k - l) + (l - 1) = k - 1 by omega]
    refine (Finset.sum_le_sum hterm_le).trans_eq ?_
    rw [Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, nsmul_eq_mul]
    dsimp only [c₂]; ring
  have hS2_tail := hoeffding_azuma_abs_le (martingale_truncatedErrorProcess H m b) m hS2_inc
    (div_nonneg hα zero_le_two)
  have hS2_exp : -(α / 2) ^ 2 / (2 * ∑ _i ∈ Finset.Icc 1 m, c₂ ^ 2) =
      -α ^ 2 / (8 * ε ^ 2 * (k : ℝ) ^ 2 * t ^ (2 * k - 1) * N ^ (2 * r - 1)) := by
    rw [Finset.sum_const, Nat.card_Icc, show m + 1 - 1 = m by omega, nsmul_eq_mul, hm_eq_tN]
    have h1 : t * (t ^ (k - 1)) ^ 2 = t ^ (2 * k - 1) := by
      rw [← pow_mul, ← pow_succ', show (k - 1) * 2 + 1 = 2 * k - 1 by omega]
    have h2 : N * (N ^ (r - 1)) ^ 2 = N ^ (2 * r - 1) := by
      rw [← pow_mul, ← pow_succ', show (r - 1) * 2 + 1 = 2 * r - 1 by omega]
    dsimp only [c₂]
    have hden : 2 * (t * N * (ε * k * t ^ (k - 1) * N ^ (r - 1)) ^ 2) =
        2 * ε ^ 2 * (k : ℝ) ^ 2 * (t * (t ^ (k - 1)) ^ 2) * (N * (N ^ (r - 1)) ^ 2) := by ring
    rw [hden, h1, h2]; ring
  have hS2_bd : (uniformOrderingMeasure V).real {ω | α / 2 ≤ |S2star m ω|} ≤
      2 * Real.exp (-α ^ 2 / (8 * ε ^ 2 * (k : ℝ) ^ 2 * t ^ (2 * k - 1) * N ^ (2 * r - 1))) := by
    simpa only [truncatedErrorProcess_zero, sub_zero, hS2_exp] using hS2_tail
  let E_bad : Set (VertexOrdering V) := {ω : VertexOrdering V |
    ∃ i ∈ Finset.Icc 1 m, ∃ l ∈ Finset.Icc 1 k, ∃ ω' : VertexOrdering V,
      (∀ j : Fin (Fintype.card V), j.val < i - 1 → ω'.toEquiv j = ω.toEquiv j) ∧
        b l < |H.approxErrorTerm l i ω'|}
  have hbad_bd : (uniformOrderingMeasure V).real E_bad ≤
      2 * k * N ^ 3 * Real.exp (-c * t ^ (((k : ℝ) - 1) / ((r : ℝ) - 1)) * N) :=
    hYsmall H hmax ht_lb ht1 hm_le_tN
  have hcover : {ω : VertexOrdering V |
      α ≤ |H.uniformDev m (orderingPrefix ω m : Set V) - H.degreeProcess m ω|} ⊆
      {ω | α / 2 ≤ |S1 m ω|} ∪ ({ω | α / 2 ≤ |S2star m ω|} ∪ E_bad) := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rw [H.uniformDev_sub_degreeProcess_eq hmk ω, ← hS1_end ω] at hω
    let S2 := ∑ i ∈ Finset.Icc 1 m, ∑ l ∈ Finset.Icc 1 k,
      (((Fintype.card V - m).descFactorial l : ℝ) * ((m - i).descFactorial (k - l) : ℝ) /
        ((Fintype.card V - i).descFactorial k : ℝ)) * H.approxErrorTerm l i ω
    have htri : α ≤ |S1 m ω| + |S2| := hω.trans (abs_add_le _ _)
    by_cases h1 : α / 2 ≤ |S1 m ω|
    · exact Or.inl h1
    · right; by_cases hbad : ω ∈ E_bad
      · exact Or.inr hbad
      · left
        have heq_s2 : S2star m ω = S2 := by
          simp only [S2star, truncatedErrorProcess, min_self, S2]
          refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun l hl ↦ ?_
          have hgood : ω ∈ approxGoodSet H i l (b l) := fun ω' hpre ↦ by
            by_contra hlt; exact hbad ⟨i, hi, l, hl, ω', hpre, not_le.mp hlt⟩
          rw [truncatedErrorTerm, Set.indicator_of_mem hgood]
        rw [heq_s2]; linarith
  calc (uniformOrderingMeasure V).real _
      ≤ (uniformOrderingMeasure V).real ({ω | α / 2 ≤ |S1 m ω|} ∪
          ({ω | α / 2 ≤ |S2star m ω|} ∪ E_bad)) := measureReal_mono hcover
    _ ≤ (uniformOrderingMeasure V).real {ω | α / 2 ≤ |S1 m ω|} +
          (uniformOrderingMeasure V).real ({ω | α / 2 ≤ |S2star m ω|} ∪ E_bad) :=
        measureReal_union_le _ _
    _ ≤ (uniformOrderingMeasure V).real {ω | α / 2 ≤ |S1 m ω|} +
          ((uniformOrderingMeasure V).real {ω | α / 2 ≤ |S2star m ω|} +
            (uniformOrderingMeasure V).real E_bad) :=
        add_le_add le_rfl (measureReal_union_le _ _)
    _ ≤ _ := by linarith [hS1_bd, hS2_bd, hbad_bd]

/-- **Asymptotic degree-process approximation (Proposition 5.1, Section 5)**: for `2 ≤ r ≤ k`,
`0 < C`, a sequence `H N` of weighted `k`-uniform hypergraphs
on `Fin N` with `Δ_r(H N) ≤ C`, and `t N = m N / N` satisfying
`(log N / N)^{(r-1)/(k-1)} ≪ t N ≤ 1 / 2`, if `α N` satisfies both the asymptotic upper bound
`α N ≪ t^{k - 1/2 + (k-1)/(2(r-1))} N^r` and the corrected lower bound
`c₀ t^{k - 1/2} N^{r - 1/2} ≤ α N`, then there exists `ω N → ∞` such that
`P(|D^{H_N}(B_{m_N}) - Λ^{H_N}(B_{m_N})| ≥ α_N) ≤ exp(-ω_N α_N^2 / (t^{2k-1} N^{2r-1}))`. -/
theorem approximation_tail_bound {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) {C : ℝ} (hC : 0 < C)
    (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N))
    (hmax : ∀ᶠ N in atTop, (H N).maxSetDegree r ≤ C) (m : ℕ → ℕ)
    (ht_lb : (fun N : ℕ ↦ (Real.log N / N) ^ (((r : ℝ) - 1) / ((k : ℝ) - 1))) =o[atTop]
      fun N ↦ (m N : ℝ) / N)
    (ht_ub : ∀ᶠ N in atTop, (m N : ℝ) / N ≤ 1 / 2)
    (α : ℕ → ℝ)
    (hα_lb : ∃ c₀ > 0, ∀ᶠ N in atTop,
      c₀ * ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2) * (N : ℝ) ^ ((r : ℝ) - 1 / 2) ≤ α N)
    (hα_ub : α =o[atTop] fun N : ℕ ↦
      ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2 + ((k : ℝ) - 1) / (2 * ((r : ℝ) - 1))) *
        (N : ℝ) ^ r) :
    ∃ ω : ℕ → ℝ, Tendsto ω atTop atTop ∧
      ∀ᶠ N in atTop,
        (uniformOrderingMeasure (Fin N)).real
          {σ : VertexOrdering (Fin N) |
            α N ≤ |(H N).uniformDev (m N) (orderingPrefix σ (m N) : Set (Fin N)) -
              (H N).degreeProcess (m N) σ|} ≤
          Real.exp (-ω N * (α N) ^ 2 /
            (((m N : ℝ) / N) ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1))) := by
  have hk2 : 2 ≤ k := hr.trans hrk
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    linarith
  have hkr_pos : 0 < ((k : ℝ) - 1) / ((r : ℝ) - 1) := div_pos hk1 hr1
  have hrk_pos : 0 < ((r : ℝ) - 1) / ((k : ℝ) - 1) := div_pos hr1 hk1
  have hkr_ge1 : 1 ≤ ((k : ℝ) - 1) / ((r : ℝ) - 1) :=
    (one_le_div hr1).mpr (by gcongr)
  have hmul_exps : (((r : ℝ) - 1) / ((k : ℝ) - 1)) * (((k : ℝ) - 1) / ((r : ℝ) - 1)) = 1 := by
    field_simp [hr1.ne', hk1.ne']
  let t : ℕ → ℝ := fun N ↦ (m N : ℝ) / N
  let Q : ℕ → ℝ := fun N ↦ t N ^ (((k : ℝ) - 1) / ((r : ℝ) - 1)) * N
  let R : ℕ → ℝ := fun N ↦ (α N) ^ 2 / (t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1))
  let p : ℕ → ℝ := fun N ↦ (uniformOrderingMeasure (Fin N)).real
    {σ : VertexOrdering (Fin N) |
      α N ≤ |(H N).uniformDev (m N) (orderingPrefix σ (m N) : Set (Fin N)) -
        (H N).degreeProcess (m N) σ|}
  have hlog_ge1 : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N : ℝ) :=
    tendsto_atTop.mp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) 1
  have ht_lb_fin : ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ (-((r : ℝ) - 1) / ((k : ℝ) - 1)) ≤ t N ∧ 0 < t N := by
    filter_upwards [Asymptotics.isLittleO_iff.mp ht_lb one_pos, hlog_ge1,
      eventually_ge_atTop 1] with N hN hlogN _
    have hN_pos : (0 : ℝ) < N := by positivity
    have ht_nn : 0 ≤ t N := by dsimp only [t]; positivity
    have hl_nn : 0 ≤ (Real.log N / N) ^ (((r : ℝ) - 1) / ((k : ℝ) - 1)) := by positivity
    change ‖(Real.log N / N) ^ (((r : ℝ) - 1) / ((k : ℝ) - 1))‖ ≤ 1 * ‖t N‖ at hN
    rw [Real.norm_eq_abs, abs_of_nonneg hl_nn, Real.norm_eq_abs, abs_of_nonneg ht_nn,
      one_mul] at hN
    have hpow : (N : ℝ) ^ (-((r : ℝ) - 1) / ((k : ℝ) - 1)) ≤
        (Real.log N / N) ^ (((r : ℝ) - 1) / ((k : ℝ) - 1)) := by
      rw [neg_div, Real.rpow_neg hN_pos.le, ← Real.inv_rpow hN_pos.le]
      refine Real.rpow_le_rpow (by positivity) ?_ hrk_pos.le
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_right hlogN hN_pos.le
    have hle := hpow.trans hN
    exact ⟨hle, lt_of_lt_of_le (Real.rpow_pos_of_pos hN_pos _) hle⟩
  have hlog_o : (fun N : ℕ ↦ Real.log N) =o[atTop] Q := by
    rw [Asymptotics.isLittleO_iff]
    intro δ hδ
    have hδ' : 0 < δ ^ (((r : ℝ) - 1) / ((k : ℝ) - 1)) := Real.rpow_pos_of_pos hδ _
    filter_upwards [Asymptotics.isLittleO_iff.mp ht_lb hδ', hlog_ge1,
      eventually_ge_atTop 1] with N hN hlogN _
    have hN_pos : (0 : ℝ) < N := by positivity
    have ht_nn : 0 ≤ t N := by dsimp only [t]; positivity
    have hl_nn : 0 ≤ (Real.log N / N) ^ (((r : ℝ) - 1) / ((k : ℝ) - 1)) := by positivity
    change ‖(Real.log N / N) ^ (((r : ℝ) - 1) / ((k : ℝ) - 1))‖ ≤
      δ ^ (((r : ℝ) - 1) / ((k : ℝ) - 1)) * ‖t N‖ at hN
    rw [Real.norm_eq_abs, abs_of_nonneg hl_nn, Real.norm_eq_abs, abs_of_nonneg ht_nn] at hN
    have hpow := Real.rpow_le_rpow hl_nn hN hkr_pos.le
    rw [← Real.rpow_mul (by positivity), hmul_exps, Real.rpow_one,
      Real.mul_rpow (Real.rpow_nonneg hδ.le _) ht_nn, ← Real.rpow_mul hδ.le, hmul_exps,
      Real.rpow_one] at hpow
    have hmul := mul_le_mul_of_nonneg_right hpow hN_pos.le
    rw [div_mul_cancel₀ _ hN_pos.ne'] at hmul
    have hQ_nn : 0 ≤ Q N := by dsimp only [Q]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ Real.log N),
      Real.norm_eq_abs, abs_of_nonneg hQ_nn]
    exact hmul.trans_eq (by dsimp only [Q]; ring)
  have hQ_top : Tendsto Q atTop atTop := by
    have hle : ∀ᶠ N : ℕ in atTop, Real.log N ≤ Q N := by
      filter_upwards [Asymptotics.isLittleO_iff.mp hlog_o one_pos, hlog_ge1] with
        N hN hlogN
      have hQ_nn : 0 ≤ Q N := by dsimp only [Q, t]; positivity
      simpa [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ Real.log N),
        abs_of_nonneg hQ_nn] using hN
    exact tendsto_atTop_mono' atTop hle
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have htN_top : Tendsto (fun N ↦ t N * N) atTop atTop := by
    have hle : ∀ᶠ N : ℕ in atTop, Q N ≤ t N * N := by
      filter_upwards [ht_lb_fin, ht_ub, eventually_ge_atTop 1] with N ⟨_, htN_pos⟩ htN_ub _
      have hN_pos : (0 : ℝ) < N := by positivity
      have htN_1 : t N ≤ 1 := htN_ub.trans (by norm_num)
      have hp : t N ^ (((k : ℝ) - 1) / ((r : ℝ) - 1)) ≤ t N :=
        (Real.rpow_le_rpow_of_exponent_ge htN_pos htN_1 hkr_ge1).trans_eq (Real.rpow_one _)
      exact mul_le_mul_of_nonneg_right hp hN_pos.le
    exact tendsto_atTop_mono' atTop hle hQ_top
  have hR_o : R =o[atTop] Q := by
    rw [Asymptotics.isLittleO_iff]
    intro δ hδ
    filter_upwards [Asymptotics.isLittleO_iff.mp hα_ub (Real.sqrt_pos.mpr hδ), ht_lb_fin,
      eventually_ge_atTop 1] with N hN ⟨_, htN_pos⟩ _
    have hN_pos : (0 : ℝ) < N := by positivity
    have hpow_nn : 0 ≤ t N ^ ((k : ℝ) - 1 / 2 + ((k : ℝ) - 1) / (2 * ((r : ℝ) - 1))) *
        (N : ℝ) ^ r := by positivity
    change ‖α N‖ ≤
      Real.sqrt δ * ‖t N ^ ((k : ℝ) - 1 / 2 + ((k : ℝ) - 1) / (2 * ((r : ℝ) - 1))) *
        (N : ℝ) ^ r‖ at hN
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpow_nn] at hN
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hN 2
    rw [sq_abs, mul_pow, Real.sq_sqrt hδ.le, mul_pow] at hsq
    have hexp : ((k : ℝ) - 1 / 2 + ((k : ℝ) - 1) / (2 * ((r : ℝ) - 1))) * 2 =
        ((2 * k - 1 : ℕ) : ℝ) + ((k : ℝ) - 1) / ((r : ℝ) - 1) := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      field_simp [hr1.ne']
    have ht_sq : (t N ^ ((k : ℝ) - 1 / 2 + ((k : ℝ) - 1) / (2 * ((r : ℝ) - 1)))) ^ 2 =
        t N ^ (2 * k - 1) * t N ^ (((k : ℝ) - 1) / ((r : ℝ) - 1)) := by
      rw [← Real.rpow_two, ← Real.rpow_mul htN_pos.le, hexp, Real.rpow_add htN_pos,
        Real.rpow_natCast]
    have hN_sq : ((N : ℝ) ^ r) ^ 2 = (N : ℝ) ^ (2 * r - 1) * N := by
      rw [← pow_mul, show r * 2 = (2 * r - 1) + 1 by omega, pow_add, pow_one]
    rw [ht_sq, hN_sq] at hsq
    have hden_pos : 0 < t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) := by positivity
    have hR_le : R N ≤ δ * Q N := by
      dsimp only [R, Q]
      rw [div_le_iff₀ hden_pos]
      exact hsq.trans_eq (by ring)
    have hR_nn : 0 ≤ R N := by dsimp only [R]; positivity
    have hQ_nn : 0 ≤ Q N := by dsimp only [Q]; positivity
    simpa [Real.norm_eq_abs, abs_of_nonneg hR_nn, abs_of_nonneg hQ_nn] using hR_le
  obtain ⟨c₀, hc₀, hα_lb'⟩ := hα_lb
  have hR_lb : ∀ᶠ N : ℕ in atTop, 0 ≤ α N ∧ c₀ ^ 2 ≤ R N := by
    filter_upwards [hα_lb', ht_lb_fin, eventually_ge_atTop 1] with N hN ⟨_, htN_pos⟩ _
    have hN_pos : (0 : ℝ) < N := by positivity
    have h_nn : 0 ≤ c₀ * t N ^ ((k : ℝ) - 1 / 2) * (N : ℝ) ^ ((r : ℝ) - 1 / 2) := by positivity
    change c₀ * t N ^ ((k : ℝ) - 1 / 2) * (N : ℝ) ^ ((r : ℝ) - 1 / 2) ≤ α N at hN
    have hα0 : 0 ≤ α N := h_nn.trans hN
    refine ⟨hα0, ?_⟩
    have hsq := pow_le_pow_left₀ h_nn hN 2
    rw [mul_pow, mul_pow] at hsq
    have ht_sq : (t N ^ ((k : ℝ) - 1 / 2)) ^ 2 = t N ^ (2 * k - 1) := by
      rw [← Real.rpow_two, ← Real.rpow_mul htN_pos.le,
        show ((k : ℝ) - 1 / 2) * 2 = ((2 * k - 1 : ℕ) : ℝ) by
          rw [Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
          ring,
        Real.rpow_natCast]
    have hN_sq : ((N : ℝ) ^ ((r : ℝ) - 1 / 2)) ^ 2 = (N : ℝ) ^ (2 * r - 1) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hN_pos.le,
        show ((r : ℝ) - 1 / 2) * 2 = ((2 * r - 1 : ℕ) : ℝ) by
          rw [Nat.cast_sub (by omega : 1 ≤ 2 * r), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
          ring,
        Real.rpow_natCast]
    rw [ht_sq, hN_sq, mul_assoc] at hsq
    dsimp only [R]
    rwa [le_div_iff₀ (by positivity)]
  have hM : ∀ M : ℕ, ∀ᶠ N in atTop, p N ≤ Real.exp (-(M : ℝ) * R N) := by
    intro M
    set K : ℝ := (M : ℝ) + Real.log 6 / c₀ ^ 2 + 1
    have hlog6 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
    have hK_pos : 0 < K := by positivity
    set ε : ℝ := 1 / (Real.sqrt (8 * K) * k)
    have hε_pos : 0 < ε := by positivity
    obtain ⟨c, hc, hfin⟩ := approximation_tail_bound_finite (k := k) hr hrk hC hε_pos
    have htN_ev : ∀ᶠ N in atTop, 8 * (kappaDiffConst k * C) ^ 2 * K ≤ (t N * N) ^ 2 := by
      filter_upwards [tendsto_atTop.mp htN_top
        (Real.sqrt (8 * (kappaDiffConst k * C) ^ 2 * K))] with N hN
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hN 2
      have hC1 : 0 ≤ (kappaDiffConst k * C) ^ 2 := sq_nonneg _
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have hQ_ev : ∀ᶠ N in atTop, Real.log (k : ℝ) ≤ (c / 3) * Q N := by
      have hc3 : 0 < c / 3 := by positivity
      filter_upwards [tendsto_atTop.mp hQ_top (Real.log k / (c / 3))] with N hN
      linarith [(div_le_iff₀ hc3).mp hN]
    have hlog_ev : ∀ᶠ N : ℕ in atTop, 3 * Real.log (N : ℝ) ≤ (c / 3) * Q N := by
      filter_upwards [Asymptotics.isLittleO_iff.mp hlog_o (by positivity : 0 < c / 9),
        hlog_ge1] with N hN hlogN
      have hQ_nn : 0 ≤ Q N := by dsimp only [Q, t]; positivity
      simp only [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ Real.log N),
        abs_of_nonneg hQ_nn] at hN
      linarith
    have hR_ev : ∀ᶠ N in atTop, K * R N ≤ (c / 3) * Q N := by
      filter_upwards [Asymptotics.isLittleO_iff.mp hR_o (by positivity : 0 < c / (3 * K)),
        ht_lb_fin, eventually_ge_atTop 1] with N hN ⟨_, _⟩ _
      have hR_nn : 0 ≤ R N := by dsimp only [R]; positivity
      have hQ_nn : 0 ≤ Q N := by dsimp only [Q]; positivity
      simp only [Real.norm_eq_abs, abs_of_nonneg hR_nn, abs_of_nonneg hQ_nn] at hN
      calc K * R N ≤ K * (c / (3 * K) * Q N) := mul_le_mul_of_nonneg_left hN hK_pos.le
        _ = (c / 3) * Q N := by field_simp [hK_pos.ne']
    filter_upwards [hmax, ht_ub, ht_lb_fin, hR_lb, htN_ev, hQ_ev, hlog_ev, hR_ev,
      eventually_ge_atTop (max 3 (2 * k))] with
      N hmaxN htN_ub ⟨htN_lb, htN_pos⟩ ⟨hα0, hc₀_le⟩ htN_sq hQk hQN hQR hN_ge
    have hN3 : 3 ≤ N := (le_max_left 3 (2 * k)).trans hN_ge
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have h2mN : 2 * m N ≤ N := by
      have hle : ((2 * m N : ℕ) : ℝ) ≤ N := by
        rw [div_le_iff₀ hN_pos] at htN_ub
        push_cast; linarith
      exact Nat.cast_le.mp hle
    have hmk : m N + k ≤ N := by
      have h2kN : 2 * k ≤ N := le_trans (le_max_right 3 (2 * k)) hN_ge
      omega
    have hbd := hfin (H N) hmaxN
      (by simpa only [Fintype.card_fin] using htN_lb)
      (by simpa only [Fintype.card_fin] using h2mN)
      (by simpa only [Fintype.card_fin] using hmk) hα0
    simp only [Fintype.card_fin] at hbd
    change p N ≤ _ at hbd
    have hkC_pos : 0 < kappaDiffConst k := kappaDiffConst_pos (by omega)
    have hden1 :
        0 < 8 * (kappaDiffConst k * C) ^ 2 * t N ^ (2 * k - 3) * (N : ℝ) ^ (2 * r - 3) := by
      positivity
    have hdenR : 0 < t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1) := by positivity
    have ht_pow : t N ^ (2 * k - 1) = t N ^ (2 * k - 3) * t N ^ 2 := by
      rw [← pow_add, show (2 * k - 3) + 2 = 2 * k - 1 by omega]
    have hN_pow : (N : ℝ) ^ (2 * r - 1) = (N : ℝ) ^ (2 * r - 3) * (N : ℝ) ^ 2 := by
      rw [← pow_add, show (2 * r - 3) + 2 = 2 * r - 1 by omega]
    have hexp1_le : -(α N) ^ 2 /
        (8 * (kappaDiffConst k * C) ^ 2 * t N ^ (2 * k - 3) * (N : ℝ) ^ (2 * r - 3)) ≤
        -K * R N := by
      rw [neg_div, neg_mul, neg_le_neg_iff]
      dsimp only [R]
      rw [mul_div_assoc', div_le_div_iff₀ hdenR hden1]
      calc K * (α N) ^ 2 *
              (8 * (kappaDiffConst k * C) ^ 2 * t N ^ (2 * k - 3) * (N : ℝ) ^ (2 * r - 3))
          = (α N) ^ 2 * (8 * (kappaDiffConst k * C) ^ 2 * K) *
              (t N ^ (2 * k - 3) * (N : ℝ) ^ (2 * r - 3)) := by ring
        _ ≤ (α N) ^ 2 * (t N * N) ^ 2 *
              (t N ^ (2 * k - 3) * (N : ℝ) ^ (2 * r - 3)) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left htN_sq (sq_nonneg _)) (by positivity)
        _ = (α N) ^ 2 * (t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1)) := by
            rw [ht_pow, hN_pow]; ring
    have hterm1 : 2 * Real.exp (-(α N) ^ 2 /
        (8 * (kappaDiffConst k * C) ^ 2 * t N ^ (2 * k - 3) * (N : ℝ) ^ (2 * r - 3))) ≤
        2 * Real.exp (-K * R N) := by gcongr
    have hε_eq : 8 * ε ^ 2 * (k : ℝ) ^ 2 = 1 / K := by
      dsimp only [ε]
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hK_pos.ne']
    have hexp2_eq : -(α N) ^ 2 /
        (8 * ε ^ 2 * (k : ℝ) ^ 2 * t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1)) = -K * R N := by
      rw [mul_assoc (8 * ε ^ 2 * (k : ℝ) ^ 2), hε_eq]
      dsimp only [R]; field_simp [hK_pos.ne']
    have hterm2 : 2 * Real.exp (-(α N) ^ 2 /
        (8 * ε ^ 2 * (k : ℝ) ^ 2 * t N ^ (2 * k - 1) * (N : ℝ) ^ (2 * r - 1))) =
        2 * Real.exp (-K * R N) := by rw [hexp2_eq]
    have hk_pos : (0 : ℝ) < k := by positivity
    have hcoef : (k : ℝ) * (N : ℝ) ^ 3 = Real.exp (Real.log k + 3 * Real.log N) := by
      rw [Real.exp_add, Real.exp_log hk_pos,
        show (3 : ℝ) * Real.log N = ((3 : ℕ) : ℝ) * Real.log N by norm_num,
        Real.exp_nat_mul, Real.exp_log hN_pos]
    have hterm3 : 2 * k * (N : ℝ) ^ 3 *
        Real.exp (-c * t N ^ (((k : ℝ) - 1) / ((r : ℝ) - 1)) * N) ≤
        2 * Real.exp (-K * R N) := by
      rw [mul_assoc (-c), mul_assoc 2 (k : ℝ) ((N : ℝ) ^ 3),
        mul_assoc 2 ((k : ℝ) * (N : ℝ) ^ 3), hcoef, ← Real.exp_add]
      gcongr
      change Real.log k + 3 * Real.log N + -c * Q N ≤ -K * R N
      linarith
    have h6 : (6 : ℝ) * Real.exp (-K * R N) ≤ Real.exp (-(M : ℝ) * R N) := by
      rw [show (6 : ℝ) = Real.exp (Real.log 6) from (Real.exp_log (by norm_num)).symm,
        ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hKM : Real.log 6 ≤ (K - M) * R N := by
        calc Real.log 6 = (Real.log 6 / c₀ ^ 2) * c₀ ^ 2 := by field_simp [hc₀.ne']
          _ ≤ (Real.log 6 / c₀ ^ 2 + 1) * c₀ ^ 2 := by nlinarith [sq_pos_of_pos hc₀]
          _ ≤ (Real.log 6 / c₀ ^ 2 + 1) * R N :=
              mul_le_mul_of_nonneg_left hc₀_le (by positivity)
          _ = (K - M) * R N := by dsimp only [K]; ring
      linarith
    dsimp only [t] at hterm1 hterm2 hterm3
    exact hbd.trans (le_trans (by linarith [hterm1, hterm2, hterm3]) h6)
  choose N₀ hN₀ using fun M : ℕ ↦ Filter.eventually_atTop.mp (hM M)
  let N₁ : ℕ → ℕ := Nat.rec 0 fun M prev ↦ max (prev + 1) (N₀ (M + 1))
  have hN₁_mono : StrictMono N₁ := strictMono_nat_of_lt_succ fun M ↦
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hN₁_id : ∀ M : ℕ, M ≤ N₁ M := hN₁_mono.id_le
  let decLeN : ∀ N : ℕ, DecidablePred (fun M ↦ N₁ M ≤ N) := fun N M ↦ Nat.decLe (N₁ M) N
  let S : ℕ → Finset ℕ := fun N ↦
    @Finset.filter ℕ (fun M ↦ N₁ M ≤ N) (decLeN N) (Finset.range (N + 1))
  let idx : ℕ → ℕ := fun N ↦ (S N).sup id
  refine ⟨fun N ↦ (idx N : ℝ), ?_, ?_⟩
  · rw [tendsto_atTop_atTop]
    intro B
    obtain ⟨M, hM_ge⟩ := exists_nat_ge B
    refine ⟨N₁ M, fun N hN ↦ ?_⟩
    have hmem : M ∈ S N :=
      (@Finset.mem_filter ℕ (fun M ↦ N₁ M ≤ N) (decLeN N) (Finset.range (N + 1)) M).mpr
        ⟨Finset.mem_range.mpr (by have := hN₁_id M; omega), hN⟩
    have hle : M ≤ idx N := Finset.le_sup (f := id) hmem
    exact hM_ge.trans (Nat.cast_le.mpr hle)
  · rw [Filter.eventually_atTop]
    refine ⟨N₁ 1, fun N hN ↦ ?_⟩
    have h1_mem : 1 ∈ S N :=
      (@Finset.mem_filter ℕ (fun M ↦ N₁ M ≤ N) (decLeN N) (Finset.range (N + 1)) 1).mpr
        ⟨Finset.mem_range.mpr (by have := hN₁_id 1; omega), hN⟩
    obtain ⟨M, hM_mem, hM_eq⟩ := Finset.exists_mem_eq_sup (S N) ⟨1, h1_mem⟩ id
    have hidx : idx N = M := hM_eq
    have hM1 : 1 ≤ M := by
      have h1_le : 1 ≤ (S N).sup id := Finset.le_sup (f := id) h1_mem
      rw [hM_eq] at h1_le; exact h1_le
    have hN₁M : N₁ M ≤ N :=
      ((@Finset.mem_filter ℕ (fun M ↦ N₁ M ≤ N) (decLeN N) (Finset.range (N + 1)) M).mp
        hM_mem).2
    have hN₀M : N₀ M ≤ N := by
      have hsucc : N₀ ((M - 1) + 1) ≤ N₁ ((M - 1) + 1) := le_max_right _ _
      rw [Nat.sub_add_cancel hM1] at hsucc
      exact hsucc.trans hN₁M
    dsimp only
    rw [hidx]
    exact (hN₀ M N hN₀M).trans_eq (congrArg Real.exp (by dsimp only [R]; ring))

private lemma cycleHypergraph_fin_ne {N : ℕ} [NeZero N] (hN : 3 ≤ N) :
    (1 : Fin N) ≠ 0 ∧ (1 + 1 : Fin N) ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hv := congrArg Fin.val h
    rw [Fin.val_one' N, Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < N)] at hv
    exact Nat.one_ne_zero hv
  · have hv := congrArg Fin.val h
    rw [Fin.val_add, Fin.val_one' N, Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < N),
      Nat.mod_eq_of_lt (by omega : 2 < N)] at hv
    omega

private noncomputable def cycleHypergraphOf (N : ℕ) [NeZero N] (hN : 3 ≤ N) :
    WeightedUniformHypergraph 2 (Fin N) :=
  let f : Fin N → Finset (Fin N) := fun i ↦ {i, i + 1}
  WeightedUniformHypergraph.ofUniform ⟨Finset.univ.image f, fun e he ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    have hne : i ≠ i + 1 := fun h ↦ by
      have h1 : (1 : Fin N) = 0 := by simpa using h.symm
      exact (cycleHypergraph_fin_ne hN).1 h1
    exact Finset.card_pair hne⟩

private noncomputable def cycleHypergraph (N : ℕ) : WeightedUniformHypergraph 2 (Fin N) :=
  if hN : 3 ≤ N then @cycleHypergraphOf N ⟨by omega⟩ hN else 0

private lemma cycleHypergraph_inj {N : ℕ} [NeZero N] (hN : 3 ≤ N) :
    Function.Injective (fun i : Fin N ↦ ({i, i + 1} : Finset (Fin N))) := by
  obtain ⟨h1_ne, h2_ne⟩ := cycleHypergraph_fin_ne hN
  intro i j hEq
  dsimp only at hEq
  have hi : i ∈ ({j, j + 1} : Finset (Fin N)) := hEq ▸ Finset.mem_insert_self i _
  rcases Finset.mem_insert.mp hi with rfl | hi'
  · rfl
  · have hi1 : i = j + 1 := Finset.mem_singleton.mp hi'
    have hi_succ : i + 1 ∈ ({j, j + 1} : Finset (Fin N)) :=
      hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rcases Finset.mem_insert.mp hi_succ with hA | hB
    · exfalso; apply h2_ne; apply add_left_cancel (a := j)
      simpa [hi1, add_assoc] using hA
    · exfalso; apply h1_ne; apply add_left_cancel (a := j + 1)
      simpa [hi1, add_assoc] using hB

private lemma cycleHypergraph_maxSetDegree {N : ℕ} (hN : 3 ≤ N) :
    (cycleHypergraph N).maxSetDegree 2 ≤ 1 := by
  rw [cycleHypergraph, dite_eq_left hN, cycleHypergraphOf]
  refine (WeightedUniformHypergraph.maxSetDegree_le_iff _ zero_le_one).mpr fun R hR ↦ ?_
  rw [WeightedUniformHypergraph.setDegree_eq_weight_of_card_eq _ hR,
    WeightedUniformHypergraph.ofUniform_weight_eq_ite]
  split_ifs <;> norm_num

private lemma cycleHypergraph_edgeWeightSum {N : ℕ} (hN : 3 ≤ N) :
    (cycleHypergraph N).edgeWeightSum = N := by
  have : NeZero N := ⟨by omega⟩
  rw [cycleHypergraph, dite_eq_left hN, cycleHypergraphOf,
    WeightedUniformHypergraph.ofUniform_edgeWeightSum,
    Finset.card_image_of_injective _ (cycleHypergraph_inj hN),
    Finset.card_univ, Fintype.card_fin]

private lemma cycleHypergraph_degree {N : ℕ} (hN : 3 ≤ N) (x : Fin N) :
    (cycleHypergraph N).degree x = 2 := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨h1_ne, _⟩ := cycleHypergraph_fin_ne hN
  let f : Fin N → Finset (Fin N) := fun i ↦ {i, i + 1}
  rw [cycleHypergraph, dite_eq_left hN, cycleHypergraphOf,
    WeightedUniformHypergraph.degree_def, WeightedUniformHypergraph.ofUniform_setDegree]
  have hfilt : ((Finset.univ.image f).filter ({x} ⊆ ·)) =
      (Finset.univ.filter (fun i : Fin N ↦ {x} ⊆ f i)).image f := by
    ext e; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨i, hi⟩, hx⟩ ↦ ⟨i, hi ▸ hx, hi⟩, fun ⟨i, hx, hi⟩ ↦ ⟨⟨i, hi⟩, hi ▸ hx⟩⟩
  have hsub_eq : Finset.univ.filter (fun i : Fin N ↦ {x} ⊆ f i) = {x, x - 1} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.singleton_subset_iff, f,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr (eq_sub_iff_add_eq.mpr h.symm)
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (by rw [sub_add_cancel])
  have hne : x ≠ x - 1 := fun h ↦ h1_ne (by
    have h' := congrArg (· + 1) h.symm
    simpa [sub_add_cancel] using h')
  rw [hfilt, Finset.card_image_of_injective _ (cycleHypergraph_inj hN), hsub_eq,
    Finset.card_pair hne]
  norm_num

private lemma cycleHypergraph_degreeProcess_zero {N m : ℕ} (hN : 3 ≤ N) (hm : m ≤ N)
    (σ : VertexOrdering (Fin N)) :
    (cycleHypergraph N).degreeProcess m σ = 0 := by
  rw [WeightedUniformHypergraph.degreeProcess_def]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  obtain ⟨hi1, him⟩ := Finset.mem_Icc.mp hi
  have hiN : i ≤ Fintype.card (Fin N) := by simpa using him.trans hm
  have hstep : (cycleHypergraph N).stepIncrement 1 i = fun _ ↦ (2 : ℝ) := funext fun ω ↦ by
    rw [(cycleHypergraph N).stepIncrement_one_eq_degree hi1 hiN ω, cycleHypergraph_degree hN]
  have hce : (uniformOrderingMeasure (Fin N))[(cycleHypergraph N).stepIncrement 1 i |
      orderingFiltration (Fin N) (i - 1)] σ = 2 := by
    rw [hstep, condExp_orderingFiltration_step hi1 hiN (fun _ _ ↦ (2 : ℝ)) σ]
    have hc : #(Finset.univ \ orderingPrefix σ (i - 1)) = Fintype.card (Fin N) - (i - 1) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        card_orderingPrefix, Nat.min_eq_left (by omega)]
    have hden_eq : (Fintype.card (Fin N) - ((i : ℝ) - 1)) =
        (#(Finset.univ \ orderingPrefix σ (i - 1)) : ℝ) := by
      rw [hc, Nat.cast_sub (by omega : i - 1 ≤ Fintype.card (Fin N)), Nat.cast_sub hi1,
        Nat.cast_one]
    have hden_ne : (Fintype.card (Fin N) - ((i : ℝ) - 1)) ≠ 0 := by
      have : ((i - 1 : ℕ) : ℝ) < Fintype.card (Fin N) := by
        exact_mod_cast (by omega : i - 1 < Fintype.card (Fin N))
      rw [Nat.cast_sub hi1, Nat.cast_one] at this; linarith
    rw [Finset.sum_const, nsmul_eq_mul, ← hden_eq, mul_div_cancel_left₀ 2 hden_ne]
  rw [WeightedUniformHypergraph.centeredIncrement_def, hce, hstep]
  dsimp only
  rw [sub_self, mul_zero]

/-- **Small-`α` counterexample for Proposition 5.1 (`irreg.tex` L932–938)**: omitting a lower
bound on `α_N`
falsifies `prop:approx`. Using the $2$-regular cycle $C_N$ (`k = r = 2`, `C = 1`),
`m N = 6q + 1` for `N = 12q + 4`, and `α N = 1 / 5`, we have `Λ ≡ 0` while `|D| ≥ 1 / 5`
everywhere, so `P(|D - Λ| ≥ α_N) = 1` infinitely often, contradicting `exp(-ω_N α_N^2 / ...)`. -/
theorem exists_prop_approx_counterexample_small_alpha :
    ∃ (H : ∀ N : ℕ, WeightedUniformHypergraph 2 (Fin N)) (m : ℕ → ℕ) (α : ℕ → ℝ),
      (∀ᶠ N in atTop, (H N).maxSetDegree 2 ≤ (1 : ℝ)) ∧
      ((fun N : ℕ ↦ (Real.log N / N) ^ (((2 : ℝ) - 1) / ((2 : ℝ) - 1))) =o[atTop]
        fun N ↦ (m N : ℝ) / N) ∧
      (∀ᶠ N in atTop, (m N : ℝ) / N ≤ 1 / 2) ∧
      (∀ N : ℕ, 0 < α N) ∧
      (α =o[atTop] fun N : ℕ ↦
        ((m N : ℝ) / N) ^ ((2 : ℝ) - 1 / 2 + ((2 : ℝ) - 1) / (2 * ((2 : ℝ) - 1))) *
          (N : ℝ) ^ 2) ∧
      ¬ ∃ ω : ℕ → ℝ, Tendsto ω atTop atTop ∧
        ∀ᶠ N in atTop,
          (uniformOrderingMeasure (Fin N)).real
            {σ : VertexOrdering (Fin N) |
              α N ≤ |(H N).uniformDev (m N) (orderingPrefix σ (m N) : Set (Fin N)) -
                (H N).degreeProcess (m N) σ|} ≤
            Real.exp (-ω N * (α N) ^ 2 /
              (((m N : ℝ) / N) ^ (2 * 2 - 1) * (N : ℝ) ^ (2 * 2 - 1))) := by
  let H : ∀ N : ℕ, WeightedUniformHypergraph 2 (Fin N) := cycleHypergraph
  let m : ℕ → ℕ := fun N ↦ if N % 12 = 4 then 6 * (N / 12) + 1 else N / 2
  let α : ℕ → ℝ := fun _ ↦ 1 / 5
  have hm_ub : ∀ N : ℕ, 2 * m N ≤ N := fun N ↦ by dsimp only [m]; split_ifs <;> omega
  have hm_lb : ∀ N : ℕ, 12 ≤ N → N ≤ 3 * m N := fun N hN ↦ by
    dsimp only [m]; split_ifs <;> omega
  refine ⟨H, m, α, ?_, ?_, ?_, fun _ ↦ by norm_num, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 3] with N hN
    exact cycleHypergraph_maxSetDegree hN
  · rw [Asymptotics.isLittleO_iff]
    intro δ hδ
    have hlog_sqrt : ∀ N : ℕ, 1 ≤ N → Real.log (N : ℝ) ≤ 2 * Real.sqrt N := fun N hN1 ↦ by
      have hN_pos : (0 : ℝ) < N := by positivity
      have hs_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
      have h1 : Real.log (Real.sqrt N) ≤ Real.sqrt N :=
        (Real.log_le_sub_one_of_pos hs_pos).trans (by linarith)
      have h2 : Real.log (N : ℝ) = 2 * Real.log (Real.sqrt N) := by
        rw [show (2 : ℝ) * Real.log (Real.sqrt N) =
            ((2 : ℕ) : ℝ) * Real.log (Real.sqrt N) by norm_num,
          ← Real.log_pow, Real.sq_sqrt hN_pos.le]
      linarith
    obtain ⟨B, hB⟩ := exists_nat_ge ((6 / δ) ^ 2)
    filter_upwards [eventually_ge_atTop (max 12 (B + 1))] with N hN
    have hN12 : 12 ≤ N := (le_max_left _ _).trans hN
    have hNB : B + 1 ≤ N := (le_max_right _ _).trans hN
    have hN_pos : (0 : ℝ) < N := by positivity
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    have hm_ge : (1 : ℝ) / 3 ≤ (m N : ℝ) / N := by
      rw [le_div_iff₀ hN_pos]
      have h3m : (N : ℝ) ≤ 3 * (m N : ℝ) := by exact_mod_cast hm_lb N hN12
      linarith
    have hsqrt : 6 / δ ≤ Real.sqrt N := by
      have hsq : (6 / δ) ^ 2 ≤ N := hB.trans (by exact_mod_cast (by omega : B ≤ N))
      exact Real.le_sqrt_of_sq_le hsq
    have hexp1 : (((2 : ℝ) - 1) / ((2 : ℝ) - 1)) = 1 := by norm_num
    rw [hexp1, Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hlog_nn hN_pos.le), abs_of_nonneg (by positivity)]
    calc Real.log (N : ℝ) / N ≤ (2 * Real.sqrt N) / N :=
          div_le_div_of_nonneg_right (hlog_sqrt N (by omega)) hN_pos.le
      _ = 2 / Real.sqrt N := by
          have hsqN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN_pos.le
          calc (2 * Real.sqrt N) / N
              = (2 * Real.sqrt N) / (Real.sqrt N * Real.sqrt N) := by rw [hsqN]
            _ = 2 / Real.sqrt N := by field_simp [Real.sqrt_ne_zero'.mpr hN_pos]
      _ ≤ 2 / (6 / δ) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hsqrt
      _ = δ * (1 / 3) := by field_simp [hδ.ne']; ring
      _ ≤ δ * ((m N : ℝ) / N) := mul_le_mul_of_nonneg_left hm_ge hδ.le
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < N := by positivity
    rw [div_le_iff₀ hN_pos]
    have h2mN : ((2 * m N : ℕ) : ℝ) ≤ N := Nat.cast_le.mpr (hm_ub N)
    push_cast at h2mN; linarith
  · rw [Asymptotics.isLittleO_iff]
    intro δ hδ
    have hexp2 : (2 : ℝ) - 1 / 2 + ((2 : ℝ) - 1) / (2 * ((2 : ℝ) - 1)) = (2 : ℝ) := by norm_num
    obtain ⟨B, hB⟩ := exists_nat_ge (1 / (5 * δ))
    filter_upwards [eventually_ge_atTop (max 12 (3 * (B + 1)))] with N hN
    have hN12 : 12 ≤ N := (le_max_left _ _).trans hN
    have hNB : 3 * (B + 1) ≤ N := (le_max_right _ _).trans hN
    have hN_pos : (0 : ℝ) < N := by positivity
    have hm_ge_B : (B + 1 : ℝ) ≤ m N := by
      have h3 : 3 * (B + 1) ≤ 3 * m N := hNB.trans (hm_lb N hN12)
      exact_mod_cast (by omega : B + 1 ≤ m N)
    have hm_sq : 1 / (5 * δ) ≤ (m N : ℝ) ^ 2 := by
      have h1 : 1 / (5 * δ) ≤ (m N : ℝ) := hB.trans (by linarith)
      have h2 : (1 : ℝ) ≤ m N := by linarith [show (1 : ℝ) ≤ B + 1 by linarith]
      nlinarith
    rw [hexp2, Real.rpow_two, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hN_pos.ne')]
    simp only [α, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (1 : ℝ) / 5),
      abs_of_nonneg (sq_nonneg (m N : ℝ))]
    rw [div_le_iff₀ (by positivity)] at hm_sq
    linarith
  · rintro ⟨ω, hω_top, hω_ev⟩
    rw [Filter.eventually_atTop] at hω_ev
    obtain ⟨N₀, hN₀⟩ := hω_ev
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (tendsto_atTop.mp hω_top 1)
    set q : ℕ := max 1 (max N₀ N₁)
    set N : ℕ := 12 * q + 4
    have hq1 : 1 ≤ q := le_max_left _ _
    have hq0 : N₀ ≤ q := le_trans (le_max_left _ _) (le_max_right 1 _)
    have hq2 : N₁ ≤ q := le_trans (le_max_right _ _) (le_max_right 1 _)
    have hN_ge0 : N₀ ≤ N := by omega
    have hN_ge1 : N₁ ≤ N := by omega
    have hN3 : 3 ≤ N := by omega
    have hmN_eq : m N = 6 * q + 1 := by
      dsimp only [m]
      have hmod : N % 12 = 4 := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hmod h]
      congr 1; omega
    have hbd := hN₀ N hN_ge0
    have hω_pos : 1 ≤ ω N := hN₁ N hN_ge1
    have hind_int : ∀ σ : VertexOrdering (Fin N), ∃ n : ℕ,
        (H N).inducedCount (orderingPrefix σ (m N) : Set (Fin N)) = n := fun σ ↦ by
      have : NeZero N := ⟨by omega⟩
      let f : Fin N → Finset (Fin N) := fun i ↦ {i, i + 1}
      let edges : Finset (Finset (Fin N)) := Finset.univ.image f
      refine ⟨∑ S ∈ (orderingPrefix σ (m N)).powersetCard 2, if S ∈ edges then 1 else 0, ?_⟩
      rw [← WeightedUniformHypergraph.partialCount_self,
        WeightedUniformHypergraph.partialCount_eq_sum_powersetCard_setDegree, Nat.cast_sum]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hSc : #S = 2 := (Finset.mem_powersetCard.mp hS).2
      dsimp only [H]
      rw [cycleHypergraph, dite_eq_left hN3, cycleHypergraphOf,
        WeightedUniformHypergraph.setDegree_eq_weight_of_card_eq _ hSc,
        WeightedUniformHypergraph.ofUniform_weight_eq_ite]
      dsimp only [edges, f]
      split_ifs <;> simp
    have hmean : (H N).uniformMean (m N) = 3 * (q : ℝ) - (q : ℝ) / (4 * (q : ℝ) + 1) := by
      have hm_le : m N ≤ Fintype.card (Fin N) := by simp; omega
      rw [(H N).uniformMean_eq hm_le, Fintype.card_fin,
        cycleHypergraph_edgeWeightSum hN3, hmN_eq]
      rw [show 6 * q + 1 = (6 * q) + 1 by omega, Nat.descFactorial_succ, Nat.descFactorial_one,
        show N = (12 * q + 3) + 1 by omega, Nat.descFactorial_succ, Nat.descFactorial_one]
      have hqR : (0 : ℝ) < q := by positivity
      push_cast
      field_simp
      ring
    have hevent_univ : {σ : VertexOrdering (Fin N) |
        α N ≤ |(H N).uniformDev (m N) (orderingPrefix σ (m N) : Set (Fin N)) -
          (H N).degreeProcess (m N) σ|} = Set.univ := by
      ext σ; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      obtain ⟨n, hn⟩ := hind_int σ
      rw [WeightedUniformHypergraph.uniformDev_def, hn, hmean,
        cycleHypergraph_degreeProcess_zero hN3 (by omega), sub_zero]
      have hqR1 : (1 : ℝ) ≤ q := by exact_mod_cast hq1
      have hq_lb : (1 : ℝ) / 5 ≤ (q : ℝ) / (4 * (q : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      have hq_ub : (q : ℝ) / (4 * (q : ℝ) + 1) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      dsimp only [α]
      rcases le_or_gt (3 * q) n with hge | hlt
      · have hn_ge : 3 * (q : ℝ) ≤ n := by exact_mod_cast hge
        rw [abs_of_nonneg (by linarith)]; linarith
      · have hn_le : (n : ℝ) + 1 ≤ 3 * (q : ℝ) := by exact_mod_cast hlt
        rw [abs_of_nonpos (by linarith)]; linarith
    rw [hevent_univ, probReal_univ] at hbd
    have hneg : -ω N * (α N) ^ 2 /
        (((m N : ℝ) / N) ^ (2 * 2 - 1) * (N : ℝ) ^ (2 * 2 - 1)) < 0 := by
      have hm_pos : (0 : ℝ) < m N := by rw [hmN_eq]; positivity
      have hN_pos : (0 : ℝ) < N := by positivity
      have hα_pos : (0 : ℝ) < α N := by dsimp only [α]; norm_num
      have hden_pos : 0 < ((m N : ℝ) / N) ^ (2 * 2 - 1) * (N : ℝ) ^ (2 * 2 - 1) := by positivity
      rw [neg_mul, neg_div, neg_lt_zero]
      exact div_pos (mul_pos (by linarith) (sq_pos_of_pos hα_pos)) hden_pos
    linarith [Real.exp_lt_one_iff.mpr hneg]

end DegreeApprox

end Papers.arxiv_2012_09280

