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

public import Papers.arxiv_2012_09280.ExposureDefs
public import PaperLib.Probability.Martingale.Azuma
public import PaperLib.Probability.Martingale.Concentration
public import PaperLib.Probability.Martingale.ConverseFreedman

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Martingale Representation and Concentration Inequalities

Formalization of Section 2 (`\label{sec:Aux}`, `\label{sec:Mart}`) of Griffiths–Koch–Secco
(`arXiv:2012.09280`):

1. **Martingale representation of uniform subset deviations** (`lem:Mart`, `eq:Mart`): exact
   conditional expectation formula `condExp_partialCount_orderingFiltration`, Doob potential
   telescoping proof of `WeightedUniformHypergraph.martingale_representation`, and general
   sequential martingale constructor `WeightedUniformHypergraph.martingale_weightedCenteredSum`.
2. **Hoeffding–Azuma inequality** (`lem:HA`): `hoeffding_azuma_upper`, `hoeffding_azuma_lower`,
   and `hoeffding_azuma_abs` (plus non-strict variants) derived from
   `PaperLib.Probability.Martingale.Azuma`.
3. **Freedman's inequality** (`lem:Freedman`): `predictableQuadVariation_eq_sum_Icc`,
   `freedman_upper`, and `freedman_abs` with exact `2 * (β + R * α)` denominator derived from
   `PaperLib.Probability.Martingale.Concentration`.
4. **Converse Freedman inequality and sharpness** (`lem:Freedman_converse`):
   `converse_freedman_finite`, `converse_freedman_finite_sub`, and `converse_freedman` derived
   from `PaperLib.Probability.Martingale.ConverseFreedman`, plus sharpness counterexamples
   `exists_converse_freedman_counterexample_delta_gt_one` and
   `exists_converse_freedman_counterexample_quadVar_le`.
5. **Non-vacuity witness**: `WeightedUniformHypergraph.starFinFour_martingale_witness` on `Fin 4`.

## Main declarations

- `Papers.«arxiv-2012.09280».WeightedUniformHypergraph.condExp_partialCount_orderingFiltration`
- `Papers.«arxiv-2012.09280».WeightedUniformHypergraph.martingale_representation`
- `Papers.«arxiv-2012.09280».WeightedUniformHypergraph.weightedCenteredSum`
- `Papers.«arxiv-2012.09280».WeightedUniformHypergraph.martingale_weightedCenteredSum`
- `Papers.«arxiv-2012.09280».hoeffding_azuma_upper`
- `Papers.«arxiv-2012.09280».hoeffding_azuma_lower`
- `Papers.«arxiv-2012.09280».hoeffding_azuma_abs`
- `Papers.«arxiv-2012.09280».predictableQuadVariation_eq_sum_Icc`
- `Papers.«arxiv-2012.09280».freedman_upper`
- `Papers.«arxiv-2012.09280».freedman_abs`
- `Papers.«arxiv-2012.09280».converse_freedman_finite`
- `Papers.«arxiv-2012.09280».converse_freedman_finite_sub`
- `Papers.«arxiv-2012.09280».converse_freedman`
- `Papers.«arxiv-2012.09280».exists_converse_freedman_counterexample_delta_gt_one`
- `Papers.«arxiv-2012.09280».exists_converse_freedman_counterexample_quadVar_le`
- `Papers.«arxiv-2012.09280».WeightedUniformHypergraph.starFinFour_martingale_witness`

## Source correspondence

`irreg.tex` Section 2 (lines 609–695):
- Sec. 2.1 (`\label{lem:Mart}`, `\label{eq:Mart}`): `martingale_representation` (with tacit
  domain bound `m + k ≤ Fintype.card V`, satisfied throughout the paper where `m ≤ N / 2` and
  `2 * k ≤ N`).
- Sec. 2.2 (`\label{lem:HA}`): `hoeffding_azuma_upper`, `hoeffding_azuma_lower`,
  `hoeffding_azuma_abs`.
- Sec. 2.2 (`\label{lem:Freedman}`): `freedman_upper`, `freedman_abs`.
- Sec. 2.2 (`\label{lem:Freedman_converse}`): `converse_freedman_finite`,
  `converse_freedman_finite_sub`, `converse_freedman`.

## Formalization notes

- In `irreg.tex` lines 689–695 (`\label{lem:Freedman_converse}`), the converse Freedman bound is
  stated for a finite-horizon martingale `(S_i)_{i=0}^m` without explicitly requiring `δ ≤ 1` or
  that quadratic variation crosses `β` (or adding the uncrossed residual `{V(m) ≤ β}`).
  `exists_converse_freedman_counterexample_delta_gt_one` and
  `exists_converse_freedman_counterexample_quadVar_le` verify the necessity of both conditions.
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

/-! ### 1. Martingale Representation (`lem:Mart`, `eq:Mart`) -/

namespace WeightedUniformHypergraph

section MartingaleRepresentation

private lemma real_choose_identity (k s : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    ((k : ℝ) - (s : ℝ)) * (s.choose (l - 1) : ℝ) =
      ((k : ℝ) - (l : ℝ) + 1) * (s.choose (l - 1) : ℝ) - (l : ℝ) * (s.choose l : ℝ) := by
  have hmul : (l : ℝ) * (s.choose l : ℝ) =
      ((s : ℝ) - (l : ℝ) + 1) * (s.choose (l - 1) : ℝ) := by
    rcases lt_or_ge s l with hsl | hsl
    · rw [Nat.choose_eq_zero_of_lt hsl, Nat.cast_zero, mul_zero]
      rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hsl) with hEq | hlt
      · have hs : (s : ℝ) = (l : ℝ) - 1 := by
          have : s + 1 = l := by omega
          have := congrArg (Nat.cast (R := ℝ)) this; push_cast at this; linarith
        rw [hs]; ring
      · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
    · have hnat := Nat.choose_succ_right_eq s (l - 1)
      rw [Nat.sub_add_cancel hl] at hnat
      have hr := congrArg (Nat.cast (R := ℝ)) hnat
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show l - 1 ≤ s by omega),
        Nat.cast_sub hl, Nat.cast_one] at hr; linarith
  linarith

private lemma partialCount_zero {k : ℕ} {V : Type*} [Finite V]
    (H : WeightedUniformHypergraph k V) (B : Finset V) :
    H.partialCount 0 B = H.edgeWeightSum := by
  let _ := Fintype.ofFinite V; let _ := Classical.decEq V
  rw [partialCount_eq_sum_choose, edgeWeightSum_def]; simp

private lemma partialCount_cons {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : WeightedUniformHypergraph k V) {l : ℕ} (hl : 1 ≤ l) (B : Finset V) {x : V}
    (hx : x ∉ B) :
    H.partialCount l (B.cons x hx) = H.partialCount l B +
      ∑ e : Finset V, if x ∈ e then H.weight e * ((#(e ∩ B)).choose (l - 1) : ℝ) else 0 := by
  rw [partialCount_eq_sum_choose, partialCount_eq_sum_choose, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hxe : x ∈ e
  · have hinter : e ∩ B.cons x hx = (e ∩ B).cons x (fun h ↦ hx (Finset.mem_inter.mp h).2) := by
      ext y; simp only [Finset.mem_inter, Finset.mem_cons]
      exact ⟨fun ⟨hy, h⟩ ↦ h.elim (fun h' ↦ Or.inl h') (fun hyB ↦ Or.inr ⟨hy, hyB⟩),
        fun h ↦ h.elim (fun h' ↦ ⟨h' ▸ hxe, Or.inl h'⟩) (fun ⟨hy, hyB⟩ ↦ ⟨hy, Or.inr hyB⟩)⟩
    rw [hinter, Finset.card_cons]
    conv_lhs =>
      rw [← Nat.sub_add_cancel hl, Nat.choose_succ_succ, Nat.succ_eq_add_one,
        Nat.sub_add_cancel hl]
    simp only [hxe, ite_true, Nat.cast_add]; ring
  · have hinter : e ∩ B.cons x hx = e ∩ B := by
      ext y; simp only [Finset.mem_inter, Finset.mem_cons]
      exact ⟨fun ⟨hy, hyc⟩ ↦ ⟨hy, hyc.resolve_left (fun h ↦ hxe (h ▸ hy))⟩,
        fun ⟨hy, hyB⟩ ↦ ⟨hy, Or.inr hyB⟩⟩
    rw [hinter]; simp [hxe]

private lemma orderingPrefix_eq_of_lt {V : Type*} [Fintype V] (i : ℕ)
    {ω₁ ω₂ : VertexOrdering V}
    (h : ∀ j : Fin (Fintype.card V), j.val < i → ω₁.toEquiv j = ω₂.toEquiv j) :
    orderingPrefix ω₁ i = orderingPrefix ω₂ i := by
  ext x; simp only [mem_orderingPrefix_iff]
  exact ⟨fun ⟨j, hj, hx⟩ ↦ ⟨j, hj, (h j hj).symm.trans hx⟩,
    fun ⟨j, hj, hx⟩ ↦ ⟨j, hj, (h j hj).trans hx⟩⟩

/-- **Exact conditional expectation of `partialCount` given the first `i - 1` vertices**:
for `1 ≤ l` and `1 ≤ i ≤ |V|`,
`E[N_l(B_i) | F_{i-1}] = ((N - i + 1 - l)/(N - i + 1)) * N_l(B_{i-1}) +
((k - l + 1)/(N - i + 1)) * N_{l-1}(B_{i-1})`. -/
theorem condExp_partialCount_orderingFiltration {k : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) {l i : ℕ} (hl : 1 ≤ l) (hi1 : 1 ≤ i)
    (hiN : i ≤ Fintype.card V) (ω : VertexOrdering V) :
    (uniformOrderingMeasure V)[fun ω' ↦ H.partialCount l (orderingPrefix ω' i) |
        orderingFiltration V (i - 1)] ω =
      (((Fintype.card V : ℝ) - (i : ℝ) + 1 - (l : ℝ)) /
          ((Fintype.card V : ℝ) - (i : ℝ) + 1)) *
          H.partialCount l (orderingPrefix ω (i - 1)) +
        (((k : ℝ) - (l : ℝ) + 1) / ((Fintype.card V : ℝ) - (i : ℝ) + 1)) *
          H.partialCount (l - 1) (orderingPrefix ω (i - 1)) := by
  let _ := Classical.decEq V
  let B := orderingPrefix ω (i - 1)
  let F : Finset V → V → ℝ := fun B' x ↦ H.partialCount l B' +
    ∑ e : Finset V, if x ∈ e then H.weight e * ((#(e ∩ B')).choose (l - 1) : ℝ) else 0
  have hfun : (fun ω' ↦ H.partialCount l (orderingPrefix ω' i)) =
      fun ω' ↦ F (orderingPrefix ω' (i - 1)) (ω'.toEquiv ⟨i - 1, by omega⟩) := by
    ext ω'
    rw [orderingPrefix_eq_cons ω' hi1 hiN,
      H.partialCount_cons hl _ (notMem_orderingPrefix_pred ω' hi1 hiN)]
  rw [hfun, condExp_orderingFiltration_step hi1 hiN F ω]
  have hsdiff_card : #(Finset.univ \ B) = Fintype.card V - (i - 1) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ,
      show #B = i - 1 by dsimp only [B]; rw [card_orderingPrefix]; omega]
  have hden : (Fintype.card V : ℝ) - ((i : ℝ) - 1) = (Fintype.card V : ℝ) - (i : ℝ) + 1 := by ring
  have hden_nat : (Fintype.card V : ℝ) - ((i - 1 : ℕ) : ℝ) =
      (Fintype.card V : ℝ) - (i : ℝ) + 1 := by
    rw [Nat.cast_sub hi1, Nat.cast_one]; ring
  have hpos : (Fintype.card V : ℝ) - (i : ℝ) + 1 ≠ 0 := by
    have : i ≤ Fintype.card V := hiN
    linarith [show (i : ℝ) ≤ (Fintype.card V : ℝ) from Nat.cast_le.mpr this]
  have hsum : ∑ x ∈ Finset.univ \ B, F B x =
      ((Fintype.card V : ℝ) - (i : ℝ) + 1) * H.partialCount l B +
        (((k : ℝ) - (l : ℝ) + 1) * H.partialCount (l - 1) B - (l : ℝ) * H.partialCount l B) := by
    simp only [F, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hsdiff_card,
      Nat.cast_sub (show i - 1 ≤ Fintype.card V by omega), hden_nat]
    congr 1; rw [Finset.sum_comm]
    have he_eq : ∀ e : Finset V,
        (∑ x ∈ Finset.univ \ B,
          if x ∈ e then H.weight e * ((#(e ∩ B)).choose (l - 1) : ℝ) else 0) =
        ((k : ℝ) - (l : ℝ) + 1) * (H.weight e * ((#(e ∩ B)).choose (l - 1) : ℝ)) -
          (l : ℝ) * (H.weight e * ((#(e ∩ B)).choose l : ℝ)) := fun e ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        show (Finset.univ \ B).filter (· ∈ e) = e \ B by
          ext x; simp [Finset.mem_filter, Finset.mem_sdiff, and_comm]]
      rcases eq_or_lt_of_le (H.weight_nonneg e) with hw | hw
      · simp [← hw]
      · have hek : #e = k := H.card_eq_of_weight_pos hw
        have hle : #(e ∩ B) ≤ #e := Finset.card_le_card Finset.inter_subset_left
        have hcard : #(e \ B) = k - #(e ∩ B) := by
          have := Finset.card_sdiff_add_card_inter e B; omega
        rw [hcard, Nat.cast_sub (hek ▸ hle)]
        calc (((k : ℝ) - (#(e ∩ B) : ℝ)) * (H.weight e * ((#(e ∩ B)).choose (l - 1) : ℝ)))
            = H.weight e * (((k : ℝ) - (#(e ∩ B) : ℝ)) * ((#(e ∩ B)).choose (l - 1) : ℝ)) := by
                ring
          _ = H.weight e * (((k : ℝ) - (l : ℝ) + 1) * ((#(e ∩ B)).choose (l - 1) : ℝ) -
                (l : ℝ) * ((#(e ∩ B)).choose l : ℝ)) := by
                rw [real_choose_identity k (#(e ∩ B)) hl]
          _ = ((k : ℝ) - (l : ℝ) + 1) * (H.weight e * ((#(e ∩ B)).choose (l - 1) : ℝ)) -
                (l : ℝ) * (H.weight e * ((#(e ∩ B)).choose l : ℝ)) := by ring
    simp_rw [he_eq, Finset.sum_sub_distrib, ← Finset.mul_sum, ← H.partialCount_eq_sum_choose]
  change (∑ x ∈ Finset.univ \ B, F B x) / ((Fintype.card V : ℝ) - ((i : ℝ) - 1)) = _
  rw [hsum, hden]; field_simp [hpos]; ring

private lemma centeredIncrement_eq_partialCount_sub_condExp {k : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) {l i : ℕ} (hl : 1 ≤ l) (hi1 : 1 ≤ i)
    (hiN : i ≤ Fintype.card V) (ω : VertexOrdering V) :
    H.centeredIncrement l i ω = H.partialCount l (orderingPrefix ω i) -
      ((((Fintype.card V : ℝ) - (i : ℝ) + 1 - (l : ℝ)) /
          ((Fintype.card V : ℝ) - (i : ℝ) + 1)) *
          H.partialCount l (orderingPrefix ω (i - 1)) +
        (((k : ℝ) - (l : ℝ) + 1) / ((Fintype.card V : ℝ) - (i : ℝ) + 1)) *
          H.partialCount (l - 1) (orderingPrefix ω (i - 1))) := by
  have hsm_prev : StronglyMeasurable[orderingFiltration V (i - 1)]
      (fun ω' ↦ H.partialCount l (orderingPrefix ω' (i - 1))) :=
    stronglyMeasurable_orderingFiltration_iff.mpr fun ω₁ ω₂ h ↦ by
      rw [orderingPrefix_eq_of_lt (i - 1) h]
  have hsub := condExp_sub (μ := uniformOrderingMeasure V) (m := orderingFiltration V (i - 1))
    (Integrable.of_finite (f := fun ω' ↦ H.partialCount l (orderingPrefix ω' i)))
    (Integrable.of_finite (f := fun ω' ↦ H.partialCount l (orderingPrefix ω' (i - 1))))
  have hprev := condExp_of_stronglyMeasurable (μ := uniformOrderingMeasure V)
    ((orderingFiltration V).le (i - 1)) hsm_prev
    (Integrable.of_finite (f := fun ω' ↦ H.partialCount l (orderingPrefix ω' (i - 1))))
  have hstep : H.stepIncrement l i =
      (fun ω' ↦ H.partialCount l (orderingPrefix ω' i)) -
        (fun ω' ↦ H.partialCount l (orderingPrefix ω' (i - 1))) := by
    ext ω'; exact H.stepIncrement_def l i ω'
  rw [centeredIncrement_def, stepIncrement_def, hstep,
    eq_of_ae_eq_uniformOrderingMeasure hsub ω, Pi.sub_apply, congrFun hprev ω,
    H.condExp_partialCount_orderingFiltration hl hi1 hiN ω]
  ring

private noncomputable def martCoeff (N k m i l : ℕ) : ℝ :=
  ((N - m).descFactorial l : ℝ) * ((m - i).descFactorial (k - l) : ℝ) /
    ((N - i).descFactorial k : ℝ)

private lemma martCoeff_step {N k m i l : ℕ} (hmk : m + k ≤ N) (hi1 : 1 ≤ i) (him : i ≤ m)
    (hlk : l ≤ k) :
    martCoeff N k m i l * (((N : ℝ) - (i : ℝ) + 1 - (l : ℝ)) / ((N : ℝ) - (i : ℝ) + 1)) +
      martCoeff N k m i (l + 1) * (((k : ℝ) - (l : ℝ)) / ((N : ℝ) - (i : ℝ) + 1)) =
      martCoeff N k m (i - 1) l := by
  have hD_pos : (0 : ℝ) < (N : ℝ) - (i : ℝ) + 1 := by
    have : i ≤ N := by omega
    linarith [show (i : ℝ) ≤ (N : ℝ) from Nat.cast_le.mpr this]
  have hden_i_pos : (0 : ℝ) < ((N - i).descFactorial k : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  have hden_prev_pos : (0 : ℝ) < ((N - (i - 1)).descFactorial k : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  have hden_rel : ((N : ℝ) - (i : ℝ) + 1) * ((N - i).descFactorial k : ℝ) =
      ((N - (i - 1)).descFactorial k : ℝ) * ((N : ℝ) - (i : ℝ) + 1 - (k : ℝ)) := by
    have hnat : (N - i + 1) * (N - i).descFactorial k =
        (N - (i - 1)).descFactorial k * (N - i + 1 - k) := by
      rw [show N - (i - 1) = (N - i) + 1 by omega, ← Nat.succ_descFactorial_succ,
        Nat.descFactorial_succ]
      ring
    have hreal := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast [show i ≤ N by omega, show k ≤ N - i + 1 by omega] at hreal
    exact hreal
  rcases eq_or_lt_of_le hlk with rfl | hlt
  · simp only [martCoeff, Nat.sub_self, Nat.descFactorial_zero, Nat.cast_one, mul_one,
      sub_self, zero_div, mul_zero, add_zero]
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hden_i_pos.ne' hD_pos.ne')
      hden_prev_pos.ne']
    calc ((N - m).descFactorial l : ℝ) * ((N : ℝ) - (i : ℝ) + 1 - (l : ℝ)) *
            ((N - (i - 1)).descFactorial l : ℝ)
        = ((N - m).descFactorial l : ℝ) * (((N - (i - 1)).descFactorial l : ℝ) *
            ((N : ℝ) - (i : ℝ) + 1 - (l : ℝ))) := by ring
      _ = ((N - m).descFactorial l : ℝ) *
            (((N : ℝ) - (i : ℝ) + 1) * ((N - i).descFactorial l : ℝ)) := by rw [← hden_rel]
      _ = ((N - m).descFactorial l : ℝ) * (((N - i).descFactorial l : ℝ) *
            ((N : ℝ) - (i : ℝ) + 1)) := by ring
  · by_cases hmi : k - l ≤ m - i + 1
    · set r := k - l - 1
      have hkl : k - l = r + 1 := by omega
      have hkl' : k - (l + 1) = r := by omega
      have hNm_succ : ((N - m).descFactorial (l + 1) : ℝ) =
          ((N - m).descFactorial l : ℝ) * ((N : ℝ) - (m : ℝ) - (l : ℝ)) := by
        have hr := congrArg (Nat.cast (R := ℝ)) (Nat.descFactorial_succ (N - m) l)
        push_cast [show m ≤ N by omega, show l ≤ N - m by omega] at hr; linarith
      have hmi_succ : ((m - i).descFactorial (k - l) : ℝ) =
          ((m - i).descFactorial r : ℝ) * ((m : ℝ) - (i : ℝ) - (k : ℝ) + (l : ℝ) + 1) := by
        rw [hkl, Nat.descFactorial_succ]
        rcases le_or_gt r (m - i) with hrmi | hrmi
        · push_cast [him, hrmi]
          have h2 : (r : ℝ) = (k : ℝ) - (l : ℝ) - 1 := by
            have : r + l + 1 = k := by omega
            have := congrArg (Nat.cast (R := ℝ)) this; push_cast at this; linarith
          rw [h2]; ring
        · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hrmi]
      have hmi_prev : ((m - (i - 1)).descFactorial (k - l) : ℝ) =
          ((m : ℝ) - (i : ℝ) + 1) * ((m - i).descFactorial r : ℝ) := by
        rw [show m - (i - 1) = (m - i) + 1 by omega, hkl, Nat.succ_descFactorial_succ]
        push_cast [him]; ring
      simp only [martCoeff, hkl', hNm_succ, hmi_succ, hmi_prev]
      have hden_nz : ((N - i).descFactorial k : ℝ) * ((N : ℝ) - (i : ℝ) + 1) ≠ 0 :=
        mul_ne_zero hden_i_pos.ne' hD_pos.ne'
      rw [div_mul_div_comm, div_mul_div_comm, ← add_div, div_eq_div_iff hden_nz hden_prev_pos.ne']
      calc ((((N - m).descFactorial l : ℝ) *
              (((m - i).descFactorial r : ℝ) * ((m : ℝ) - (i : ℝ) - (k : ℝ) + (l : ℝ) + 1)) *
              ((N : ℝ) - (i : ℝ) + 1 - (l : ℝ)) +
            ((N - m).descFactorial l : ℝ) * ((N : ℝ) - (m : ℝ) - (l : ℝ)) *
              ((m - i).descFactorial r : ℝ) * ((k : ℝ) - (l : ℝ))) *
              ((N - (i - 1)).descFactorial k : ℝ))
          = ((N - m).descFactorial l : ℝ) * ((m - i).descFactorial r : ℝ) *
              (((m : ℝ) - (i : ℝ) + 1) *
                (((N - (i - 1)).descFactorial k : ℝ) * ((N : ℝ) - (i : ℝ) + 1 - (k : ℝ)))) := by
              ring
        _ = ((N - m).descFactorial l : ℝ) * ((m - i).descFactorial r : ℝ) *
              (((m : ℝ) - (i : ℝ) + 1) *
                (((N : ℝ) - (i : ℝ) + 1) * ((N - i).descFactorial k : ℝ))) := by
              rw [← hden_rel]
        _ = ((N - m).descFactorial l : ℝ) *
              (((m : ℝ) - (i : ℝ) + 1) * ((m - i).descFactorial r : ℝ)) *
              (((N - i).descFactorial k : ℝ) * ((N : ℝ) - (i : ℝ) + 1)) := by ring
    · simp [martCoeff, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : m - i < k - l),
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : m - i < k - (l + 1)),
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : m - (i - 1) < k - l)]

private noncomputable def doobPotential {k : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) (m i : ℕ) (ω : VertexOrdering V) : ℝ :=
  ∑ l ∈ Finset.range (k + 1),
    martCoeff (Fintype.card V) k m i l * H.partialCount l (orderingPrefix ω i)

private lemma doobPotential_step {k : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) {m i : ℕ} (hmk : m + k ≤ Fintype.card V)
    (hi1 : 1 ≤ i) (him : i ≤ m) (ω : VertexOrdering V) :
    ∑ l ∈ Finset.Icc 1 k,
        martCoeff (Fintype.card V) k m i l * H.centeredIncrement l i ω =
      doobPotential H m i ω - doobPotential H m (i - 1) ω := by
  set N := Fintype.card V
  set B := orderingPrefix ω (i - 1)
  have hiN : i ≤ N := by omega
  have hD_pos : (0 : ℝ) < (N : ℝ) - (i : ℝ) + 1 := by
    linarith [show (i : ℝ) ≤ (N : ℝ) from Nat.cast_le.mpr hiN]
  have hcent : ∀ l ∈ Finset.Icc 1 k,
      martCoeff N k m i l * H.centeredIncrement l i ω =
        martCoeff N k m i l * H.partialCount l (orderingPrefix ω i) -
          (martCoeff N k m i l * (((N : ℝ) - (i : ℝ) + 1 - (l : ℝ)) /
            ((N : ℝ) - (i : ℝ) + 1))) * H.partialCount l B -
          (martCoeff N k m i l * (((k : ℝ) - (l : ℝ) + 1) /
            ((N : ℝ) - (i : ℝ) + 1))) * H.partialCount (l - 1) B := fun l hl ↦ by
    rw [H.centeredIncrement_eq_partialCount_sub_condExp (Finset.mem_Icc.mp hl).1 hi1 hiN ω]; ring
  rw [Finset.sum_congr rfl hcent, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have hsum1 :
      ∑ l ∈ Finset.Icc 1 k, martCoeff N k m i l * H.partialCount l (orderingPrefix ω i) =
        doobPotential H m i ω - martCoeff N k m i 0 * H.partialCount 0 B := by
    rw [doobPotential, Finset.sum_range_succ', sum_Icc_one_eq_sum_range,
      H.partialCount_zero (orderingPrefix ω i), H.partialCount_zero B]; ring
  have hsum2 :
      martCoeff N k m i 0 * H.partialCount 0 B +
        ∑ l ∈ Finset.Icc 1 k,
          (martCoeff N k m i l * (((N : ℝ) - (i : ℝ) + 1 - (l : ℝ)) /
            ((N : ℝ) - (i : ℝ) + 1))) * H.partialCount l B =
        ∑ l ∈ Finset.range (k + 1),
          (martCoeff N k m i l * (((N : ℝ) - (i : ℝ) + 1 - (l : ℝ)) /
            ((N : ℝ) - (i : ℝ) + 1))) * H.partialCount l B := by
    rw [Finset.sum_range_succ', sum_Icc_one_eq_sum_range, add_comm]
    congr 1
    rw [show (((N : ℝ) - (i : ℝ) + 1 - ((0 : ℕ) : ℝ)) / ((N : ℝ) - (i : ℝ) + 1)) = 1 by
      rw [Nat.cast_zero, sub_zero, div_self hD_pos.ne'], mul_one]
  have hsum3 :
      ∑ l ∈ Finset.Icc 1 k,
          (martCoeff N k m i l * (((k : ℝ) - (l : ℝ) + 1) /
            ((N : ℝ) - (i : ℝ) + 1))) * H.partialCount (l - 1) B =
        ∑ l ∈ Finset.range (k + 1),
          (martCoeff N k m i (l + 1) * (((k : ℝ) - (l : ℝ)) /
            ((N : ℝ) - (i : ℝ) + 1))) * H.partialCount l B := by
    rw [sum_Icc_one_eq_sum_range, Finset.sum_range_succ]
    simp only [sub_self, zero_div, mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Nat.add_sub_cancel]; push_cast; ring
  have hcomb :
      ∑ l ∈ Finset.range (k + 1),
          (martCoeff N k m i l * (((N : ℝ) - (i : ℝ) + 1 - (l : ℝ)) /
            ((N : ℝ) - (i : ℝ) + 1))) * H.partialCount l B +
        ∑ l ∈ Finset.range (k + 1),
          (martCoeff N k m i (l + 1) * (((k : ℝ) - (l : ℝ)) /
            ((N : ℝ) - (i : ℝ) + 1))) * H.partialCount l B =
        doobPotential H m (i - 1) ω := by
    rw [← Finset.sum_add_distrib, doobPotential]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [← add_mul, martCoeff_step hmk hi1 him (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))]
  linarith

/-- **Martingale representation of uniform subset deviations (`lem:Mart`, `eq:Mart`)**:
for any weighted `k`-uniform hypergraph `H` on `V` and `m + k ≤ |V|`,
`D^H(B_m) = ∑_{i=1}^m ∑_{l=1}^k ((N - m)_l (m - i)_{k - l} / (N - i)_k) X_l^H(B_i)`. -/
theorem martingale_representation {k : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) (m : ℕ) (hmk : m + k ≤ Fintype.card V)
    (ω : VertexOrdering V) :
    H.uniformDev m (orderingPrefix ω m : Set V) =
      ∑ i ∈ Finset.Icc 1 m, ∑ l ∈ Finset.Icc 1 k,
        (((Fintype.card V - m).descFactorial l : ℝ) *
          ((m - i).descFactorial (k - l) : ℝ) /
          ((Fintype.card V - i).descFactorial k : ℝ)) *
          H.centeredIncrement l i ω := by
  set N := Fintype.card V
  have htel :
      ∑ i ∈ Finset.Icc 1 m, ∑ l ∈ Finset.Icc 1 k,
          martCoeff N k m i l * H.centeredIncrement l i ω =
        doobPotential H m m ω - doobPotential H m 0 ω := by
    rw [sum_Icc_one_eq_sum_range]
    have hcong : ∀ j ∈ Finset.range m,
        ∑ l ∈ Finset.Icc 1 k,
          martCoeff N k m (j + 1) l * H.centeredIncrement l (j + 1) ω =
        doobPotential H m (j + 1) ω - doobPotential H m j ω := fun j hj ↦
      H.doobPotential_step hmk (by omega) (Finset.mem_range.mp hj) ω
    rw [Finset.sum_congr rfl hcong, Finset.sum_range_sub (fun i ↦ doobPotential H m i ω) m]
  have hm_eq : doobPotential H m m ω = H.inducedCount (orderingPrefix ω m : Set V) := by
    rw [doobPotential, Finset.sum_range_succ]
    have hzero : ∀ l ∈ Finset.range k,
        martCoeff N k m m l * H.partialCount l (orderingPrefix ω m) = 0 := fun l hl ↦ by
      have hl' := Finset.mem_range.mp hl
      have h0 : (m - m).descFactorial (k - l) = 0 := by
        rw [Nat.sub_self]; exact Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      rw [martCoeff, h0, Nat.cast_zero, mul_zero, zero_div, zero_mul]
    have hden : ((N - m).descFactorial k : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))).ne'
    rw [Finset.sum_eq_zero hzero, zero_add, martCoeff, Nat.sub_self, Nat.sub_self,
      Nat.descFactorial_zero, Nat.cast_one, mul_one, div_self hden, one_mul, partialCount_self]
  have h0_eq : doobPotential H m 0 ω = H.uniformMean m := by
    let _ := Classical.decEq V
    rw [doobPotential, Finset.sum_range_succ']
    have hpref0 : orderingPrefix ω 0 = ∅ := by ext x; simp [mem_orderingPrefix_iff]
    have hzero : ∀ l ∈ Finset.range k,
        martCoeff N k m 0 (l + 1) * H.partialCount (l + 1) (orderingPrefix ω 0) = 0 :=
      fun l _ ↦ by
        rw [hpref0, partialCount_eq_sum_choose]
        simp [Nat.choose_eq_zero_of_lt (Nat.succ_pos l)]
    rw [Finset.sum_eq_zero hzero, zero_add, hpref0, H.partialCount_zero ∅,
      H.uniformMean_eq (by omega : m ≤ N)]
    simp only [martCoeff, Nat.descFactorial_zero, Nat.cast_one, one_mul, Nat.sub_zero]
  rw [uniformDev_def, ← hm_eq, ← h0_eq, ← htel]; rfl

/-- Partial-sum process of centered increments up to horizon `m` with weights `a`. -/
noncomputable def weightedCenteredSum {k : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) (m : ℕ) (a : ℕ → ℕ → ℝ) (n : ℕ)
    (ω : VertexOrdering V) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (min n m), ∑ l ∈ Finset.Icc 1 k, a i l * H.centeredIncrement l i ω

/-- Definitional equation for `weightedCenteredSum`. -/
theorem weightedCenteredSum_def {k : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) (m : ℕ) (a : ℕ → ℕ → ℝ) (n : ℕ)
    (ω : VertexOrdering V) :
    H.weightedCenteredSum m a n ω =
      ∑ i ∈ Finset.Icc 1 (min n m), ∑ l ∈ Finset.Icc 1 k, a i l * H.centeredIncrement l i ω := by
  dsimp only [weightedCenteredSum]

/-- At time `0`, `weightedCenteredSum` vanishes identically. -/
@[simp] theorem weightedCenteredSum_zero {k : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) (m : ℕ) (a : ℕ → ℕ → ℝ) (ω : VertexOrdering V) :
    H.weightedCenteredSum m a 0 ω = 0 := by
  simp [weightedCenteredSum_def]

/-- At the horizon `m`, `weightedCenteredSum m a m` equals the full sum over `1 ≤ i ≤ m`. -/
theorem weightedCenteredSum_self {k : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) (m : ℕ) (a : ℕ → ℕ → ℝ) (ω : VertexOrdering V) :
    H.weightedCenteredSum m a m ω =
      ∑ i ∈ Finset.Icc 1 m, ∑ l ∈ Finset.Icc 1 k, a i l * H.centeredIncrement l i ω := by
  simp [weightedCenteredSum_def]

/-- One-step difference of `weightedCenteredSum` at step `j + 1`. -/
theorem weightedCenteredSum_sub_prev {k : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) (m : ℕ) (a : ℕ → ℕ → ℝ) (j : ℕ)
    (ω : VertexOrdering V) :
    H.weightedCenteredSum m a (j + 1) ω - H.weightedCenteredSum m a j ω =
      if j < m then ∑ l ∈ Finset.Icc 1 k, a (j + 1) l * H.centeredIncrement l (j + 1) ω
      else 0 := by
  split_ifs with hjm
  · rw [weightedCenteredSum_def, weightedCenteredSum_def, Nat.min_eq_left hjm,
      Nat.min_eq_left hjm.le, sum_Icc_one_eq_sum_range, sum_Icc_one_eq_sum_range,
      Finset.sum_range_succ, add_sub_cancel_left]
  · rw [weightedCenteredSum_def, weightedCenteredSum_def,
      Nat.min_eq_right (by omega : m ≤ j + 1), Nat.min_eq_right (by omega : m ≤ j), sub_self]

private lemma stronglyMeasurable_centeredIncrement {k : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) (l i : ℕ) :
    StronglyMeasurable[orderingFiltration V i] (H.centeredIncrement l i) := by
  have hstep : StronglyMeasurable[orderingFiltration V i] (H.stepIncrement l i) :=
    stronglyMeasurable_orderingFiltration_iff.mpr fun ω₁ ω₂ h ↦ by
      rw [stepIncrement_def, stepIncrement_def, orderingPrefix_eq_of_lt i h,
        orderingPrefix_eq_of_lt (i - 1) fun j hj ↦ h j (hj.trans_le (Nat.sub_le i 1))]
  have hce : StronglyMeasurable[orderingFiltration V i]
      (uniformOrderingMeasure V)[H.stepIncrement l i | orderingFiltration V (i - 1)] :=
    stronglyMeasurable_condExp.mono ((orderingFiltration V).mono (Nat.sub_le i 1))
  rw [show H.centeredIncrement l i = H.stepIncrement l i -
      (uniformOrderingMeasure V)[H.stepIncrement l i | orderingFiltration V (i - 1)] from
    funext (H.centeredIncrement_def l i)]
  exact hstep.sub hce

/-- Every sequential linear combination `H.weightedCenteredSum m a` is a martingale with respect
to `orderingFiltration V` and `uniformOrderingMeasure V`. -/
theorem martingale_weightedCenteredSum {k : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) (m : ℕ) (a : ℕ → ℕ → ℝ) :
    Martingale (H.weightedCenteredSum m a) (orderingFiltration V) (uniformOrderingMeasure V) := by
  have hadapt : StronglyAdapted (orderingFiltration V) (H.weightedCenteredSum m a) := fun n ↦ by
    rw [show H.weightedCenteredSum m a n = fun ω ↦
        ∑ i ∈ Finset.Icc 1 (min n m), ∑ l ∈ Finset.Icc 1 k, a i l * H.centeredIncrement l i ω from
      funext (H.weightedCenteredSum_def m a n)]
    refine Finset.stronglyMeasurable_fun_sum _ fun i hi ↦
      Finset.stronglyMeasurable_fun_sum _ fun l _ ↦ ?_
    have him : i ≤ n := (Finset.mem_Icc.mp hi).2.trans (min_le_left n m)
    exact ((H.stronglyMeasurable_centeredIncrement l i).mono
      ((orderingFiltration V).mono him)).const_mul _
  refine martingale_nat hadapt (fun _ ↦ Integrable.of_finite) fun j ↦ ?_
  by_cases hjm : j < m
  · let g : VertexOrdering V → ℝ := fun ω ↦
      ∑ l ∈ Finset.Icc 1 k, a (j + 1) l * H.centeredIncrement l (j + 1) ω
    have hsplit : H.weightedCenteredSum m a (j + 1) = H.weightedCenteredSum m a j + g := by
      ext ω; have h := H.weightedCenteredSum_sub_prev m a j ω; simp only [hjm, ↓reduceIte] at h
      simp only [Pi.add_apply]; linarith
    have hg_ce :
        (uniformOrderingMeasure V)[g | orderingFiltration V j] =ᵐ[uniformOrderingMeasure V]
          0 := by
      have hg_eq : g = ∑ l ∈ Finset.Icc 1 k,
          fun ω ↦ a (j + 1) l * H.centeredIncrement l (j + 1) ω := by
        ext ω; simp [g]
      have hsum := condExp_finsetSum (μ := uniformOrderingMeasure V)
        (m := orderingFiltration V j) (s := Finset.Icc 1 k)
        (f := fun l ω ↦ a (j + 1) l * H.centeredIncrement l (j + 1) ω)
        fun _ _ ↦ Integrable.of_finite
      rw [← hg_eq] at hsum
      refine hsum.trans (ae_of_all _ fun ω ↦ ?_)
      simp only [Finset.sum_apply, Pi.zero_apply]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have hsmul := condExp_smul (μ := uniformOrderingMeasure V) (a (j + 1) l)
        (H.centeredIncrement l (j + 1)) (orderingFiltration V j)
      rw [show (fun ω' ↦ a (j + 1) l * H.centeredIncrement l (j + 1) ω') =
          a (j + 1) l • H.centeredIncrement l (j + 1) from rfl,
        eq_of_ae_eq_uniformOrderingMeasure hsmul ω, Pi.smul_apply, smul_eq_mul]
      have h0 := H.condExp_centeredIncrement l (j + 1) ω
      simp only [Nat.add_sub_cancel] at h0; rw [h0, mul_zero]
    rw [hsplit]
    refine ((condExp_add Integrable.of_finite Integrable.of_finite _).trans ?_).symm
    filter_upwards [hg_ce] with ω hω
    rw [Pi.add_apply, condExp_of_stronglyMeasurable ((orderingFiltration V).le j) (hadapt j)
      Integrable.of_finite, hω, Pi.zero_apply, add_zero]
  · have heq : H.weightedCenteredSum m a (j + 1) = H.weightedCenteredSum m a j := by
      ext ω; have h := H.weightedCenteredSum_sub_prev m a j ω; simp only [hjm, ↓reduceIte] at h
      linarith
    rw [heq]
    exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable ((orderingFiltration V).le j)
      (hadapt j) Integrable.of_finite).symm

end MartingaleRepresentation

end WeightedUniformHypergraph

/-! ### 2. Hoeffding–Azuma Inequality (`lem:HA`) -/

section HoeffdingAzuma

private lemma hoeffding_azuma_nnreal_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : ℕ → Ω → ℝ} (m : ℕ) {c : ℕ → ℝ}
    (hc : ∀ i ∈ Finset.Icc 1 m, ∀ᵐ ω ∂μ, |S i ω - S (i - 1) ω| ≤ c i) :
    ∃ b : ℕ → ℝ≥0, (∀ j < m, ∀ᵐ ω ∂μ, |S (j + 1) ω - S j ω| ≤ (b j : ℝ)) ∧
      ∑ j ∈ Finset.range m, (b j : ℝ) ^ 2 = ∑ i ∈ Finset.Icc 1 m, c i ^ 2 := by
  let b : ℕ → ℝ≥0 := fun j ↦ ⟨max (c (j + 1)) 0, le_max_right _ _⟩
  have hc0 : ∀ j < m, 0 ≤ c (j + 1) := fun j hj ↦ by
    obtain ⟨ω, hω⟩ := (hc (j + 1) (Finset.mem_Icc.mpr ⟨by omega, hj⟩)).exists
    exact (abs_nonneg _).trans hω
  refine ⟨b, fun j hj ↦ ?_, ?_⟩
  · have hcoe : (b j : ℝ) = c (j + 1) := max_eq_left (hc0 j hj)
    rw [hcoe]
    simpa only [Nat.add_sub_cancel] using hc (j + 1) (Finset.mem_Icc.mpr ⟨by omega, hj⟩)
  · rw [sum_Icc_one_eq_sum_range]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hcoe : (b j : ℝ) = c (j + 1) := max_eq_left (hc0 j (Finset.mem_range.mp hj))
    rw [hcoe]

/-- **Hoeffding–Azuma upper tail (non-strict)** for a martingale `(S_i)_{i=0}^m`. -/
theorem hoeffding_azuma_upper_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {S : ℕ → Ω → ℝ}
    (hS : Martingale S ℱ μ) (m : ℕ) {c : ℕ → ℝ}
    (hc : ∀ i ∈ Finset.Icc 1 m, ∀ᵐ ω ∂μ, |S i ω - S (i - 1) ω| ≤ c i)
    {a : ℝ} (ha : 0 ≤ a) :
    μ.real {ω | a ≤ S m ω - S 0 ω} ≤
      Real.exp (-a ^ 2 / (2 * ∑ i ∈ Finset.Icc 1 m, c i ^ 2)) := by
  obtain ⟨b, hb, hsum⟩ := hoeffding_azuma_nnreal_bound m hc
  simpa only [hsum] using hS.supermartingale.measureReal_sub_ge_le_exp m hb ha

/-- **Hoeffding–Azuma upper tail (`lem:HA`)**:
`P(S_m - S_0 > a) ≤ exp(-a^2 / (2 ∑_{i=1}^m c_i^2))`. -/
theorem hoeffding_azuma_upper {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {S : ℕ → Ω → ℝ}
    (hS : Martingale S ℱ μ) (m : ℕ) {c : ℕ → ℝ}
    (hc : ∀ i ∈ Finset.Icc 1 m, ∀ᵐ ω ∂μ, |S i ω - S (i - 1) ω| ≤ c i)
    {a : ℝ} (ha : 0 ≤ a) :
    μ.real {ω | a < S m ω - S 0 ω} ≤
      Real.exp (-a ^ 2 / (2 * ∑ i ∈ Finset.Icc 1 m, c i ^ 2)) :=
  (measureReal_mono fun _ h ↦ le_of_lt (by simpa only [Set.mem_ofPred_eq] using h)).trans
    (hoeffding_azuma_upper_le hS m hc ha)

/-- **Hoeffding–Azuma lower tail (non-strict)** for a martingale `(S_i)_{i=0}^m`. -/
theorem hoeffding_azuma_lower_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {S : ℕ → Ω → ℝ}
    (hS : Martingale S ℱ μ) (m : ℕ) {c : ℕ → ℝ}
    (hc : ∀ i ∈ Finset.Icc 1 m, ∀ᵐ ω ∂μ, |S i ω - S (i - 1) ω| ≤ c i)
    {a : ℝ} (ha : 0 ≤ a) :
    μ.real {ω | S m ω - S 0 ω ≤ -a} ≤
      Real.exp (-a ^ 2 / (2 * ∑ i ∈ Finset.Icc 1 m, c i ^ 2)) := by
  obtain ⟨b, hb, hsum⟩ := hoeffding_azuma_nnreal_bound m hc
  simpa only [hsum] using hS.submartingale.measureReal_sub_le_neg_le_exp m hb ha

/-- **Hoeffding–Azuma lower tail (`lem:HA`)**:
`P(S_m - S_0 < -a) ≤ exp(-a^2 / (2 ∑_{i=1}^m c_i^2))`. -/
theorem hoeffding_azuma_lower {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {S : ℕ → Ω → ℝ}
    (hS : Martingale S ℱ μ) (m : ℕ) {c : ℕ → ℝ}
    (hc : ∀ i ∈ Finset.Icc 1 m, ∀ᵐ ω ∂μ, |S i ω - S (i - 1) ω| ≤ c i)
    {a : ℝ} (ha : 0 ≤ a) :
    μ.real {ω | S m ω - S 0 ω < -a} ≤
      Real.exp (-a ^ 2 / (2 * ∑ i ∈ Finset.Icc 1 m, c i ^ 2)) :=
  (measureReal_mono fun _ h ↦ le_of_lt (by simpa only [Set.mem_ofPred_eq] using h)).trans
    (hoeffding_azuma_lower_le hS m hc ha)

/-- **Hoeffding–Azuma two-sided tail (non-strict)** for a martingale `(S_i)_{i=0}^m`. -/
theorem hoeffding_azuma_abs_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {S : ℕ → Ω → ℝ}
    (hS : Martingale S ℱ μ) (m : ℕ) {c : ℕ → ℝ}
    (hc : ∀ i ∈ Finset.Icc 1 m, ∀ᵐ ω ∂μ, |S i ω - S (i - 1) ω| ≤ c i)
    {a : ℝ} (ha : 0 ≤ a) :
    μ.real {ω | a ≤ |S m ω - S 0 ω|} ≤
      2 * Real.exp (-a ^ 2 / (2 * ∑ i ∈ Finset.Icc 1 m, c i ^ 2)) := by
  have hsub : {ω | a ≤ |S m ω - S 0 ω|} ⊆
      {ω | a ≤ S m ω - S 0 ω} ∪ {ω | S m ω - S 0 ω ≤ -a} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_abs.mp hω with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  calc μ.real {ω | a ≤ |S m ω - S 0 ω|}
      ≤ μ.real ({ω | a ≤ S m ω - S 0 ω} ∪ {ω | S m ω - S 0 ω ≤ -a}) := measureReal_mono hsub
    _ ≤ μ.real {ω | a ≤ S m ω - S 0 ω} + μ.real {ω | S m ω - S 0 ω ≤ -a} :=
        measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-a ^ 2 / (2 * ∑ i ∈ Finset.Icc 1 m, c i ^ 2)) := by
        linarith [hoeffding_azuma_upper_le hS m hc ha, hoeffding_azuma_lower_le hS m hc ha]

/-- **Hoeffding–Azuma two-sided tail (`lem:HA`)**:
`P(|S_m - S_0| > a) ≤ 2 exp(-a^2 / (2 ∑_{i=1}^m c_i^2))`. -/
theorem hoeffding_azuma_abs {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {S : ℕ → Ω → ℝ}
    (hS : Martingale S ℱ μ) (m : ℕ) {c : ℕ → ℝ}
    (hc : ∀ i ∈ Finset.Icc 1 m, ∀ᵐ ω ∂μ, |S i ω - S (i - 1) ω| ≤ c i)
    {a : ℝ} (ha : 0 ≤ a) :
    μ.real {ω | a < |S m ω - S 0 ω|} ≤
      2 * Real.exp (-a ^ 2 / (2 * ∑ i ∈ Finset.Icc 1 m, c i ^ 2)) :=
  (measureReal_mono fun _ h ↦ le_of_lt (by simpa only [Set.mem_ofPred_eq] using h)).trans
    (hoeffding_azuma_abs_le hS m hc ha)

end HoeffdingAzuma

/-! ### 3. Freedman's Inequality (`lem:Freedman`) -/

section Freedman

/-- Bridge identity rewriting `predictableQuadVariation M ℱ μ j ω` in the paper's `1 ≤ i ≤ j`
indexing `V(j) = ∑_{i=1}^j E[(M_i - M_{i-1})^2 | F_{i-1}]`. -/
theorem predictableQuadVariation_eq_sum_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (j : ℕ) (ω : Ω) :
    predictableQuadVariation M ℱ μ j ω =
      ∑ i ∈ Finset.Icc 1 j, μ[fun ω' ↦ (M i ω' - M (i - 1) ω') ^ 2 | ℱ (i - 1)] ω := by
  rw [predictableQuadVariation_def, sum_Icc_one_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Nat.add_sub_cancel, Real.norm_eq_abs, sq_abs]

private lemma martingale_shifted_stopped {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {S : ℕ → Ω → ℝ} (hS : Martingale S ℱ μ)
    (m : ℕ) :
    Martingale (fun n ω ↦ S (min n m) ω - S 0 ω) ℱ μ := by
  let M : ℕ → Ω → ℝ := fun n ω ↦ S (min n m) ω - S 0 ω
  have hadapt : StronglyAdapted ℱ M := fun n ↦
    ((hS.stronglyAdapted (min n m)).mono (ℱ.mono (Nat.min_le_left n m))).sub
      ((hS.stronglyAdapted 0).mono (ℱ.mono (Nat.zero_le n)))
  refine martingale_nat hadapt
    (fun n ↦ (hS.integrable (min n m)).sub (hS.integrable 0)) fun k ↦ ?_
  change M k =ᵐ[μ] μ[M (k + 1) | ℱ k]
  by_cases hkm : k < m
  · have hk1 : M (k + 1) = S (k + 1) - S 0 := by ext ω; simp [M, Nat.min_eq_left hkm]
    have hk0 : M k = S k - S 0 := by ext ω; simp [M, Nat.min_eq_left hkm.le]
    rw [hk1, hk0]
    have hsub := condExp_sub (hS.integrable (k + 1)) (hS.integrable 0) (ℱ k)
    have hceS : μ[S (k + 1) | ℱ k] =ᵐ[μ] S k := hS.2 k (k + 1) (Nat.le_succ k)
    have hce0 : μ[S 0 | ℱ k] =ᵐ[μ] S 0 := EventuallyEq.of_eq <|
      condExp_of_stronglyMeasurable (ℱ.le k)
        ((hS.stronglyAdapted 0).mono (ℱ.mono (Nat.zero_le k))) (hS.integrable 0)
    filter_upwards [hsub, hceS, hce0] with ω h1 h2 h3
    simp only [Pi.sub_apply] at h1 ⊢; rw [h1, h2, h3]
  · have hEq : M (k + 1) = M k := by
      ext ω; simp [M, Nat.min_eq_right (by omega : m ≤ k + 1),
        Nat.min_eq_right (by omega : m ≤ k)]
    rw [hEq]
    exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le k) (hadapt k)
      ((hS.integrable (min k m)).sub (hS.integrable 0))).symm

private lemma predictableQuadVariation_shifted_stopped_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} (S : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) {m j : ℕ} (hjm : j ≤ m) (ω : Ω) :
    predictableQuadVariation (fun n ω' ↦ S (min n m) ω' - S 0 ω') ℱ μ j ω =
      predictableQuadVariation S ℱ μ j ω := by
  rw [predictableQuadVariation_def, predictableQuadVariation_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < j := Finset.mem_range.mp hk
  have hfn : (fun ω' ↦ ‖(S (min (k + 1) m) ω' - S 0 ω') - (S (min k m) ω' - S 0 ω')‖ ^ 2) =
      fun ω' ↦ ‖S (k + 1) ω' - S k ω'‖ ^ 2 := by
    ext ω'; rw [Nat.min_eq_left (by omega : k + 1 ≤ m), Nat.min_eq_left (by omega : k ≤ m),
      sub_sub_sub_cancel_right]
  rw [hfn]

private lemma memLp_two_of_ae_abs_step_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ}
    (hM : StronglyAdapted ℱ M) (hM0 : M 0 =ᵐ[μ] 0) {R : ℝ}
    (hb : ∀ k, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ R) (n : ℕ) : MemLp (M n) 2 μ := by
  have hbdd : ∀ m, ∀ᵐ ω ∂μ, |M m ω| ≤ m * R := fun m ↦ by
    induction m with
    | zero =>
      filter_upwards [hM0] with ω hω
      simp only [Pi.zero_apply, hω, abs_zero, Nat.cast_zero, zero_mul, le_rfl]
    | succ k ih =>
      filter_upwards [ih, hb k] with ω h1 h2
      have htri : |M (k + 1) ω| ≤ |M k ω| + |M (k + 1) ω - M k ω| := by
        simpa only [add_sub_cancel] using abs_add_le (M k ω) (M (k + 1) ω - M k ω)
      push_cast; linarith
  refine MemLp.of_bound ((hM n).mono (ℱ.le n)).aestronglyMeasurable (n * R) ?_
  filter_upwards [hbdd n] with ω hω; simpa only [Real.norm_eq_abs] using hω

/-- **Freedman's one-sided inequality (`lem:Freedman`)**:
`P(∃ j ≤ m, S_j - S_0 ≥ α ∧ V(j) ≤ β) ≤ exp(-α^2 / (2 * (β + R * α)))`. -/
theorem freedman_upper {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {S : ℕ → Ω → ℝ}
    (hS : Martingale S ℱ μ) (m : ℕ) {R α β : ℝ} (hR : 0 ≤ R) (hα : 0 < α) (hβ : 0 < β)
    (hstep : ∀ i ∈ Finset.Icc 1 m, ∀ᵐ ω ∂μ, |S i ω - S (i - 1) ω| ≤ R) :
    μ.real {ω | ∃ j ≤ m, α ≤ S j ω - S 0 ω ∧ predictableQuadVariation S ℱ μ j ω ≤ β} ≤
      Real.exp (-α ^ 2 / (2 * (β + R * α))) := by
  let M : ℕ → Ω → ℝ := fun n ω ↦ S (min n m) ω - S 0 ω
  have hM : Martingale M ℱ μ := martingale_shifted_stopped hS m
  have hM0 : M 0 =ᵐ[μ] 0 := ae_of_all _ fun ω ↦ by simp [M]
  have hM_abs : ∀ k, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ R := fun k ↦ by
    by_cases hkm : k < m
    · filter_upwards [hstep (k + 1) (Finset.mem_Icc.mpr ⟨by omega, hkm⟩)] with ω hω
      simpa [M, Nat.min_eq_left hkm, Nat.min_eq_left hkm.le] using hω
    · exact ae_of_all _ fun ω ↦ by
        simpa [M, Nat.min_eq_right (by omega : m ≤ k + 1),
          Nat.min_eq_right (by omega : m ≤ k)] using hR
  have hM_up : ∀ k, ∀ᵐ ω ∂μ, M (k + 1) ω - M k ω ≤ R := fun k ↦
    (hM_abs k).mono fun _ h ↦ (le_abs_self _).trans h
  have hL2 : ∀ n, MemLp (M n) 2 μ := memLp_two_of_ae_abs_step_le hM.stronglyAdapted hM0 hM_abs
  have hsub :
      {ω | ∃ j ≤ m, α ≤ S j ω - S 0 ω ∧ predictableQuadVariation S ℱ μ j ω ≤ β} ⊆
        {ω | ∃ n : ℕ, α ≤ M n ω ∧ predictableQuadVariation M ℱ μ n ω ≤ β} := by
    rintro ω ⟨j, hjm, hSj, hVj⟩
    exact ⟨j, by simpa [M, Nat.min_eq_left hjm] using hSj,
      by rwa [predictableQuadVariation_shifted_stopped_eq S ℱ hjm ω]⟩
  have hconc := hM.supermartingale.measureReal_exists_ge_and_predictableQuadVariation_le
    hM0 hL2 hR hM_up hα.le hβ
  have hexp : Real.exp (-α ^ 2 / (2 * (β + R * α / 3))) ≤
      Real.exp (-α ^ 2 / (2 * (β + R * α))) := by
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg α) (by positivity) (by nlinarith)
  exact (measureReal_mono hsub).trans (hconc.trans hexp)

/-- **Freedman's two-sided inequality (`lem:Freedman`)**:
`P(∃ j ≤ m, |S_j - S_0| ≥ α ∧ V(j) ≤ β) ≤ 2 exp(-α^2 / (2 * (β + R * α)))`. -/
theorem freedman_abs {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {S : ℕ → Ω → ℝ}
    (hS : Martingale S ℱ μ) (m : ℕ) {R α β : ℝ} (hR : 0 ≤ R) (hα : 0 < α) (hβ : 0 < β)
    (hstep : ∀ i ∈ Finset.Icc 1 m, ∀ᵐ ω ∂μ, |S i ω - S (i - 1) ω| ≤ R) :
    μ.real {ω | ∃ j ≤ m, α ≤ |S j ω - S 0 ω| ∧ predictableQuadVariation S ℱ μ j ω ≤ β} ≤
      2 * Real.exp (-α ^ 2 / (2 * (β + R * α))) := by
  have hstep_neg : ∀ i ∈ Finset.Icc 1 m, ∀ᵐ ω ∂μ, |(-S) i ω - (-S) (i - 1) ω| ≤ R :=
    fun i hi ↦ (hstep i hi).mono fun _ hω ↦ by
      simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using hω
  have hup := freedman_upper hS m hR hα hβ hstep
  have hlo := freedman_upper hS.neg m hR hα hβ hstep_neg
  have hsub :
      {ω | ∃ j ≤ m, α ≤ |S j ω - S 0 ω| ∧ predictableQuadVariation S ℱ μ j ω ≤ β} ⊆
        {ω | ∃ j ≤ m, α ≤ S j ω - S 0 ω ∧ predictableQuadVariation S ℱ μ j ω ≤ β} ∪
          {ω | ∃ j ≤ m, α ≤ (-S) j ω - (-S) 0 ω ∧
            predictableQuadVariation (-S) ℱ μ j ω ≤ β} := by
    rintro ω ⟨j, hjm, habs, hV⟩
    rcases le_abs.mp habs with h | h
    · exact Or.inl ⟨j, hjm, h, hV⟩
    · exact Or.inr ⟨j, hjm, by simp only [Pi.neg_apply]; linarith,
        by simpa only [predictableQuadVariation_neg] using hV⟩
  calc μ.real {ω | ∃ j ≤ m, α ≤ |S j ω - S 0 ω| ∧ predictableQuadVariation S ℱ μ j ω ≤ β}
      ≤ μ.real ({ω | ∃ j ≤ m, α ≤ S j ω - S 0 ω ∧ predictableQuadVariation S ℱ μ j ω ≤ β} ∪
          {ω | ∃ j ≤ m, α ≤ (-S) j ω - (-S) 0 ω ∧
            predictableQuadVariation (-S) ℱ μ j ω ≤ β}) := measureReal_mono hsub
    _ ≤ μ.real {ω | ∃ j ≤ m, α ≤ S j ω - S 0 ω ∧ predictableQuadVariation S ℱ μ j ω ≤ β} +
          μ.real {ω | ∃ j ≤ m, α ≤ (-S) j ω - (-S) 0 ω ∧
            predictableQuadVariation (-S) ℱ μ j ω ≤ β} := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-α ^ 2 / (2 * (β + R * α))) := by linarith

end Freedman

/-! ### 4. Converse Freedman Inequality (Lemma 2.4) and Sharpness Witnesses -/

section ConverseFreedman

/-- **Finite-horizon converse Freedman inequality (Lemma 2.4)** including the
uncrossed residual event `{V(m) ≤ β}` (cf. Formalization Notes in `README.md`). -/
theorem converse_freedman_finite {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {S : ℕ → Ω → ℝ}
    (hS : Martingale S ℱ μ) (m : ℕ) {R α β δ : ℝ} (hR : 0 ≤ R) (hα : 0 < α) (hβ : 0 < β)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ i ∈ Finset.Icc 1 m, ∀ᵐ ω ∂μ, |S i ω - S (i - 1) ω| ≤ R)
    (hRδ : 9 * R / δ ^ 2 ≤ β / α)
    (hlogδ : 16 / δ ^ 2 * Real.log (64 / δ ^ 2) ≤ α ^ 2 / β) :
    (1 / 2 : ℝ) * Real.exp (-α ^ 2 * (1 + 4 * δ) / (2 * β)) ≤
      μ.real {ω | (∃ j ≤ m, α < S j ω - S 0 ω ∧
        predictableQuadVariation S ℱ μ j ω ≤ β) ∨ predictableQuadVariation S ℱ μ m ω ≤ β} :=
  hS.measureReal_converseFreedman_finite m hR hα hβ hδ0 hδ1
    (fun k hk ↦ by simpa using hstep (k + 1) (Finset.mem_Icc.mpr ⟨by omega, hk⟩)) hRδ hlogδ

/-- **Subtracted finite-horizon converse Freedman inequality (`lem:Freedman_converse`)**. -/
theorem converse_freedman_finite_sub {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {S : ℕ → Ω → ℝ}
    (hS : Martingale S ℱ μ) (m : ℕ) {R α β δ : ℝ} (hR : 0 ≤ R) (hα : 0 < α) (hβ : 0 < β)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ i ∈ Finset.Icc 1 m, ∀ᵐ ω ∂μ, |S i ω - S (i - 1) ω| ≤ R)
    (hRδ : 9 * R / δ ^ 2 ≤ β / α)
    (hlogδ : 16 / δ ^ 2 * Real.log (64 / δ ^ 2) ≤ α ^ 2 / β) :
    (1 / 2 : ℝ) * Real.exp (-α ^ 2 * (1 + 4 * δ) / (2 * β)) -
        μ.real {ω | predictableQuadVariation S ℱ μ m ω ≤ β} ≤
      μ.real {ω | ∃ j ≤ m, α < S j ω - S 0 ω ∧ predictableQuadVariation S ℱ μ j ω ≤ β} :=
  hS.measureReal_converseFreedman_finite_sub m hR hα hβ hδ0 hδ1
    (fun k hk ↦ by simpa using hstep (k + 1) (Finset.mem_Icc.mpr ⟨by omega, hk⟩)) hRδ hlogδ

/-- **Infinite-horizon converse Freedman inequality (`lem:Freedman_converse`)**:
under `∀ᵐ ω, ∃ n, β < V(n)(ω)`, `P(∃ j, S_j - S_0 > α ∧ V(j) ≤ β) ≥ (1/2) exp(-α^2(1+4δ)/(2β))`.
-/
theorem converse_freedman {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {S : ℕ → Ω → ℝ}
    (hS : Martingale S ℱ μ) {R α β δ : ℝ} (hR : 0 ≤ R) (hα : 0 < α) (hβ : 0 < β)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hstep : ∀ i, 1 ≤ i → ∀ᵐ ω ∂μ, |S i ω - S (i - 1) ω| ≤ R)
    (hquad : ∀ᵐ ω ∂μ, ∃ n : ℕ, β < predictableQuadVariation S ℱ μ n ω)
    (hRδ : 9 * R / δ ^ 2 ≤ β / α)
    (hlogδ : 16 / δ ^ 2 * Real.log (64 / δ ^ 2) ≤ α ^ 2 / β) :
    (1 / 2 : ℝ) * Real.exp (-α ^ 2 * (1 + 4 * δ) / (2 * β)) ≤
      μ.real {ω | ∃ j : ℕ, α < S j ω - S 0 ω ∧ predictableQuadVariation S ℱ μ j ω ≤ β} :=
  hS.measureReal_converseFreedman hR hα hβ hδ0 hδ1
    (fun k ↦ by simpa using hstep (k + 1) (Nat.succ_pos k)) hquad hRδ hlogδ

/-- **Sharpness witness (necessity of `δ ≤ 1`)**: `δ = 4 > 1` satisfies all remaining
hypotheses of `converse_freedman_finite` while the finite-horizon event has measure `0`. -/
theorem exists_converse_freedman_counterexample_delta_gt_one :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (M : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧ Martingale M ℱ μ ∧ M 1 true ≠ M 1 false ∧
      (∀ k < 1, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ (16 : ℝ)) ∧
      (9 : ℝ) * 16 / (4 : ℝ) ^ 2 ≤ 180 / 20 ∧
      16 / (4 : ℝ) ^ 2 * Real.log (64 / (4 : ℝ) ^ 2) ≤ (20 : ℝ) ^ 2 / 180 ∧
      μ.real {ω | (∃ j ≤ 1, 20 < M j ω - M 0 ω ∧ predictableQuadVariation M ℱ μ j ω ≤ 180) ∨
        predictableQuadVariation M ℱ μ 1 ω ≤ 180} = 0 ∧
      μ.real {ω | (∃ j ≤ 1, 20 < M j ω - M 0 ω ∧ predictableQuadVariation M ℱ μ j ω ≤ 180) ∨
        predictableQuadVariation M ℱ μ 1 ω ≤ 180} <
        (1 / 2 : ℝ) * Real.exp (-(20 : ℝ) ^ 2 * (1 + 4 * 4) / (2 * 180)) :=
  MeasureTheory.exists_converseFreedman_counterexample_delta_gt_one

/-- **Sharpness witness (necessity of crossing quadratic variation)**: bounded increments without
`∃ n, β < V(n)` can have empty strict-crossing event `{∃ j, α < M_j - M_0 ∧ V(j) ≤ β}`. -/
theorem exists_converse_freedman_counterexample_quadVar_le :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (M : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧ Martingale M ℱ μ ∧ M 1 true ≠ M 1 false ∧
      (∀ k, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ (1 : ℝ)) ∧
      (9 : ℝ) * 1 / (1 : ℝ) ^ 2 ≤ 8100 / 900 ∧
      16 / (1 : ℝ) ^ 2 * Real.log (64 / (1 : ℝ) ^ 2) ≤ (900 : ℝ) ^ 2 / 8100 ∧
      μ.real {ω | ∃ j : ℕ, 900 < M j ω - M 0 ω ∧ predictableQuadVariation M ℱ μ j ω ≤ 8100} = 0 ∧
      μ.real {ω | ∃ j : ℕ, 900 < M j ω - M 0 ω ∧ predictableQuadVariation M ℱ μ j ω ≤ 8100} <
        (1 / 2 : ℝ) * Real.exp (-(900 : ℝ) ^ 2 * (1 + 4 * 1) / (2 * 8100)) :=
  MeasureTheory.exists_converseFreedman_counterexample_quadVar_le

end ConverseFreedman

/-! ### 5. `[Nontrivial]` Non-Vacuity Witness on `Fin 4` (`starFinFour`) -/

namespace WeightedUniformHypergraph

section Witness

private lemma exists_orderingPrefix_eq {V : Type*} [Fintype V]
    {m : ℕ} {B : Finset V} (hB : #B = m) :
    ∃ ω : VertexOrdering V, orderingPrefix ω m = B := by
  classical
  have hmN : m ≤ Fintype.card V := hB ▸ Finset.card_le_univ B
  let eB : Fin m ≃ B := (Fintype.equivFinOfCardEq (by simp [hB])).symm
  let eC : Fin (Fintype.card V - m) ≃ {x : V // x ∉ B} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype_compl, Fintype.card_coe, hB])).symm
  let castE : Fin (Fintype.card V) ≃ Fin (m + (Fintype.card V - m)) :=
    (Fin.castOrderIso (Nat.add_sub_cancel' hmN)).symm.toEquiv
  let φ : Fin (Fintype.card V) ≃ V :=
    (castE.trans finSumFinEquiv.symm).trans ((eB.sumCongr eC).trans (Equiv.sumCompl (· ∈ B)))
  refine ⟨⟨φ⟩, ?_⟩
  ext x; rw [mem_orderingPrefix_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨s, hs⟩ := finSumFinEquiv.surjective (castE j)
    have hs' : finSumFinEquiv.symm (castE j) = s := finSumFinEquiv.symm_apply_eq.mpr hs.symm
    rcases s with r | r
    · have hval : φ j = (eB r).1 := by
        change (Equiv.sumCompl (· ∈ B)) ((eB.sumCongr eC) (finSumFinEquiv.symm (castE j))) = _
        rw [hs', Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
      rw [hval]; exact (eB r).2
    · exfalso
      have hlt : (finSumFinEquiv (Sum.inr r : Fin m ⊕ Fin (Fintype.card V - m))).val =
          m + r.val := by simp [finSumFinEquiv_apply_right]
      have hj' : (castE j).val = j.val := rfl
      have := congrArg Fin.val hs
      omega
  · intro hx
    obtain ⟨r, hr⟩ := eB.surjective ⟨x, hx⟩
    let j : Fin (Fintype.card V) := castE.symm (finSumFinEquiv (Sum.inl r))
    refine ⟨j, ?_, ?_⟩
    · change (finSumFinEquiv (Sum.inl r : Fin m ⊕ Fin (Fintype.card V - m))).val < m
      simp [finSumFinEquiv_apply_left]
    · change (Equiv.sumCompl (· ∈ B)) ((eB.sumCongr eC) (finSumFinEquiv.symm (castE j))) = x
      have hj1 : finSumFinEquiv.symm (castE j) = Sum.inl r := by simp [j]
      rw [hj1, Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl, hr]

private lemma le_of_ae_le_uniformOrderingMeasure {V : Type*} [Fintype V]
    {f g : VertexOrdering V → ℝ} (h : f ≤ᵐ[uniformOrderingMeasure V] g)
    (ω : VertexOrdering V) : f ω ≤ g ω := by
  by_contra hlt
  have hle := measure_mono (μ := uniformOrderingMeasure V)
    (fun _ h' ↦ (Set.mem_singleton_iff.mp h') ▸ hlt : ({ω} : Set _) ⊆ {ω' | ¬ f ω' ≤ g ω'})
  rw [ae_iff.mp h, nonpos_iff_eq_zero, uniformOrderingMeasure_singleton] at hle
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _) hle

/-- Active `[Nontrivial]` non-vacuity witness on `Fin 4` (`starFinFour`): verifies
`martingale_representation` at `m = 2`, distinct non-zero deviations, strictly positive tail
probability, and simultaneous application of `hoeffding_azuma_abs`, `freedman_abs`, and
`converse_freedman_finite` to the representation martingale on `VertexOrdering (Fin 4)`. -/
theorem starFinFour_martingale_witness :
    Nontrivial (Fin 4) ∧ Nontrivial (VertexOrdering (Fin 4)) ∧
      ∃ (ω₀ ω₁ : VertexOrdering (Fin 4)) (M : ℕ → VertexOrdering (Fin 4) → ℝ) (R a : ℝ),
        0 ≤ R ∧ 0 < a ∧
        Martingale M (orderingFiltration (Fin 4)) (uniformOrderingMeasure (Fin 4)) ∧
        M 0 = 0 ∧
        (∀ ω, M 2 ω = starFinFour.uniformDev 2 (orderingPrefix ω 2 : Set (Fin 4))) ∧
        M 2 ω₀ ≠ M 2 ω₁ ∧
        (∀ i ∈ Finset.Icc 1 2, ∀ᵐ ω ∂uniformOrderingMeasure (Fin 4),
          |M i ω - M (i - 1) ω| ≤ R) ∧
        0 < (uniformOrderingMeasure (Fin 4)).real {ω | a < |M 2 ω - M 0 ω|} ∧
        (uniformOrderingMeasure (Fin 4)).real {ω | a < |M 2 ω - M 0 ω|} ≤
          2 * Real.exp (-a ^ 2 / (2 * ∑ _i ∈ Finset.Icc 1 2, R ^ 2)) ∧
        (uniformOrderingMeasure (Fin 4)).real
            {ω | ∃ j ≤ 2, a ≤ |M j ω - M 0 ω| ∧
              predictableQuadVariation M (orderingFiltration (Fin 4))
                (uniformOrderingMeasure (Fin 4)) j ω ≤ 2 * R ^ 2} ≤
          2 * Real.exp (-a ^ 2 / (2 * (2 * R ^ 2 + R * a))) ∧
        (1 / 2 : ℝ) * Real.exp (-(12096 : ℝ) ^ 2 * (1 + 4 * 1) / (2 * 1306368)) ≤
          (uniformOrderingMeasure (Fin 4)).real
            {ω | (∃ j ≤ 2, 12096 < M j ω - M 0 ω ∧
              predictableQuadVariation M (orderingFiltration (Fin 4))
                (uniformOrderingMeasure (Fin 4)) j ω ≤ 1306368) ∨
              predictableQuadVariation M (orderingFiltration (Fin 4))
                (uniformOrderingMeasure (Fin 4)) 2 ω ≤ 1306368} := by
  let coeff : ℕ → ℕ → ℝ := fun i l ↦ martCoeff (Fintype.card (Fin 4)) 2 2 i l
  let M : ℕ → VertexOrdering (Fin 4) → ℝ := starFinFour.weightedCenteredSum 2 coeff
  have hM_mg : Martingale M (orderingFiltration (Fin 4)) (uniformOrderingMeasure (Fin 4)) :=
    starFinFour.martingale_weightedCenteredSum 2 coeff
  have hM0 : M 0 = 0 := by ext ω; exact starFinFour.weightedCenteredSum_zero 2 coeff ω
  have hM_rep : ∀ ω, M 2 ω = starFinFour.uniformDev 2 (orderingPrefix ω 2 : Set (Fin 4)) :=
    fun ω ↦ by
      rw [starFinFour.martingale_representation 2 (by simp) ω]
      exact (starFinFour.weightedCenteredSum_self 2 coeff ω).symm
  have hmean : starFinFour.uniformMean 2 = 1 / 2 := starFinFour_active_witness.2.2
  have he : starFinFour.edgeWeightSum = 3 := by
    have hu := starFinFour.uniformMean_eq (by simp : 2 ≤ Fintype.card (Fin 4))
    rw [hmean, Fintype.card_fin] at hu
    norm_num [Nat.descFactorial] at hu; linarith
  have hne0 : ∃ ω₀ : VertexOrdering (Fin 4), M 2 ω₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hdeg : ∀ x : Fin 4, starFinFour.degree x = 3 / 2 := fun x ↦ by
      have hw : ∀ B : Finset (Fin 4), #B = 2 → starFinFour.weight B = 1 / 2 := fun B hB ↦ by
        obtain ⟨ω, hω⟩ := exists_orderingPrefix_eq hB
        have hdev := hall ω
        rw [hM_rep ω, uniformDev_def, hω, hmean, sub_eq_zero] at hdev
        have hpc : starFinFour.inducedCount (B : Set (Fin 4)) = starFinFour.weight B := by
          rw [← starFinFour.partialCount_self B,
            starFinFour.partialCount_eq_sum_powersetCard_setDegree,
            show Finset.powersetCard 2 B = {B} from hB ▸ Finset.powersetCard_self B,
            Finset.sum_singleton, starFinFour.setDegree_eq_weight_of_card_eq hB]
        linarith
      rw [starFinFour.degree_eq_sum_ite]
      calc ∑ e : Finset (Fin 4), (if x ∈ e then starFinFour.weight e else 0)
          = ∑ e ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
              if x ∈ e then (1 / 2 : ℝ) else 0 := by
            rw [← Finset.sum_subset (Finset.subset_univ _)]
            · refine Finset.sum_congr rfl fun e he ↦ ?_
              rw [hw e (Finset.mem_powersetCard.mp he).2]
            · intro e _ hne
              have hne2 : #e ≠ 2 := fun h ↦
                hne (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, h⟩)
              simp [starFinFour.weight_eq_zero_of_card_ne hne2]
        _ = (1 / 2 : ℝ) *
              (#(((Finset.univ : Finset (Fin 4)).powersetCard 2).filter (x ∈ ·)) : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ = 3 / 2 := by
            have hcard :
                #(((Finset.univ : Finset (Fin 4)).powersetCard 2).filter (x ∈ ·)) = 3 := by
              fin_cases x <;> decide
            rw [hcard]; norm_num
    have havg : starFinFour.avgDegree = 3 / 2 := by
      rw [starFinFour.avgDegree_def, Fin.sum_univ_four, hdeg 0, hdeg 1, hdeg 2, hdeg 3,
        Fintype.card_fin]; norm_num
    have hvar : starFinFour.degreeVariance = 0 := by
      rw [starFinFour.degreeVariance_def, Fin.sum_univ_four, hdeg 0, hdeg 1, hdeg 2, hdeg 3,
        havg, Fintype.card_fin]; norm_num
    have hv := starFinFour_active_witness.2.1
    rw [hvar, Fintype.card_fin] at hv; norm_num at hv
  obtain ⟨ω₀, hω₀⟩ := hne0
  have hω₁_ex : ∃ ω₁ : VertexOrdering (Fin 4), M 2 ω₀ ≠ M 2 ω₁ := by
    by_contra hall
    push Not at hall
    have hconst : ∀ ω, M 2 ω = M 2 ω₀ := fun ω ↦ (hall ω).symm
    have hint2 : ∫ ω, M 2 ω ∂uniformOrderingMeasure (Fin 4) =
        ∫ ω, M 0 ω ∂uniformOrderingMeasure (Fin 4) := by
      have hce : (uniformOrderingMeasure (Fin 4))[M 2 | orderingFiltration (Fin 4) 0] =ᵐ[
          uniformOrderingMeasure (Fin 4)] M 0 := hM_mg.2 0 2 (by simp)
      rw [← integral_condExp ((orderingFiltration (Fin 4)).le 0), integral_congr_ae hce]
    rw [show M 2 = fun _ ↦ M 2 ω₀ from funext hconst, integral_const, probReal_univ,
      smul_eq_mul, one_mul, hM0] at hint2
    simp only [Pi.zero_apply, integral_zero] at hint2
    exact hω₀ hint2
  obtain ⟨ω₁, hω₀₁⟩ := hω₁_ex
  let a : ℝ := |M 2 ω₀| / 2
  have ha : 0 < a := half_pos (abs_pos.mpr hω₀)
  let R : ℝ := 12
  have hR : 0 ≤ R := by norm_num
  have hcoeff_le : ∀ i ∈ Finset.Icc 1 2, ∀ l ∈ Finset.Icc 1 2, |coeff i l| ≤ 1 :=
    fun i hi l hl ↦ by
      rw [Finset.mem_Icc] at hi hl
      have hi' : i = 1 ∨ i = 2 := by omega
      have hl' : l = 1 ∨ l = 2 := by omega
      rcases hi' with rfl | rfl <;> rcases hl' with rfl | rfl <;>
        simp [coeff, martCoeff, Fintype.card_fin, Nat.descFactorial] <;> norm_num
  have hpc_bd : ∀ l ∈ Finset.Icc 1 2, ∀ B : Finset (Fin 4),
      0 ≤ starFinFour.partialCount l B ∧ starFinFour.partialCount l B ≤ 6 := fun l hl B ↦ by
    rw [partialCount_eq_sum_choose]
    refine ⟨Finset.sum_nonneg fun e _ ↦
      mul_nonneg (starFinFour.weight_nonneg e) (Nat.cast_nonneg _), ?_⟩
    have hl' : l = 1 ∨ l = 2 := by rw [Finset.mem_Icc] at hl; omega
    have hterm : ∀ e : Finset (Fin 4),
        starFinFour.weight e * ((#(e ∩ B)).choose l : ℝ) ≤ 2 * starFinFour.weight e := fun e ↦ by
      rcases eq_or_lt_of_le (starFinFour.weight_nonneg e) with hw | hw
      · simp [← hw]
      · have he2 : #e = 2 := starFinFour.card_eq_of_weight_pos hw
        have hch : (#(e ∩ B)).choose l ≤ 2 := by
          have hsub : #(e ∩ B) ≤ 2 := he2 ▸ Finset.card_le_card Finset.inter_subset_left
          rcases hl' with rfl | rfl
          · simpa using hsub
          · exact (Nat.choose_le_choose 2 hsub).trans (by decide)
        rw [mul_comm (2 : ℝ)]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hch) hw.le
    calc ∑ e : Finset (Fin 4), starFinFour.weight e * ((#(e ∩ B)).choose l : ℝ)
        ≤ ∑ e : Finset (Fin 4), 2 * starFinFour.weight e := Finset.sum_le_sum fun e _ ↦ hterm e
      _ = 2 * starFinFour.edgeWeightSum := by
          rw [← Finset.mul_sum, ← starFinFour.edgeWeightSum_def]
      _ = 6 := by rw [he]; norm_num
  have hstep : ∀ i ∈ Finset.Icc 1 2, ∀ᵐ ω ∂uniformOrderingMeasure (Fin 4),
      |M i ω - M (i - 1) ω| ≤ R := fun i hi ↦ ae_of_all _ fun ω ↦ by
    have hi' : 1 ≤ i ∧ i ≤ 2 := Finset.mem_Icc.mp hi
    have hdiff : M i ω - M (i - 1) ω =
        ∑ l ∈ Finset.Icc 1 2, coeff i l * starFinFour.centeredIncrement l i ω := by
      have h := starFinFour.weightedCenteredSum_sub_prev 2 coeff (i - 1) ω
      rw [Nat.sub_add_cancel hi'.1, ite_eq_left (by omega : i - 1 < 2)] at h; exact h
    have hinc : ∀ l ∈ Finset.Icc 1 2, |starFinFour.centeredIncrement l i ω| ≤ 6 := fun l hl ↦ by
      have hstep_nonneg : ∀ ω', 0 ≤ starFinFour.stepIncrement l i ω' := fun ω' ↦ by
        have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
        have hiN : i ≤ Fintype.card (Fin 4) := by rw [Fintype.card_fin]; omega
        rw [stepIncrement_def, orderingPrefix_eq_cons ω' hi'.1 hiN,
          starFinFour.partialCount_cons hl1 _ (notMem_orderingPrefix_pred ω' hi'.1 hiN),
          add_sub_cancel_left]
        refine Finset.sum_nonneg fun e _ ↦ ?_
        split_ifs
        · exact mul_nonneg (starFinFour.weight_nonneg e) (Nat.cast_nonneg _)
        · exact le_rfl
      have hstep_le : ∀ ω', starFinFour.stepIncrement l i ω' ≤ 6 := fun ω' ↦ by
        rw [stepIncrement_def]
        have h1 := (hpc_bd l hl (orderingPrefix ω' i)).2
        have h2 := (hpc_bd l hl (orderingPrefix ω' (i - 1))).1
        linarith
      have hce_nn : 0 ≤ (uniformOrderingMeasure (Fin 4))[starFinFour.stepIncrement l i |
          orderingFiltration (Fin 4) (i - 1)] ω :=
        le_of_ae_le_uniformOrderingMeasure
          (condExp_nonneg (ae_of_all _ hstep_nonneg) (m := orderingFiltration (Fin 4) (i - 1))) ω
      have hce_le : (uniformOrderingMeasure (Fin 4))[starFinFour.stepIncrement l i |
          orderingFiltration (Fin 4) (i - 1)] ω ≤ 6 := by
        have hm := (condExp_mono (μ := uniformOrderingMeasure (Fin 4))
          (m := orderingFiltration (Fin 4) (i - 1)) Integrable.of_finite Integrable.of_finite
          (ae_of_all _ hstep_le)).trans
          (ae_of_all _ fun _ ↦ by rw [condExp_const ((orderingFiltration (Fin 4)).le (i - 1))])
        exact le_of_ae_le_uniformOrderingMeasure hm ω
      rw [centeredIncrement_def]
      exact abs_le.mpr ⟨by linarith [hstep_nonneg ω], by linarith [hstep_le ω]⟩
    calc |M i ω - M (i - 1) ω|
        = |∑ l ∈ Finset.Icc 1 2, coeff i l * starFinFour.centeredIncrement l i ω| := by rw [hdiff]
      _ ≤ ∑ l ∈ Finset.Icc 1 2, |coeff i l * starFinFour.centeredIncrement l i ω| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l ∈ Finset.Icc 1 2, (6 : ℝ) := by
          refine Finset.sum_le_sum fun l hl ↦ ?_
          rw [abs_mul]
          calc |coeff i l| * |starFinFour.centeredIncrement l i ω|
              ≤ 1 * 6 := mul_le_mul (hcoeff_le i hi l hl) (hinc l hl) (abs_nonneg _) zero_le_one
            _ = 6 := one_mul 6
      _ = R := by norm_num [R]
  have hpos_tail : 0 < (uniformOrderingMeasure (Fin 4)).real {ω | a < |M 2 ω - M 0 ω|} := by
    have hmem : ({ω₀} : Set (VertexOrdering (Fin 4))) ⊆ {ω | a < |M 2 ω - M 0 ω|} := by
      intro ω hω; rw [Set.mem_singleton_iff] at hω; subst hω
      simp only [Set.mem_ofPred_eq, hM0, Pi.zero_apply, sub_zero, a]; linarith [abs_pos.mpr hω₀]
    have hs :
        0 < (uniformOrderingMeasure (Fin 4)).real ({ω₀} : Set (VertexOrdering (Fin 4))) := by
      rw [measureReal_def, uniformOrderingMeasure_singleton, Fintype.card_fin]
      norm_num [ENNReal.toReal_inv, Nat.factorial]
    exact hs.trans_le (measureReal_mono hmem)
  have hha := hoeffding_azuma_abs hM_mg 2 hstep ha.le
  have hfr := freedman_abs hM_mg 2 hR ha (β := 2 * R ^ 2) (by norm_num [R]) hstep
  have hlog_bd : 16 / (1 : ℝ) ^ 2 * Real.log (64 / (1 : ℝ) ^ 2) ≤ (12096 : ℝ) ^ 2 / 1306368 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have hexp7 : (64 : ℝ) < Real.exp 7 := by
      calc (64 : ℝ) < (2 : ℝ) ^ 7 := by norm_num
        _ < (Real.exp 1) ^ 7 := pow_lt_pow_left₀ h2 (by norm_num) (by norm_num)
        _ = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
    have hlog7 : Real.log 64 < 7 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp7
    rw [show (64 / (1 : ℝ) ^ 2 : ℝ) = 64 by norm_num,
      show (16 / (1 : ℝ) ^ 2 : ℝ) = 16 by norm_num]
    linarith
  have hcf := converse_freedman_finite hM_mg 2 hR (by norm_num : (0 : ℝ) < 12096)
    (by norm_num : (0 : ℝ) < 1306368) (by norm_num : (0 : ℝ) < 1) le_rfl hstep (by norm_num)
    hlog_bd
  exact ⟨inferInstance, ⟨⟨ω₀, ω₁, fun h ↦ hω₀₁ (congrArg (M 2) h)⟩⟩,
    ω₀, ω₁, M, R, a, hR, ha, hM_mg, hM0, hM_rep, hω₀₁, hstep, hpos_tail, hha, hfr, hcf⟩

end Witness

end WeightedUniformHypergraph

end Papers.arxiv_2012_09280
