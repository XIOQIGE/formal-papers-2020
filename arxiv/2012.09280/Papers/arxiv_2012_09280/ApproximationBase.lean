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

public import Papers.arxiv_2012_09280.LargeDeviations
public import Papers.arxiv_2012_09280.Martingale

import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Link-Shadow Error Control and Martingale Coefficient Difference (`sec:ellto1`, `lem:kappadiff`)

Core infrastructure for Sections 4 and 5 of Griffiths–Koch–Secco (`arXiv:2012.09280`):

1. **Link-shadow representation and conditional `L^∞` error bounds (`sec:ellto1`, `prop:Ysmall`)**:
   exact identification `approxRawTerm_eq_link_shadow_uniformDev` of $T_\ell(B_i)$ with
   $D^{\mathcal{H}(x)_{\ell-1}}(B_{i-1})$, pointwise conditional `L^∞` bound
   `abs_approxErrorTerm_le_two_mul_sup_link_shadow` (`eq:stpy`), and the union-bound event
   estimate `approxErrorTerm_small_event` (`prop:Ysmall`).
2. **Coefficient decomposition and comparison (`sec:approx`, `eq:diff`, `lem:kappadiff`)**:
   `kappaCoeff`, `kappaApproxCoeff`, martingale difference decomposition
   `uniformDev_sub_degreeProcess_eq` (`eq:diff`), and non-asymptotic difference estimate
   `abs_kappaCoeff_sub_kappaApproxCoeff_le` (`lem:kappadiff`).

## Main declarations

- `WeightedUniformHypergraph.approxRawTerm_one`
- `WeightedUniformHypergraph.approxErrorTerm_one`
- `WeightedUniformHypergraph.stepIncrement_eq_link_shadow_inducedCount`
- `WeightedUniformHypergraph.approxRawTerm_eq_link_shadow_uniformDev`
- `WeightedUniformHypergraph.abs_approxErrorTerm_le_two_mul_sup_link_shadow`
- `approxErrorTerm_small_event`
- `kappaCoeff`
- `kappaApproxCoeff`
- `WeightedUniformHypergraph.uniformDev_sub_degreeProcess_eq`
- `kappaDiffConst`
- `abs_kappaCoeff_sub_kappaApproxCoeff_le`

## Source correspondence

`irreg.tex`:
- Sec. 4 (`\label{sec:ellto1}`, `\label{eq:stpy}`, `\label{prop:Ysmall}`):
  `approxRawTerm_eq_link_shadow_uniformDev`, `abs_approxErrorTerm_le_two_mul_sup_link_shadow`,
  `approxErrorTerm_small_event`.
- Sec. 5 (`\label{eq:diff}`, `\label{lem:kappadiff}`):
  `kappaCoeff`, `kappaApproxCoeff`, `uniformDev_sub_degreeProcess_eq`,
  `abs_kappaCoeff_sub_kappaApproxCoeff_le`.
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

/-! ### 1. Link-Shadow Representation and Conditional `L^∞` Bounds (`sec:ellto1`, `prop:Ysmall`) -/

section LinkShadowApprox

namespace WeightedUniformHypergraph

/-- At `l = 1`, `H.approxRawTerm 1 i ω = 0` identically. -/
@[simp, grind =] theorem approxRawTerm_one {k : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) (i : ℕ) (ω : VertexOrdering V) :
    H.approxRawTerm 1 i ω = 0 := by
  simp [approxRawTerm_def]

/-- At `l = 1`, `H.approxErrorTerm 1 i ω = 0` identically. -/
@[simp, grind =] theorem approxErrorTerm_one {k : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) (i : ℕ) (ω : VertexOrdering V) :
    H.approxErrorTerm 1 i ω = 0 := by
  simp [approxErrorTerm_def]

/-- Exact link-shadow identity for `stepIncrement`:
for `1 ≤ l ≤ k` and `1 ≤ i ≤ |V|`, setting `x = ω(i - 1)`,
`A_l^H(B_i) = N^{H(x)_{l-1}}(B_{i-1})`. -/
theorem stepIncrement_eq_link_shadow_inducedCount {k : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) {l i : ℕ} (hl1 : 1 ≤ l) (hlk : l ≤ k)
    (hi1 : 1 ≤ i) (hiN : i ≤ Fintype.card V) (ω : VertexOrdering V) :
    H.stepIncrement l i ω =
      ((H.link (ω.toEquiv ⟨i - 1, by omega⟩)).shadow (l - 1)).inducedCount
        {y : {y : V // y ≠ ω.toEquiv ⟨i - 1, by omega⟩} |
          y.1 ∈ orderingPrefix ω (i - 1)} := by
  classical
  set x := ω.toEquiv ⟨i - 1, by omega⟩
  set B := orderingPrefix ω (i - 1)
  have hxB : x ∉ B := notMem_orderingPrefix_pred ω hi1 hiN
  let B' : Finset {y : V // y ≠ x} := Finset.univ.filter (fun y : {y : V // y ≠ x} ↦ y.1 ∈ B)
  have hB'_coe : (B' : Set {y : V // y ≠ x}) = {y : {y : V // y ≠ x} | y.1 ∈ B} := by
    ext y; simp [B']
  have hstep : H.stepIncrement l i ω =
      ∑ S ∈ ((B.cons x hxB).powersetCard l).filter (x ∈ ·), H.setDegree S := by
    rw [stepIncrement_def, orderingPrefix_eq_cons ω hi1 hiN,
      H.partialCount_eq_sum_powersetCard_setDegree, H.partialCount_eq_sum_powersetCard_setDegree]
    have hsub : B.powersetCard l ⊆ (B.cons x hxB).powersetCard l :=
      Finset.powersetCard_mono (Finset.subset_cons hxB)
    have hsplit := Finset.sum_sdiff hsub (f := H.setDegree)
    have hsdiff : (B.cons x hxB).powersetCard l \ B.powersetCard l =
        ((B.cons x hxB).powersetCard l).filter (x ∈ ·) := by
      ext S; simp only [Finset.mem_sdiff, Finset.mem_powersetCard, Finset.mem_filter]
      refine ⟨fun ⟨⟨hSB, hSl⟩, hnot⟩ ↦ ⟨⟨hSB, hSl⟩, by
        by_contra hxS
        exact hnot ⟨fun y hy ↦ (Finset.mem_cons.mp (hSB hy)).resolve_left
          (fun hyx ↦ hxS (hyx ▸ hy)), hSl⟩⟩,
        fun ⟨⟨hSB, hSl⟩, hxS⟩ ↦ ⟨⟨hSB, hSl⟩, fun ⟨hSsub, _⟩ ↦ hxB (hSsub hxS)⟩⟩
    rw [← hsdiff]; linarith
  have hrhs : ((H.link x).shadow (l - 1)).inducedCount (B' : Set {y : V // y ≠ x}) =
      ∑ S' ∈ B'.powersetCard (l - 1),
        H.setDegree ((S'.map ⟨Subtype.val, Subtype.val_injective⟩).cons x (by simp)) := by
    rw [← partialCount_self, partialCount_eq_sum_powersetCard_setDegree]
    refine Finset.sum_congr rfl fun S' hS' ↦ ?_
    have hcard : #S' = l - 1 := (Finset.mem_powersetCard.mp hS').2
    rw [(H.link x).shadow_setDegree (hcard ▸ le_rfl), hcard, Nat.sub_self, Nat.choose_zero_right,
      Nat.cast_one, one_mul, H.link_setDegree (by omega : 1 ≤ k) x S']
  rw [← hB'_coe, hstep, hrhs]
  let emb : {y : V // y ≠ x} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  refine (Finset.sum_nbij (fun S' : Finset {y : V // y ≠ x} ↦ (S'.map emb).cons x (by simp [emb]))
    (fun S' hS' ↦ ?_) (fun S₁' _ S₂' _ hEq ↦ ?_) (fun S hS ↦ ?_) (fun _ _ ↦ rfl)).symm
  · obtain ⟨hS'B, hS'c⟩ := Finset.mem_powersetCard.mp hS'
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.mem_cons_self x _⟩
    · intro z hz
      rcases Finset.mem_cons.mp hz with rfl | hz'
      · exact Finset.mem_cons_self x _
      · obtain ⟨y, hyS', rfl⟩ := Finset.mem_map.mp hz'
        exact Finset.mem_cons_of_mem (Finset.mem_filter.mp (hS'B hyS')).2
    · rw [Finset.card_cons, Finset.card_map, hS'c]; omega
  · ext y
    have hmem := Finset.ext_iff.mp hEq y.1
    simpa [emb, Finset.mem_cons, Finset.mem_map, y.2] using hmem
  · obtain ⟨hSBc, hxS⟩ := Finset.mem_filter.mp hS
    obtain ⟨hSB, hSc⟩ := Finset.mem_powersetCard.mp hSBc
    let S' : Finset {y : V // y ≠ x} := Finset.univ.filter (fun y : {y : V // y ≠ x} ↦ y.1 ∈ S)
    have hS'_map : (S'.map emb).cons x (by simp [emb]) = S := by
      ext z; by_cases hzx : z = x
      · subst hzx; simp [hxS]
      · simp [S', emb, hzx]
    have hS'_card : #S' = l - 1 := by
      have hc := congrArg Finset.card hS'_map
      rw [Finset.card_cons, Finset.card_map, hSc] at hc; omega
    refine ⟨S', Finset.mem_powersetCard.mpr ⟨fun y hy ↦ ?_, hS'_card⟩, hS'_map⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ y,
      (Finset.mem_cons.mp (hSB (Finset.mem_filter.mp hy).2)).resolve_left y.2⟩

/-- **Exact link-shadow representation of `approxRawTerm`**:
for `2 ≤ l ≤ k` and `1 ≤ i ≤ |V|`, setting `x = ω(i - 1)`,
`T_l(B_i) = D^{H(x)_{l-1}}(B_{i-1})`. -/
theorem approxRawTerm_eq_link_shadow_uniformDev {k : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) {l i : ℕ} (hl2 : 2 ≤ l) (hlk : l ≤ k)
    (hi1 : 1 ≤ i) (hiN : i ≤ Fintype.card V) (ω : VertexOrdering V) :
    H.approxRawTerm l i ω =
      ((H.link (ω.toEquiv ⟨i - 1, by omega⟩)).shadow (l - 1)).uniformDev (i - 1)
        {y : {y : V // y ≠ ω.toEquiv ⟨i - 1, by omega⟩} |
          y.1 ∈ orderingPrefix ω (i - 1)} := by
  classical
  set x := ω.toEquiv ⟨i - 1, by omega⟩
  have hcard : Fintype.card {y : V // y ≠ x} = Fintype.card V - 1 := by
    simp [Fintype.card_subtype_compl]
  have hi_le : i - 1 ≤ Fintype.card {y : V // y ≠ x} := by omega
  rw [approxRawTerm_def, uniformDev_def,
    H.stepIncrement_eq_link_shadow_inducedCount (by omega) hlk hi1 hiN ω,
    H.stepIncrement_one_eq_degree hi1 hiN ω,
    ((H.link x).shadow (l - 1)).uniformMean_eq hi_le, hcard, shadow_edgeWeightSum,
    H.link_edgeWeightSum (by omega : 1 ≤ k)]
  ring

/-- Conditional `L^∞` implication: if every `x ∉ orderingPrefix ω (i - 1)` has link-shadow
deviation at most `M`, then every extension `ω'` agreeing with `ω` on `< i - 1` satisfies
`|H.approxErrorTerm l i ω'| ≤ 2 * M`. -/
theorem abs_approxErrorTerm_le_of_forall_link_shadow_le {k : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) {l i : ℕ} (hl2 : 2 ≤ l) (hlk : l ≤ k)
    (hi1 : 1 ≤ i) (hiN : i ≤ Fintype.card V) (ω ω' : VertexOrdering V)
    (hpre : ∀ j : Fin (Fintype.card V), j.val < i - 1 → ω'.toEquiv j = ω.toEquiv j)
    {M : ℝ}
    (hbd : ∀ x : V, x ∉ orderingPrefix ω (i - 1) →
      |((H.link x).shadow (l - 1)).uniformDev (i - 1)
        {y : {y : V // y ≠ x} | y.1 ∈ orderingPrefix ω (i - 1)}| ≤ M) :
    |H.approxErrorTerm l i ω'| ≤ 2 * M := by
  classical
  set B := orderingPrefix ω (i - 1)
  have hB' : orderingPrefix ω' (i - 1) = B := orderingPrefix_eq_of_lt (i - 1) hpre
  have hraw_eq : H.approxRawTerm l i = fun ω'' ↦
      ((H.link (ω''.toEquiv ⟨i - 1, by omega⟩)).shadow (l - 1)).uniformDev (i - 1)
        {y : {y : V // y ≠ ω''.toEquiv ⟨i - 1, by omega⟩} | y.1 ∈ orderingPrefix ω'' (i - 1)} :=
    funext fun ω'' ↦ H.approxRawTerm_eq_link_shadow_uniformDev hl2 hlk hi1 hiN ω''
  let F : Finset V → V → ℝ := fun B₀ x ↦
    ((H.link x).shadow (l - 1)).uniformDev (i - 1) {y : {y : V // y ≠ x} | y.1 ∈ B₀}
  have hx' : ω'.toEquiv ⟨i - 1, by omega⟩ ∉ B :=
    hB' ▸ notMem_orderingPrefix_pred ω' hi1 hiN
  have hraw_le : |H.approxRawTerm l i ω'| ≤ M := by
    rw [H.approxRawTerm_eq_link_shadow_uniformDev hl2 hlk hi1 hiN ω', hB']
    exact hbd _ hx'
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hraw_le
  have hce : (uniformOrderingMeasure V)[H.approxRawTerm l i | orderingFiltration V (i - 1)] ω' =
      (∑ x ∈ Finset.univ \ B, F B x) / (Fintype.card V - (i - 1) : ℝ) := by
    rw [hraw_eq, condExp_orderingFiltration_step hi1 hiN F ω', hB']
  have hden_eq : (Fintype.card V - ((i : ℝ) - 1) : ℝ) = (#(Finset.univ \ B) : ℝ) := by
    have hcard : #(Finset.univ \ B) = Fintype.card V - (i - 1) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ,
        show #B = i - 1 by dsimp only [B]; rw [card_orderingPrefix]; omega]
    rw [hcard, Nat.cast_sub (by omega : i - 1 ≤ Fintype.card V), Nat.cast_sub hi1, Nat.cast_one]
  have hden_pos : (0 : ℝ) < Fintype.card V - (i - 1) := by
    have : ((i - 1 : ℕ) : ℝ) < Fintype.card V := by
      exact_mod_cast (by omega : i - 1 < Fintype.card V)
    rw [Nat.cast_sub hi1, Nat.cast_one] at this; linarith
  have hce_le :
      |(uniformOrderingMeasure V)[H.approxRawTerm l i | orderingFiltration V (i - 1)] ω'| ≤ M := by
    rw [hce, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun x hx ↦ hbd x (Finset.mem_sdiff.mp hx).2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, hden_eq, mul_comm]
  rw [H.approxErrorTerm_eq_sub_condExp l i ω']
  exact (abs_sub _ _).trans (by linarith)

/-- **Conditional `L^∞` norm bound (`eq:stpy`)**:
for `2 ≤ l ≤ k`, `1 ≤ i ≤ |V|`, and any `ω'` agreeing with `ω` on `< i - 1`,
`|Y_l(B_i)(ω')| ≤ 2 * sup_{x ∉ B_{i-1}} |D^{H(x)_{l-1}}(B_{i-1})|`. -/
theorem abs_approxErrorTerm_le_two_mul_sup_link_shadow {k : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) {l i : ℕ} (hl2 : 2 ≤ l) (hlk : l ≤ k)
    (hi1 : 1 ≤ i) (hiN : i ≤ Fintype.card V) (ω ω' : VertexOrdering V)
    (hpre : ∀ j : Fin (Fintype.card V), j.val < i - 1 → ω'.toEquiv j = ω.toEquiv j) :
    |H.approxErrorTerm l i ω'| ≤
      2 * ⨆ x : {x : V // x ∉ orderingPrefix ω (i - 1)},
        |((H.link x.1).shadow (l - 1)).uniformDev (i - 1)
          {y : {y : V // y ≠ x.1} | y.1 ∈ orderingPrefix ω (i - 1)}| :=
  H.abs_approxErrorTerm_le_of_forall_link_shadow_le hl2 hlk hi1 hiN ω ω' hpre fun x hx ↦
    le_ciSup (f := fun z : {x : V // x ∉ orderingPrefix ω (i - 1)} ↦
        |((H.link z.1).shadow (l - 1)).uniformDev (i - 1)
          {y : {y : V // y ≠ z.1} | y.1 ∈ orderingPrefix ω (i - 1)}|)
      (Set.Finite.bddAbove (Set.finite_range _)) ⟨x, hx⟩

end WeightedUniformHypergraph

/-- **Uniform-over-extensions conditional `L^∞` error bound (`prop:Ysmall`, Section 4)**:
with probability at least `1 - 2 k N^3 exp(-c t^{(k-1)/(r-1)} N)`, for every `i ∈ [1, m]`,
`l ∈ [1, k]`, and prefix extension `ω'`, `|Y_l(B_i)(ω')| ≤ ε t^{l - 1} N^{r - 1}`. -/
theorem approxErrorTerm_small_event {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ c > 0, ∀ {V : Type*} [Fintype V] (H : WeightedUniformHypergraph k V),
      H.maxSetDegree r ≤ C →
      ∀ {t : ℝ}, (Fintype.card V : ℝ) ^ (-((r : ℝ) - 1) / ((k : ℝ) - 1)) ≤ t → t ≤ 1 →
      ∀ {m : ℕ}, (m : ℝ) ≤ t * Fintype.card V →
      (uniformOrderingMeasure V).real
        {ω : VertexOrdering V |
          ∃ i ∈ Finset.Icc 1 m, ∃ l ∈ Finset.Icc 1 k, ∃ ω' : VertexOrdering V,
            (∀ j : Fin (Fintype.card V), j.val < i - 1 → ω'.toEquiv j = ω.toEquiv j) ∧
              ε * t ^ (l - 1) * (Fintype.card V : ℝ) ^ (r - 1) <
                |H.approxErrorTerm l i ω'|} ≤
        2 * k * (Fintype.card V : ℝ) ^ 3 *
          Real.exp (-c * t ^ (((k : ℝ) - 1) / ((r : ℝ) - 1)) * Fintype.card V) := by
  obtain ⟨c, hc, hlink⟩ := link_shadow_large_deviation (k := k) hr hrk hC (half_pos hε)
  refine ⟨c, hc, fun {V} _ H hmax {t} ht0 ht1 {m} hm ↦ ?_⟩
  set N : ℝ := (Fintype.card V : ℝ)
  have hsub :
      {ω : VertexOrdering V |
        ∃ i ∈ Finset.Icc 1 m, ∃ l ∈ Finset.Icc 1 k, ∃ ω' : VertexOrdering V,
          (∀ j : Fin (Fintype.card V), j.val < i - 1 → ω'.toEquiv j = ω.toEquiv j) ∧
            ε * t ^ (l - 1) * N ^ (r - 1) < |H.approxErrorTerm l i ω'|} ⊆
      {ω : VertexOrdering V | ∃ i ∈ Finset.Icc 1 m, ∃ j ∈ Finset.Icc 1 (k - 1), ∃ x : V,
        x ∉ orderingPrefix ω (i - 1) ∧
          (ε / 2) * t ^ j * N ^ (r - 1) <
            |((H.link x).shadow j).uniformDev (i - 1)
              {y : {y : V // y ≠ x} | y.1 ∈ orderingPrefix ω (i - 1)}|} := by
    rintro ω ⟨i, hi, l, hl, ω', hpre, hlt⟩
    obtain ⟨hi1, him⟩ := Finset.mem_Icc.mp hi
    obtain ⟨hl1, hlk⟩ := Finset.mem_Icc.mp hl
    have hmN : m ≤ Fintype.card V := by
      rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hV
      · have hle : (m : ℝ) ≤ (Fintype.card V : ℝ) := by
          have : N = 0 := by simp [N, h0]
          have hm0 : (m : ℝ) ≤ 0 := by simpa [this] using hm
          linarith [show (Fintype.card V : ℝ) = 0 from by simp [h0]]
        exact_mod_cast hle
      · have hN_pos : 0 < N := Nat.cast_pos.mpr hV
        have hle : (m : ℝ) ≤ (Fintype.card V : ℝ) :=
          hm.trans (mul_le_of_le_one_left hN_pos.le ht1)
        exact_mod_cast hle
    have hiN : i ≤ Fintype.card V := him.trans hmN
    have hV_pos : 0 < Fintype.card V := lt_of_lt_of_le hi1 hiN
    have hN_pos : 0 < N := Nat.cast_pos.mpr hV_pos
    have ht_pos : 0 < t := lt_of_lt_of_le (Real.rpow_pos_of_pos hN_pos _) ht0
    rcases eq_or_lt_of_le hl1 with rfl | hl2
    · rw [H.approxErrorTerm_one, abs_zero] at hlt
      exact absurd hlt (not_lt_of_ge (by positivity))
    · have hl2' : 2 ≤ l := by omega
      by_contra hnone
      simp only [Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hnone
      have hbd : ∀ x : V, x ∉ orderingPrefix ω (i - 1) →
          |((H.link x).shadow (l - 1)).uniformDev (i - 1)
            {y : {y : V // y ≠ x} | y.1 ∈ orderingPrefix ω (i - 1)}| ≤
            (ε / 2) * t ^ (l - 1) * N ^ (r - 1) :=
        fun x hx ↦ hnone i (Finset.mem_Icc.mpr ⟨hi1, him⟩) (l - 1)
          (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) x hx
      have hle := H.abs_approxErrorTerm_le_of_forall_link_shadow_le hl2' hlk hi1 hiN ω ω' hpre hbd
      linarith
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (hlink H hmax ht0 ht1 hm)

end LinkShadowApprox

/-! ### 2. Coefficient Approximation and Degree-Process Error (`sec:approx`, `lem:kappadiff`) -/

section KappaAndDiff

/-- Exact martingale coefficient $\kappa(i, m)$ for $X_1^{\mathcal{H}}(B_i)$ in `D^H(B_m)`. -/
noncomputable def kappaCoeff (k N i m : ℕ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 k,
    (((N - m).descFactorial l : ℝ) * ((m - i).descFactorial (k - l) : ℝ) /
      ((N - i).descFactorial k : ℝ)) *
      (((k - 1).choose (l - 1) : ℝ) *
        (((i - 1).descFactorial (l - 1) : ℝ) / ((N - 1).descFactorial (l - 1) : ℝ)))

theorem kappaCoeff_def (k N i m : ℕ) : kappaCoeff k N i m =
    ∑ l ∈ Finset.Icc 1 k,
      (((N - m).descFactorial l : ℝ) * ((m - i).descFactorial (k - l) : ℝ) /
        ((N - i).descFactorial k : ℝ)) *
        (((k - 1).choose (l - 1) : ℝ) *
          (((i - 1).descFactorial (l - 1) : ℝ) / ((N - 1).descFactorial (l - 1) : ℝ))) := by
  dsimp only [kappaCoeff]

/-- Limiting degree-process coefficient $\kappa'(i, m) = \frac{t^{k-1}(1 - t)}{1 - s}$ (`L949`). -/
noncomputable def kappaApproxCoeff (k N i m : ℕ) : ℝ :=
  ((m : ℝ) / N) ^ (k - 1) * (1 - (m : ℝ) / N) / (1 - (i : ℝ) / N)

theorem kappaApproxCoeff_def (k N i m : ℕ) : kappaApproxCoeff k N i m =
    ((m : ℝ) / N) ^ (k - 1) * (1 - (m : ℝ) / N) / (1 - (i : ℝ) / N) := by
  dsimp only [kappaApproxCoeff]

namespace WeightedUniformHypergraph

/-- Rewriting `H.degreeProcess m ω` in terms of `kappaApproxCoeff`. -/
theorem degreeProcess_eq_sum_kappaApproxCoeff {k : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) (m : ℕ) (ω : VertexOrdering V) :
    H.degreeProcess m ω =
      ∑ i ∈ Finset.Icc 1 m,
        kappaApproxCoeff k (Fintype.card V) i m * H.centeredIncrement 1 i ω := by
  simp only [degreeProcess_def, kappaApproxCoeff_def]

/-- **Exact difference identity (`eq:diff`, Section 5)**:
for `m + k ≤ |V|`,
`D^H(B_m) - Λ^H(B_m) = ∑_{i=1}^m (κ(i,m)-κ'(i,m)) X_1^H(B_i) + ∑_{i=1}^m ∑_{l=1}^k c_{i,l} Y_l`. -/
theorem uniformDev_sub_degreeProcess_eq {k : ℕ} {V : Type*} [Fintype V]
    (H : WeightedUniformHypergraph k V) {m : ℕ} (hmk : m + k ≤ Fintype.card V)
    (ω : VertexOrdering V) :
    H.uniformDev m (orderingPrefix ω m : Set V) - H.degreeProcess m ω =
      (∑ i ∈ Finset.Icc 1 m,
        (kappaCoeff k (Fintype.card V) i m - kappaApproxCoeff k (Fintype.card V) i m) *
          H.centeredIncrement 1 i ω) +
        ∑ i ∈ Finset.Icc 1 m, ∑ l ∈ Finset.Icc 1 k,
          (((Fintype.card V - m).descFactorial l : ℝ) *
            ((m - i).descFactorial (k - l) : ℝ) /
            ((Fintype.card V - i).descFactorial k : ℝ)) *
            H.approxErrorTerm l i ω := by
  set N := Fintype.card V
  have hrep := H.martingale_representation m hmk ω
  have hexp : ∀ i ∈ Finset.Icc 1 m,
      ∑ l ∈ Finset.Icc 1 k,
        (((N - m).descFactorial l : ℝ) * ((m - i).descFactorial (k - l) : ℝ) /
          ((N - i).descFactorial k : ℝ)) * H.centeredIncrement l i ω =
        kappaCoeff k N i m * H.centeredIncrement 1 i ω +
          ∑ l ∈ Finset.Icc 1 k,
            (((N - m).descFactorial l : ℝ) * ((m - i).descFactorial (k - l) : ℝ) /
              ((N - i).descFactorial k : ℝ)) * H.approxErrorTerm l i ω := by
    intro i _
    have hsplit : ∀ l ∈ Finset.Icc 1 k,
        (((N - m).descFactorial l : ℝ) * ((m - i).descFactorial (k - l) : ℝ) /
          ((N - i).descFactorial k : ℝ)) * H.centeredIncrement l i ω =
          ((((N - m).descFactorial l : ℝ) * ((m - i).descFactorial (k - l) : ℝ) /
            ((N - i).descFactorial k : ℝ)) * (((k - 1).choose (l - 1) : ℝ) *
              (((i - 1).descFactorial (l - 1) : ℝ) / ((N - 1).descFactorial (l - 1) : ℝ)))) *
            H.centeredIncrement 1 i ω +
            (((N - m).descFactorial l : ℝ) * ((m - i).descFactorial (k - l) : ℝ) /
              ((N - i).descFactorial k : ℝ)) * H.approxErrorTerm l i ω := fun l _ ↦ by
      rw [H.approxErrorTerm_def l i ω]; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, kappaCoeff_def]
  rw [hrep, Finset.sum_congr rfl hexp, Finset.sum_add_distrib,
    H.degreeProcess_eq_sum_kappaApproxCoeff, add_sub_right_comm, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

end WeightedUniformHypergraph

private lemma abs_prod_range_sub_prod_range_le : ∀ (n : ℕ) {u v : ℕ → ℝ} {M δ : ℝ},
    (∀ j < n, 0 ≤ u j) → (∀ j < n, u j ≤ M) →
    (∀ j < n, 0 ≤ v j) → (∀ j < n, v j ≤ M) →
    (∀ j < n, |u j - v j| ≤ δ) →
    |∏ j ∈ Finset.range n, u j - ∏ j ∈ Finset.range n, v j| ≤ (n : ℝ) * δ * M ^ (n - 1)
  | 0, _, _, _, _, _, _, _, _, _ => by simp
  | n + 1, u, v, M, δ, hu0, huM, hv0, hvM, huv => by
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hsplit : (∏ j ∈ Finset.range n, u j) * u n - (∏ j ∈ Finset.range n, v j) * v n =
        (∏ j ∈ Finset.range n, u j) * (u n - v n) +
          ((∏ j ∈ Finset.range n, u j) - (∏ j ∈ Finset.range n, v j)) * v n := by ring
    have hM0 : 0 ≤ M := (hu0 0 (Nat.zero_lt_succ n)).trans (huM 0 (Nat.zero_lt_succ n))
    have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (huv 0 (Nat.zero_lt_succ n))
    have hprod_u : |∏ j ∈ Finset.range n, u j| ≤ M ^ n := by
      have hnn : 0 ≤ ∏ j ∈ Finset.range n, u j :=
        Finset.prod_nonneg fun j hj ↦ hu0 j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))
      rw [abs_of_nonneg hnn, show M ^ n = ∏ _j ∈ Finset.range n, M by simp]
      exact Finset.prod_le_prod₀ (fun j hj ↦ hu0 j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
        (fun j hj ↦ huM j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
    have hv_abs : |v n| ≤ M := by
      rw [abs_of_nonneg (hv0 n (Nat.lt_succ_self n))]; exact hvM n (Nat.lt_succ_self n)
    have hih := abs_prod_range_sub_prod_range_le n
      (fun j hj ↦ hu0 j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ huM j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hv0 j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hvM j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ huv j (Nat.lt_succ_of_lt hj))
    have hmul_ih : |(∏ j ∈ Finset.range n, u j) - (∏ j ∈ Finset.range n, v j)| * |v n| ≤
        (n : ℝ) * δ * M ^ n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · calc |(∏ j ∈ Finset.range n, u j) - (∏ j ∈ Finset.range n, v j)| * |v n|
            ≤ ((n : ℝ) * δ * M ^ (n - 1)) * M :=
              mul_le_mul hih hv_abs (abs_nonneg _) (by positivity)
          _ = (n : ℝ) * δ * (M ^ (n - 1) * M) := by ring
          _ = (n : ℝ) * δ * M ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
    calc |(∏ j ∈ Finset.range n, u j) * u n - (∏ j ∈ Finset.range n, v j) * v n|
        ≤ |(∏ j ∈ Finset.range n, u j) * (u n - v n)| +
            |((∏ j ∈ Finset.range n, u j) - (∏ j ∈ Finset.range n, v j)) * v n| := by
          rw [hsplit]; exact abs_add_le _ _
      _ = |∏ j ∈ Finset.range n, u j| * |u n - v n| +
            |(∏ j ∈ Finset.range n, u j) - (∏ j ∈ Finset.range n, v j)| * |v n| := by
          rw [abs_mul, abs_mul]
      _ ≤ M ^ n * δ + (n : ℝ) * δ * M ^ n :=
          add_le_add (mul_le_mul hprod_u (huv n (Nat.lt_succ_self n)) (abs_nonneg _)
            (pow_nonneg hM0 n)) hmul_ih
      _ = ((n + 1 : ℕ) : ℝ) * δ * M ^ ((n + 1) - 1) := by
          simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]; ring

private lemma descFactorial_cast_eq_prod (A d : ℕ) :
    ((A.descFactorial d : ℕ) : ℝ) = ∏ r ∈ Finset.range d, max ((A : ℝ) - r) 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih, mul_comm]
    congr 1
    rcases le_or_gt d A with hdA | hAd
    · rw [Nat.cast_sub hdA, max_eq_left (by linarith [show (d : ℝ) ≤ A from Nat.cast_le.mpr hdA])]
    · have h0 : A - d = 0 := by omega
      rw [h0, Nat.cast_zero, max_eq_right (by linarith [show (A : ℝ) < d from Nat.cast_lt.mpr hAd])]

private lemma descFactorial_div_pow_eq_prod (A d : ℕ) {N : ℝ} (hN : 0 < N) :
    (A.descFactorial d : ℝ) / N ^ d =
      ∏ r ∈ Finset.range d, max ((A : ℝ) / N - (r : ℝ) / N) 0 := by
  rw [descFactorial_cast_eq_prod, show N ^ d = ∏ _r ∈ Finset.range d, N by simp,
    ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [← max_div_div_right hN.le, zero_div, sub_div]

private lemma kappaApproxCoeff_eq_sum {k N i m : ℕ} (hk : 1 ≤ k) (hiN : i < N) :
    kappaApproxCoeff k N i m =
      ∑ l ∈ Finset.Icc 1 k,
        ((1 - (m : ℝ) / N) ^ l * ((m : ℝ) / N - (i : ℝ) / N) ^ (k - l) /
          (1 - (i : ℝ) / N) ^ k) *
          (((k - 1).choose (l - 1) : ℝ) * ((i : ℝ) / N) ^ (l - 1)) := by
  set t : ℝ := (m : ℝ) / N
  set s : ℝ := (i : ℝ) / N
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hs_lt : s < 1 := (div_lt_one hN_pos).mpr (Nat.cast_lt.mpr hiN)
  have h1s_ne : 1 - s ≠ 0 := sub_ne_zero.mpr hs_lt.ne'
  have hpow : ((1 - s) * t) ^ (k - 1) =
      ∑ j ∈ Finset.range k, ((1 - t) * s) ^ j * (t - s) ^ (k - 1 - j) *
        ((k - 1).choose j : ℝ) := by
    rw [show (1 - s) * t = (1 - t) * s + (t - s) by ring, add_pow, Nat.sub_add_cancel hk]
  rw [kappaApproxCoeff_def, sum_Icc_one_eq_sum_range]
  change t ^ (k - 1) * (1 - t) / (1 - s) = _
  have hmul : t ^ (k - 1) * (1 - t) / (1 - s) =
      ((1 - s) * t) ^ (k - 1) * ((1 - t) / (1 - s) ^ k) := by
    rw [mul_pow, show (1 - s) ^ k = (1 - s) ^ (k - 1) * (1 - s) by
      rw [← pow_succ, Nat.sub_add_cancel hk]]
    field_simp [h1s_ne]
  rw [hmul, hpow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j < k := Finset.mem_range.mp hj
  rw [Nat.add_sub_cancel, show k - (j + 1) = k - 1 - j by omega, mul_pow,
    show (1 - t) ^ (j + 1) = (1 - t) ^ j * (1 - t) by rw [pow_succ]]
  ring

/-- Explicit polynomial-exponential constant $C_\kappa(k)$ for `lem:kappadiff`. -/
noncomputable def kappaDiffConst (k : ℕ) : ℝ :=
  (4 : ℝ) * 2 ^ (k - 1) * (k : ℝ) ^ 2 * (4 * (k : ℝ)) ^ (3 * k)

theorem kappaDiffConst_def (k : ℕ) : kappaDiffConst k =
    (4 : ℝ) * 2 ^ (k - 1) * (k : ℝ) ^ 2 * (4 * (k : ℝ)) ^ (3 * k) := by
  dsimp only [kappaDiffConst]

theorem kappaDiffConst_pos {k : ℕ} (hk : 1 ≤ k) : 0 < kappaDiffConst k := by
  rw [kappaDiffConst_def]
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  positivity

/-- **Quantitative coefficient difference bound (`lem:kappadiff`, Section 5)**:
for `2 ≤ k`, `1 ≤ i ≤ m`, `2 * m ≤ N`, and `m + k ≤ N`,
`|\kappa(i, m) - \kappa'(i, m)| \le C_\kappa(k) (m / N)^{k - 2} / N`. -/
theorem abs_kappaCoeff_sub_kappaApproxCoeff_le {k N i m : ℕ} (hk : 2 ≤ k) (hi1 : 1 ≤ i)
    (him : i ≤ m) (hmN : 2 * m ≤ N) (hmk : m + k ≤ N) :
    |kappaCoeff k N i m - kappaApproxCoeff k N i m| ≤
      kappaDiffConst k * ((m : ℝ) / N) ^ (k - 2) / N := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hiN : i < N := by omega
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  set t : ℝ := (m : ℝ) / N
  set s : ℝ := (i : ℝ) / N
  have ht0 : 0 ≤ t := by positivity
  have hs0 : 0 ≤ s := by positivity
  have hst : s ≤ t := div_le_div_of_nonneg_right (Nat.cast_le.mpr him) hN_pos.le
  have ht_half : t ≤ 1 / 2 := by
    rw [div_le_iff₀ hN_pos]
    have h2mN : (2 : ℝ) * m ≤ N := by exact_mod_cast hmN
    linarith
  have ht1 : t ≤ 1 := ht_half.trans (by norm_num)
  have hs_half : s ≤ 1 / 2 := hst.trans ht_half
  have h1t1 : 1 - t ≤ 1 := by linarith
  have h1s1 : 1 - s ≤ 1 := by linarith
  have hts0 : 0 ≤ t - s := by linarith
  have hts_t : t - s ≤ t := by linarith
  have hkR : (0 : ℝ) < k := by linarith
  have h4k_ge1 : (1 : ℝ) ≤ 4 * (k : ℝ) := by linarith
  have hmin_fac : ∀ {A d : ℕ}, N - m ≤ A → d ≤ k → (∀ r < d, 1 ≤ A - r) →
      (1 / (4 * (k : ℝ))) ^ k ≤ (A.descFactorial d : ℝ) / N ^ d := by
    intro A d hmA hdk hAr
    rw [descFactorial_div_pow_eq_prod A d hN_pos]
    have hfac : ∀ r ∈ Finset.range d, 1 / (4 * (k : ℝ)) ≤ max ((A : ℝ) / N - (r : ℝ) / N) 0 := by
      intro r hr; have hr' := Finset.mem_range.mp hr
      refine le_max_of_le_left ?_
      rw [← sub_div]
      rcases le_or_gt (4 * k) N with hkN | hkN
      · have hAr_ge : (N : ℝ) ≤ 2 * A := by exact_mod_cast (by omega : N ≤ 2 * A)
        have hA2 : 1 / 2 ≤ (A : ℝ) / N := by rw [le_div_iff₀ hN_pos]; linarith
        have hrN : (r : ℝ) / N ≤ 1 / 4 := by
          rw [div_le_iff₀ hN_pos]
          have : 4 * (r : ℝ) ≤ N := by exact_mod_cast (by omega : 4 * r ≤ N)
          linarith
        have h14 : 1 / (4 * (k : ℝ)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
        rw [sub_div]; linarith
      · have hAr1 : (1 : ℝ) ≤ (A : ℝ) - r := by
          have h1 : (1 : ℝ) ≤ ((A - r : ℕ) : ℝ) := by exact_mod_cast hAr r hr'
          rwa [Nat.cast_sub (by have := hAr r hr'; omega)] at h1
        have hN_le : (N : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast hkN.le
        rw [div_le_div_iff₀ (by positivity) hN_pos]; nlinarith
    have hpow_le : (1 / (4 * (k : ℝ))) ^ k ≤ (1 / (4 * (k : ℝ))) ^ d :=
      pow_le_pow_of_le_one (by positivity) (by rw [div_le_one (by positivity)]; linarith) hdk
    refine hpow_le.trans ?_
    rw [show (1 / (4 * (k : ℝ))) ^ d = ∏ _r ∈ Finset.range d, (1 / (4 * (k : ℝ))) by simp]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hfac
  have hd4_lb : (1 / (4 * (k : ℝ))) ^ k ≤ ((N - i).descFactorial k : ℝ) / (N : ℝ) ^ k :=
    hmin_fac (by omega) le_rfl (fun r hr ↦ by omega)
  have hd4_pos : 0 < ((N - i).descFactorial k : ℝ) / (N : ℝ) ^ k :=
    lt_of_lt_of_le (by positivity) hd4_lb
  have hd4_inv_le : (((N - i).descFactorial k : ℝ) / (N : ℝ) ^ k)⁻¹ ≤ (4 * (k : ℝ)) ^ k := by
    rw [show (4 * (k : ℝ)) ^ k = ((1 / (4 * (k : ℝ))) ^ k)⁻¹ by rw [one_div, inv_pow, inv_inv]]
    exact (inv_le_comm₀ hd4_pos (by positivity)).mpr (by simpa using hd4_lb)
  have he4_pos : 0 < (1 - s) ^ k := pow_pos (by linarith) k
  have he4_lb : (1 / (4 * (k : ℝ))) ^ k ≤ (1 - s) ^ k := by
    refine pow_le_pow_left₀ (by positivity) ?_ k
    have h4k : 1 / (4 * (k : ℝ)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have he4_inv_le : ((1 - s) ^ k)⁻¹ ≤ (4 * (k : ℝ)) ^ k := by
    rw [show (4 * (k : ℝ)) ^ k = ((1 / (4 * (k : ℝ))) ^ k)⁻¹ by rw [one_div, inv_pow, inv_inv]]
    exact (inv_le_comm₀ he4_pos (by positivity)).mpr (by simpa using he4_lb)
  have hd4_diff : |((N - i).descFactorial k : ℝ) / (N : ℝ) ^ k - (1 - s) ^ k| ≤
      (k : ℝ) ^ 2 / N := by
    rw [descFactorial_div_pow_eq_prod (N - i) k hN_pos,
      show (1 - s) ^ k = ∏ _r ∈ Finset.range k, (1 - s) by simp]
    have hprod := abs_prod_range_sub_prod_range_le k
      (u := fun r ↦ max (((N - i : ℕ) : ℝ) / N - (r : ℝ) / N) 0)
      (v := fun _ ↦ 1 - s) (M := 1) (δ := (k : ℝ) / N)
      (fun _ _ ↦ le_max_right _ _)
      (fun r _ ↦ max_le (by
        rw [Nat.cast_sub (by omega : i ≤ N), sub_div, div_self hN_pos.ne']
        have : 0 ≤ (r : ℝ) / N := by positivity
        linarith) zero_le_one)
      (fun _ _ ↦ by linarith) (fun _ _ ↦ h1s1)
      (fun r hr ↦ by
        rw [Nat.cast_sub (by omega : i ≤ N), sub_div, div_self hN_pos.ne']
        have hnn : 0 ≤ 1 - s - (r : ℝ) / N := by
          have hir : s + (r : ℝ) / N ≤ 1 := by
            rw [← add_div, div_le_one hN_pos]
            have : ((i + r : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega : i + r ≤ N)
            push_cast at this; exact this
          linarith
        rw [max_eq_left hnn, show 1 - s - (r : ℝ) / N - (1 - s) = -((r : ℝ) / N) by ring,
          abs_neg, abs_of_nonneg (by positivity)]
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hr.le) hN_pos.le)
    refine hprod.trans_eq ?_; simp [sq, mul_div_assoc']
  have hd4_inv_diff : |(((N - i).descFactorial k : ℝ) / (N : ℝ) ^ k)⁻¹ - ((1 - s) ^ k)⁻¹| ≤
      (k : ℝ) ^ 2 * (4 * (k : ℝ)) ^ (2 * k) / N := by
    rw [inv_sub_inv hd4_pos.ne' he4_pos.ne', abs_div, abs_sub_comm, abs_mul,
      abs_of_pos hd4_pos, abs_of_pos he4_pos, div_le_iff₀ (mul_pos hd4_pos he4_pos)]
    calc |(N - i).descFactorial k / (N : ℝ) ^ k - (1 - s) ^ k|
        ≤ (k : ℝ) ^ 2 / N := hd4_diff
      _ = ((k : ℝ) ^ 2 * (4 * (k : ℝ)) ^ (2 * k) / N) *
            ((1 / (4 * (k : ℝ))) ^ k * (1 / (4 * (k : ℝ))) ^ k) := by
          rw [show 2 * k = k + k by omega, pow_add, one_div, inv_pow]
          field_simp [hkR.ne']
      _ ≤ ((k : ℝ) ^ 2 * (4 * (k : ℝ)) ^ (2 * k) / N) *
            (((N - i).descFactorial k : ℝ) / (N : ℝ) ^ k * (1 - s) ^ k) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hd4_lb he4_lb (by positivity) (by positivity))
            (by positivity)
  have hterm : ∀ l ∈ Finset.Icc 1 k,
      |(((N - m).descFactorial l : ℝ) * ((m - i).descFactorial (k - l) : ℝ) /
          ((N - i).descFactorial k : ℝ)) *
          (((k - 1).choose (l - 1) : ℝ) *
            (((i - 1).descFactorial (l - 1) : ℝ) / ((N - 1).descFactorial (l - 1) : ℝ))) -
        ((1 - t) ^ l * (t - s) ^ (k - l) / (1 - s) ^ k) *
          (((k - 1).choose (l - 1) : ℝ) * s ^ (l - 1))| ≤
      4 * (k : ℝ) ^ 2 * (4 * (k : ℝ)) ^ (3 * k) * t ^ (k - 2) / N *
        ((k - 1).choose (l - 1) : ℝ) := by
    intro l hl
    obtain ⟨hl1, hlk⟩ := Finset.mem_Icc.mp hl
    set a₁ : ℝ := ((N - m).descFactorial l : ℝ) / (N : ℝ) ^ l
    set b₁ : ℝ := (1 - t) ^ l
    set a₂ : ℝ := ((m - i).descFactorial (k - l) : ℝ) / (N : ℝ) ^ (k - l)
    set b₂ : ℝ := (t - s) ^ (k - l)
    set a₃ : ℝ := ((i - 1).descFactorial (l - 1) : ℝ) / (N : ℝ) ^ (l - 1)
    set b₃ : ℝ := s ^ (l - 1)
    set d₄ : ℝ := ((N - i).descFactorial k : ℝ) / (N : ℝ) ^ k
    set e₄ : ℝ := (1 - s) ^ k
    set d₅ : ℝ := ((N - 1).descFactorial (l - 1) : ℝ) / (N : ℝ) ^ (l - 1)
    have hd5_lb : (1 / (4 * (k : ℝ))) ^ k ≤ d₅ :=
      hmin_fac (by omega) (by omega) (fun r hr ↦ by omega)
    have hd5_pos : 0 < d₅ := lt_of_lt_of_le (by positivity) hd5_lb
    have hd5_inv_le : d₅⁻¹ ≤ (4 * (k : ℝ)) ^ k := by
      rw [show (4 * (k : ℝ)) ^ k = ((1 / (4 * (k : ℝ))) ^ k)⁻¹ by rw [one_div, inv_pow, inv_inv]]
      exact (inv_le_comm₀ hd5_pos (by positivity)).mpr (by simpa using hd5_lb)
    have ha1_diff : |a₁ - b₁| ≤ (k : ℝ) ^ 2 / N := by
      dsimp only [a₁, b₁]
      rw [descFactorial_div_pow_eq_prod (N - m) l hN_pos,
        show (1 - t) ^ l = ∏ _r ∈ Finset.range l, (1 - t) by simp]
      have hprod := abs_prod_range_sub_prod_range_le l
        (u := fun r ↦ max (((N - m : ℕ) : ℝ) / N - (r : ℝ) / N) 0)
        (v := fun _ ↦ 1 - t) (M := 1) (δ := (k : ℝ) / N)
        (fun _ _ ↦ le_max_right _ _)
        (fun r _ ↦ max_le (by
          rw [Nat.cast_sub (by omega : m ≤ N), sub_div, div_self hN_pos.ne']
          have : 0 ≤ (r : ℝ) / N := by positivity
          linarith) zero_le_one)
        (fun _ _ ↦ by linarith) (fun _ _ ↦ h1t1)
        (fun r hr ↦ by
          rw [Nat.cast_sub (by omega : m ≤ N), sub_div, div_self hN_pos.ne']
          have hnn : 0 ≤ 1 - t - (r : ℝ) / N := by
            have hmr : t + (r : ℝ) / N ≤ 1 := by
              rw [← add_div, div_le_one hN_pos]
              have : ((m + r : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega : m + r ≤ N)
              push_cast at this; exact this
            linarith
          rw [max_eq_left hnn, show 1 - t - (r : ℝ) / N - (1 - t) = -((r : ℝ) / N) by ring,
            abs_neg, abs_of_nonneg (by positivity)]
          exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hr.le.trans hlk)) hN_pos.le)
      refine hprod.trans ?_; simp only [one_pow, mul_one]
      calc (l : ℝ) * ((k : ℝ) / N) ≤ (k : ℝ) * ((k : ℝ) / N) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlk) (by positivity)
        _ = (k : ℝ) ^ 2 / N := by ring
    have hd5_diff : |d₅ - 1| ≤ (k : ℝ) ^ 2 / N := by
      dsimp only [d₅]
      rw [descFactorial_div_pow_eq_prod (N - 1) (l - 1) hN_pos,
        show (1 : ℝ) = ∏ _r ∈ Finset.range (l - 1), (1 : ℝ) by simp]
      have hprod := abs_prod_range_sub_prod_range_le (l - 1)
        (u := fun r ↦ max (((N - 1 : ℕ) : ℝ) / N - (r : ℝ) / N) 0)
        (v := fun _ ↦ 1) (M := 1) (δ := (k : ℝ) / N)
        (fun _ _ ↦ le_max_right _ _)
        (fun r _ ↦ max_le (by
          rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, sub_div, div_self hN_pos.ne']
          have : 0 ≤ 1 / N + (r : ℝ) / N := by positivity
          linarith) zero_le_one)
        (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_rfl)
        (fun r _ ↦ by
          rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, sub_div, div_self hN_pos.ne']
          have hnn : 0 ≤ 1 - 1 / N - (r : ℝ) / N := by
            have hr1' : (1 : ℝ) / N + (r : ℝ) / N ≤ 1 := by
              rw [← add_div, div_le_one hN_pos]
              have : ((1 + r : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega : 1 + r ≤ N)
              push_cast at this; exact this
            linarith
          rw [max_eq_left hnn, show 1 - 1 / N - (r : ℝ) / N - 1 = -(((r + 1 : ℕ) : ℝ) / N) by
            push_cast; ring, abs_neg, abs_of_nonneg (by positivity)]
          exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega : r + 1 ≤ k)) hN_pos.le)
      refine hprod.trans ?_; simp only [one_pow, mul_one]
      calc ((l - 1 : ℕ) : ℝ) * ((k : ℝ) / N) ≤ (k : ℝ) * ((k : ℝ) / N) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity)
        _ = (k : ℝ) ^ 2 / N := by ring
    have hd5_inv_diff : |d₅⁻¹ - 1| ≤ (k : ℝ) ^ 2 * (4 * (k : ℝ)) ^ k / N := by
      rw [show d₅⁻¹ - 1 = (1 - d₅) / d₅ by field_simp [hd5_pos.ne'], abs_div, abs_sub_comm,
        abs_of_pos hd5_pos, div_eq_mul_inv]
      calc |d₅ - 1| * d₅⁻¹ ≤ ((k : ℝ) ^ 2 / N) * (4 * (k : ℝ)) ^ k :=
            mul_le_mul hd5_diff hd5_inv_le (by positivity) (by positivity)
        _ = (k : ℝ) ^ 2 * (4 * (k : ℝ)) ^ k / N := by ring
    have hA_diff : |a₁ * d₄⁻¹ * d₅⁻¹ - b₁ * e₄⁻¹ * 1| ≤
        3 * (k : ℝ) ^ 2 * (4 * (k : ℝ)) ^ (3 * k) / N := by
      have hsplit : a₁ * d₄⁻¹ * d₅⁻¹ - b₁ * e₄⁻¹ * 1 =
          (a₁ - b₁) * (d₄⁻¹ * d₅⁻¹) + b₁ * (d₄⁻¹ - e₄⁻¹) * d₅⁻¹ + b₁ * e₄⁻¹ * (d₅⁻¹ - 1) := by
        ring
      have hb1_0 : 0 ≤ b₁ := pow_nonneg (by linarith) l
      have hb1_1 : b₁ ≤ 1 := pow_le_one₀ (by linarith) h1t1
      have h4k_pow : (1 : ℝ) ≤ (4 * (k : ℝ)) ^ k := one_le_pow₀ h4k_ge1
      have h1 : |(a₁ - b₁) * (d₄⁻¹ * d₅⁻¹)| ≤ (k : ℝ) ^ 2 * (4 * (k : ℝ)) ^ (3 * k) / N := by
        rw [abs_mul,
          abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hd4_pos.le) (inv_nonneg.mpr hd5_pos.le))]
        calc |a₁ - b₁| * (d₄⁻¹ * d₅⁻¹)
            ≤ ((k : ℝ) ^ 2 / N) * ((4 * (k : ℝ)) ^ k * (4 * (k : ℝ)) ^ k) :=
              mul_le_mul ha1_diff (mul_le_mul hd4_inv_le hd5_inv_le (by positivity) (by positivity))
                (by positivity) (by positivity)
          _ ≤ ((k : ℝ) ^ 2 / N) * ((4 * (k : ℝ)) ^ k * (4 * (k : ℝ)) ^ k * (4 * (k : ℝ)) ^ k) := by
              gcongr; exact le_mul_of_one_le_right (by positivity) h4k_pow
          _ = (k : ℝ) ^ 2 * (4 * (k : ℝ)) ^ (3 * k) / N := by
              rw [show 3 * k = k + k + k by omega, pow_add, pow_add]; ring
      have h2 : |b₁ * (d₄⁻¹ - e₄⁻¹) * d₅⁻¹| ≤ (k : ℝ) ^ 2 * (4 * (k : ℝ)) ^ (3 * k) / N := by
        rw [abs_mul, abs_mul, abs_of_nonneg hb1_0, abs_of_nonneg (inv_nonneg.mpr hd5_pos.le)]
        calc b₁ * |d₄⁻¹ - e₄⁻¹| * d₅⁻¹
            ≤ 1 * ((k : ℝ) ^ 2 * (4 * (k : ℝ)) ^ (2 * k) / N) * (4 * (k : ℝ)) ^ k :=
              mul_le_mul (mul_le_mul hb1_1 hd4_inv_diff (abs_nonneg _) zero_le_one)
                hd5_inv_le (by positivity) (by positivity)
          _ = (k : ℝ) ^ 2 * (4 * (k : ℝ)) ^ (3 * k) / N := by
              rw [show 3 * k = 2 * k + k by omega, pow_add]; ring
      have h3 : |b₁ * e₄⁻¹ * (d₅⁻¹ - 1)| ≤ (k : ℝ) ^ 2 * (4 * (k : ℝ)) ^ (3 * k) / N := by
        rw [abs_mul, abs_mul, abs_of_nonneg hb1_0, abs_of_nonneg (inv_nonneg.mpr he4_pos.le)]
        have hpow_2k : (k : ℝ) ^ 2 * (4 * (k : ℝ)) ^ k / N ≤
            (k : ℝ) ^ 2 * (4 * (k : ℝ)) ^ (2 * k) / N := by
          gcongr; omega
        calc b₁ * e₄⁻¹ * |d₅⁻¹ - 1|
            ≤ 1 * (4 * (k : ℝ)) ^ k * ((k : ℝ) ^ 2 * (4 * (k : ℝ)) ^ k / N) :=
              mul_le_mul (mul_le_mul hb1_1 he4_inv_le (by positivity) zero_le_one)
                hd5_inv_diff (abs_nonneg _) (by positivity)
          _ ≤ 1 * (4 * (k : ℝ)) ^ k * ((k : ℝ) ^ 2 * (4 * (k : ℝ)) ^ (2 * k) / N) :=
              mul_le_mul_of_nonneg_left hpow_2k (by positivity)
          _ = (k : ℝ) ^ 2 * (4 * (k : ℝ)) ^ (3 * k) / N := by
              rw [show 3 * k = k + 2 * k by omega, pow_add]; ring
      rw [hsplit]
      exact (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans
        ((add_le_add (add_le_add h1 h2) h3).trans_eq (by ring)))
    have hB_le : |b₁ * e₄⁻¹ * 1| ≤ (4 * (k : ℝ)) ^ (2 * k) := by
      have hb1_0 : 0 ≤ b₁ := pow_nonneg (by linarith) l
      rw [abs_mul, abs_mul, abs_of_nonneg hb1_0, abs_of_nonneg (inv_nonneg.mpr he4_pos.le),
        abs_one, mul_one]
      calc b₁ * e₄⁻¹ ≤ 1 * (4 * (k : ℝ)) ^ k :=
            mul_le_mul (pow_le_one₀ (by linarith) h1t1) he4_inv_le (by positivity) zero_le_one
        _ ≤ (4 * (k : ℝ)) ^ (2 * k) := by
            simpa using pow_le_pow_right₀ h4k_ge1 (by omega : k ≤ 2 * k)
    have ha2_0 : 0 ≤ a₂ := by positivity
    have ha2_le : a₂ ≤ t ^ (k - l) := by
      dsimp only [a₂]
      rw [descFactorial_div_pow_eq_prod (m - i) (k - l) hN_pos,
        show t ^ (k - l) = ∏ _r ∈ Finset.range (k - l), t by simp]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ le_max_right _ _) fun r _ ↦ max_le ?_ ht0
      refine (sub_le_self _ (by positivity)).trans ?_
      rw [Nat.cast_sub him]
      exact div_le_div_of_nonneg_right (by linarith) hN_pos.le
    have hb2_0 : 0 ≤ b₂ := pow_nonneg hts0 _
    have hb2_le : b₂ ≤ t ^ (k - l) := pow_le_pow_left₀ hts0 hts_t _
    have ha3_0 : 0 ≤ a₃ := by positivity
    have ha3_le : a₃ ≤ t ^ (l - 1) := by
      dsimp only [a₃]
      rw [descFactorial_div_pow_eq_prod (i - 1) (l - 1) hN_pos,
        show t ^ (l - 1) = ∏ _r ∈ Finset.range (l - 1), t by simp]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ le_max_right _ _) fun r _ ↦ max_le ?_ ht0
      refine (sub_le_self _ (by positivity)).trans ?_
      rw [Nat.cast_sub hi1, Nat.cast_one]
      exact div_le_div_of_nonneg_right (by linarith [show (i : ℝ) ≤ m from Nat.cast_le.mpr him])
        hN_pos.le
    have hb3_0 : 0 ≤ b₃ := pow_nonneg hs0 _
    have hb3_le : b₃ ≤ t ^ (l - 1) := pow_le_pow_left₀ hs0 hst _
    have ha2_diff : |a₂ - b₂| ≤ ((k - l : ℕ) : ℝ) * ((k : ℝ) / N) * t ^ (k - l - 1) := by
      dsimp only [a₂, b₂]
      rw [descFactorial_div_pow_eq_prod (m - i) (k - l) hN_pos,
        show (t - s) ^ (k - l) = ∏ _r ∈ Finset.range (k - l), (t - s) by simp]
      refine abs_prod_range_sub_prod_range_le (k - l)
        (u := fun r ↦ max (((m - i : ℕ) : ℝ) / N - (r : ℝ) / N) 0)
        (v := fun _ ↦ t - s) (M := t) (δ := (k : ℝ) / N)
        (fun _ _ ↦ le_max_right _ _)
        (fun r _ ↦ max_le ((sub_le_self _ (by positivity)).trans (by
          rw [Nat.cast_sub him]
          exact div_le_div_of_nonneg_right (by linarith) hN_pos.le)) ht0)
        (fun _ _ ↦ hts0) (fun _ _ ↦ hts_t)
        (fun r hr ↦ by
          have hrk : (r : ℝ) / N ≤ (k : ℝ) / N :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr (hr.le.trans (Nat.sub_le k l))) hN_pos.le
          have hts_eq : ((m - i : ℕ) : ℝ) / N = t - s := by rw [Nat.cast_sub him, sub_div]
          rw [hts_eq]
          rcases le_total ((r : ℝ) / N) (t - s) with hle | hlt
          · rw [max_eq_left (by linarith), show t - s - (r : ℝ) / N - (t - s) = -((r : ℝ) / N)
              by ring, abs_neg, abs_of_nonneg (by positivity)]
            exact hrk
          · rw [max_eq_right (by linarith), zero_sub, abs_neg, abs_of_nonneg hts0]
            linarith)
    have ha3_diff : |a₃ - b₃| ≤ ((l - 1 : ℕ) : ℝ) * ((k : ℝ) / N) * t ^ (l - 2) := by
      dsimp only [a₃, b₃]
      rw [descFactorial_div_pow_eq_prod (i - 1) (l - 1) hN_pos,
        show s ^ (l - 1) = ∏ _r ∈ Finset.range (l - 1), s by simp]
      refine abs_prod_range_sub_prod_range_le (l - 1)
        (u := fun r ↦ max (((i - 1 : ℕ) : ℝ) / N - (r : ℝ) / N) 0)
        (v := fun _ ↦ s) (M := t) (δ := (k : ℝ) / N)
        (fun _ _ ↦ le_max_right _ _)
        (fun r _ ↦ max_le ((sub_le_self _ (by positivity)).trans (by
          rw [Nat.cast_sub hi1, Nat.cast_one]
          have himR : (i : ℝ) ≤ m := by exact_mod_cast him
          exact div_le_div_of_nonneg_right (by linarith) hN_pos.le)) ht0)
        (fun _ _ ↦ hs0) (fun _ _ ↦ hst)
        (fun r _ ↦ by
          have hr1k : ((r + 1 : ℕ) : ℝ) / N ≤ (k : ℝ) / N :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hN_pos.le
          have his_eq : ((i - 1 : ℕ) : ℝ) / N - (r : ℝ) / N = s - ((r + 1 : ℕ) : ℝ) / N := by
            rw [Nat.cast_sub hi1, Nat.cast_one]; push_cast; ring
          rw [his_eq]
          rcases le_total (((r + 1 : ℕ) : ℝ) / N) s with hle | hlt
          · rw [max_eq_left (by linarith), show s - ((r + 1 : ℕ) : ℝ) / N - s =
              -(((r + 1 : ℕ) : ℝ) / N) by ring, abs_neg, abs_of_nonneg (by positivity)]
            exact hr1k
          · rw [max_eq_right (by linarith), zero_sub, abs_neg, abs_of_nonneg hs0]
            linarith)
    have hU_le : |a₂ * a₃| ≤ t ^ (k - 2) := by
      rw [abs_of_nonneg (mul_nonneg ha2_0 ha3_0)]
      calc a₂ * a₃ ≤ t ^ (k - l) * t ^ (l - 1) := mul_le_mul ha2_le ha3_le ha3_0 (by positivity)
        _ = t ^ (k - 1) := by rw [← pow_add, show (k - l) + (l - 1) = k - 1 by omega]
        _ ≤ t ^ (k - 2) := pow_le_pow_of_le_one ht0 ht1 (by omega)
    have hUV_diff : |a₂ * a₃ - b₂ * b₃| ≤ (k : ℝ) ^ 2 * t ^ (k - 2) / N := by
      have hsplit : a₂ * a₃ - b₂ * b₃ = (a₂ - b₂) * a₃ + b₂ * (a₃ - b₃) := by ring
      have hpart1 : |(a₂ - b₂) * a₃| ≤ ((k - l : ℕ) : ℝ) * (k : ℝ) * t ^ (k - 2) / N := by
        rcases eq_or_lt_of_le hlk with rfl | hlt
        · simp [a₂, b₂]
        · rw [abs_mul, abs_of_nonneg ha3_0]
          calc |a₂ - b₂| * a₃
              ≤ (((k - l : ℕ) : ℝ) * ((k : ℝ) / N) * t ^ (k - l - 1)) * t ^ (l - 1) :=
                mul_le_mul ha2_diff ha3_le ha3_0 (by positivity)
            _ = ((k - l : ℕ) : ℝ) * (k : ℝ) * (t ^ (k - l - 1) * t ^ (l - 1)) / N := by ring
            _ = ((k - l : ℕ) : ℝ) * (k : ℝ) * t ^ (k - 2) / N := by
                rw [← pow_add, show (k - l - 1) + (l - 1) = k - 2 by omega]
      have hpart2 : |b₂ * (a₃ - b₃)| ≤ ((l - 1 : ℕ) : ℝ) * (k : ℝ) * t ^ (k - 2) / N := by
        rcases eq_or_lt_of_le hl1 with rfl | hlt
        · simp [a₃, b₃]
        · rw [abs_mul, abs_of_nonneg hb2_0]
          calc b₂ * |a₃ - b₃|
              ≤ t ^ (k - l) * (((l - 1 : ℕ) : ℝ) * ((k : ℝ) / N) * t ^ (l - 2)) :=
                mul_le_mul hb2_le ha3_diff (abs_nonneg _) (by positivity)
            _ = ((l - 1 : ℕ) : ℝ) * (k : ℝ) * (t ^ (k - l) * t ^ (l - 2)) / N := by ring
            _ = ((l - 1 : ℕ) : ℝ) * (k : ℝ) * t ^ (k - 2) / N := by
                rw [← pow_add, show (k - l) + (l - 2) = k - 2 by omega]
      rw [hsplit]
      refine (abs_add_le _ _).trans ((add_le_add hpart1 hpart2).trans ?_)
      have hkl_sum : ((k - l : ℕ) : ℝ) + ((l - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub hlk, Nat.cast_sub hl1, Nat.cast_one]; ring
      calc ((k - l : ℕ) : ℝ) * (k : ℝ) * t ^ (k - 2) / N +
              ((l - 1 : ℕ) : ℝ) * (k : ℝ) * t ^ (k - 2) / N
          = (((k - l : ℕ) : ℝ) + ((l - 1 : ℕ) : ℝ)) * (k : ℝ) * t ^ (k - 2) / N := by ring
        _ = ((k : ℝ) - 1) * (k : ℝ) * t ^ (k - 2) / N := by rw [hkl_sum]
        _ ≤ (k : ℝ) * (k : ℝ) * t ^ (k - 2) / N := by gcongr; linarith
        _ = (k : ℝ) ^ 2 * t ^ (k - 2) / N := by ring
    have hexact_eq :
        (((N - m).descFactorial l : ℝ) * ((m - i).descFactorial (k - l) : ℝ) /
            ((N - i).descFactorial k : ℝ)) *
            (((k - 1).choose (l - 1) : ℝ) *
              (((i - 1).descFactorial (l - 1) : ℝ) / ((N - 1).descFactorial (l - 1) : ℝ))) =
          (a₁ * d₄⁻¹ * d₅⁻¹) * (a₂ * a₃) * ((k - 1).choose (l - 1) : ℝ) := by
      dsimp only [a₁, a₂, a₃, d₄, d₅]
      have hpow_N : (N : ℝ) ^ l * (N : ℝ) ^ (k - l) = (N : ℝ) ^ k := by
        rw [← pow_add, show l + (k - l) = k by omega]
      have hd4_ne : ((N - i).descFactorial k : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega)).ne'
      have hd5_ne : ((N - 1).descFactorial (l - 1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega)).ne'
      field_simp [hN_pos.ne', hd4_ne, hd5_ne]
      rw [mul_assoc _ ((N : ℝ) ^ l), hpow_N]
    have happrox_eq :
        ((1 - t) ^ l * (t - s) ^ (k - l) / (1 - s) ^ k) *
            (((k - 1).choose (l - 1) : ℝ) * s ^ (l - 1)) =
          (b₁ * e₄⁻¹ * 1) * (b₂ * b₃) * ((k - 1).choose (l - 1) : ℝ) := by
      dsimp only [b₁, b₂, b₃, e₄]; ring
    rw [hexact_eq, happrox_eq, ← sub_mul, abs_mul,
      show |((k - 1).choose (l - 1) : ℝ)| = ((k - 1).choose (l - 1) : ℝ) from
        abs_of_nonneg (Nat.cast_nonneg _)]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hsplit : (a₁ * d₄⁻¹ * d₅⁻¹) * (a₂ * a₃) - (b₁ * e₄⁻¹ * 1) * (b₂ * b₃) =
        (a₁ * d₄⁻¹ * d₅⁻¹ - b₁ * e₄⁻¹ * 1) * (a₂ * a₃) +
          (b₁ * e₄⁻¹ * 1) * (a₂ * a₃ - b₂ * b₃) := by ring
    rw [hsplit]
    have h1 : |(a₁ * d₄⁻¹ * d₅⁻¹ - b₁ * e₄⁻¹ * 1) * (a₂ * a₃)| ≤
        3 * (k : ℝ) ^ 2 * (4 * (k : ℝ)) ^ (3 * k) * t ^ (k - 2) / N := by
      rw [abs_mul]
      calc |a₁ * d₄⁻¹ * d₅⁻¹ - b₁ * e₄⁻¹ * 1| * |a₂ * a₃|
          ≤ (3 * (k : ℝ) ^ 2 * (4 * (k : ℝ)) ^ (3 * k) / N) * t ^ (k - 2) :=
            mul_le_mul hA_diff hU_le (abs_nonneg _) (by positivity)
        _ = 3 * (k : ℝ) ^ 2 * (4 * (k : ℝ)) ^ (3 * k) * t ^ (k - 2) / N := by ring
    have h2 : |(b₁ * e₄⁻¹ * 1) * (a₂ * a₃ - b₂ * b₃)| ≤
        (k : ℝ) ^ 2 * (4 * (k : ℝ)) ^ (3 * k) * t ^ (k - 2) / N := by
      rw [abs_mul]
      calc |b₁ * e₄⁻¹ * 1| * |a₂ * a₃ - b₂ * b₃|
          ≤ (4 * (k : ℝ)) ^ (2 * k) * ((k : ℝ) ^ 2 * t ^ (k - 2) / N) :=
            mul_le_mul hB_le hUV_diff (abs_nonneg _) (by positivity)
        _ ≤ (4 * (k : ℝ)) ^ (3 * k) * ((k : ℝ) ^ 2 * t ^ (k - 2) / N) := by
            gcongr; omega
        _ = (k : ℝ) ^ 2 * (4 * (k : ℝ)) ^ (3 * k) * t ^ (k - 2) / N := by ring
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  rw [kappaCoeff_def, kappaApproxCoeff_eq_sum (by omega) hiN, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [← Finset.mul_sum, sum_Icc_one_eq_sum_range]
  have hsum_ch : ∑ j ∈ Finset.range k, (((k - 1).choose (j + 1 - 1) : ℕ) : ℝ) =
      (2 : ℝ) ^ (k - 1) := by
    have hnat := Nat.sum_range_choose (k - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hnat
    have hr := congrArg (Nat.cast (R := ℝ)) hnat
    simpa using hr
  rw [hsum_ch, kappaDiffConst_def]; ring

end KappaAndDiff

end Papers.arxiv_2012_09280
