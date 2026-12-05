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

public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Basic.Real.Basic
public import TauCeti.Combinatorics.Hypergraph.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.NNReal.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Weighted Uniform Hypergraphs, Invariants, Links, Shadows, and Codegree Bounds

Paper-specific weighted $k$-uniform hypergraph carriers, invariants, derived link/shadow/degree
hypergraphs, codegree hierarchy bounds, and non-vacuity witnesses for Griffiths–Koch–Secco
(`arXiv:2012.09280`):

1. **Weighted $k$-uniform hypergraphs (`WeightedUniformHypergraph`)**: `scale`,
   `WeightedUniformHypergraph.ofUniform` from `TauCeti.UniformHypergraph`, `edgeWeightSum`,
   `setDegree`, `degree`, `avgDegree`, `degreeSecondMoment`, `degreeVariance`, `maxSetDegree`.
2. **Double-counting & codegree hierarchy**: handshaking identity, variance identity,
   `setDegree_le_pow_mul_maxSetDegree`, `div_sq_le_avgDegree_of_le_degreeVariance`, and
   `div_mul_sq_le_edgeWeightSum_of_le_degreeVariance`.
3. **Derived hypergraphs**: `link`, `shadow`, `link_shadow_maxSetDegree_pred_le`,
   `link_shadow_maxSetDegree_self_le`, `degHypergraph`, and `degSqHypergraph`.
4. **Witnesses**: `pathFinThree` on `Fin 3` separating irregular hypergraphs from regular ones.

## Main declarations

- `Papers.«arxiv-2012.09280».WeightedUniformHypergraph`
- `Papers.«arxiv-2012.09280».WeightedUniformHypergraph.ofUniform`
- `Papers.«arxiv-2012.09280».WeightedUniformHypergraph.edgeWeightSum`
- `Papers.«arxiv-2012.09280».WeightedUniformHypergraph.setDegree`
- `Papers.«arxiv-2012.09280».WeightedUniformHypergraph.degree`
- `Papers.«arxiv-2012.09280».WeightedUniformHypergraph.avgDegree`
- `Papers.«arxiv-2012.09280».WeightedUniformHypergraph.degreeSecondMoment`
- `Papers.«arxiv-2012.09280».WeightedUniformHypergraph.degreeVariance`
- `Papers.«arxiv-2012.09280».WeightedUniformHypergraph.maxSetDegree`
- `Papers.«arxiv-2012.09280».WeightedUniformHypergraph.link`
- `Papers.«arxiv-2012.09280».WeightedUniformHypergraph.shadow`
- `Papers.«arxiv-2012.09280».WeightedUniformHypergraph.degHypergraph`
- `Papers.«arxiv-2012.09280».WeightedUniformHypergraph.degSqHypergraph`
- `Papers.«arxiv-2012.09280».WeightedUniformHypergraph.exists_nontrivial_degreeVariance_fin_three`

## Source correspondence

`irreg.tex`:
- Sec. 1: `WeightedUniformHypergraph`, `edgeWeightSum`, `setDegree`, `degree`, `avgDegree`,
  `degreeVariance`, `maxSetDegree`.
- Sec. 3 (`\label{sec:known}`, `\label{cor:link}`): `setDegree_le_pow_mul_maxSetDegree`,
  `edgeWeightSum_le_pow_mul_maxSetDegree`, `link`, `shadow`, `link_shadow_maxSetDegree_pred_le`,
  `link_shadow_maxSetDegree_self_le`.
- Sec. 6 (`\label{sec:var}`): `degHypergraph`, `degreeSecondMoment`, `degSqHypergraph`.

## Formalization notes

None for this module.
-/

public section

namespace Papers.arxiv_2012_09280

open TauCeti
open scoped Finset NNReal

/-! ### 1. Weighted `k`-Uniform Hypergraph Carrier, Scaling, and Unweighted Embedding -/

/-- A **weighted `k`-uniform hypergraph** on `V`: nonnegative real weights supported on `k`-sets. -/
@[ext] structure WeightedUniformHypergraph (k : ℕ) (V : Type*) where
  /-- Nonnegative real weight assigned to each finite subset of `V`. -/
  weight : Finset V → ℝ
  /-- Every finite subset has nonnegative weight. -/
  weight_nonneg : ∀ e, 0 ≤ weight e
  /-- Positive weight occurs only on `k`-element subsets. -/
  card_eq_of_weight_pos : ∀ {e}, 0 < weight e → #e = k

namespace WeightedUniformHypergraph

section Carrier

variable {k : ℕ} {V : Type*}

/-- The zero weighted `k`-uniform hypergraph with `weight e = 0` everywhere. -/
instance instZero : Zero (WeightedUniformHypergraph k V) :=
  ⟨⟨fun _ ↦ 0, fun _ ↦ le_rfl, fun h ↦ absurd h (lt_irrefl 0)⟩⟩

@[simp, grind =] theorem zero_weight (e : Finset V) :
    (0 : WeightedUniformHypergraph k V).weight e = 0 := by rfl

/-- Any finite subset with `#e ≠ k` has weight `0`. -/
theorem weight_eq_zero_of_card_ne (H : WeightedUniformHypergraph k V) {e : Finset V}
    (he : #e ≠ k) : H.weight e = 0 :=
  le_antisymm (le_of_not_gt fun hpos ↦ he (H.card_eq_of_weight_pos hpos)) (H.weight_nonneg e)

/-- Nonnegative scalar multiple `c · H` multiplying every edge weight by `c ≥ 0`. -/
def scale (H : WeightedUniformHypergraph k V) (c : ℝ) (hc : 0 ≤ c) :
    WeightedUniformHypergraph k V :=
  ⟨fun e ↦ c * H.weight e, fun e ↦ mul_nonneg hc (H.weight_nonneg e), fun {e} hpos ↦
    H.card_eq_of_weight_pos <| by
      by_contra hle; rw [le_antisymm (not_lt.mp hle) (H.weight_nonneg e), mul_zero] at hpos
      exact lt_irrefl 0 hpos⟩

@[simp, grind =] theorem scale_weight (H : WeightedUniformHypergraph k V) (c : ℝ) (hc : 0 ≤ c)
    (e : Finset V) : (H.scale c hc).weight e = c * H.weight e := by rfl

/-- Canonical embedding of a `TauCeti.UniformHypergraph k V` with `0`/`1` edge weights. -/
noncomputable def ofUniform (H : UniformHypergraph k V) : WeightedUniformHypergraph k V :=
  ⟨fun e ↦ @ite ℝ (e ∈ H.edges) (Classical.propDecidable _) 1 0,
    fun e ↦ by classical exact by by_cases he : e ∈ H.edges <;> simp [he],
    fun {e} hpos ↦ by
      classical exact by by_cases he : e ∈ H.edges <;> [exact H.edge_card e he; simp [he] at hpos]⟩

theorem ofUniform_weight_eq_ite [DecidableEq V] (H : UniformHypergraph k V)
    (e : Finset V) : (ofUniform H).weight e = if e ∈ H.edges then 1 else 0 := by
  dsimp only [ofUniform]; by_cases he : e ∈ H.edges <;> simp [he]

@[simp, grind =] theorem ofUniform_weight_of_mem {H : UniformHypergraph k V} {e : Finset V}
    (he : e ∈ H.edges) : (ofUniform H).weight e = 1 := by
  classical exact (ofUniform_weight_eq_ite H e).trans (ite_eq_left he)

@[simp, grind =] theorem ofUniform_weight_of_notMem {H : UniformHypergraph k V} {e : Finset V}
    (he : e ∉ H.edges) : (ofUniform H).weight e = 0 := by
  classical exact (ofUniform_weight_eq_ite H e).trans (ite_eq_right he)

end Carrier

/-! ### 2. Hypergraph Parameters, Double-Counting, Variance, and Codegree Hierarchy -/

section FiniteParameters

variable {k : ℕ} {V : Type*} [Finite V] (H : WeightedUniformHypergraph k V)

/-- Total edge weight $e(\mathcal{H}) = \sum_{e \subseteq V} w(e)$ on a finite vertex type `V`. -/
noncomputable def edgeWeightSum : ℝ := let _ := Fintype.ofFinite V; ∑ e : Finset V, H.weight e

/-- Set degree $d_{\mathcal{H}}(R) = \sum_{e \supseteq R} w(e)$ of `R : Finset V` in `H`. -/
noncomputable def setDegree (R : Finset V) : ℝ := let _ := Fintype.ofFinite V
  ∑ e : Finset V, @ite ℝ (R ⊆ e) (Classical.propDecidable _) (H.weight e) 0

/-- Vertex degree $d_{\mathcal{H}}(x) = d_{\mathcal{H}}(\{x\})$ of `x : V` in `H`. -/
noncomputable def degree (x : V) : ℝ := H.setDegree {x}

theorem degree_def (x : V) : H.degree x = H.setDegree {x} := by rfl

/-- Average vertex degree $\bar{d}(\mathcal{H}) = (\sum_{x \in V} d_{\mathcal{H}}(x)) / |V|$. -/
noncomputable def avgDegree : ℝ :=
  let _ := Fintype.ofFinite V; (∑ x : V, H.degree x) / Fintype.card V

/-- Second moment $\bar{d}^{(2)}(\mathcal{H}) = (\sum_{x \in V} d_{\mathcal{H}}(x)^2) / |V|$. -/
noncomputable def degreeSecondMoment : ℝ :=
  let _ := Fintype.ofFinite V; (∑ x : V, H.degree x ^ 2) / Fintype.card V

/-- Degree variance $\sigma^2(\mathcal{H})$ of vertex degrees in `H`. -/
noncomputable def degreeVariance : ℝ :=
  let _ := Fintype.ofFinite V; (∑ x : V, (H.degree x - H.avgDegree) ^ 2) / Fintype.card V

/-- Maximum `r`-set degree $\Delta_r(\mathcal{H}) = \max_{|R| = r} d_{\mathcal{H}}(R)$. -/
noncomputable def maxSetDegree (r : ℕ) : ℝ := let _ := Fintype.ofFinite V
  ((((Finset.univ : Finset V).powersetCard r).sup (fun R ↦ (H.setDegree R).toNNReal) : ℝ≥0) : ℝ)

end FiniteParameters

section FintypeParameterDefs

variable {k : ℕ} {V : Type*} [Fintype V] (H : WeightedUniformHypergraph k V)

theorem edgeWeightSum_def : H.edgeWeightSum = ∑ e : Finset V, H.weight e := by
  dsimp only [edgeWeightSum]; congr!

theorem setDegree_eq_sum_ite [DecidableEq V] (R : Finset V) :
    H.setDegree R = ∑ e : Finset V, if R ⊆ e then H.weight e else 0 := by
  dsimp only [setDegree]; rw [Subsingleton.elim (Fintype.ofFinite V) ‹Fintype V›]
  exact Finset.sum_congr rfl fun e _ ↦ by by_cases h : R ⊆ e <;> simp [h]

theorem degree_eq_sum_ite [DecidableEq V] (x : V) :
    H.degree x = ∑ e : Finset V, if x ∈ e then H.weight e else 0 := by
  simp [degree_def, setDegree_eq_sum_ite]

theorem avgDegree_def : H.avgDegree = (∑ x : V, H.degree x) / Fintype.card V := by
  dsimp only [avgDegree]; congr!

theorem degreeSecondMoment_def :
    H.degreeSecondMoment = (∑ x : V, H.degree x ^ 2) / Fintype.card V := by
  dsimp only [degreeSecondMoment]; congr!

theorem degreeVariance_def :
    H.degreeVariance = (∑ x : V, (H.degree x - H.avgDegree) ^ 2) / Fintype.card V := by
  dsimp only [degreeVariance]; congr!

theorem maxSetDegree_def (r : ℕ) : H.maxSetDegree r =
    ((((Finset.univ : Finset V).powersetCard r).sup
      (fun R ↦ (H.setDegree R).toNNReal) : ℝ≥0) : ℝ) := by
  dsimp only [maxSetDegree]; congr!

end FintypeParameterDefs

section FiniteParameterLemmas

variable {k : ℕ} {V : Type*} [Finite V] (H : WeightedUniformHypergraph k V)

theorem edgeWeightSum_nonneg : 0 ≤ H.edgeWeightSum := by
  let _ := Fintype.ofFinite V; rw [edgeWeightSum_def]
  exact Finset.sum_nonneg fun e _ ↦ H.weight_nonneg e

theorem setDegree_nonneg (R : Finset V) : 0 ≤ H.setDegree R := by
  let _ := Fintype.ofFinite V; let _ := Classical.decEq V; rw [setDegree_eq_sum_ite]
  exact Finset.sum_nonneg fun e _ ↦ by split_ifs <;> [exact H.weight_nonneg e; exact le_rfl]

@[simp, grind =] theorem setDegree_empty : H.setDegree ∅ = H.edgeWeightSum := by
  let _ := Fintype.ofFinite V; let _ := Classical.decEq V
  simp [setDegree_eq_sum_ite, edgeWeightSum_def]

theorem setDegree_eq_weight_of_card_eq {R : Finset V} (hR : #R = k) :
    H.setDegree R = H.weight R := by
  let _ := Fintype.ofFinite V; let _ := Classical.decEq V
  rw [setDegree_eq_sum_ite, Finset.sum_eq_single R]
  · simp
  · intro e _ heR; split_ifs with hRe <;> [exact H.weight_eq_zero_of_card_ne fun _ ↦
      heR (Finset.eq_of_subset_of_card_le hRe (by omega)).symm; rfl]
  · simp

theorem degree_nonneg (x : V) : 0 ≤ H.degree x := H.setDegree_nonneg {x}

/-- The degree variance $\sigma^2(\mathcal{H})$ is always nonnegative. -/
theorem degreeVariance_nonneg : 0 ≤ H.degreeVariance := by
  let _ := Fintype.ofFinite V; rw [degreeVariance_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- Algebraic variance identity $\sigma^2(\mathcal{H}) = \bar{d}^{(2)}(\mathcal{H}) -
\bar{d}(\mathcal{H})^2$. -/
theorem degreeVariance_eq_sub_sq : H.degreeVariance = H.degreeSecondMoment - H.avgDegree ^ 2 := by
  cases nonempty_fintype V; rw [degreeVariance_def, degreeSecondMoment_def]
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · simp [avgDegree_def, h0]
  · have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    have hsum : ∑ x : V, H.degree x = (Fintype.card V : ℝ) * H.avgDegree := by
      rw [avgDegree_def, mul_div_cancel₀ _ hN]
    have hexp : ∑ x : V, (H.degree x - H.avgDegree) ^ 2 =
        (∑ x : V, H.degree x ^ 2) - (Fintype.card V : ℝ) * H.avgDegree ^ 2 := by
      have h1 : ∀ x : V, (H.degree x - H.avgDegree) ^ 2 =
          H.degree x ^ 2 - 2 * H.avgDegree * H.degree x + H.avgDegree ^ 2 := fun _ ↦ by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    rw [hexp, sub_div, mul_div_cancel_left₀ _ hN]

/-- `H.maxSetDegree r` is always nonnegative. -/
theorem maxSetDegree_nonneg (r : ℕ) : 0 ≤ H.maxSetDegree r := by
  let _ := Fintype.ofFinite V; rw [maxSetDegree_def]; exact NNReal.coe_nonneg _

@[simp, grind =] theorem scale_maxSetDegree (c : ℝ) (hc : 0 ≤ c) (r : ℕ) :
    (H.scale c hc).maxSetDegree r = c * H.maxSetDegree r := by
  let _ := Fintype.ofFinite V; let _ := Classical.decEq V
  rw [maxSetDegree_def, maxSetDegree_def]; lift c to ℝ≥0 using hc; norm_cast
  rw [Finset.apply_sup_eq_sup_comp (c * ·) (fun _ _ ↦ mul_max c _ _) (mul_zero c)]
  refine Finset.sup_congr rfl fun R _ ↦ ?_
  have hs : (H.scale c hc).setDegree R = (c : ℝ) * H.setDegree R := by
    simp [setDegree_eq_sum_ite, Finset.mul_sum, mul_ite]
  simp [hs, Real.toNNReal_mul c.coe_nonneg, Real.toNNReal_coe]

/-- Every `r`-element subset `R` satisfies `H.setDegree R ≤ H.maxSetDegree r`. -/
theorem setDegree_le_maxSetDegree {R : Finset V} {r : ℕ} (hR : #R = r) :
    H.setDegree R ≤ H.maxSetDegree r := by
  let _ := Fintype.ofFinite V; rw [maxSetDegree_def]
  exact (Real.coe_toNNReal (H.setDegree R) (H.setDegree_nonneg R)).symm.trans_le
    (NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun S ↦ (H.setDegree S).toNNReal)
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ R, hR⟩)))

/-- For `0 ≤ C`, `H.maxSetDegree r ≤ C` holds iff `H.setDegree R ≤ C` for all `#R = r`. -/
theorem maxSetDegree_le_iff {r : ℕ} {C : ℝ} (hC : 0 ≤ C) :
    H.maxSetDegree r ≤ C ↔ ∀ R : Finset V, #R = r → H.setDegree R ≤ C := by
  refine ⟨fun h R hR ↦ (H.setDegree_le_maxSetDegree hR).trans h, fun h ↦ ?_⟩
  let _ := Fintype.ofFinite V; rw [maxSetDegree_def]; lift C to ℝ≥0 using hC
  rw [NNReal.coe_le_coe, Finset.sup_le_iff]
  exact fun R hR ↦ Real.toNNReal_le_iff_le_coe.mpr (h R (Finset.mem_powersetCard.mp hR).2)

@[simp, grind =] theorem ofUniform_edgeWeightSum (H₀ : UniformHypergraph k V) :
    (ofUniform H₀).edgeWeightSum = #H₀.edges := by
  let _ := Fintype.ofFinite V; let _ := Classical.decEq V
  rw [edgeWeightSum_def]; simp_rw [ofUniform_weight_eq_ite]
  rw [Finset.sum_ite_mem, Finset.univ_inter]; simp

theorem ofUniform_setDegree [DecidableEq V] (H₀ : UniformHypergraph k V) (R : Finset V) :
    (ofUniform H₀).setDegree R = #(H₀.edges.filter (R ⊆ ·)) := by
  let _ := Fintype.ofFinite V; rw [setDegree_eq_sum_ite]
  simp_rw [ofUniform_weight_eq_ite]
  have hite : ∀ e : Finset V, (if R ⊆ e then if e ∈ H₀.edges then (1 : ℝ) else 0 else 0) =
      if e ∈ H₀.edges.filter (R ⊆ ·) then 1 else 0 := fun e ↦ by
    by_cases hRe : R ⊆ e <;> by_cases he : e ∈ H₀.edges <;> simp [hRe, he]
  simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]

end FiniteParameterLemmas

section CodegreeHierarchy

variable {k : ℕ} {V : Type*} [Fintype V] (H : WeightedUniformHypergraph k V)

/-- **Handshaking identity**: $\sum_{x \in V} d_{\mathcal{H}}(x) = k \, e(\mathcal{H})$. -/
theorem sum_degree_eq_mul_edgeWeightSum : ∑ x : V, H.degree x = k * H.edgeWeightSum := by
  let _ := Classical.decEq V; simp_rw [H.degree_eq_sum_ite]
  rw [Finset.sum_comm, H.edgeWeightSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul]
  rcases eq_or_lt_of_le (H.weight_nonneg e) with hw | hw <;>
    [simp [← hw]; rw [H.card_eq_of_weight_pos hw]]

/-- Average-degree handshaking formula $\bar{d}(\mathcal{H}) = k \, e(\mathcal{H}) / |V|$. -/
theorem avgDegree_eq_mul_edgeWeightSum_div :
    H.avgDegree = k * H.edgeWeightSum / Fintype.card V := by
  rw [avgDegree_def, sum_degree_eq_mul_edgeWeightSum]

omit [Fintype V] in
private lemma card_powersetCard_filter_superset [DecidableEq V] {A B : Finset V} (hAB : A ⊆ B)
    {r : ℕ} (hAr : #A ≤ r) : #((B.powersetCard r).filter (A ⊆ ·)) = (#B - #A).choose (r - #A) := by
  have hbij : #((B.powersetCard r).filter (A ⊆ ·)) = #((B \ A).powersetCard (r - #A)) := by
    refine Finset.card_bij (fun R _ ↦ R \ A) (fun R hR ↦ ?_)
      (fun _ h₁ _ h₂ hEq ↦ ?_) (fun T hT ↦ ?_)
    · obtain ⟨hRB, hAR⟩ := Finset.mem_filter.mp hR
      obtain ⟨hRsub, hRc⟩ := Finset.mem_powersetCard.mp hRB
      exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hRsub le_rfl,
        by rw [Finset.card_sdiff_of_subset hAR, hRc]⟩
    · rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp h₁).2,
        ← Finset.sdiff_union_of_subset (Finset.mem_filter.mp h₂).2, hEq]
    · obtain ⟨hTsub, hTc⟩ := Finset.mem_powersetCard.mp hT
      have hd : Disjoint A T := Disjoint.mono_right hTsub disjoint_sdiff_self_right
      exact ⟨A ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.union_subset hAB (hTsub.trans Finset.sdiff_subset),
          by rw [Finset.card_union_of_disjoint hd, hTc]; omega⟩, Finset.subset_union_left⟩,
        Finset.union_sdiff_cancel_left hd⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset hAB]

theorem choose_mul_setDegree_eq_sum_powersetCard [DecidableEq V] {j r : ℕ} (hjr : j ≤ r)
    {J : Finset V} (hJ : #J = j) : ((k - j).choose (r - j) : ℝ) * H.setDegree J =
      ∑ R ∈ ((Finset.univ : Finset V).powersetCard r).filter (J ⊆ ·), H.setDegree R := by
  simp_rw [H.setDegree_eq_sum_ite]; rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hJe : J ⊆ e
  · simp only [hJe, ↓reduceIte]
    have hfilt : (((Finset.univ : Finset V).powersetCard r).filter (J ⊆ ·)).filter (· ⊆ e) =
        (e.powersetCard r).filter (J ⊆ ·) := by ext R; simp [Finset.mem_powersetCard]; tauto
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul,
      card_powersetCard_filter_superset hJe (hJ ▸ hjr), hJ]
    rcases eq_or_lt_of_le (H.weight_nonneg e) with hw | hw <;>
      [simp [← hw]; rw [H.card_eq_of_weight_pos hw]]
  · simp only [hJe, ↓reduceIte, mul_zero]; exact (Finset.sum_eq_zero fun R hR ↦
      ite_eq_right fun hRe ↦ hJe ((Finset.mem_filter.mp hR).2.trans hRe)).symm

/-- **Codegree hierarchy bound**: $d_{\mathcal{H}}(J) \le |V|^{r - j} \Delta_r(\mathcal{H})$. -/
theorem setDegree_le_pow_mul_maxSetDegree {j r : ℕ} (hjr : j ≤ r) (hrk : r ≤ k) {J : Finset V}
    (hJ : #J = j) : H.setDegree J ≤ (Fintype.card V : ℝ) ^ (r - j) * H.maxSetDegree r := by
  let _ := Classical.decEq V
  have h1 : H.setDegree J ≤ ((k - j).choose (r - j) : ℝ) * H.setDegree J :=
    le_mul_of_one_le_left (H.setDegree_nonneg J) (by exact_mod_cast Nat.choose_pos (by omega))
  rw [H.choose_mul_setDegree_eq_sum_powersetCard hjr hJ] at h1
  refine h1.trans ((Finset.sum_le_sum fun R hR ↦ H.setDegree_le_maxSetDegree
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hR).1).2).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, card_powersetCard_filter_superset (Finset.subset_univ J)
    (hJ ▸ hjr), Finset.card_univ, hJ]
  refine mul_le_mul_of_nonneg_right ?_ (H.maxSetDegree_nonneg r)
  exact_mod_cast (Nat.choose_le_descFactorial _ _).trans
    ((Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _))

/-- Vertex degree upper bound $d_{\mathcal{H}}(x) \le |V|^{r - 1} \Delta_r(\mathcal{H})$. -/
theorem degree_le_pow_mul_maxSetDegree {r : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k) (x : V) :
    H.degree x ≤ (Fintype.card V : ℝ) ^ (r - 1) * H.maxSetDegree r :=
  H.setDegree_le_pow_mul_maxSetDegree hr hrk (Finset.card_singleton x)

/-- Total edge-weight bound $e(\mathcal{H}) \le |V|^r \Delta_r(\mathcal{H})$ for `r ≤ k`. -/
theorem edgeWeightSum_le_pow_mul_maxSetDegree {r : ℕ} (hrk : r ≤ k) :
    H.edgeWeightSum ≤ (Fintype.card V : ℝ) ^ r * H.maxSetDegree r := by
  simpa using H.setDegree_le_pow_mul_maxSetDegree (Nat.zero_le r) hrk Finset.card_empty

/-- **Variance-to-average-degree lower bound**: $|V|^{r - 1} / C^2 \le \bar{d}(\mathcal{H})$. -/
theorem div_sq_le_avgDegree_of_le_degreeVariance {r : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k) {C : ℝ}
    (hC : 0 < C) (hmax : H.maxSetDegree r ≤ C)
    (hvar : (Fintype.card V : ℝ) ^ (2 * r - 2) / C ≤ H.degreeVariance)
    (hV : 1 ≤ Fintype.card V) : (Fintype.card V : ℝ) ^ (r - 1) / C ^ 2 ≤ H.avgDegree := by
  set N : ℝ := (Fintype.card V : ℝ); have hN_pos : 0 < N := Nat.cast_pos.mpr hV
  have hpow_pos : 0 < N ^ (r - 1) := pow_pos hN_pos _
  have hm2 : H.degreeSecondMoment ≤ C * N ^ (r - 1) * H.avgDegree := by
    rw [degreeSecondMoment_def, avgDegree_def, mul_div_assoc', Finset.mul_sum]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ ↦ ?_) hN_pos.le
    have hdx := (H.degree_le_pow_mul_maxSetDegree hr hrk x).trans
      (by nlinarith [mul_le_mul_of_nonneg_left hmax hpow_pos.le] : _ ≤ C * N ^ (r - 1))
    nlinarith [H.degree_nonneg x]
  have hchain : N ^ (2 * r - 2) / C ≤ C * N ^ (r - 1) * H.avgDegree := by
    linarith [H.degreeVariance_eq_sub_sq, sq_nonneg H.avgDegree]
  rw [show 2 * r - 2 = (r - 1) + (r - 1) by omega, pow_add, div_le_iff₀ hC] at hchain
  rw [div_le_iff₀ (sq_pos_of_pos hC)]
  exact le_of_mul_le_mul_left (by nlinarith : N ^ (r - 1) * N ^ (r - 1) ≤
    N ^ (r - 1) * (H.avgDegree * C ^ 2)) hpow_pos

/-- **Variance-to-edge-weight lower bound**: $|V|^r / (k \, C^2) \le e(\mathcal{H})$. -/
theorem div_mul_sq_le_edgeWeightSum_of_le_degreeVariance {r : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k)
    {C : ℝ} (hC : 0 < C) (hmax : H.maxSetDegree r ≤ C)
    (hvar : (Fintype.card V : ℝ) ^ (2 * r - 2) / C ≤ H.degreeVariance)
    (hV : 1 ≤ Fintype.card V) : (Fintype.card V : ℝ) ^ r / (k * C ^ 2) ≤ H.edgeWeightSum := by
  have havg := H.div_sq_le_avgDegree_of_le_degreeVariance hr hrk hC hmax hvar hV
  have hC2_pos : 0 < C ^ 2 := sq_pos_of_pos hC
  have hmul := mul_le_mul_of_nonneg_left havg (Nat.cast_nonneg (Fintype.card V) : (0 : ℝ) ≤ _)
  have hcard : (Fintype.card V : ℝ) * H.avgDegree = k * H.edgeWeightSum := by
    rw [avgDegree_eq_mul_edgeWeightSum_div, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  rw [hcard, mul_div_assoc', div_le_iff₀ hC2_pos,
    show (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ (r - 1) = (Fintype.card V : ℝ) ^ r by
      conv_rhs => rw [show r = 1 + (r - 1) by omega, pow_add, pow_one]] at hmul
  rw [div_le_iff₀ (mul_pos (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < k) hC2_pos)]; nlinarith

end CodegreeHierarchy

/-! ### 3. Derived Hypergraphs: Links, Shadows, and Degree Hypergraphs -/

section Links

variable {k : ℕ} {V : Type*} (H : WeightedUniformHypergraph k V)

/-- **Link hypergraph** $\mathcal{H}(x)$ on `{y : V // y ≠ x}` (`0` for `k = 0`). -/
noncomputable def link (x : V) : WeightedUniformHypergraph (k - 1) {y : V // y ≠ x} :=
  if k = 0 then 0 else
    ⟨fun e' ↦ H.weight ((e'.map ⟨Subtype.val, Subtype.val_injective⟩).cons x (by simp)),
      fun _ ↦ H.weight_nonneg _, fun hpos ↦ by
        have hc := H.card_eq_of_weight_pos hpos
        rw [Finset.card_cons, Finset.card_map] at hc; omega⟩

theorem link_weight_of_pos (hk : 1 ≤ k) (x : V) (e' : Finset {y : V // y ≠ x}) :
    (H.link x).weight e' =
      H.weight ((e'.map ⟨Subtype.val, Subtype.val_injective⟩).cons x (by simp)) := by
  simp [link, show k ≠ 0 by omega]

@[simp, grind =] theorem link_weight_eq_insert [DecidableEq V] (hk : 1 ≤ k) (x : V)
    (e' : Finset {y : V // y ≠ x}) :
    (H.link x).weight e' = H.weight (insert x (e'.map ⟨Subtype.val, Subtype.val_injective⟩)) := by
  rw [H.link_weight_of_pos hk, Finset.cons_eq_insert]

end Links

section ShadowsAndDegrees

variable {k : ℕ} {V : Type*} [Finite V] (H : WeightedUniformHypergraph k V)

theorem link_setDegree (hk : 1 ≤ k) (x : V) (R' : Finset {y : V // y ≠ x}) :
    (H.link x).setDegree R' =
      H.setDegree ((R'.map ⟨Subtype.val, Subtype.val_injective⟩).cons x (by simp)) := by
  let _ := Fintype.ofFinite V; let _ := Classical.decEq V
  let _ := Fintype.ofFinite {y : V // y ≠ x}; let _ := Classical.decEq {y : V // y ≠ x}
  rw [setDegree_eq_sum_ite, setDegree_eq_sum_ite, Finset.cons_eq_insert]
  simp_rw [H.link_weight_eq_insert hk x]
  let emb : {y : V // y ≠ x} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  rw [← Finset.sum_subset (Finset.subset_univ ((Finset.univ : Finset (Finset V)).filter (x ∈ ·)))
    fun e _ hx ↦ ite_eq_right fun h ↦
      (Finset.mem_filter.not.mp hx) ⟨Finset.mem_univ e, h (Finset.mem_insert_self x _)⟩]
  refine Finset.sum_nbij (fun e' ↦ insert x (e'.map emb))
    (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self x _⟩)
    (fun e₁ _ e₂ _ hEq ↦ by ext y; simpa [emb, y.2] using Finset.ext_iff.mp hEq y.1)
    (fun e he ↦ ⟨Finset.univ.filter (fun y : {y : V // y ≠ x} ↦ y.1 ∈ e), Finset.mem_univ _, by
      ext z; by_cases hzx : z = x <;> [subst hzx; skip]
      · simp [(Finset.mem_filter.mp he).2]
      · simp [emb, hzx]⟩) (fun e' _ ↦ ?_)
  have hiff : R' ⊆ e' ↔ insert x (R'.map emb) ⊆ insert x (e'.map emb) :=
    ⟨fun h ↦ Finset.insert_subset_insert x (Finset.map_subset_map.mpr h), fun h y hy ↦ by
      simpa [emb, y.2] using h (Finset.mem_insert_of_mem (Finset.mem_map_of_mem emb hy))⟩
  by_cases hR' : R' ⊆ e' <;> [rw [ite_eq_left hR', ite_eq_left (hiff.mp hR')];
    rw [ite_eq_right hR', ite_eq_right (mt hiff.mpr hR')]]

/-- For `1 ≤ k`, `(H.link x).edgeWeightSum = H.degree x`. -/
@[simp, grind =] theorem link_edgeWeightSum (hk : 1 ≤ k) (x : V) :
    (H.link x).edgeWeightSum = H.degree x := by
  rw [← setDegree_empty, H.link_setDegree hk x ∅, degree_def]; congr 1

/-- For `1 ≤ r`, `(H.link x).maxSetDegree (r - 1) ≤ H.maxSetDegree r`. -/
theorem link_maxSetDegree_le {r : ℕ} (hr : 1 ≤ r) (x : V) :
    (H.link x).maxSetDegree (r - 1) ≤ H.maxSetDegree r := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ((H.link x).maxSetDegree_le_iff (H.maxSetDegree_nonneg r)).mpr fun R' _ ↦ ?_
    let _ := Fintype.ofFinite {y : V // y ≠ x}; let _ := Classical.decEq {y : V // y ≠ x}
    change (0 : WeightedUniformHypergraph 0 _).setDegree R' ≤ _
    simp [setDegree_eq_sum_ite, H.maxSetDegree_nonneg r]
  · refine ((H.link x).maxSetDegree_le_iff (H.maxSetDegree_nonneg r)).mpr fun R' hR' ↦ ?_
    rw [H.link_setDegree hk x R']
    exact H.setDegree_le_maxSetDegree (by rw [Finset.card_cons, Finset.card_map, hR']; omega)

/-- **`j`-shadow hypergraph** $\mathcal{H}_j$ assigning weight `H.setDegree f` to `#f = j`. -/
noncomputable def shadow (j : ℕ) : WeightedUniformHypergraph j V :=
  ⟨fun f ↦ if #f = j then H.setDegree f else 0,
    fun f ↦ by split_ifs <;> [exact H.setDegree_nonneg f; exact le_rfl],
    fun hpos ↦ by by_contra hne; simp [hne] at hpos⟩

@[simp, grind =] theorem shadow_weight_apply (j : ℕ) (f : Finset V) :
    (H.shadow j).weight f = if #f = j then H.setDegree f else 0 := by
  dsimp only [shadow]

theorem shadow_setDegree {j : ℕ} {R : Finset V} (hRj : #R ≤ j) :
    (H.shadow j).setDegree R = ((k - #R).choose (j - #R) : ℝ) * H.setDegree R := by
  let _ := Fintype.ofFinite V; let _ := Classical.decEq V
  rw [H.choose_mul_setDegree_eq_sum_powersetCard hRj rfl, setDegree_eq_sum_ite]
  simp_rw [shadow_weight_apply]
  have hite : ∀ f : Finset V, (if R ⊆ f then if #f = j then H.setDegree f else 0 else 0) =
      if f ∈ ((Finset.univ : Finset V).powersetCard j).filter (R ⊆ ·) then H.setDegree f else 0 :=
    fun f ↦ by
      by_cases hRf : R ⊆ f <;> by_cases hfj : #f = j <;> simp [hRf, hfj, Finset.mem_powersetCard]
  simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter]

/-- Total edge weight of the `j`-shadow: $e(\mathcal{H}_j) = \binom{k}{j} e(\mathcal{H})$. -/
@[simp, grind =] theorem shadow_edgeWeightSum (j : ℕ) :
    (H.shadow j).edgeWeightSum = (k.choose j : ℝ) * H.edgeWeightSum := by
  simpa using H.shadow_setDegree (R := ∅) (Nat.zero_le j)

/-- **Corollary 3.3 link-shadow bound (Case I)**: `Δ_{r-1}(H(x)_j) ≤ C * 2 ^ k`. -/
theorem link_shadow_maxSetDegree_pred_le {r j : ℕ} (hr : 1 ≤ r) (hrj : r - 1 ≤ j) {C : ℝ}
    (hmax : H.maxSetDegree r ≤ C) (x : V) :
    ((H.link x).shadow j).maxSetDegree (r - 1) ≤ C * 2 ^ k := by
  have hC : 0 ≤ C := (H.maxSetDegree_nonneg r).trans hmax
  refine (((H.link x).shadow j).maxSetDegree_le_iff (by positivity)).mpr fun R' hR' ↦ ?_
  rw [(H.link x).shadow_setDegree (hR' ▸ hrj), hR']
  have hdeg := (((H.link x).setDegree_le_maxSetDegree hR').trans
    (H.link_maxSetDegree_le hr x)).trans hmax
  have hch : (((k - 1) - (r - 1)).choose (j - (r - 1)) : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  exact (mul_le_mul hch hdeg ((H.link x).setDegree_nonneg R')
    (by positivity)).trans_eq (mul_comm _ _)

/-- **$1$-uniform degree hypergraph** $\mathcal{H}_{\mathrm{deg}}$ with weight `H.degree x` on
`{x}`. -/
noncomputable def degHypergraph : WeightedUniformHypergraph 1 V :=
  ⟨fun e ↦ if #e = 1 then ∑ x ∈ e, H.degree x else 0,
    fun _ ↦ by split_ifs <;> [exact Finset.sum_nonneg fun x _ ↦ H.degree_nonneg x; exact le_rfl],
    fun hpos ↦ by by_contra hne; simp [hne] at hpos⟩

@[simp, grind =] theorem degHypergraph_weight_singleton (x : V) :
    H.degHypergraph.weight {x} = H.degree x := by simp [degHypergraph]

@[simp, grind =] theorem degHypergraph_maxSetDegree_one :
    H.degHypergraph.maxSetDegree 1 = H.maxSetDegree 1 := by
  let _ := Fintype.ofFinite V; rw [maxSetDegree_def, maxSetDegree_def]; congr 1
  refine Finset.sup_congr rfl fun R hR ↦ ?_
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hR).2
  rw [H.degHypergraph.setDegree_eq_weight_of_card_eq (Finset.card_singleton x),
    degHypergraph_weight_singleton, degree_def]

/-- **$1$-uniform squared-degree hypergraph** $\mathcal{H}_{\mathrm{deg}, 2}$ with weight
`H.degree x ^ 2` on `{x}`. -/
noncomputable def degSqHypergraph : WeightedUniformHypergraph 1 V :=
  ⟨fun e ↦ if #e = 1 then ∑ x ∈ e, H.degree x ^ 2 else 0,
    fun _ ↦ by split_ifs <;> [exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _; exact le_rfl],
    fun hpos ↦ by by_contra hne; simp [hne] at hpos⟩

@[simp, grind =] theorem degSqHypergraph_weight_singleton (x : V) :
    H.degSqHypergraph.weight {x} = H.degree x ^ 2 := by simp [degSqHypergraph]

@[simp, grind =] theorem degSqHypergraph_maxSetDegree_one :
    H.degSqHypergraph.maxSetDegree 1 = H.maxSetDegree 1 ^ 2 := by
  let _ := Fintype.ofFinite V; rw [maxSetDegree_def, maxSetDegree_def]; norm_cast
  have hmax_sq : ∀ a b : ℝ≥0, max a b ^ 2 = max (a ^ 2) (b ^ 2) := fun a b ↦ by
    rcases le_total a b with h | h <;> simp [max_eq_right h, max_eq_left h, pow_le_pow_left' h 2]
  rw [Finset.apply_sup_eq_sup_comp (· ^ 2) hmax_sq (zero_pow two_ne_zero)]
  refine Finset.sup_congr rfl fun R hR ↦ ?_
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hR).2
  rw [H.degSqHypergraph.setDegree_eq_weight_of_card_eq (Finset.card_singleton x),
    degSqHypergraph_weight_singleton, degree_def, Real.toNNReal_pow (H.setDegree_nonneg {x}) 2]; rfl

end ShadowsAndDegrees

section DerivedFintype

variable {k : ℕ} {V : Type*} [Fintype V] (H : WeightedUniformHypergraph k V)

/-- **Corollary 3.3 link-shadow bound (Case II)**:
`Δ_j(H(x)_j) ≤ C * 2 ^ k * |V| ^ (r - j - 1)`. -/
theorem link_shadow_maxSetDegree_self_le {r j : ℕ} (hjr : j + 1 ≤ r) (hrk : r ≤ k) {C : ℝ}
    (hmax : H.maxSetDegree r ≤ C) (x : V) :
    ((H.link x).shadow j).maxSetDegree j ≤ C * 2 ^ k * (Fintype.card V : ℝ) ^ (r - j - 1) := by
  have hC : 0 ≤ C := (H.maxSetDegree_nonneg r).trans hmax
  refine (((H.link x).shadow j).maxSetDegree_le_iff
    (mul_nonneg (by positivity) (pow_nonneg (Nat.cast_nonneg _) _))).mpr fun R' hR' ↦ ?_
  rw [((H.link x).shadow j).setDegree_eq_weight_of_card_eq hR', shadow_weight_apply,
    ite_eq_left hR', H.link_setDegree (by omega) x R']
  have hdeg := H.setDegree_le_pow_mul_maxSetDegree hjr hrk
    (by rw [Finset.card_cons, Finset.card_map, hR'] :
      #((R'.map ⟨Subtype.val, Subtype.val_injective⟩).cons x (by simp)) = j + 1)
  rw [show r - (j + 1) = r - j - 1 by omega] at hdeg
  have hpow : 0 ≤ (Fintype.card V : ℝ) ^ (r - j - 1) := pow_nonneg (Nat.cast_nonneg _) _
  exact (hdeg.trans (mul_le_mul_of_nonneg_left hmax hpow)).trans (by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC) hpow])

private lemma edgeWeightSum_one_eq_sum_singleton (G : WeightedUniformHypergraph 1 V) :
    G.edgeWeightSum = ∑ x : V, G.weight {x} := by
  rw [edgeWeightSum_def, ← Finset.sum_subset (Finset.subset_univ
      ((Finset.univ : Finset V).powersetCard 1)) fun e _ he ↦
    G.weight_eq_zero_of_card_ne (by simpa [Finset.mem_powersetCard] using he),
    Finset.powersetCard_one, Finset.sum_map]; simp

@[simp, grind =] theorem degHypergraph_edgeWeightSum :
    H.degHypergraph.edgeWeightSum = ∑ x : V, H.degree x := by
  rw [edgeWeightSum_one_eq_sum_singleton]; simp

@[simp, grind =] theorem degSqHypergraph_edgeWeightSum :
    H.degSqHypergraph.edgeWeightSum = ∑ x : V, H.degree x ^ 2 := by
  rw [edgeWeightSum_one_eq_sum_singleton]; simp

end DerivedFintype

/-! ### 4. `[Nontrivial]` Variance Separation Witness on `Fin 3` -/

section Witnesses

/-- Irregular $2$-uniform path hypergraph $\{\{0, 1\}, \{1, 2\}\}$ on `[Nontrivial]` `Fin 3`. -/
noncomputable def pathFinThree : WeightedUniformHypergraph 2 (Fin 3) :=
  ofUniform (⟨{{0, 1}, {1, 2}}, by decide⟩ : UniformHypergraph 2 (Fin 3))

/-- On `[Nontrivial]` `Fin 3`, `pathFinThree` has `0 < degreeVariance`, whereas the complete
$2$-uniform hypergraph on `Fin 3` has `0 < edgeWeightSum` and `degreeVariance = 0`. -/
theorem exists_nontrivial_degreeVariance_fin_three :
    (∃ H : WeightedUniformHypergraph 2 (Fin 3), 0 < H.degreeVariance) ∧
      (∃ H : WeightedUniformHypergraph 2 (Fin 3), 0 < H.edgeWeightSum ∧ H.degreeVariance = 0) := by
  refine ⟨⟨pathFinThree, ?_⟩, ⟨ofUniform (UniformHypergraph.complete 2 (Fin 3)), ?_, ?_⟩⟩
  · have hd : ∀ x : Fin 3, pathFinThree.degree x = if x = 1 then 2 else 1 := fun x ↦ by
      rw [pathFinThree, degree_def, ofUniform_setDegree]
      fin_cases x <;> exact_mod_cast (by decide : #(_ : Finset _) = _)
    have havg : pathFinThree.avgDegree = 4 / 3 := by
      rw [avgDegree_def, Fin.sum_univ_three, hd 0, hd 1, hd 2, Fintype.card_fin]; norm_num
    rw [degreeVariance_def, Fin.sum_univ_three, hd 0, hd 1, hd 2, havg, Fintype.card_fin]; norm_num
  · rw [ofUniform_edgeWeightSum, UniformHypergraph.card_edges_complete]; norm_num
  · have hd : ∀ x : Fin 3, (ofUniform (UniformHypergraph.complete 2 (Fin 3))).degree x = 2 := by
      intro x; rw [degree_def, ofUniform_setDegree,
        show (UniformHypergraph.complete 2 (Fin 3)).edges =
          (Finset.univ : Finset (Fin 3)).powersetCard 2 by ext e; simp]
      fin_cases x <;> exact_mod_cast (by decide : #(_ : Finset _) = 2)
    have havg : (ofUniform (UniformHypergraph.complete 2 (Fin 3))).avgDegree = 2 := by
      rw [avgDegree_def, Fin.sum_univ_three, hd 0, hd 1, hd 2, Fintype.card_fin]; norm_num
    rw [degreeVariance_def, Fin.sum_univ_three, hd 0, hd 1, hd 2, havg]; norm_num

end Witnesses

end WeightedUniformHypergraph

end Papers.arxiv_2012_09280
