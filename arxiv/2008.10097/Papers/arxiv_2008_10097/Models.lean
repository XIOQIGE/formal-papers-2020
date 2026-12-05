module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihong Wu, Jiaming Xu, Sophie H. Yu,
   "Testing correlation of unlabeled random graphs", arXiv:2008.10097,
   https://arxiv.org/abs/2008.10097v4, DOI: https://doi.org/10.1214/22-aap1786. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.ChiSqMoments
public import PaperLib.Probability.Combinatorics.RandomPermutation.Basic
public import PaperLib.Probability.StatisticalMechanics.DobrushinRetraction
public import Mathlib.MeasureTheory.Constructions.SimpleGraph

import Mathlib.Data.Sym.Card
import Mathlib.Probability.ConditionalProbability
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Graph Relabeling, Detection Guarantees, and Conditional Second-Moment Bounds

This module formalizes the foundational graph-relabeling, detection-guarantee, and second-moment
impossibility framework for *Testing Correlation of Unlabeled Random Graphs* (Wu, Xu, Yu,
`arXiv:2008.10097`):

1. **Weighted graphs, edge permutations, relabeling, isomorphism, and orbit definitions**:
   off-diagonal unordered pairs `OffDiagSym2 V := {e : Sym2 V // ¬ e.IsDiag}`, induced edge
   permutations `graphEdgePerm`, relabeling `relabelGraph`, isomorphism `GraphIso`, quotient
   `UnlabeledGraph`, `Nontrivial` positive/negative witnesses, node-orbit counts
   `nodeOrbitCount σ m`, edge orbits `edgeOrbit σ e`, `allEdgeOrbits σ`, and edge-orbit counts
   `edgeOrbitCount σ k`.
2. **Strong and weak detection**: `AchievesStrongDetection`, `AchievesWeakDetection`, the
   Neyman–Pearson / Le Cam testing lower bound `one_sub_probTvDist_le_testingError`, exact
   optimality of the likelihood ratio test `testingError_likelihoodRatio_eq`, and characterizations
   via `probTvDist` convergence (`exists_achievesStrongDetection_iff`,
   `exists_achievesWeakDetection_iff`, `exists_achievesWeakDetection_iff_liminf_pos`).
3. **Unconditional and conditional second-moment TV bounds**: Cauchy–Schwarz and bounded
   second-moment bounds on `probTvDist`, exact TV distance of a conditioned probability measure
   `probTvDist_cond_eq_one_sub`, data-processing contraction `probTvDist_marginal_cond_le_one_sub`,
   and conditional second-moment impossibility theorems
   (`conditional_secondMoment_strong_impossibility`, `conditional_secondMoment_weak_impossibility`).
4. **Planted-model density transport and QAP test statistic**: `pi_pair_map_withDensity`,
   `bind_uniformMeasure_withDensity`, `edgeIndicatorEquivSimpleGraph`, `qapStat`, and
   `qapStat_relabelGraph`.

## Main declarations

- `OffDiagSym2`, `graphEdgePerm`,
  `relabelGraph`, `GraphIso`,
  `graphIsoSetoid`, `UnlabeledGraph`,
  `toUnlabeledGraph`, `exists_graphIso_and_not_graphIso`,
  `nodeOrbitCount`, `edgeOrbit`,
  `allEdgeOrbits`, `edgeOrbitCount`.
- `AchievesStrongDetection`, `AchievesWeakDetection`,
  `one_sub_probTvDist_le_testingError`,
  `testingError_likelihoodRatio_eq`,
  `exists_achievesStrongDetection_iff`,
  `exists_achievesWeakDetection_iff`,
  `exists_achievesWeakDetection_iff_liminf_pos`.
- `probTvDist_le_half_sqrt_secondMoment_sub_one`,
  `probTvDist_le_one_sub_inv_four_mul_secondMoment`,
  `probTvDist_cond_eq_one_sub`,
  `probTvDist_marginal_cond_le_one_sub`,
  `conditional_secondMoment_strong_impossibility`,
  `conditional_secondMoment_weak_impossibility`.
- `pi_pair_map_withDensity`,
  `bind_uniformMeasure_withDensity`,
  `edgeIndicatorEquivSimpleGraph`,
  `qapStat`, `qapStat_relabelGraph`.

## Source correspondence

Source file: `main.tex`:
- , , :
  `OffDiagSym2`, `graphEdgePerm`,
  `relabelGraph`, `GraphIso`,
  `UnlabeledGraph`, `nodeOrbitCount`,
  `edgeOrbit`, `edgeOrbitCount`.
- , : `AchievesStrongDetection`,
  `AchievesWeakDetection`, `one_sub_probTvDist_le_testingError`,
  `testingError_likelihoodRatio_eq`,
  `exists_achievesStrongDetection_iff`,
  `exists_achievesWeakDetection_iff`.
- , ,
  ,
  :
  `probTvDist_le_half_sqrt_secondMoment_sub_one`,
  `probTvDist_le_one_sub_inv_four_mul_secondMoment`,
  `probTvDist_cond_eq_one_sub`,
  `probTvDist_marginal_cond_le_one_sub`,
  `conditional_secondMoment_strong_impossibility`,
  `conditional_secondMoment_weak_impossibility`.
- : `qapStat`, `qapStat_relabelGraph`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology Finset BigOperators

namespace Papers.arxiv_2008_10097

/-! ### 1. Off-Diagonal Edge Index, Edge Permutations, Relabeling, and Graph Isomorphism -/

section GraphSetup

variable {V α : Type*}

/-- The set of off-diagonal unordered vertex pairs (edges of the complete graph on `V`). -/
abbrev OffDiagSym2 (V : Type*) : Type _ := {e : Sym2 V // ¬ e.IsDiag}

/-- Edge permutation on `OffDiagSym2 V` induced by `π : Equiv.Perm V`, sending `s(i, j)` to
`s(π i, π j)`. -/
def graphEdgePerm (π : Equiv.Perm V) : Equiv.Perm (OffDiagSym2 V) where
  toFun e := ⟨e.1.map π, by rw [Sym2.isDiag_map π.injective]; exact e.2⟩
  invFun e := ⟨e.1.map π.symm, by rw [Sym2.isDiag_map π.symm.injective]; exact e.2⟩
  left_inv e := Subtype.ext (by simp [Sym2.map_map])
  right_inv e := Subtype.ext (by simp [Sym2.map_map])

/-- Definitional unfolding of `graphEdgePerm`. -/
theorem graphEdgePerm_def (π : Equiv.Perm V) (e : OffDiagSym2 V) :
    graphEdgePerm π e = ⟨e.1.map π, by rw [Sym2.isDiag_map π.injective]; exact e.2⟩ := rfl

@[simp, grind =]
theorem graphEdgePerm_apply_val (π : Equiv.Perm V) (e : OffDiagSym2 V) :
    (graphEdgePerm π e : Sym2 V) = e.1.map π := rfl

@[simp, grind =]
theorem graphEdgePerm_one : graphEdgePerm (1 : Equiv.Perm V) = 1 := by
  ext e : 1; exact Subtype.ext (by simp [graphEdgePerm_def])

@[simp, grind =]
theorem graphEdgePerm_mul (π σ : Equiv.Perm V) :
    graphEdgePerm (π * σ) = graphEdgePerm π * graphEdgePerm σ := by
  ext e : 1; exact Subtype.ext (by simp [graphEdgePerm_def, Sym2.map_map])

@[simp, grind =]
theorem graphEdgePerm_inv (π : Equiv.Perm V) :
    graphEdgePerm π⁻¹ = (graphEdgePerm π)⁻¹ := by
  ext e : 1; exact Subtype.ext (by simp [graphEdgePerm_def]; rfl)

/-- Relabeling `B : OffDiagSym2 V → α` by `π : Equiv.Perm V`: `(B^π)_e = B_{π(e)}`. -/
def relabelGraph (π : Equiv.Perm V) (B : OffDiagSym2 V → α) : OffDiagSym2 V → α :=
  B ∘ graphEdgePerm π

theorem relabelGraph_def (π : Equiv.Perm V) (B : OffDiagSym2 V → α) :
    relabelGraph π B = B ∘ graphEdgePerm π := rfl

@[simp, grind =]
theorem relabelGraph_apply (π : Equiv.Perm V) (B : OffDiagSym2 V → α) (e : OffDiagSym2 V) :
    relabelGraph π B e = B (graphEdgePerm π e) := rfl

@[simp, grind =]
theorem relabelGraph_one (B : OffDiagSym2 V → α) : relabelGraph (1 : Equiv.Perm V) B = B := by
  ext e; simp

@[simp, grind =]
theorem relabelGraph_mul (π σ : Equiv.Perm V) (B : OffDiagSym2 V → α) :
    relabelGraph (π * σ) B = relabelGraph σ (relabelGraph π B) := by
  ext e; simp

/-- Weighted graph isomorphism: `W₁ ≅ W₂` iff `∃ π, relabelGraph π W₂ = W₁`. -/
def GraphIso (W₁ W₂ : OffDiagSym2 V → α) : Prop :=
  ∃ π : Equiv.Perm V, relabelGraph π W₂ = W₁

theorem graphIso_def (W₁ W₂ : OffDiagSym2 V → α) :
    GraphIso W₁ W₂ ↔ ∃ π : Equiv.Perm V, relabelGraph π W₂ = W₁ := Iff.rfl

@[simp, grind =]
theorem graphIso_iff (W₁ W₂ : OffDiagSym2 V → α) :
    GraphIso W₁ W₂ ↔ ∃ π : Equiv.Perm V, relabelGraph π W₂ = W₁ := Iff.rfl

theorem graphIso_refl (W : OffDiagSym2 V → α) : GraphIso W W := ⟨1, relabelGraph_one W⟩

theorem graphIso_symm {W₁ W₂ : OffDiagSym2 V → α} (h : GraphIso W₁ W₂) : GraphIso W₂ W₁ := by
  obtain ⟨π, rfl⟩ := h
  exact ⟨π⁻¹, by rw [← relabelGraph_mul, mul_inv_cancel, relabelGraph_one]⟩

theorem graphIso_trans {W₁ W₂ W₃ : OffDiagSym2 V → α}
    (h₁₂ : GraphIso W₁ W₂) (h₂₃ : GraphIso W₂ W₃) : GraphIso W₁ W₃ := by
  obtain ⟨π, rfl⟩ := h₁₂; obtain ⟨σ, rfl⟩ := h₂₃
  exact ⟨σ * π, by rw [relabelGraph_mul]⟩

/-- Setoid of weighted graph isomorphism on `OffDiagSym2 V → α`. -/
def graphIsoSetoid (V α : Type*) : Setoid (OffDiagSym2 V → α) :=
  ⟨GraphIso, ⟨graphIso_refl, graphIso_symm, graphIso_trans⟩⟩

/-- Unlabeled weighted graphs on `V` (isomorphism classes). -/
abbrev UnlabeledGraph (V α : Type*) : Type _ := Quotient (graphIsoSetoid V α)

/-- Quotient map sending a weighted graph to its isomorphism class. -/
def toUnlabeledGraph (W : OffDiagSym2 V → α) : UnlabeledGraph V α :=
  Quotient.mk (graphIsoSetoid V α) W

@[simp, grind =]
theorem toUnlabeledGraph_eq_iff (W₁ W₂ : OffDiagSym2 V → α) :
    toUnlabeledGraph W₁ = toUnlabeledGraph W₂ ↔ GraphIso W₁ W₂ :=
  Quotient.eq (r := graphIsoSetoid V α)

/-- Non-vacuity witness for `GraphIso` on `Fin 3`. -/
theorem exists_graphIso_and_not_graphIso :
    (∃ W₁ W₂ : OffDiagSym2 (Fin 3) → ℝ, W₁ ≠ W₂ ∧ GraphIso W₁ W₂) ∧
    (∃ W₁ W₂ : OffDiagSym2 (Fin 3) → ℝ, ¬ GraphIso W₁ W₂) := by
  constructor
  · let e₀ : OffDiagSym2 (Fin 3) := ⟨s(0, 1), by decide⟩
    let e₁ : OffDiagSym2 (Fin 3) := ⟨s(0, 2), by decide⟩
    refine ⟨fun e ↦ if e = e₀ then 1 else 0, fun e ↦ if e = e₁ then 1 else 0, ?_,
      Equiv.swap (1 : Fin 3) 2, ?_⟩
    · intro h
      have hne : e₀ ≠ e₁ := fun he ↦ absurd (congrArg Subtype.val he) (by decide)
      simpa [hne] using congrFun h e₀
    · ext e; simp only [relabelGraph_apply]
      have hiff : graphEdgePerm (Equiv.swap (1 : Fin 3) 2) e = e₁ ↔ e = e₀ := by
        constructor
        · intro he
          have h1 := congrArg (graphEdgePerm (Equiv.swap (1 : Fin 3) 2)) he
          change (graphEdgePerm (Equiv.swap (1 : Fin 3) 2) *
            graphEdgePerm (Equiv.swap (1 : Fin 3) 2)) e = _ at h1
          rw [← graphEdgePerm_mul, Equiv.swap_mul_self, graphEdgePerm_one] at h1
          have h2 : graphEdgePerm (Equiv.swap (1 : Fin 3) 2) e₁ = e₀ := Subtype.ext (by decide)
          simpa [h2] using h1
        · rintro rfl; exact Subtype.ext (by decide)
      simp [hiff]
  · refine ⟨fun _ ↦ 0, fun _ ↦ 1, ?_⟩
    rintro ⟨π, hπ⟩; have h0 := congrFun hπ ⟨s(0, 1), by decide⟩; norm_num at h0

end GraphSetup

/-! ### 1b. Node-Orbit and Edge-Orbit Counts (`eq:sigmae`, `eq:N1N2`) -/

section OrbitCounts

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number `n_m` of `m`-vertex cycle orbits of `σ : Equiv.Perm V`. -/
def nodeOrbitCount (σ : Equiv.Perm V) (m : ℕ) : ℕ :=
  #{c ∈ Finset.univ.image σ.cycleOrbit | #c = m}

theorem nodeOrbitCount_def (σ : Equiv.Perm V) (m : ℕ) :
    nodeOrbitCount σ m = #{c ∈ Finset.univ.image σ.cycleOrbit | #c = m} := rfl

/-- Edge orbit of `e : OffDiagSym2 V` under `graphEdgePerm σ`. -/
def edgeOrbit (σ : Equiv.Perm V) (e : OffDiagSym2 V) : Finset (OffDiagSym2 V) :=
  (graphEdgePerm σ).cycleOrbit e

theorem edgeOrbit_def (σ : Equiv.Perm V) (e : OffDiagSym2 V) :
    edgeOrbit σ e = (graphEdgePerm σ).cycleOrbit e := rfl

@[simp, grind =]
theorem mem_edgeOrbit_iff {σ : Equiv.Perm V} {e₁ e₂ : OffDiagSym2 V} :
    e₂ ∈ edgeOrbit σ e₁ ↔ (graphEdgePerm σ).SameCycle e₁ e₂ :=
  Equiv.Perm.mem_cycleOrbit_iff

theorem self_mem_edgeOrbit (σ : Equiv.Perm V) (e : OffDiagSym2 V) : e ∈ edgeOrbit σ e :=
  Equiv.Perm.self_mem_cycleOrbit _ _

theorem edgeOrbit_eq_iff_sameCycle {σ : Equiv.Perm V} {e₁ e₂ : OffDiagSym2 V} :
    edgeOrbit σ e₁ = edgeOrbit σ e₂ ↔ (graphEdgePerm σ).SameCycle e₁ e₂ :=
  Equiv.Perm.cycleOrbit_eq_iff_sameCycle

@[simp, grind =]
theorem card_edgeOrbit (σ : Equiv.Perm V) (e : OffDiagSym2 V) :
    #(edgeOrbit σ e) = (graphEdgePerm σ).cycleLength e :=
  Equiv.Perm.card_cycleOrbit _ _

/-- The finset of all edge orbits of `σ` on `OffDiagSym2 V`. -/
def allEdgeOrbits (σ : Equiv.Perm V) : Finset (Finset (OffDiagSym2 V)) :=
  Finset.univ.image (edgeOrbit σ)

theorem allEdgeOrbits_def (σ : Equiv.Perm V) :
    allEdgeOrbits σ = Finset.univ.image (edgeOrbit σ) := rfl

/-- Number `N_k` of `k`-element edge orbits of `σ` on `OffDiagSym2 V`. -/
def edgeOrbitCount (σ : Equiv.Perm V) (k : ℕ) : ℕ :=
  #{O ∈ allEdgeOrbits σ | #O = k}

theorem edgeOrbitCount_def (σ : Equiv.Perm V) (k : ℕ) :
    edgeOrbitCount σ k = #{O ∈ allEdgeOrbits σ | #O = k} := rfl

theorem card_filter_orbit_eq {α : Type*} [Fintype α] [DecidableEq α]
    (τ : Equiv.Perm α) (k : ℕ) :
    #{x : α | τ.cycleLength x = k} = k * #{c ∈ Finset.univ.image τ.cycleOrbit | #c = k} := by
  let S := (Finset.univ.image τ.cycleOrbit).filter (fun c ↦ #c = k)
  have hmaps : Set.MapsTo τ.cycleOrbit (Finset.univ.filter fun x ↦ τ.cycleLength x = k) S := by
    intro x hx; rw [Finset.mem_coe, Finset.mem_filter] at hx
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
      true_and, Equiv.Perm.card_cycleOrbit]
    exact ⟨⟨x, rfl⟩, hx.2⟩
  rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
  have hterm : ∀ c ∈ S, ∑ _x ∈ (Finset.univ.filter fun x ↦ τ.cycleLength x = k).filter
      (fun x ↦ τ.cycleOrbit x = c), 1 = k := by
    intro c hc
    obtain ⟨hm_mem, hc_card⟩ := Finset.mem_filter.mp hc
    obtain ⟨x₀, -, rfl⟩ := Finset.mem_image.mp hm_mem
    have hfib : (Finset.univ.filter fun x ↦ τ.cycleLength x = k).filter
        (fun x ↦ τ.cycleOrbit x = τ.cycleOrbit x₀) = τ.cycleOrbit x₀ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mem_cycleOrbit_iff,
        Equiv.Perm.cycleOrbit_eq_iff_sameCycle, Equiv.Perm.sameCycle_comm]
      refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
      rw [← h.cycleLength_eq, ← Equiv.Perm.card_cycleOrbit]
      exact hc_card
    rw [hfib, Finset.sum_const, smul_eq_mul, mul_one, hc_card]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl

theorem graphEdgePerm_pow_apply {α : Type*} (σ : Equiv.Perm α) (k : ℕ)
    (e : OffDiagSym2 α) : (((graphEdgePerm σ) ^ k) e : Sym2 α) = e.1.map (σ ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, graphEdgePerm_apply_val, ih, Sym2.map_map,
      pow_succ', Equiv.Perm.coe_mul]

theorem two_mul_card_filter_offDiagSym2 {P : OffDiagSym2 V → Prop} [DecidablePred P] :
    2 * #{e : OffDiagSym2 V | P e} =
      #{p ∈ (Finset.univ : Finset V).offDiag |
        ∃ h : ¬ s(p.1, p.2).IsDiag, P ⟨s(p.1, p.2), h⟩} := by
  let S_edge := Finset.univ.filter P
  let S_pair := (Finset.univ : Finset V).offDiag.filter fun p ↦
    ∃ h : ¬ s(p.1, p.2).IsDiag, P ⟨s(p.1, p.2), h⟩
  let g : V × V → Sym2 V := fun p ↦ s(p.1, p.2)
  have hmaps : Set.MapsTo g S_pair (S_edge.map ⟨Subtype.val, Subtype.val_injective⟩) := by
    intro p hp; obtain ⟨_, hnd, hP⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨⟨s(p.1, p.2), hnd⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩, rfl⟩)
  change 2 * #S_edge = #S_pair
  rw [Finset.card_eq_sum_ones S_pair, ← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib_two : ∀ z ∈ S_edge.map ⟨Subtype.val, Subtype.val_injective⟩,
      ∑ _p ∈ S_pair.filter (fun p ↦ g p = z), 1 = 2 := by
    intro z hz
    obtain ⟨⟨z', hz'_nd⟩, hz'_mem, rfl⟩ := Finset.mem_map.mp hz
    have hPz' : P ⟨z', hz'_nd⟩ := (Finset.mem_filter.mp hz'_mem).2
    induction z' using Sym2.ind with | _ u v =>
    have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hz'_nd
    have hfib_eq : S_pair.filter (fun p ↦ g p = s(u, v)) = {(u, v), (v, u)} := by
      ext ⟨x, y⟩
      simp only [S_pair, g, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
        Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun ⟨_, hxy⟩ ↦ hxy, fun hxy ↦ ?_⟩
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1; subst h2; exact ⟨⟨huv, hz'_nd, hPz'⟩, Or.inl ⟨rfl, rfl⟩⟩
      · subst h1; subst h2
        have hvu_nd : ¬ s(x, y).IsDiag := by simpa [Sym2.mk_isDiag_iff] using huv.symm
        have heq_edge : (⟨s(x, y), hvu_nd⟩ : OffDiagSym2 V) = ⟨s(y, x), hz'_nd⟩ :=
          Subtype.ext Sym2.eq_swap
        exact ⟨⟨huv.symm, hvu_nd, heq_edge ▸ hPz'⟩, Or.inr ⟨rfl, rfl⟩⟩
    change ∑ _p ∈ S_pair.filter (fun p ↦ g p = s(u, v)), 1 = 2
    rw [hfib_eq, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_pair (fun h ↦ huv (Prod.mk.inj h).1)]
  rw [Finset.sum_congr rfl hfib_two, Finset.sum_const, Finset.card_map, smul_eq_mul, mul_comm]

theorem cycleLength_eq_two_iff {α : Type*} (τ : Equiv.Perm α) (x : α) :
    τ.cycleLength x = 2 ↔ (τ ^ 2) x = x ∧ τ x ≠ x := by
  rw [Equiv.Perm.cycleLength_eq_iff (by decide : 0 < 2)]
  refine ⟨fun ⟨h2, hlt⟩ ↦ ⟨h2, by simpa using hlt 1 zero_lt_one (by decide)⟩,
    fun ⟨h2, h1⟩ ↦ ⟨h2, fun m hm0 hm2 ↦ ?_⟩⟩
  have hm1 : m = 1 := by omega
  subst hm1; simpa using h1

theorem cycleLength_eq_four_iff {α : Type*} (σ : Equiv.Perm α) (v : α) :
    σ.cycleLength v = 4 ↔ (σ ^ 4) v = v ∧ (σ ^ 2) v ≠ v := by
  rw [Equiv.Perm.cycleLength_eq_iff (by decide : 0 < 4)]
  refine ⟨fun ⟨h4, hlt⟩ ↦ ⟨h4, hlt 2 (by decide) (by decide)⟩,
    fun ⟨h4, h2⟩ ↦ ⟨h4, fun m hm0 hm4 ↦ ?_⟩⟩
  rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl
  · intro h1; rw [pow_one] at h1; apply h2; rw [sq, Equiv.Perm.mul_apply, h1, h1]
  · exact h2
  · intro h3
    have h1 : σ v = v := by
      have : (σ ^ 4) v = σ ((σ ^ 3) v) := by rw [show 4 = 3 + 1 from rfl, pow_add, pow_one]; rfl
      rw [h4, h3] at this; exact this.symm
    apply h2; rw [sq, Equiv.Perm.mul_apply, h1, h1]

theorem two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · exact ⟨(2 * k + 1) * k, by simp; ring⟩)

end OrbitCounts

/-! ### 2. Strong and Weak Detection and Total Variation Characterization -/

section Detection

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- Strong detection: the sum of type-I and type-II error probabilities converges to `0`. -/
def AchievesStrongDetection (P Q : ∀ n, Measure (Ω n)) (T : ∀ n, Ω n → ℝ) (τ : ℕ → ℝ) : Prop :=
  Tendsto (fun n ↦ (P n).real {ω | T n ω < τ n} + (Q n).real {ω | τ n ≤ T n ω}) atTop (𝓝 0)

theorem achievesStrongDetection_def (P Q : ∀ n, Measure (Ω n)) (T : ∀ n, Ω n → ℝ) (τ : ℕ → ℝ) :
    AchievesStrongDetection P Q T τ ↔
      Tendsto (fun n ↦ (P n).real {ω | T n ω < τ n} + (Q n).real {ω | τ n ≤ T n ω})
        atTop (𝓝 0) := Iff.rfl

@[simp, grind =]
theorem achievesStrongDetection_iff (P Q : ∀ n, Measure (Ω n)) (T : ∀ n, Ω n → ℝ) (τ : ℕ → ℝ) :
    AchievesStrongDetection P Q T τ ↔
      Tendsto (fun n ↦ (P n).real {ω | T n ω < τ n} + (Q n).real {ω | τ n ≤ T n ω})
        atTop (𝓝 0) := Iff.rfl

/-- Weak detection: the `limsup` of the sum of type-I and type-II errors is strictly `< 1`. -/
def AchievesWeakDetection (P Q : ∀ n, Measure (Ω n)) (T : ∀ n, Ω n → ℝ) (τ : ℕ → ℝ) : Prop :=
  limsup (fun n ↦ (P n).real {ω | T n ω < τ n} + (Q n).real {ω | τ n ≤ T n ω}) atTop < 1

theorem achievesWeakDetection_def (P Q : ∀ n, Measure (Ω n)) (T : ∀ n, Ω n → ℝ) (τ : ℕ → ℝ) :
    AchievesWeakDetection P Q T τ ↔
      limsup (fun n ↦ (P n).real {ω | T n ω < τ n} + (Q n).real {ω | τ n ≤ T n ω}) atTop < 1 :=
  Iff.rfl

@[simp, grind =]
theorem achievesWeakDetection_iff (P Q : ∀ n, Measure (Ω n)) (T : ∀ n, Ω n → ℝ) (τ : ℕ → ℝ) :
    AchievesWeakDetection P Q T τ ↔
      limsup (fun n ↦ (P n).real {ω | T n ω < τ n} + (Q n).real {ω | τ n ≤ T n ω}) atTop < 1 :=
  Iff.rfl

private lemma withDensity_ofReal_rnDeriv {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) :
    P = Q.withDensity (fun x ↦ ENNReal.ofReal (P.rnDeriv Q x).toReal) := by
  have hae : P.rnDeriv Q =ᵐ[Q] fun x ↦ ENNReal.ofReal (P.rnDeriv Q x).toReal := by
    filter_upwards [P.rnDeriv_lt_top Q] with x hx
    exact (ENNReal.ofReal_toReal hx.ne).symm
  exact (Measure.withDensity_rnDeriv_eq P Q hPQ).symm.trans (withDensity_congr_ae hae)

private lemma withDensity_ofReal_one {α : Type*} [MeasurableSpace α] (Q : Measure α) :
    Q = Q.withDensity (fun _ ↦ ENNReal.ofReal (1 : ℝ)) := by
  simpa only [ENNReal.ofReal_one] using (withDensity_one (μ := Q)).symm ▸ rfl

/-- **Neyman–Pearson / Le Cam lower bound**: every measurable test `(T, τ)` has testing error at
least `1 - probTvDist P Q`. -/
theorem one_sub_probTvDist_le_testingError {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {T : α → ℝ} (hT : Measurable T) (τ : ℝ) :
    1 - probTvDist P Q ≤ P.real {ω | T ω < τ} + Q.real {ω | τ ≤ T ω} := by
  set S : Set α := {ω | τ ≤ T ω}
  have hS : MeasurableSet S := measurableSet_le measurable_const hT
  have hSc : {ω | T ω < τ} = Sᶜ := by ext ω; simp [S]
  have htv : P.real S - Q.real S ≤ probTvDist P Q :=
    (le_abs_self _).trans (abs_measureReal_sub_le_probTvDist P Q hS)
  rw [hSc, probReal_compl_eq_one_sub hS]; linarith

/-- **Neyman–Pearson optimality**: when `P ≪ Q`, thresholding `dP/dQ` at `1` achieves testing error
`1 - probTvDist P Q`. -/
theorem testingError_likelihoodRatio_eq {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) :
    P.real {ω | (P.rnDeriv Q ω).toReal < 1} + Q.real {ω | 1 ≤ (P.rnDeriv Q ω).toReal} =
      1 - probTvDist P Q := by
  let f : α → ℝ := fun ω ↦ (P.rnDeriv Q ω).toReal
  have hf_meas : Measurable f := (P.measurable_rnDeriv Q).ennreal_toReal
  have hf_int : Integrable f Q := Measure.integrable_toReal_rnDeriv
  have hf1 : ∫ ω, f ω ∂Q = 1 := by rw [Measure.integral_toReal_rnDeriv hPQ, probReal_univ]
  have htv : probTvDist P Q = ∫ ω, max (f ω - 1) 0 ∂Q := by
    have h := probTvDist_withDensity_eq_integral_posPart Q hf_meas measurable_const
      (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ zero_le_one) hf_int (integrable_const 1) hf1
      (by simp)
    rwa [← withDensity_ofReal_rnDeriv P Q hPQ, ← withDensity_ofReal_one Q] at h
  set S : Set α := {ω | 1 ≤ f ω}
  have hS : MeasurableSet S := measurableSet_le measurable_const hf_meas
  have hSc : {ω | f ω < 1} = Sᶜ := by ext ω; simp [S]
  have hpos_eq : ∫ ω, max (f ω - 1) 0 ∂Q = P.real S - Q.real S := by
    have hint : Integrable (fun ω ↦ max (f ω - 1) 0) Q :=
      (hf_int.sub (integrable_const 1)).sup (integrable_zero _ _ _)
    have hPS : P.real S = ∫ ω in S, f ω ∂Q := (Measure.setIntegral_toReal_rnDeriv hPQ S).symm
    rw [← integral_add_compl hS hint,
      setIntegral_congr_fun hS (fun ω hω ↦ max_eq_left (sub_nonneg.mpr hω)),
      setIntegral_congr_fun hS.compl
        (fun ω hω ↦ max_eq_right (sub_nonpos.mpr (le_of_not_ge hω))),
      integral_zero, add_zero, integral_sub hf_int.integrableOn (integrable_const 1).integrableOn,
      hPS]
    simp
  rw [hSc, probReal_compl_eq_one_sub hS, htv, hpos_eq]; ring

/-- Strong detection is achievable iff `probTvDist (P n) (Q n) → 1`. -/
theorem exists_achievesStrongDetection_iff
    (P Q : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)]
    (hPQ : ∀ n, P n ≪ Q n) :
    (∃ (T : ∀ n, Ω n → ℝ) (τ : ℕ → ℝ), (∀ n, Measurable (T n)) ∧
      AchievesStrongDetection P Q T τ) ↔
    Tendsto (fun n ↦ probTvDist (P n) (Q n)) atTop (𝓝 1) := by
  constructor
  · rintro ⟨T, τ, hT, hstrong⟩
    have h0 := squeeze_zero (fun n ↦ sub_nonneg.mpr (probTvDist_le_one (P n) (Q n)))
      (fun n ↦ one_sub_probTvDist_le_testingError (P n) (Q n) (hT n) (τ n)) hstrong
    simpa only [sub_sub_cancel, sub_zero] using h0.const_sub 1
  · intro htv
    refine ⟨fun n ω ↦ ((P n).rnDeriv (Q n) ω).toReal, fun _ ↦ 1,
      fun n ↦ ((P n).measurable_rnDeriv (Q n)).ennreal_toReal, ?_⟩
    rw [achievesStrongDetection_iff]
    simp_rw [testingError_likelihoodRatio_eq (P _) (Q _) (hPQ _)]
    simpa only [sub_self] using htv.const_sub 1

/-- Weak detection is achievable iff `∃ c > 0, ∀ᶠ n, c ≤ probTvDist (P n) (Q n)`. -/
theorem exists_achievesWeakDetection_iff
    (P Q : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)]
    (hPQ : ∀ n, P n ≪ Q n) :
    (∃ (T : ∀ n, Ω n → ℝ) (τ : ℕ → ℝ), (∀ n, Measurable (T n)) ∧
      AchievesWeakDetection P Q T τ) ↔
    ∃ c > 0, ∀ᶠ n in atTop, c ≤ probTvDist (P n) (Q n) := by
  constructor
  · rintro ⟨T, τ, hT, hweak⟩
    have hbdd_above : IsBoundedUnder (· ≤ ·) atTop
        (fun n ↦ (P n).real {ω | T n ω < τ n} + (Q n).real {ω | τ n ≤ T n ω}) :=
      isBoundedUnder_of ⟨2, fun n ↦ by
        have h1 : (P n).real {ω | T n ω < τ n} ≤ 1 := by
          simpa only [probReal_univ] using measureReal_mono (μ := P n) (Set.subset_univ _)
        have h2 : (Q n).real {ω | τ n ≤ T n ω} ≤ 1 := by
          simpa only [probReal_univ] using measureReal_mono (μ := Q n) (Set.subset_univ _)
        linarith⟩
    set L := limsup (fun n ↦ (P n).real {ω | T n ω < τ n} + (Q n).real {ω | τ n ≤ T n ω}) atTop
    set c := (1 - L) / 2
    have hL_lt : L < 1 := hweak
    have hc : 0 < c := by dsimp [c]; linarith
    have hev := eventually_lt_of_limsup_lt (by dsimp [c]; linarith : L < 1 - c) hbdd_above
    refine ⟨c, hc, hev.mono fun n hn ↦ ?_⟩
    linarith [one_sub_probTvDist_le_testingError (P n) (Q n) (hT n) (τ n)]
  · rintro ⟨c, hc, hev⟩
    refine ⟨fun n ω ↦ ((P n).rnDeriv (Q n) ω).toReal, fun _ ↦ 1,
      fun n ↦ ((P n).measurable_rnDeriv (Q n)).ennreal_toReal, ?_⟩
    rw [achievesWeakDetection_iff]
    simp_rw [testingError_likelihoodRatio_eq (P _) (Q _) (hPQ _)]
    have hle := limsup_le_of_le
      (isCoboundedUnder_le_of_le atTop (fun n ↦ sub_nonneg.mpr (probTvDist_le_one (P n) (Q n))))
      (hev.mono fun n hn ↦ by linarith : ∀ᶠ n in atTop, 1 - probTvDist (P n) (Q n) ≤ 1 - c)
    linarith

/-- Equivalent `liminf` characterization of weak detection. -/
theorem exists_achievesWeakDetection_iff_liminf_pos
    (P Q : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)]
    (hPQ : ∀ n, P n ≪ Q n) :
    (∃ (T : ∀ n, Ω n → ℝ) (τ : ℕ → ℝ), (∀ n, Measurable (T n)) ∧
      AchievesWeakDetection P Q T τ) ↔
    0 < liminf (fun n ↦ probTvDist (P n) (Q n)) atTop := by
  rw [exists_achievesWeakDetection_iff P Q hPQ]
  have hcob := isCoboundedUnder_ge_of_le atTop (fun n ↦ probTvDist_le_one (P n) (Q n))
  have hbdd : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ probTvDist (P n) (Q n)) :=
    isBoundedUnder_of ⟨0, fun n ↦ probTvDist_nonneg (P n) (Q n)⟩
  exact ⟨fun ⟨c, hc, hev⟩ ↦ hc.trans_le (le_liminf_of_le hcob hev),
    fun hpos ↦ ⟨_, half_pos hpos,
      (eventually_lt_of_lt_liminf (half_lt_self hpos) hbdd).mono fun _ h ↦ h.le⟩⟩

end Detection

/-! ### 3. Unconditional and Conditional Second-Moment Total-Variation Bounds -/

section SecondMomentBounds

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- **Cauchy–Schwarz second-moment TV bound** (eq. (1341)):
`probTvDist P Q ≤ (1 / 2) * √(E_Q[(dP/dQ)^2] - 1)`. -/
theorem probTvDist_le_half_sqrt_secondMoment_sub_one
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) (hL2 : Integrable (fun x ↦ (P.rnDeriv Q x).toReal ^ 2) Q) :
    probTvDist P Q ≤ (1 / 2 : ℝ) * √((∫ x, (P.rnDeriv Q x).toReal ^ 2 ∂Q) - 1) := by
  set L : α → ℝ := fun x ↦ (P.rnDeriv Q x).toReal
  have hL_meas : Measurable L := (P.measurable_rnDeriv Q).ennreal_toReal
  have hL_int : Integrable L Q := Measure.integrable_toReal_rnDeriv
  have hL1 : ∫ x, L x ∂Q = 1 := by rw [Measure.integral_toReal_rnDeriv hPQ, probReal_univ]
  have hL2' : Integrable (fun x ↦ L x ^ 2) Q := hL2
  have hsub2_int : Integrable (fun x ↦ (L x - 1) ^ 2) Q := by
    have heq : (fun x ↦ (L x - 1) ^ 2) = fun x ↦ L x ^ 2 - 2 * L x + 1 := by ext x; ring
    rw [heq]; exact (hL2'.sub (hL_int.const_mul 2)).add (integrable_const 1)
  have hsub2_eq : ∫ x, (L x - 1) ^ 2 ∂Q = (∫ x, L x ^ 2 ∂Q) - 1 := by
    have heq : (fun x ↦ (L x - 1) ^ 2) = fun x ↦ L x ^ 2 - 2 * L x + 1 := by ext x; ring
    have hsub_int : Integrable (fun x ↦ L x ^ 2 - 2 * L x) Q := hL2'.sub (hL_int.const_mul 2)
    rw [heq, integral_add hsub_int (integrable_const 1),
      integral_sub hL2' (hL_int.const_mul 2), integral_const_mul, hL1, integral_const,
      probReal_univ, smul_eq_mul]
    ring
  have htv : probTvDist P Q = (1 / 2 : ℝ) * ∫ x, |L x - 1| ∂Q := by
    have h := probTvDist_withDensity_eq_half_integral_abs_sub Q hL_meas measurable_const
      (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ zero_le_one) hL_int (integrable_const 1) hL1
      (by simp)
    rwa [← withDensity_ofReal_rnDeriv P Q hPQ, ← withDensity_ofReal_one Q] at h
  have hcs : (∫ x, |L x - 1| ∂Q) ^ 2 ≤ ∫ x, (L x - 1) ^ 2 ∂Q := by
    have hsq_nonneg : 0 ≤ ∫ x, (|L x - 1| - ∫ y, |L y - 1| ∂Q) ^ 2 ∂Q :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun x ↦ (|L x - 1| - ∫ y, |L y - 1| ∂Q) ^ 2) =
        fun x ↦ (L x - 1) ^ 2 - 2 * (∫ y, |L y - 1| ∂Q) * |L x - 1| +
          (∫ y, |L y - 1| ∂Q) ^ 2 := by ext x; rw [sub_sq, sq_abs]; ring
    have habs_int : Integrable (fun x ↦ |L x - 1|) Q := (hL_int.sub (integrable_const 1)).abs
    have hsub_abs : Integrable (fun x ↦ (L x - 1) ^ 2 - 2 * (∫ y, |L y - 1| ∂Q) * |L x - 1|) Q :=
      hsub2_int.sub (habs_int.const_mul _)
    rw [hexp, integral_add hsub_abs (integrable_const _),
      integral_sub hsub2_int (habs_int.const_mul _), integral_const_mul, integral_const,
      probReal_univ, smul_eq_mul, one_mul] at hsq_nonneg
    linarith
  rw [htv]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ∫ x, |L x - 1| ∂Q = √((∫ x, |L x - 1| ∂Q) ^ 2) :=
        (Real.sqrt_sq (integral_nonneg fun _ ↦ abs_nonneg _)).symm
    _ ≤ √(∫ x, (L x - 1) ^ 2 ∂Q) := Real.sqrt_le_sqrt hcs
    _ = √((∫ x, L x ^ 2 ∂Q) - 1) := by rw [hsub2_eq]

/-- **Bounded second-moment strong-detection impossibility bound** (eq. (1339)): if `P ≪ Q` and
`E_Q[(dP/dQ)^2] ≤ M` with `0 < M`, then `probTvDist P Q ≤ 1 - 1 / (4 * M)`. -/
theorem probTvDist_le_one_sub_inv_four_mul_secondMoment
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) (hL2 : Integrable (fun x ↦ (P.rnDeriv Q x).toReal ^ 2) Q)
    {M : ℝ} (hM_pos : 0 < M) (hM : ∫ x, (P.rnDeriv Q x).toReal ^ 2 ∂Q ≤ M) :
    probTvDist P Q ≤ 1 - 1 / (4 * M) := by
  set L : α → ℝ := fun x ↦ (P.rnDeriv Q x).toReal
  have hL_meas : Measurable L := (P.measurable_rnDeriv Q).ennreal_toReal
  have hL_nn : ∀ x, 0 ≤ L x := fun _ ↦ ENNReal.toReal_nonneg
  have hL_int : Integrable L Q := Measure.integrable_toReal_rnDeriv
  have hL1 : ∫ x, L x ∂Q = 1 := by rw [Measure.integral_toReal_rnDeriv hPQ, probReal_univ]
  have hL2' : Integrable (fun x ↦ L x ^ 2) Q := hL2
  have htv : probTvDist P Q = 1 - ∫ x, min (L x) 1 ∂Q := by
    have h := probTvDist_withDensity_eq_one_sub_integral_min Q hL_meas measurable_const hL_nn
      (fun _ ↦ zero_le_one) hL_int (integrable_const 1) hL1 (by simp)
    rwa [← withDensity_ofReal_rnDeriv P Q hPQ, ← withDensity_ofReal_one Q] at h
  have hM_ge1 : 1 ≤ M := by
    have h0 : 0 ≤ ∫ x, (L x - 1) ^ 2 ∂Q := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun x ↦ (L x - 1) ^ 2) = fun x ↦ L x ^ 2 - 2 * L x + 1 := by ext x; ring
    have hsub_int : Integrable (fun x ↦ L x ^ 2 - 2 * L x) Q := hL2'.sub (hL_int.const_mul 2)
    rw [hexp, integral_add hsub_int (integrable_const 1),
      integral_sub hL2' (hL_int.const_mul 2), integral_const_mul, hL1, integral_const,
      probReal_univ, smul_eq_mul] at h0
    linarith
  set A : Set α := {x | L x ≤ 2 * M}
  have hA : MeasurableSet A := measurableSet_le hL_meas measurable_const
  have htail : ∫ x in Aᶜ, L x ∂Q ≤ 1 / 2 := by
    calc ∫ x in Aᶜ, L x ∂Q
        ≤ ∫ x in Aᶜ, L x ^ 2 / (2 * M) ∂Q :=
          setIntegral_mono_on hL_int.integrableOn (hL2'.div_const _).integrableOn hA.compl
            fun x hx ↦ (le_div_iff₀ (by positivity)).mpr (by
              have hgt : 2 * M < L x := lt_of_not_ge (by simpa [A] using hx)
              nlinarith)
      _ ≤ ∫ x, L x ^ 2 / (2 * M) ∂Q :=
          setIntegral_le_integral (hL2'.div_const _)
            (ae_of_all _ fun _ ↦ div_nonneg (sq_nonneg _) (by positivity))
      _ = (∫ x, L x ^ 2 ∂Q) / (2 * M) := integral_div _ _
      _ ≤ M / (2 * M) := div_le_div_of_nonneg_right hM (by positivity)
      _ = 1 / 2 := by field_simp [hM_pos.ne']
  have hbody : 1 / 2 ≤ ∫ x in A, L x ∂Q := by linarith [integral_add_compl hA hL_int]
  have hmin_int : Integrable (fun x ↦ min (L x) 1) Q := hL_int.inf (integrable_const 1)
  have hmin_ge : 1 / (4 * M) ≤ ∫ x, min (L x) 1 ∂Q := by
    calc 1 / (4 * M) = (1 / 2) / (2 * M) := by ring
      _ ≤ (∫ x in A, L x ∂Q) / (2 * M) := div_le_div_of_nonneg_right hbody (by positivity)
      _ = ∫ x in A, L x / (2 * M) ∂Q := (integral_div _ _).symm
      _ ≤ ∫ x in A, min (L x) 1 ∂Q :=
          setIntegral_mono_on (hL_int.div_const _).integrableOn hmin_int.integrableOn hA
            fun x hx ↦ le_min ((div_le_iff₀ (by positivity)).mpr (by nlinarith [hL_nn x]))
              ((div_le_one (by positivity)).mpr hx)
      _ ≤ ∫ x, min (L x) 1 ∂Q :=
          setIntegral_le_integral hmin_int (ae_of_all _ fun x ↦ le_min (hL_nn x) zero_le_one)
  rw [htv]; linarith

/-- **Exact TV distance of a conditioned probability measure**:
`probTvDist μ (μ[|E]) = 1 - μ.real E` for `MeasurableSet E` with `μ E ≠ 0`. -/
theorem probTvDist_cond_eq_one_sub (μ : Measure α) [IsProbabilityMeasure μ]
    {E : Set α} (hE : MeasurableSet E) (hE0 : μ E ≠ 0) :
    probTvDist μ (μ[|E]) = 1 - μ.real E := by
  have hE_top : μ E ≠ ∞ := measure_ne_top μ E
  have hpos : 0 < μ.real E := ENNReal.toReal_pos hE0 hE_top
  let g : α → ℝ := E.indicator (fun _ ↦ (μ.real E)⁻¹)
  have hg_meas : Measurable g := measurable_const.indicator hE
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr hpos.le) x
  have hg_int : Integrable g μ := (integrable_const _).indicator hE
  have hg1 : ∫ x, g x ∂μ = 1 := by
    rw [integral_indicator hE, setIntegral_const, smul_eq_mul, mul_inv_cancel₀ hpos.ne']
  have hcond_eq : μ[|E] = μ.withDensity (fun x ↦ ENNReal.ofReal (g x)) := by
    ext s hs
    rw [cond_apply hE, withDensity_apply _ hs]
    have hfun : (fun x ↦ ENNReal.ofReal (g x)) = E.indicator (fun _ ↦ (μ E)⁻¹) := by
      ext x; by_cases hx : x ∈ E
      · simp only [g, Set.indicator_of_mem hx]
        rw [ENNReal.ofReal_inv_of_pos hpos, measureReal_def, ENNReal.ofReal_toReal hE_top]
      · simp [g, hx]
    rw [hfun, lintegral_indicator hE, setLIntegral_const, Measure.restrict_apply hE,
      Set.inter_comm, mul_comm]
  have htv : probTvDist μ (μ[|E]) = ∫ x, max (1 - g x) 0 ∂μ := by
    have h := probTvDist_withDensity_eq_integral_posPart μ measurable_const hg_meas
      (fun _ ↦ zero_le_one) hg_nn (integrable_const 1) hg_int (by simp) hg1
    rwa [← withDensity_ofReal_one μ, ← hcond_eq] at h
  have hle1 : μ.real E ≤ 1 := by
    simpa only [probReal_univ] using measureReal_mono (μ := μ) (Set.subset_univ E)
  have h1le : 1 ≤ (μ.real E)⁻¹ := (one_le_inv₀ hpos).mpr hle1
  have hint : Integrable (fun x ↦ max (1 - g x) 0) μ :=
    ((integrable_const 1).sub hg_int).sup (integrable_zero _ _ _)
  rw [htv, ← integral_add_compl hE hint,
    setIntegral_congr_fun hE (fun x hx ↦ by
      simp only [g, Set.indicator_of_mem hx]; exact max_eq_right (by linarith)),
    integral_zero, zero_add]
  have hcongr : ∫ x in Eᶜ, max (1 - g x) 0 ∂μ = ∫ _ in Eᶜ, (1 : ℝ) ∂μ :=
    setIntegral_congr_fun hE.compl fun x hx ↦ by
      simp only [g, Set.indicator_of_notMem hx, sub_zero, max_eq_left zero_le_one]
  rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, probReal_compl_eq_one_sub hE]

/-- **Data-processing TV bound for conditioned marginals** (eq. (3952)). -/
theorem probTvDist_marginal_cond_le_one_sub (μ : Measure α) [IsProbabilityMeasure μ]
    {f : α → β} (hf : Measurable f) {E : Set α} (hE : MeasurableSet E) (hE0 : μ E ≠ 0) :
    probTvDist (μ.map f) ((μ[|E]).map f) ≤ 1 - μ.real E :=
  (probTvDist_map_le hf μ (μ[|E])).trans_eq (probTvDist_cond_eq_one_sub μ hE hE0)

/-- **Conditional second-moment strong-detection impossibility** (eq. (3956)). -/
theorem conditional_secondMoment_strong_impossibility
    {Ω Γ : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Γ n)]
    (P_joint : ∀ n, Measure (Ω n × Γ n)) [∀ n, IsProbabilityMeasure (P_joint n)]
    (Q : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (Q n)]
    (E : ∀ n, Set (Ω n × Γ n)) (hE_meas : ∀ n, MeasurableSet (E n))
    (hE_lim : Tendsto (fun n ↦ (P_joint n).real (E n)) atTop (𝓝 1))
    {M : ℝ} (hM_pos : 0 < M)
    (hP'_ac : ∀ᶠ n in atTop, ((P_joint n)[|E n]).map Prod.fst ≪ Q n)
    (hP'_L2 : ∀ᶠ n in atTop,
      Integrable (fun x ↦ ((((P_joint n)[|E n]).map Prod.fst).rnDeriv (Q n) x).toReal ^ 2) (Q n))
    (hP'_bd : ∀ᶠ n in atTop,
      ∫ x, ((((P_joint n)[|E n]).map Prod.fst).rnDeriv (Q n) x).toReal ^ 2 ∂(Q n) ≤ M) :
    ∃ c > 0, ∀ᶠ n in atTop, probTvDist ((P_joint n).map Prod.fst) (Q n) ≤ 1 - c := by
  refine ⟨1 / (8 * M), by positivity, ?_⟩
  have h18_pos : 0 < 1 / (8 * M) := by positivity
  have hE_high := hE_lim.eventually (Ioi_mem_nhds (by linarith : 1 - 1 / (8 * M) < 1))
  have hE_pos := hE_lim.eventually (Ioi_mem_nhds zero_lt_one)
  filter_upwards [hE_high, hE_pos, hP'_ac, hP'_L2, hP'_bd] with n hhigh hpos hac hL2 hbd
  have hE0 : P_joint n (E n) ≠ 0 := fun h0 ↦ by simp [measureReal_def, h0] at hpos
  have _ : IsProbabilityMeasure ((P_joint n)[|E n]) := cond_isProbabilityMeasure hE0
  have _ : IsProbabilityMeasure (((P_joint n)[|E n]).map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have h1 := probTvDist_marginal_cond_le_one_sub (P_joint n) measurable_fst (hE_meas n) hE0
  have h2 := probTvDist_le_one_sub_inv_four_mul_secondMoment
    (((P_joint n)[|E n]).map Prod.fst) (Q n) hac hL2 hM_pos hbd
  have htri := probTvDist_triangle ((P_joint n).map Prod.fst)
    (((P_joint n)[|E n]).map Prod.fst) (Q n)
  have hdiff : 1 - (P_joint n).real (E n) ≤ 1 / (8 * M) := by linarith
  have h1' : probTvDist ((P_joint n).map Prod.fst) (((P_joint n)[|E n]).map Prod.fst) ≤
      1 / (8 * M) := h1.trans hdiff
  have hsum : probTvDist ((P_joint n).map Prod.fst) (((P_joint n)[|E n]).map Prod.fst) +
      probTvDist (((P_joint n)[|E n]).map Prod.fst) (Q n) ≤
      1 / (8 * M) + (1 - 1 / (4 * M)) := add_le_add h1' h2
  have heq : (1 : ℝ) / (8 * M) + (1 - 1 / (4 * M)) = 1 - 1 / (8 * M) := by ring
  exact htri.trans (hsum.trans_eq heq)

/-- **Conditional second-moment weak-detection impossibility** (eq. (3958)). -/
theorem conditional_secondMoment_weak_impossibility
    {Ω Γ : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Γ n)]
    (P_joint : ∀ n, Measure (Ω n × Γ n)) [∀ n, IsProbabilityMeasure (P_joint n)]
    (Q : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (Q n)]
    (E : ∀ n, Set (Ω n × Γ n)) (hE_meas : ∀ n, MeasurableSet (E n))
    (hE_lim : Tendsto (fun n ↦ (P_joint n).real (E n)) atTop (𝓝 1))
    (hP'_ac : ∀ᶠ n in atTop, ((P_joint n)[|E n]).map Prod.fst ≪ Q n)
    (hP'_L2 : ∀ᶠ n in atTop,
      Integrable (fun x ↦ ((((P_joint n)[|E n]).map Prod.fst).rnDeriv (Q n) x).toReal ^ 2) (Q n))
    (hP'_lim : Tendsto (fun n ↦
      ∫ x, ((((P_joint n)[|E n]).map Prod.fst).rnDeriv (Q n) x).toReal ^ 2 ∂(Q n))
      atTop (𝓝 1)) :
    Tendsto (fun n ↦ probTvDist ((P_joint n).map Prod.fst) (Q n)) atTop (𝓝 0) := by
  have hE_pos := hE_lim.eventually (Ioi_mem_nhds zero_lt_one)
  have hbound : ∀ᶠ n in atTop, probTvDist ((P_joint n).map Prod.fst) (Q n) ≤
      (1 - (P_joint n).real (E n)) + (1 / 2 : ℝ) *
        √((∫ x, ((((P_joint n)[|E n]).map Prod.fst).rnDeriv (Q n) x).toReal ^ 2 ∂(Q n)) - 1) := by
    filter_upwards [hE_pos, hP'_ac, hP'_L2] with n hpos hac hL2
    have hE0 : P_joint n (E n) ≠ 0 := fun h0 ↦ by simp [measureReal_def, h0] at hpos
    have _ : IsProbabilityMeasure ((P_joint n)[|E n]) := cond_isProbabilityMeasure hE0
    have _ : IsProbabilityMeasure (((P_joint n)[|E n]).map Prod.fst) :=
      (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
    linarith [probTvDist_marginal_cond_le_one_sub (P_joint n) measurable_fst (hE_meas n) hE0,
      probTvDist_le_half_sqrt_secondMoment_sub_one (((P_joint n)[|E n]).map Prod.fst) (Q n) hac hL2,
      probTvDist_triangle ((P_joint n).map Prod.fst) (((P_joint n)[|E n]).map Prod.fst) (Q n)]
  have h1 : Tendsto (fun n ↦ 1 - (P_joint n).real (E n)) atTop (𝓝 0) := by
    simpa only [sub_self] using hE_lim.const_sub 1
  have h2 : Tendsto (fun n ↦ (1 / 2 : ℝ) *
      √((∫ x, ((((P_joint n)[|E n]).map Prod.fst).rnDeriv (Q n) x).toReal ^ 2 ∂(Q n)) - 1))
      atTop (𝓝 0) := by
    have hsub : Tendsto (fun n ↦
        (∫ x, ((((P_joint n)[|E n]).map Prod.fst).rnDeriv (Q n) x).toReal ^ 2 ∂(Q n)) - 1)
        atTop (𝓝 0) := by simpa only [sub_self] using hP'_lim.sub_const 1
    simpa only [Real.sqrt_zero, mul_zero] using hsub.sqrt.const_mul (1 / 2 : ℝ)
  exact squeeze_zero' (Eventually.of_forall fun n ↦ probTvDist_nonneg _ _) hbound
    (by simpa only [add_zero] using h1.add h2)

end SecondMomentBounds

/-! ### 4. Planted-Model Density Transport and QAP Test Statistic -/

section DensityAndQAP

/-- Generic helper: reindexing an i.i.d. edge-pair measure `(OffDiagSym2 V → α × α)` along
`(A, B^π)` transports a single-edge density `L` to the product density
`∏ e, L (A_e) (B_{π(e)})`. -/
theorem pi_pair_map_withDensity {V α : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace α] {μ_edge : Measure α} [IsProbabilityMeasure μ_edge]
    {μ_pair : Measure (α × α)}
    {L : α → α → ℝ} (hL_meas : Measurable fun p : α × α ↦ L p.1 p.2)
    (hL_nn : ∀ a b, 0 ≤ L a b)
    (hdens : μ_pair = (μ_edge.prod μ_edge).withDensity (fun p ↦ ENNReal.ofReal (L p.1 p.2)))
    (π : Equiv.Perm V) :
    (Measure.pi fun _ : OffDiagSym2 V ↦ μ_pair).map
        (fun f : OffDiagSym2 V → α × α ↦
          (fun e ↦ (f e).1, fun e ↦ (f ((graphEdgePerm π)⁻¹ e)).2)) =
      ((Measure.pi fun _ : OffDiagSym2 V ↦ μ_edge).prod
        (Measure.pi fun _ : OffDiagSym2 V ↦ μ_edge)).withDensity
          (fun p ↦ ENNReal.ofReal (∏ e : OffDiagSym2 V, L (p.1 e) (p.2 (graphEdgePerm π e)))) := by
  let φ : (OffDiagSym2 V → α × α) ≃ᵐ ((OffDiagSym2 V → α) × (OffDiagSym2 V → α)) :=
    (MeasurableEquiv.arrowProdEquivProdArrow α α (OffDiagSym2 V)).trans
      ((MeasurableEquiv.refl _).prodCongr
        (MeasurableEquiv.piCongrLeft (fun _ : OffDiagSym2 V ↦ α) (graphEdgePerm π)))
  have hφ_apply : ∀ f : OffDiagSym2 V → α × α,
      φ f = (fun e ↦ (f e).1, fun e ↦ (f ((graphEdgePerm π)⁻¹ e)).2) := fun f ↦ by
    ext e
    · rfl
    · change (MeasurableEquiv.piCongrLeft (fun _ : OffDiagSym2 V ↦ α) (graphEdgePerm π))
        (fun e' ↦ (f e').2) e = (f ((graphEdgePerm π)⁻¹ e)).2
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]; rfl
  have hmp : MeasurePreserving φ
      (Measure.pi fun _ : OffDiagSym2 V ↦ μ_edge.prod μ_edge)
      ((Measure.pi fun _ : OffDiagSym2 V ↦ μ_edge).prod
        (Measure.pi fun _ : OffDiagSym2 V ↦ μ_edge)) :=
    ((MeasurePreserving.id _).prod
      (measurePreserving_piCongrLeft (fun _ : OffDiagSym2 V ↦ μ_edge) (graphEdgePerm π))).comp
      (measurePreserving_arrowProdEquivProdArrow α α (OffDiagSym2 V) (fun _ ↦ μ_edge)
        (fun _ ↦ μ_edge))
  have hpi : (Measure.pi fun _ : OffDiagSym2 V ↦ μ_pair) =
      (Measure.pi fun _ : OffDiagSym2 V ↦ μ_edge.prod μ_edge).withDensity
        (fun f ↦ ∏ e : OffDiagSym2 V, ENNReal.ofReal (L (f e).1 (f e).2)) := by
    have hsf : ∀ _ : OffDiagSym2 V, SigmaFinite (μ_edge.prod μ_edge) := fun _ ↦ inferInstance
    rw [show (fun _ : OffDiagSym2 V ↦ μ_pair) =
        (fun _ : OffDiagSym2 V ↦ (μ_edge.prod μ_edge).withDensity
          (fun p ↦ ENNReal.ofReal (L p.1 p.2))) from funext fun _ ↦ hdens]
    exact TauCeti.pi_withDensity (fun _ : OffDiagSym2 V ↦ μ_edge.prod μ_edge)
      (fun _ ↦ hL_meas.ennreal_ofReal)
  let g : (OffDiagSym2 V → α) × (OffDiagSym2 V → α) → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (∏ e : OffDiagSym2 V, L (p.1 e) (p.2 (graphEdgePerm π e)))
  have hg_meas : Measurable g :=
    (Finset.measurable_prod Finset.univ fun e _ ↦
      hL_meas.comp (((measurable_pi_apply e).comp measurable_fst).prodMk
        ((measurable_pi_apply (graphEdgePerm π e)).comp measurable_snd))).ennreal_ofReal
  have hcomp : (fun f : OffDiagSym2 V → α × α ↦
      ∏ e : OffDiagSym2 V, ENNReal.ofReal (L (f e).1 (f e).2)) = g ∘ φ := by
    ext f
    simp only [g, Function.comp_apply, hφ_apply]
    rw [ENNReal.ofReal_prod_of_nonneg (fun e _ ↦ hL_nn _ _)]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    have hinv : (graphEdgePerm π)⁻¹ (graphEdgePerm π e) = e :=
      Equiv.symm_apply_apply (graphEdgePerm π) e
    rw [hinv]
  rw [show (fun f : OffDiagSym2 V → α × α ↦
      (fun e ↦ (f e).1, fun e ↦ (f ((graphEdgePerm π)⁻¹ e)).2)) = (φ : _ → _) from
      (funext hφ_apply).symm, hpi, hcomp, Measure.map_withDensity_comp φ.measurable hg_meas,
    hmp.map_eq]

/-- Averaging `Q.withDensity (ofReal (f π ·))` over `π ~ uniformMeasure V` yields
`Q.withDensity (ofReal (∫ π, f π · ∂uniformMeasure V))`. -/
theorem bind_uniformMeasure_withDensity (V : Type*) {Ω : Type*} [Finite V]
    [MeasurableSpace Ω] [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    (Q : Measure Ω) {f : Equiv.Perm V → Ω → ℝ}
    (hf_meas : ∀ π, Measurable (f π)) (hf_nn : ∀ π ω, 0 ≤ f π ω) :
    (Equiv.Perm.uniformMeasure V).bind (fun π ↦ Q.withDensity (fun ω ↦ ENNReal.ofReal (f π ω))) =
      Q.withDensity (fun ω ↦ ENNReal.ofReal (∫ π, f π ω ∂Equiv.Perm.uniformMeasure V)) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  ext s hs
  rw [Measure.bind_apply hs (measurable_of_finite _).aemeasurable, withDensity_apply _ hs]
  simp_rw [withDensity_apply _ hs]
  rw [lintegral_fintype]
  simp_rw [Equiv.Perm.uniformMeasure_singleton]
  calc ∑ π : Equiv.Perm V, (∫⁻ ω in s, ENNReal.ofReal (f π ω) ∂Q) *
        ((Fintype.card V).factorial : ℝ≥0∞)⁻¹
      = ((Fintype.card V).factorial : ℝ≥0∞)⁻¹ *
          ∑ π : Equiv.Perm V, ∫⁻ ω in s, ENNReal.ofReal (f π ω) ∂Q := by
        rw [Finset.mul_sum]; congr 1; ext π; exact mul_comm _ _
    _ = ((Fintype.card V).factorial : ℝ≥0∞)⁻¹ *
          ∫⁻ ω in s, ∑ π : Equiv.Perm V, ENNReal.ofReal (f π ω) ∂Q := by
        rw [lintegral_finsetSum _ fun π _ ↦ (hf_meas π).ennreal_ofReal]
    _ = ∫⁻ ω in s, ((Fintype.card V).factorial : ℝ≥0∞)⁻¹ *
          ∑ π : Equiv.Perm V, ENNReal.ofReal (f π ω) ∂Q :=
        (lintegral_const_mul _ (Finset.measurable_sum _ fun π _ ↦ (hf_meas π).ennreal_ofReal)).symm
    _ = ∫⁻ ω in s, ENNReal.ofReal (∫ π, f π ω ∂Equiv.Perm.uniformMeasure V) ∂Q := by
        refine setLIntegral_congr_fun hs fun ω _ ↦ ?_
        rw [Equiv.Perm.integral_uniformMeasure, smul_eq_mul,
          ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
          ENNReal.ofReal_sum_of_nonneg (fun π _ ↦ hf_nn π ω),
          ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)),
          ENNReal.ofReal_natCast]

/-- Quadratic assignment problem (QAP) test statistic `T(A, B) = max_π ∑_e A_e B_{π(e)}`
(`eq:QAP_test`, `eq:generalized`). -/
noncomputable def qapStat (V : Type*) [Fintype V] [DecidableEq V]
    (A B : OffDiagSym2 V → ℝ) : ℝ :=
  ⨆ π : Equiv.Perm V, ∑ e : OffDiagSym2 V, A e * B (graphEdgePerm π e)

theorem qapStat_def (V : Type*) [Fintype V] [DecidableEq V] (A B : OffDiagSym2 V → ℝ) :
    qapStat V A B = ⨆ π : Equiv.Perm V, ∑ e : OffDiagSym2 V, A e * B (graphEdgePerm π e) := rfl

/-- `qapStat` is invariant under arbitrary relabelings of `A` and `B` (graph invariant). -/
theorem qapStat_relabelGraph {V : Type*} [Fintype V] [DecidableEq V]
    (σ₁ σ₂ : Equiv.Perm V) (A B : OffDiagSym2 V → ℝ) :
    qapStat V (relabelGraph σ₁ A) (relabelGraph σ₂ B) = qapStat V A B := by
  rw [qapStat_def, qapStat_def]
  refine Equiv.iSup_congr ((Equiv.mulRight σ₁⁻¹).trans (Equiv.mulLeft σ₂)) fun π ↦ ?_
  refine (Equiv.sum_comp (graphEdgePerm σ₁)
    (fun e ↦ A e * B (graphEdgePerm (σ₂ * (π * σ₁⁻¹)) e))).symm.trans ?_
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [relabelGraph_apply]; congr 2
  have h1 : graphEdgePerm (σ₂ * (π * σ₁⁻¹)) (graphEdgePerm σ₁ e) =
      (graphEdgePerm (σ₂ * (π * σ₁⁻¹)) * graphEdgePerm σ₁) e := rfl
  have h2 : graphEdgePerm σ₂ (graphEdgePerm π e) = (graphEdgePerm σ₂ * graphEdgePerm π) e := rfl
  rw [h1, h2, ← graphEdgePerm_mul, ← graphEdgePerm_mul, mul_assoc, mul_assoc, inv_mul_cancel,
    mul_one]

/-- Canonical measurable equivalence `(OffDiagSym2 V → Bool) ≃ᵐ SimpleGraph V`. -/
noncomputable def edgeIndicatorEquivSimpleGraph (V : Type*) [DecidableEq V] :
    (OffDiagSym2 V → Bool) ≃ᵐ SimpleGraph V where
  toFun A := SimpleGraph.fromEdgeSet {e : Sym2 V | ∃ h : ¬ e.IsDiag, A ⟨e, h⟩ = true}
  invFun G e := by classical exact decide (e.1 ∈ G.edgeSet)
  left_inv A := by
    classical
    ext ⟨e, he⟩
    induction e using Sym2.ind with | _ u v =>
    have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he
    simp [huv]
  right_inv G := by
    classical
    ext u v
    simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, decide_eq_true_iff,
      SimpleGraph.mem_edgeSet]
    exact ⟨fun ⟨⟨_, h⟩, _⟩ ↦ h,
      fun h ↦ ⟨⟨by simpa [Sym2.mk_isDiag_iff] using G.ne_of_adj h, h⟩, G.ne_of_adj h⟩⟩
  measurable_toFun := by
    rw [SimpleGraph.measurable_iff_adj]
    intro u v
    change Measurable fun A : OffDiagSym2 V → Bool ↦
      (SimpleGraph.fromEdgeSet {e : Sym2 V | ∃ h : ¬ e.IsDiag, A ⟨e, h⟩ = true}).Adj u v
    by_cases huv : u = v
    · subst huv
      simp only [SimpleGraph.fromEdgeSet_adj, ne_eq, not_true_eq_false, and_false]
      exact measurable_const
    · have hnd : ¬ (s(u, v) : Sym2 V).IsDiag := by simpa [Sym2.mk_isDiag_iff] using huv
      have hfn : (fun A : OffDiagSym2 V → Bool ↦
          (SimpleGraph.fromEdgeSet {e : Sym2 V | ∃ h : ¬ e.IsDiag, A ⟨e, h⟩ = true}).Adj u v) =
          fun A ↦ A ⟨s(u, v), hnd⟩ = true := by
        ext A; simp [SimpleGraph.fromEdgeSet_adj, huv, hnd]
      rw [hfn]
      intro S _
      let e0 : OffDiagSym2 V := ⟨s(u, v), hnd⟩
      have hpre : (fun A : OffDiagSym2 V → Bool ↦ A e0 = true) ⁻¹' S =
          (fun A : OffDiagSym2 V → Bool ↦ A e0) ⁻¹' {b : Bool | (b = true) ∈ S} := rfl
      rw [hpre]
      exact (measurable_pi_apply e0) MeasurableSpace.measurableSet_top
  measurable_invFun := by
    classical
    rw [measurable_pi_iff]
    rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ u v =>
    have hadj : Measurable (fun G : SimpleGraph V ↦ G.Adj u v) :=
      SimpleGraph.measurable_iff_adj.mp measurable_id u v
    have hm1 : MeasurableSet {G : SimpleGraph V | G.Adj u v} := by
      have hpre1 : {G : SimpleGraph V | G.Adj u v} =
          (fun G : SimpleGraph V ↦ G.Adj u v) ⁻¹' {True} := by ext G; simp
      rw [hpre1]; exact hadj (MeasurableSet.singleton True)
    have hfun : (fun G : SimpleGraph V ↦ decide (s(u, v) ∈ G.edgeSet)) =
        fun G ↦ if G.Adj u v then true else false := by
      ext G; by_cases h : G.Adj u v <;> simp [h]
    change Measurable (fun G : SimpleGraph V ↦ decide (s(u, v) ∈ G.edgeSet))
    rw [hfun]
    exact Measurable.ite hm1 measurable_const measurable_const

@[simp, grind =]
theorem edgeIndicatorEquivSimpleGraph_symm_apply_eq_true {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (e : OffDiagSym2 V) :
    (edgeIndicatorEquivSimpleGraph V).symm G e = true ↔ e.1 ∈ G.edgeSet := by
  classical
  simp [edgeIndicatorEquivSimpleGraph]

end DensityAndQAP

end Papers.arxiv_2008_10097
