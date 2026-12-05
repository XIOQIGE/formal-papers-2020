module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Gottesbüren, Michael Hamann, Sebastian
   Schlag, Dorothea Wagner, "Advanced Flow-Based Multilevel Hypergraph Partitioning",
   arXiv:2003.12110, https://arxiv.org/abs/2003.12110. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2003_12110.LawlerNetwork
import Mathlib.Tactic.Abel

/-!
# Direct Maximum Flows on Weighted Hypergraphs (`arXiv:2003.12110`, Section 4)

This module formalizes the direct weighted hypergraph flow representation, pushable flow formula,
skip optimization, unweighted pin-uniqueness, exact residual reachability equivalence with the
Lawler network, and the four-step hyperedge flow routing algorithm from Section 4
(`sec:flows_on_hypergraphs`, `main.tex:331-385`) of Gottesbüren, Hamann, Schlag, and Wagner,
*Advanced Flow-Based Multilevel Hypergraph Partitioning* (`arXiv:2003.12110`).

## Main definitions

- `posPart`, `negPart`: positive and negative parts `f̃(u, e)⁺ = max(f̃(u, e), 0)` and
  `f̃(u, e)⁻ = max(-f̃(u, e), 0)` (`main.tex:351`).
- `HypergraphFlow H ω S T`: direct weighted hypergraph flow storing only net pin flows
  `pinFlow : V → E → ℤ` (`main.tex:349-352`).
- `HypergraphFlow.edgeFlow`, `HypergraphFlow.val`, `HypergraphFlow.toLawlerFlow`, `ofLawlerFlow`,
  `IsCanonicalLawlerFlow`: hyperedge flow `f(e)`, flow value, and correspondence with Lawler
  network flows (`main.tex:352, 374-375`).
- `pushCap`: maximum pushable flow `c(e) - f(e) + f̃(u, e)⁻ + f̃(v, e)⁺` (`main.tex:353`).
- `HyperResStep`: direct hypergraph residual step relation (`main.tex:353-356, 380-383`).
- `RoutingState`, `routeStep1`–`routeStep4`, `routeFlow`: the four-step hyperedge flow routing
  procedure along `p₁, p₂, p₃, p₄` (`main.tex:364-375`, with repaired sign `f(e) := f(e) + Δ`
  in Step 4).
- `routeStep4Literal`, `routeFlowLiteral`: literal Step 4 wording from `main.tex:372` for
  counterexample verification.

## Main results

- `HypergraphFlow.edgeFlow_eq_sum_negPart`: `f(e) = ∑ u ∈ e, f̃(u, e)⁺ = ∑ u ∈ e, f̃(u, e)⁻`
  (`main.tex:352`).
- `ofLawlerFlow_toLawlerFlow`, `toLawlerFlow_ofLawlerFlow`, and `hypergraphFlow_maxFlow_eq_minCut`:
  exact bijection between `HypergraphFlow` and canonical Lawler flows, yielding hypergraph
  max-flow = min-cut directly on `HypergraphFlow`.
- `pushPinFlow_feasible_iff`: pushing `Δ ≥ 0` from `u` to `v ≠ u` via `e` respects `f'(e) ≤ c(e)`
  if and only if `Δ ≤ c(e) - f(e) + f̃(u, e)⁻ + f̃(v, e)⁺` (`main.tex:353`).
- `pushCap_pos_of_saturated_nonneg_iff`: skip rule when `c(e) - f(e) = 0` and `f̃(u, e) ≥ 0`
  (`main.tex:355`).
- `unweighted_card_pos_pinFlow_le_one` and `unweighted_card_neg_pinFlow_le_one`: unweighted
  hyperedges have at most one positive-flow pin and one negative-flow pin (`main.tex:357-358`).
- `pushCap_pos_iff_unrestricted_or_restricted` and
  `hyperResReachable_iff_lawler_positiveReachable`: exact reachability equivalence between the
  direct hypergraph residual graph and the Lawler residual network (`main.tex:353-356, 383`).
- `routeFlow_fe`, `routeFlow_preserves_invariant`, `routeFlow_lawler_steps_valid`:
  full correctness of the 4-step routing algorithm (`main.tex:364-375`).
- `routeFlowLiteral_counterexample` and `routeFlow_order_matters_witness`: counterexample to the
  literal Step 4 sign at `main.tex:372` and witness that step order matters (`main.tex:367`).
-/

public section

namespace Papers.arxiv_2003_12110

open Finset

/-! ### Positive and Negative Parts (`main.tex:351`) -/

section PosNegPart

/-- Net flow sent by a pin into a hyperedge: `z⁺ = max(z, 0)` (`main.tex:351`). -/
def posPart (z : ℤ) : ℤ := max z 0

/-- Net flow received by a pin from a hyperedge: `z⁻ = max(-z, 0)` (`main.tex:351`). -/
def negPart (z : ℤ) : ℤ := max (-z) 0

/-- Explicit formula `posPart z = max z 0`. -/
lemma posPart_eq_max (z : ℤ) : posPart z = max z 0 := by rfl

/-- Explicit formula `negPart z = max (-z) 0`. -/
lemma negPart_eq_max (z : ℤ) : negPart z = max (-z) 0 := by rfl

/-- `posPart z` is always nonnegative. -/
lemma posPart_nonneg (z : ℤ) : 0 ≤ posPart z := le_max_right z 0

/-- `negPart z` is always nonnegative. -/
lemma negPart_nonneg (z : ℤ) : 0 ≤ negPart z := le_max_right (-z) 0

@[simp]
lemma posPart_zero : posPart 0 = 0 := by simp [posPart]

@[simp]
lemma negPart_zero : negPart 0 = 0 := by simp [negPart]

/-- `posPart z - negPart z = z`. -/
lemma posPart_sub_negPart (z : ℤ) : posPart z - negPart z = z := by
  unfold posPart negPart; omega

/-- At least one of `posPart z` and `negPart z` vanishes. -/
lemma min_posPart_negPart (z : ℤ) : min (posPart z) (negPart z) = 0 := by
  unfold posPart negPart; omega

/-- `posPart z > 0 ↔ z > 0`. -/
lemma posPart_pos_iff (z : ℤ) : 0 < posPart z ↔ 0 < z := by
  unfold posPart; omega

/-- `negPart z > 0 ↔ z < 0`. -/
lemma negPart_pos_iff (z : ℤ) : 0 < negPart z ↔ z < 0 := by
  unfold negPart; omega

/-- `posPart (a - b) ≤ a` for nonnegative `a, b`. -/
lemma posPart_sub_le {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) : posPart (a - b) ≤ a := by
  unfold posPart; omega

/-- Change in `posPart` under increasing `z` by `Δ ≥ 0`. -/
lemma posPart_add_sub_posPart (z Δ : ℤ) (hΔ : 0 ≤ Δ) :
    posPart (z + Δ) - posPart z = max 0 (Δ - negPart z) := by
  unfold posPart negPart; omega

/-- Change in `posPart` under decreasing `z` by `Δ ≥ 0`. -/
lemma posPart_sub_sub_posPart (z Δ : ℤ) (hΔ : 0 ≤ Δ) :
    posPart (z - Δ) - posPart z = -min Δ (posPart z) := by
  unfold posPart; omega

end PosNegPart

/-! ### Direct Weighted Hypergraph Flows and Lawler Equivalence (`main.tex:349-358, 374-375`) -/

section DirectHypergraphFlow

universe u v

variable {V : Type u} {E : Type v}

/-- A direct *weighted hypergraph `S`-`T` flow* (`main.tex:349-352`) on `(H, ω)`, storing only a
signed net flow `pinFlow u e : ℤ` per pin `(u, e)`. Positive values indicate flow from `u` into
`e`; negative values indicate flow from `e` into `u`. -/
@[ext]
structure HypergraphFlow (H : MultiHypergraph V E) (ω : E → ℕ) (S T : Finset V) where
  /-- Net flow `f̃(u, e)` that vertex `u` sends into hyperedge `e`. -/
  pinFlow : V → E → ℤ
  /-- Pin flow vanishes outside active pins `(u, e)`. -/
  pinFlow_eq_zero_of_notMem : ∀ u e, (e ∉ H.edges ∨ u ∉ H.inc e) → pinFlow u e = 0
  /-- Hyperedge flow conservation: net flow entering each hyperedge sums to `0`. -/
  edge_conserve : ∀ e ∈ H.edges, ∑ u ∈ H.inc e, pinFlow u e = 0
  /-- Vertex flow conservation at every non-terminal vertex. -/
  vert_conserve : ∀ u ∈ H.verts, u ∉ S → u ∉ T → ∑ e ∈ H.edges, pinFlow u e = 0
  /-- Every source terminal has nonnegative net outflow. -/
  source_out_nonneg : ∀ s ∈ S, 0 ≤ ∑ e ∈ H.edges, pinFlow s e
  /-- Every target terminal has nonnegative net inflow (nonpositive net outflow). -/
  target_in_nonneg : ∀ t ∈ T, ∑ e ∈ H.edges, pinFlow t e ≤ 0
  /-- Hyperedge capacity constraint `f(e) = ∑ u ∈ e, f̃(u, e)⁺ ≤ ω(e)`. -/
  edgeFlow_le_cap : ∀ e ∈ H.edges, ∑ u ∈ H.inc e, posPart (pinFlow u e) ≤ (ω e : ℤ)

namespace HypergraphFlow

/-- Total flow `f(e) = ∑ u ∈ e, f̃(u, e)⁺` traversing hyperedge `e` (`main.tex:352`). -/
def edgeFlow {H : MultiHypergraph V E} {ω : E → ℕ} {S T : Finset V}
    (f : HypergraphFlow H ω S T) (e : E) : ℤ :=
  ∑ u ∈ H.inc e, posPart (f.pinFlow u e)

/-- Explicit sum formula for `HypergraphFlow.edgeFlow`. -/
lemma edgeFlow_eq_sum {H : MultiHypergraph V E} {ω : E → ℕ} {S T : Finset V}
    (f : HypergraphFlow H ω S T) (e : E) :
    f.edgeFlow e = ∑ u ∈ H.inc e, posPart (f.pinFlow u e) := by rfl

/-- `edgeFlow f e` is nonnegative. -/
lemma edgeFlow_nonneg {H : MultiHypergraph V E} {ω : E → ℕ} {S T : Finset V}
    (f : HypergraphFlow H ω S T) (e : E) : 0 ≤ f.edgeFlow e :=
  Finset.sum_nonneg fun _ _ ↦ posPart_nonneg _

/-- `edgeFlow f e` is bounded by `ω e` for every `e ∈ H.edges`. -/
lemma edgeFlow_le {H : MultiHypergraph V E} {ω : E → ℕ} {S T : Finset V}
    (f : HypergraphFlow H ω S T) {e : E} (he : e ∈ H.edges) : f.edgeFlow e ≤ (ω e : ℤ) :=
  f.edgeFlow_le_cap e he

/-- **Hyperedge flow identity (`main.tex:352`)**: `f(e) = ∑ u ∈ e, f̃(u, e)⁺ = ∑ u ∈ e, f̃(u, e)⁻`.
-/
theorem edgeFlow_eq_sum_negPart {H : MultiHypergraph V E} {ω : E → ℕ} {S T : Finset V}
    (f : HypergraphFlow H ω S T) {e : E} (he : e ∈ H.edges) :
    f.edgeFlow e = ∑ u ∈ H.inc e, negPart (f.pinFlow u e) := by
  have hsub : f.edgeFlow e - ∑ u ∈ H.inc e, negPart (f.pinFlow u e) = 0 := by
    rw [edgeFlow, ← Finset.sum_sub_distrib]
    have hcongr : ∑ u ∈ H.inc e, (posPart (f.pinFlow u e) - negPart (f.pinFlow u e)) =
        ∑ u ∈ H.inc e, f.pinFlow u e :=
      Finset.sum_congr rfl fun u _ ↦ posPart_sub_negPart _
    rw [hcongr, f.edge_conserve e he]
  omega

/-- Value of a direct hypergraph `S`-`T` flow: total net inflow into `T`. -/
def val {H : MultiHypergraph V E} {ω : E → ℕ} {S T : Finset V}
    (f : HypergraphFlow H ω S T) : ℤ :=
  ∑ t ∈ T, -(∑ e ∈ H.edges, f.pinFlow t e)

/-- Explicit sum formula for `HypergraphFlow.val`. -/
lemma val_eq_sum {H : MultiHypergraph V E} {ω : E → ℕ} {S T : Finset V}
    (f : HypergraphFlow H ω S T) :
    f.val = ∑ t ∈ T, -(∑ e ∈ H.edges, f.pinFlow t e) := by rfl

/-- A hypergraph flow is *maximum* if no hypergraph flow for the same `(H, ω, S, T)` has larger
value. -/
def IsMaximum {H : MultiHypergraph V E} {ω : E → ℕ} {S T : Finset V}
    (f : HypergraphFlow H ω S T) : Prop :=
  ∀ g : HypergraphFlow H ω S T, g.val ≤ f.val

/-- Characterization of `HypergraphFlow.IsMaximum`. -/
lemma isMaximum_iff {H : MultiHypergraph V E} {ω : E → ℕ} {S T : Finset V}
    (f : HypergraphFlow H ω S T) :
    f.IsMaximum ↔ ∀ g : HypergraphFlow H ω S T, g.val ≤ f.val := by rfl

/-- **Unweighted positive-pin uniqueness (`main.tex:357`)**:
for an unweighted hyperedge (`ω e = 1`), at most one pin `v ∈ e` has `f̃(v, e) > 0`. -/
theorem unweighted_card_pos_pinFlow_le_one {H : MultiHypergraph V E} {ω : E → ℕ} {S T : Finset V}
    (f : HypergraphFlow H ω S T) {e : E} (he : e ∈ H.edges) (hω : ω e = 1) :
    #((H.inc e).filter fun v ↦ 0 < f.pinFlow v e) ≤ 1 := by
  have hle1 : ∑ u ∈ H.inc e, posPart (f.pinFlow u e) ≤ 1 := by
    simpa [hω] using f.edgeFlow_le_cap e he
  have hsub : ∑ u ∈ (H.inc e).filter fun v ↦ 0 < f.pinFlow v e, (1 : ℤ) ≤
      ∑ u ∈ H.inc e, posPart (f.pinFlow u e) := by
    calc ∑ u ∈ (H.inc e).filter fun v ↦ 0 < f.pinFlow v e, (1 : ℤ)
        ≤ ∑ u ∈ (H.inc e).filter fun v ↦ 0 < f.pinFlow v e, posPart (f.pinFlow u e) :=
          Finset.sum_le_sum fun u hu ↦ by
            have hpos := (Finset.mem_filter.mp hu).2
            unfold posPart; omega
      _ ≤ ∑ u ∈ H.inc e, posPart (f.pinFlow u e) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun u _ _ ↦ posPart_nonneg _
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsub
  omega

/-- **Unweighted negative-pin uniqueness (`main.tex:358`)**:
for an unweighted hyperedge (`ω e = 1`), at most one pin `v ∈ e` has `f̃(v, e) < 0`. -/
theorem unweighted_card_neg_pinFlow_le_one {H : MultiHypergraph V E} {ω : E → ℕ} {S T : Finset V}
    (f : HypergraphFlow H ω S T) {e : E} (he : e ∈ H.edges) (hω : ω e = 1) :
    #((H.inc e).filter fun v ↦ f.pinFlow v e < 0) ≤ 1 := by
  have hle1 : ∑ u ∈ H.inc e, negPart (f.pinFlow u e) ≤ 1 := by
    rw [← f.edgeFlow_eq_sum_negPart he]
    simpa [hω] using f.edgeFlow_le he
  have hsub : ∑ u ∈ (H.inc e).filter fun v ↦ f.pinFlow v e < 0, (1 : ℤ) ≤
      ∑ u ∈ H.inc e, negPart (f.pinFlow u e) := by
    calc ∑ u ∈ (H.inc e).filter fun v ↦ f.pinFlow v e < 0, (1 : ℤ)
        ≤ ∑ u ∈ (H.inc e).filter fun v ↦ f.pinFlow v e < 0, negPart (f.pinFlow u e) :=
          Finset.sum_le_sum fun u hu ↦ by
            have hneg := (Finset.mem_filter.mp hu).2
            unfold negPart; omega
      _ ≤ ∑ u ∈ H.inc e, negPart (f.pinFlow u e) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun u _ _ ↦ negPart_nonneg _
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsub
  omega

end HypergraphFlow

section LawlerEquivalence

variable [DecidableEq V] [DecidableEq E]

/-- A Lawler network flow is *canonical* (pin-cycle-free) if no pin simultaneously carries positive
flow both into `e_i` and out of `e_o`. -/
def IsCanonicalLawlerFlow {H : MultiHypergraph V E} {ω : E → ℕ} {S T : Finset V}
    (f : TauCeti.SetFlow (lawlerCap H ω) (lawlerVertSet H S) (lawlerVertSet H T)) : Prop :=
  ∀ (u : H.verts) (e : H.edges) (hu : u.1 ∈ H.inc e.1),
    min (f.toFun (.extIn u e hu)) (f.toFun (.extOut e u hu)) = 0

omit [DecidableEq E] in
private lemma sum_verts_ite_inc_eq {H : MultiHypergraph V E} (e : H.edges) (g : V → ℤ) :
    (∑ u : H.verts, if u.1 ∈ H.inc e.1 then g u.1 else 0) = ∑ u ∈ H.inc e.1, g u := by
  rw [Finset.sum_coe_sort H.verts (fun u ↦ if u ∈ H.inc e.1 then g u else 0)]
  rw [← Finset.sum_filter]
  congr 1
  ext u
  simp only [Finset.mem_filter, and_iff_right_iff_imp]
  exact fun hu ↦ H.inc_subset_verts e.2 hu

omit [DecidableEq E] in
private lemma sum_verts_dite_inc_eq {H : MultiHypergraph V E} (e : H.edges)
    (g : ∀ u : H.verts, u.1 ∈ H.inc e.1 → ℤ) :
    (∑ u : H.verts, if hinc : u.1 ∈ H.inc e.1 then g u hinc else 0) =
      ∑ u ∈ H.inc e.1, if hu : u ∈ H.verts then
        if hinc : u ∈ H.inc e.1 then g ⟨u, hu⟩ hinc else 0 else 0 := by
  let f : V → ℤ := fun x ↦ if hu : x ∈ H.verts then
    if hinc : x ∈ H.inc e.1 then g ⟨x, hu⟩ hinc else 0 else 0
  have h1 : (∑ u : H.verts, if hinc : u.1 ∈ H.inc e.1 then g u hinc else 0) =
      ∑ u : H.verts, f u.1 :=
    Finset.sum_congr rfl fun u _ ↦ by simp only [f, u.2, ↓reduceDIte]
  rw [h1, Finset.sum_coe_sort H.verts f]
  symm
  refine Finset.sum_subset (H.inc_subset_verts e.2) fun u huV huNot ↦ ?_
  simp [huV, huNot]

private lemma lawlerVertSet_eq_image {H : MultiHypergraph V E} (T : Finset V) :
    lawlerVertSet H T = (H.toSubFinset T).image LawlerNode.vert := by
  ext x
  simp only [mem_lawlerVertSet_iff, Finset.mem_image, MultiHypergraph.mem_toSubFinset_iff]
  exact ⟨fun ⟨u, hu, hx⟩ ↦ ⟨u, hu, hx.symm⟩, fun ⟨u, hu, hx⟩ ↦ ⟨u, hu, hx.symm⟩⟩

/-- Underlying Lawler arrow assignment of a direct hypergraph flow `f`:
`(u, e_i) ↦ f̃(u, e)⁺`, `(e_o, u) ↦ f̃(u, e)⁻`, `(e_i, e_o) ↦ f(e)`. -/
def HypergraphFlow.toLawlerAssign {H : MultiHypergraph V E} {ω : E → ℕ} {S T : Finset V}
    (f : HypergraphFlow H ω S T) : TauCeti.Assignment (LawlerHom H) ℤ
  | _, _, .extIn u e _ => posPart (f.pinFlow u.1 e.1)
  | _, _, .extOut e u _ => negPart (f.pinFlow u.1 e.1)
  | _, _, .bridge e => f.edgeFlow e.1

private lemma excessAt_toLawlerAssign_vert {H : MultiHypergraph V E} {ω : E → ℕ} {S T : Finset V}
    (f : HypergraphFlow H ω S T) (u : H.verts) :
    TauCeti.excessAt f.toLawlerAssign (.vert u) = -(∑ e ∈ H.edges, f.pinFlow u.1 e) := by
  rw [excessAt_vert]
  have h1 : (∑ e : H.edges, if hu : u.1 ∈ H.inc e.1 then
        f.toLawlerAssign (.extOut e u hu) else 0) =
      ∑ e ∈ H.edges, negPart (f.pinFlow u.1 e) := by
    rw [← Finset.sum_coe_sort H.edges]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hu : u.1 ∈ H.inc e.1
    · simp [hu, HypergraphFlow.toLawlerAssign]
    · simp [hu, f.pinFlow_eq_zero_of_notMem u.1 e.1 (Or.inr hu)]
  have h2 : (∑ e : H.edges, if hu : u.1 ∈ H.inc e.1 then
        f.toLawlerAssign (.extIn u e hu) else 0) =
      ∑ e ∈ H.edges, posPart (f.pinFlow u.1 e) := by
    rw [← Finset.sum_coe_sort H.edges]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hu : u.1 ∈ H.inc e.1
    · simp [hu, HypergraphFlow.toLawlerAssign]
    · simp [hu, f.pinFlow_eq_zero_of_notMem u.1 e.1 (Or.inr hu)]
  rw [h1, h2, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have := posPart_sub_negPart (f.pinFlow u.1 e)
  omega

/-- Embed a direct hypergraph flow `f` into the Lawler flow network (`main.tex:349-352, 374-375`).
-/
def HypergraphFlow.toLawlerFlow {H : MultiHypergraph V E} {ω : E → ℕ} {S T : Finset V}
    (f : HypergraphFlow H ω S T) :
    TauCeti.SetFlow (lawlerCap H ω) (lawlerVertSet H S) (lawlerVertSet H T) where
  toFun := f.toLawlerAssign
  mem_Icc := ⟨fun x y a ↦ by
      cases a with
      | extIn u e _ => exact posPart_nonneg _
      | extOut e u _ => exact negPart_nonneg _
      | bridge e => exact f.edgeFlow_nonneg e.1,
    fun x y a ↦ by
      cases a with
      | extIn u e hu =>
        rw [lawlerCap_extInArrow]
        have hle : posPart (f.pinFlow u.1 e.1) ≤ f.edgeFlow e.1 :=
          Finset.single_le_sum (fun w _ ↦ posPart_nonneg _) hu
        exact (hle.trans (f.edgeFlow_le e.2)).trans (weight_lt_extCap H ω e.2).le
      | extOut e u hu =>
        rw [lawlerCap_extOutArrow]
        have hle : negPart (f.pinFlow u.1 e.1) ≤ ∑ w ∈ H.inc e.1, negPart (f.pinFlow w e.1) :=
          Finset.single_le_sum (fun w _ ↦ negPart_nonneg _) hu
        rw [← f.edgeFlow_eq_sum_negPart e.2] at hle
        exact (hle.trans (f.edgeFlow_le e.2)).trans (weight_lt_extCap H ω e.2).le
      | bridge e =>
        rw [lawlerCap_bridgeArrow]
        exact f.edgeFlow_le e.2⟩
  conserve x hxS hxT := by
    cases x with
    | vert u =>
      rw [excessAt_toLawlerAssign_vert]
      have huS : u.1 ∉ S := fun h ↦ hxS (vert_mem_lawlerVertSet_iff.mpr h)
      have huT : u.1 ∉ T := fun h ↦ hxT (vert_mem_lawlerVertSet_iff.mpr h)
      rw [f.vert_conserve u.1 u.2 huS huT, neg_zero]
    | inNode e =>
      rw [excessAt_inNode]
      have hsum : (∑ u : H.verts, if hu : u.1 ∈ H.inc e.1 then
            f.toLawlerAssign (.extIn u e hu) else 0) = f.edgeFlow e.1 := by
        simpa [HypergraphFlow.toLawlerAssign, HypergraphFlow.edgeFlow] using
          sum_verts_ite_inc_eq e (fun u ↦ posPart (f.pinFlow u e.1))
      rw [hsum]
      simp [HypergraphFlow.toLawlerAssign]
    | outNode e =>
      rw [excessAt_outNode]
      have hsum : (∑ u : H.verts, if hu : u.1 ∈ H.inc e.1 then
            f.toLawlerAssign (.extOut e u hu) else 0) =
          ∑ u ∈ H.inc e.1, negPart (f.pinFlow u e.1) := by
        simpa [HypergraphFlow.toLawlerAssign] using
          sum_verts_ite_inc_eq e (fun u ↦ negPart (f.pinFlow u e.1))
      rw [hsum, ← f.edgeFlow_eq_sum_negPart e.2]
      simp [HypergraphFlow.toLawlerAssign]
  excessAt_nonpos x hxS := by
    obtain ⟨u, huS, rfl⟩ := mem_lawlerVertSet_iff.mp hxS
    rw [excessAt_toLawlerAssign_vert]
    exact neg_nonpos.mpr (f.source_out_nonneg u.1 huS)
  excessAt_nonneg x hxT := by
    obtain ⟨u, huT, rfl⟩ := mem_lawlerVertSet_iff.mp hxT
    rw [excessAt_toLawlerAssign_vert]
    exact neg_nonneg.mpr (f.target_in_nonneg u.1 huT)

/-- Value on an external in-arrow of `f.toLawlerFlow` is `posPart (f.pinFlow u e)`. -/
@[simp]
lemma toLawlerFlow_extIn {H : MultiHypergraph V E} {ω : E → ℕ} {S T : Finset V}
    (f : HypergraphFlow H ω S T) (u : H.verts) (e : H.edges) (hu : u.1 ∈ H.inc e.1) :
    f.toLawlerFlow.toFun (.extIn u e hu) = posPart (f.pinFlow u.1 e.1) := by rfl

/-- Value on an external out-arrow of `f.toLawlerFlow` is `negPart (f.pinFlow u e)`. -/
@[simp]
lemma toLawlerFlow_extOut {H : MultiHypergraph V E} {ω : E → ℕ} {S T : Finset V}
    (f : HypergraphFlow H ω S T) (e : H.edges) (u : H.verts) (hu : u.1 ∈ H.inc e.1) :
    f.toLawlerFlow.toFun (.extOut e u hu) = negPart (f.pinFlow u.1 e.1) := by rfl

/-- Value on a bridge arrow of `f.toLawlerFlow` is `f.edgeFlow e`. -/
@[simp]
lemma toLawlerFlow_bridge {H : MultiHypergraph V E} {ω : E → ℕ} {S T : Finset V}
    (f : HypergraphFlow H ω S T) (e : H.edges) :
    f.toLawlerFlow.toFun (.bridge e) = f.edgeFlow e.1 := by rfl

/-- Every Lawler flow coming from a `HypergraphFlow` is canonical (pin-cycle-free). -/
theorem isCanonical_toLawlerFlow {H : MultiHypergraph V E} {ω : E → ℕ} {S T : Finset V}
    (f : HypergraphFlow H ω S T) : IsCanonicalLawlerFlow f.toLawlerFlow := fun u e hu ↦ by
  simp [min_posPart_negPart]

/-- `HypergraphFlow.toLawlerFlow` preserves the flow value. -/
theorem val_toLawlerFlow {H : MultiHypergraph V E} {ω : E → ℕ} {S T : Finset V}
    (f : HypergraphFlow H ω S T) : f.toLawlerFlow.val = f.val := by
  rw [TauCeti.SetFlow.val_def, HypergraphFlow.val,
    Finset.sum_congr (lawlerVertSet_eq_image T) (fun _ _ ↦ rfl)]
  rw [Finset.sum_image (fun _ _ _ _ h ↦ by cases h; rfl)]
  have h1 : ∑ u ∈ H.toSubFinset T, TauCeti.excessAt f.toLawlerFlow.toFun (.vert u) =
      ∑ u ∈ H.toSubFinset T, -(∑ e ∈ H.edges, f.pinFlow u.1 e) :=
    Finset.sum_congr rfl fun u _ ↦ excessAt_toLawlerAssign_vert f u
  rw [h1]
  have h2 : ∑ u ∈ H.toSubFinset T, -(∑ e ∈ H.edges, f.pinFlow u.1 e) =
      ∑ t ∈ H.verts ∩ T, -(∑ e ∈ H.edges, f.pinFlow t e) := by
    have heq : (H.toSubFinset T).map (Function.Embedding.subtype fun v ↦ v ∈ H.verts) =
        H.verts ∩ T := by
      ext v; simp [Finset.mem_map, MultiHypergraph.mem_toSubFinset_iff, and_comm]
    rw [← heq, Finset.sum_map]
    rfl
  rw [h2]
  refine Finset.sum_subset Finset.inter_subset_right fun t htT htNot ↦ ?_
  have htV : t ∉ H.verts := fun h ↦ htNot (Finset.mem_inter.mpr ⟨h, htT⟩)
  rw [neg_eq_zero]
  refine Finset.sum_eq_zero fun e he ↦ f.pinFlow_eq_zero_of_notMem t e (Or.inr fun hinc ↦
    htV (H.inc_subset_verts he hinc))

/-- Extract a direct `HypergraphFlow` from any Lawler `SetFlow` by taking net pin flow
`f̃(u, e) = f(u, e_i) - f(e_o, u)`. -/
def ofLawlerFlow {H : MultiHypergraph V E} {ω : E → ℕ} {S T : Finset V}
    (f : TauCeti.SetFlow (lawlerCap H ω) (lawlerVertSet H S) (lawlerVertSet H T)) :
    HypergraphFlow H ω S T where
  pinFlow u e :=
    if hu : u ∈ H.verts then
      if he : e ∈ H.edges then
        if hinc : u ∈ H.inc e then
          f.toFun (.extIn ⟨u, hu⟩ ⟨e, he⟩ hinc) - f.toFun (.extOut ⟨e, he⟩ ⟨u, hu⟩ hinc)
        else 0
      else 0
    else 0
  pinFlow_eq_zero_of_notMem u e h := by
    rcases h with he | hu
    · split_ifs <;> simp_all
    · split_ifs <;> simp_all
  edge_conserve e he := by
    have hsum : (∑ u ∈ H.inc e,
        if hu : u ∈ H.verts then
          if he' : e ∈ H.edges then
            if hinc : u ∈ H.inc e then
              f.toFun (.extIn ⟨u, hu⟩ ⟨e, he'⟩ hinc) - f.toFun (.extOut ⟨e, he'⟩ ⟨u, hu⟩ hinc)
            else 0
          else 0
        else 0) =
      (∑ u : H.verts, if hinc : u.1 ∈ H.inc e then
          f.toFun (.extIn u ⟨e, he⟩ hinc) else 0) -
        ∑ u : H.verts, if hinc : u.1 ∈ H.inc e then
          f.toFun (.extOut ⟨e, he⟩ u hinc) else 0 := by
      rw [sum_verts_dite_inc_eq ⟨e, he⟩ (fun u hinc ↦ f.toFun (.extIn u ⟨e, he⟩ hinc)),
        sum_verts_dite_inc_eq ⟨e, he⟩ (fun u hinc ↦ f.toFun (.extOut ⟨e, he⟩ u hinc)),
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u huInc ↦ ?_
      have huV := H.inc_subset_verts he huInc
      simp [huV, he, huInc]
    rw [hsum, lawlerFlow_sum_extIn_eq_bridge f ⟨e, he⟩, lawlerFlow_sum_extOut_eq_bridge f ⟨e, he⟩,
      sub_self]
  vert_conserve u huV huS huT := by
    have hsum : (∑ e ∈ H.edges,
        if hu : u ∈ H.verts then
          if he : e ∈ H.edges then
            if hinc : u ∈ H.inc e then
              f.toFun (.extIn ⟨u, hu⟩ ⟨e, he⟩ hinc) - f.toFun (.extOut ⟨e, he⟩ ⟨u, hu⟩ hinc)
            else 0
          else 0
        else 0) = -TauCeti.excessAt f.toFun (.vert ⟨u, huV⟩) := by
      rw [excessAt_vert, neg_sub, ← Finset.sum_sub_distrib, ← Finset.sum_coe_sort H.edges]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases hinc : u ∈ H.inc e.1
      · simp [huV, e.2, hinc]
      · simp [huV, e.2, hinc]
    rw [hsum, f.conserve (.vert ⟨u, huV⟩) (by simp [huS]) (by simp [huT]), neg_zero]
  source_out_nonneg s hsS := by
    by_cases hsV : s ∈ H.verts
    · have hsum : (∑ e ∈ H.edges,
          if hu : s ∈ H.verts then
            if he : e ∈ H.edges then
              if hinc : s ∈ H.inc e then
                f.toFun (.extIn ⟨s, hu⟩ ⟨e, he⟩ hinc) - f.toFun (.extOut ⟨e, he⟩ ⟨s, hu⟩ hinc)
              else 0
            else 0
          else 0) = -TauCeti.excessAt f.toFun (.vert ⟨s, hsV⟩) := by
        rw [excessAt_vert, neg_sub, ← Finset.sum_sub_distrib, ← Finset.sum_coe_sort H.edges]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        by_cases hinc : s ∈ H.inc e.1
        · simp [hsV, e.2, hinc]
        · simp [hsV, e.2, hinc]
      rw [hsum]
      exact neg_nonneg.mpr (f.excessAt_nonpos (.vert ⟨s, hsV⟩) (vert_mem_lawlerVertSet_iff.mpr hsS))
    · simp [hsV]
  target_in_nonneg t htT := by
    by_cases htV : t ∈ H.verts
    · have hsum : (∑ e ∈ H.edges,
          if hu : t ∈ H.verts then
            if he : e ∈ H.edges then
              if hinc : t ∈ H.inc e then
                f.toFun (.extIn ⟨t, hu⟩ ⟨e, he⟩ hinc) - f.toFun (.extOut ⟨e, he⟩ ⟨t, hu⟩ hinc)
              else 0
            else 0
          else 0) = -TauCeti.excessAt f.toFun (.vert ⟨t, htV⟩) := by
        rw [excessAt_vert, neg_sub, ← Finset.sum_sub_distrib, ← Finset.sum_coe_sort H.edges]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        by_cases hinc : t ∈ H.inc e.1
        · simp [htV, e.2, hinc]
        · simp [htV, e.2, hinc]
      rw [hsum]
      exact neg_nonpos.mpr (f.excessAt_nonneg (.vert ⟨t, htV⟩) (vert_mem_lawlerVertSet_iff.mpr htT))
    · simp [htV]
  edgeFlow_le_cap e he := by
    have hle : (∑ u ∈ H.inc e, posPart (
        if hu : u ∈ H.verts then
          if he' : e ∈ H.edges then
            if hinc : u ∈ H.inc e then
              f.toFun (.extIn ⟨u, hu⟩ ⟨e, he'⟩ hinc) - f.toFun (.extOut ⟨e, he'⟩ ⟨u, hu⟩ hinc)
            else 0
          else 0
        else 0)) ≤
      ∑ u : H.verts, if hinc : u.1 ∈ H.inc e then f.toFun (.extIn u ⟨e, he⟩ hinc) else 0 := by
      rw [sum_verts_dite_inc_eq ⟨e, he⟩ (fun u hinc ↦ f.toFun (.extIn u ⟨e, he⟩ hinc))]
      refine Finset.sum_le_sum fun u huInc ↦ ?_
      have huV := H.inc_subset_verts he huInc
      simp only [huV, he, huInc, ↓reduceDIte]
      exact posPart_sub_le (f.nonneg _) (f.nonneg _)
    rw [lawlerFlow_sum_extIn_eq_bridge f ⟨e, he⟩] at hle
    have hcap := f.le_cap (.bridge ⟨e, he⟩)
    rw [lawlerCap_bridgeArrow] at hcap
    exact hle.trans hcap

/-- `ofLawlerFlow` preserves the flow value. -/
theorem val_ofLawlerFlow {H : MultiHypergraph V E} {ω : E → ℕ} {S T : Finset V}
    (f : TauCeti.SetFlow (lawlerCap H ω) (lawlerVertSet H S) (lawlerVertSet H T)) :
    (ofLawlerFlow f).val = f.val := by
  rw [HypergraphFlow.val, TauCeti.SetFlow.val_def,
    Finset.sum_congr (lawlerVertSet_eq_image T) (fun _ _ ↦ rfl)]
  rw [Finset.sum_image (fun _ _ _ _ h ↦ by cases h; rfl)]
  have heq : (H.toSubFinset T).map (Function.Embedding.subtype fun v ↦ v ∈ H.verts) =
      H.verts ∩ T := by
    ext v; simp [Finset.mem_map, MultiHypergraph.mem_toSubFinset_iff, and_comm]
  have h2 : ∑ t ∈ H.verts ∩ T, -(∑ e ∈ H.edges, (ofLawlerFlow f).pinFlow t e) =
      ∑ u ∈ H.toSubFinset T, TauCeti.excessAt f.toFun (.vert u) := by
    rw [← heq, Finset.sum_map]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [excessAt_vert, ← Finset.sum_sub_distrib, ← Finset.sum_coe_sort H.edges,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [ofLawlerFlow]
    by_cases hinc : u.1 ∈ H.inc e.1
    · simp [u.2, e.2, hinc]
    · simp [u.2, e.2, hinc]
  rw [← h2]
  symm
  refine Finset.sum_subset Finset.inter_subset_right fun t htT htNot ↦ ?_
  have htV : t ∉ H.verts := fun h ↦ htNot (Finset.mem_inter.mpr ⟨h, htT⟩)
  simp [ofLawlerFlow, htV]

/-- Round-trip identity `ofLawlerFlow (toLawlerFlow f) = f`. -/
theorem ofLawlerFlow_toLawlerFlow {H : MultiHypergraph V E} {ω : E → ℕ} {S T : Finset V}
    (f : HypergraphFlow H ω S T) : ofLawlerFlow f.toLawlerFlow = f := by
  ext u e
  simp only [ofLawlerFlow, toLawlerFlow_extIn, toLawlerFlow_extOut]
  by_cases hu : u ∈ H.verts
  · by_cases he : e ∈ H.edges
    · by_cases hinc : u ∈ H.inc e
      · simp only [hu, he, hinc, ↓reduceDIte, posPart_sub_negPart]
      · simp only [hu, he, hinc, ↓reduceDIte]
        exact (f.pinFlow_eq_zero_of_notMem u e (Or.inr hinc)).symm
    · simp only [hu, he, ↓reduceDIte]
      exact (f.pinFlow_eq_zero_of_notMem u e (Or.inl he)).symm
  · simp only [hu, ↓reduceDIte]
    by_cases he : e ∈ H.edges
    · exact (f.pinFlow_eq_zero_of_notMem u e (Or.inr fun h ↦ hu (H.inc_subset_verts he h))).symm
    · exact (f.pinFlow_eq_zero_of_notMem u e (Or.inl he)).symm

/-- Round-trip identity `toLawlerFlow (ofLawlerFlow f) = f` on canonical Lawler flows. -/
theorem toLawlerFlow_ofLawlerFlow {H : MultiHypergraph V E} {ω : E → ℕ} {S T : Finset V}
    {f : TauCeti.SetFlow (lawlerCap H ω) (lawlerVertSet H S) (lawlerVertSet H T)}
    (hcan : IsCanonicalLawlerFlow f) : (ofLawlerFlow f).toLawlerFlow = f := by
  have hpos_eq : ∀ (u : H.verts) (e : H.edges) (hu : u.1 ∈ H.inc e.1),
      posPart ((ofLawlerFlow f).pinFlow u.1 e.1) = f.toFun (.extIn u e hu) := by
    rintro ⟨u, huV⟩ ⟨e, heE⟩ hu
    simp only [ofLawlerFlow, huV, heE, hu, ↓reduceDIte]
    have hmin := hcan ⟨u, huV⟩ ⟨e, heE⟩ hu
    have ha := f.nonneg (.extIn ⟨u, huV⟩ ⟨e, heE⟩ hu)
    have hb := f.nonneg (.extOut ⟨e, heE⟩ ⟨u, huV⟩ hu)
    unfold posPart; omega
  have hneg_eq : ∀ (u : H.verts) (e : H.edges) (hu : u.1 ∈ H.inc e.1),
      negPart ((ofLawlerFlow f).pinFlow u.1 e.1) = f.toFun (.extOut e u hu) := by
    rintro ⟨u, huV⟩ ⟨e, heE⟩ hu
    simp only [ofLawlerFlow, huV, heE, hu, ↓reduceDIte]
    have hmin := hcan ⟨u, huV⟩ ⟨e, heE⟩ hu
    have ha := f.nonneg (.extIn ⟨u, huV⟩ ⟨e, heE⟩ hu)
    have hb := f.nonneg (.extOut ⟨e, heE⟩ ⟨u, huV⟩ hu)
    unfold negPart; omega
  ext x y a
  cases a with
  | extIn u e hu => exact hpos_eq u e hu
  | extOut e u hu => exact hneg_eq u e hu
  | bridge e =>
    rw [toLawlerFlow_bridge, HypergraphFlow.edgeFlow, ← lawlerFlow_sum_extIn_eq_bridge f e]
    rw [sum_verts_dite_inc_eq e (fun u hinc ↦ f.toFun (.extIn u e hinc))]
    refine Finset.sum_congr rfl fun u huInc ↦ ?_
    have huV := H.inc_subset_verts e.2 huInc
    simp only [huV, huInc, ↓reduceDIte]
    exact hpos_eq ⟨u, huV⟩ e huInc

omit [DecidableEq V] [DecidableEq E] in
/-- **Direct hypergraph max-flow / min-cut duality (`main.tex:346-352`)**:
for disjoint terminal sets `S, T ⊆ H.verts`, there exist a maximum direct hypergraph flow `f` and
a minimum `(S, T)`-terminal hyperedge cut `A` with `f.val = H.cutVal ω A`. -/
theorem hypergraphFlow_maxFlow_eq_minCut (H : MultiHypergraph V E) (ω : E → ℕ)
    {S T : Finset V} (hS : S ⊆ H.verts) (hST : Disjoint S T) :
    ∃ (f : HypergraphFlow H ω S T) (A : Finset V),
      f.IsMaximum ∧
        H.IsMinTerminalCut (fun e ↦ (ω e : ℤ)) S T A ∧
        f.val = H.cutVal (fun e ↦ (ω e : ℤ)) A := by
  classical
  obtain ⟨fL, A, hfL, hminA, hvalL⟩ := lawler_maxFlow_eq_hypergraph_minCut H ω hS hST
  refine ⟨ofLawlerFlow fL, A, fun g ↦ ?_, hminA, (val_ofLawlerFlow fL).trans hvalL⟩
  rw [← val_toLawlerFlow g, val_ofLawlerFlow]
  exact TauCeti.SetFlow.isMaximum_iff.mp hfL g.toLawlerFlow

end LawlerEquivalence

end DirectHypergraphFlow

/-! ### Pushable Flow Formula, Skip Rule, and Direct Residual Reachability (`main.tex:353-356`) -/

section PushCapacityAndReachability

universe u v

variable {V : Type u} {E : Type v}

/-- Maximum pushable flow `c(e) - f(e) + f̃(u, e)⁻ + f̃(v, e)⁺` from pin `u` to pin `v` across
hyperedge `e` (`main.tex:353`). -/
def pushCap (cap fe fu fv : ℤ) : ℤ :=
  cap - fe + negPart fu + posPart fv

/-- Explicit formula for `pushCap`. -/
lemma pushCap_eq (cap fe fu fv : ℤ) :
    pushCap cap fe fu fv = cap - fe + negPart fu + posPart fv := by rfl

/-- **Exact pushable flow characterization (`main.tex:353`)**:
when `fe ≤ cap` and `0 ≤ Δ`, pushing `Δ` units from pin `u` to distinct pin `v` via `e` changes
the hyperedge flow by `max 0 (Δ - f̃(u,e)⁻) - min Δ f̃(v,e)⁺`, which respects `fe' ≤ cap` if and
only if `Δ ≤ c(e) - f(e) + f̃(u, e)⁻ + f̃(v, e)⁺`. -/
theorem pushPinFlow_feasible_iff {cap fe fu fv Δ : ℤ} (hcap : fe ≤ cap) (hΔ : 0 ≤ Δ) :
    fe + max 0 (Δ - negPart fu) - min Δ (posPart fv) ≤ cap ↔ Δ ≤ pushCap cap fe fu fv := by
  unfold pushCap posPart negPart
  omega

/-- Exact change in hyperedge flow `∑ w ∈ e, f̃'(w, e)⁺` when updating two distinct pins `u ≠ v`
of `e` by `f̃'(u, e) = f̃(u, e) + Δ` and `f̃'(v, e) = f̃(v, e) - Δ` (`Δ ≥ 0`). -/
theorem edgeFlow_update_pins_eq [DecidableEq V] {S_e : Finset V} (pf : V → ℤ)
    {u v : V} (hu : u ∈ S_e) (hv : v ∈ S_e) (huv : u ≠ v) {Δ : ℤ} (hΔ : 0 ≤ Δ) :
    (∑ w ∈ S_e, posPart (if w = u then pf u + Δ else if w = v then pf v - Δ else pf w)) =
      (∑ w ∈ S_e, posPart (pf w)) +
        max 0 (Δ - negPart (pf u)) - min Δ (posPart (pf v)) := by
  have hsplit : ∀ g : V → ℤ, ∑ w ∈ S_e, g w =
      g u + g v + ∑ w ∈ (S_e.erase u).erase v, g w := fun g ↦ by
    have hv' : v ∈ S_e.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
    rw [← Finset.add_sum_erase S_e g hu, ← Finset.add_sum_erase (S_e.erase u) g hv']
    abel
  rw [hsplit, hsplit (fun w ↦ posPart (pf w))]
  have hrest :
      (∑ w ∈ (S_e.erase u).erase v,
          posPart (if w = u then pf u + Δ else if w = v then pf v - Δ else pf w)) =
        ∑ w ∈ (S_e.erase u).erase v, posPart (pf w) := by
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
    have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
    simp [hwu, hwv]
  rw [hrest]
  simp only [↓reduceIte, huv.symm]
  have hu' := posPart_add_sub_posPart (pf u) Δ hΔ
  have hv' := posPart_sub_sub_posPart (pf v) Δ hΔ
  omega

/-- **Skip-rule optimization (`main.tex:355`)**:
if hyperedge `e` is saturated (`cap - fe = 0`) and `f̃(u, e) ≥ 0`, then positive flow can be pushed
from `u` via `e` to pin `v` if and only if `f̃(v, e) > 0`. -/
theorem pushCap_pos_of_saturated_nonneg_iff {cap fe fu fv : ℤ}
    (hsat : cap - fe = 0) (hfu : 0 ≤ fu) :
    0 < pushCap cap fe fu fv ↔ 0 < fv := by
  unfold pushCap posPart negPart
  omega

/-- **Two-mode Dinic hyperedge scan dichotomy (`main.tex:355, 383`)**:
when `fe ≤ cap`, `pushCap cap fe fu fv > 0` holds iff either we have an unrestricted scan
(`fe < cap ∨ fu < 0`, reaching all pins `v ∈ e`) or `fv > 0` (the restricted positive-pin scan). -/
theorem pushCap_pos_iff_unrestricted_or_restricted {cap fe fu fv : ℤ} (hcap : fe ≤ cap) :
    0 < pushCap cap fe fu fv ↔ (fe < cap ∨ fu < 0) ∨ 0 < fv := by
  unfold pushCap posPart negPart
  omega

/-- Direct hypergraph residual step (`main.tex:353-356`): `u` can push positive flow to `v ≠ u`
via some hyperedge `e ∈ H.edges` containing both pins. -/
def HyperResStep {H : MultiHypergraph V E} {ω : E → ℕ} {S T : Finset V}
    (f : HypergraphFlow H ω S T) (u v : V) : Prop :=
  ∃ e ∈ H.edges, u ∈ H.inc e ∧ v ∈ H.inc e ∧ u ≠ v ∧
    0 < pushCap (ω e) (f.edgeFlow e) (f.pinFlow u e) (f.pinFlow v e)

/-- Characterization of `HyperResStep`. -/
lemma hyperResStep_iff {H : MultiHypergraph V E} {ω : E → ℕ} {S T : Finset V}
    (f : HypergraphFlow H ω S T) (u v : V) :
    HyperResStep f u v ↔
      ∃ e ∈ H.edges, u ∈ H.inc e ∧ v ∈ H.inc e ∧ u ≠ v ∧
        0 < pushCap (ω e) (f.edgeFlow e) (f.pinFlow u e) (f.pinFlow v e) := by rfl

section ResidualEquivalence

variable [DecidableEq V] [DecidableEq E]

/-- **Single-hyperedge residual path characterization (`main.tex:353, 366`)**:
for a direct hypergraph flow `f`, hyperedge `e`, and pins `u, v ∈ e`, `pushCap > 0` holds if and
only if at least one of the four Lawler residual paths `p₁ = (u, e_o, e_i, v)`,
`p₂ = (u, e_o, v)`, `p₃ = (u, e_i, v)`, `p₄ = (u, e_i, e_o, v)` has strictly positive residual
capacity on every arc. -/
theorem pushCap_pos_iff_lawler_four_paths {H : MultiHypergraph V E} {ω : E → ℕ} {S T : Finset V}
    (f : HypergraphFlow H ω S T) (e : H.edges) (u v : H.verts)
    (hu : u.1 ∈ H.inc e.1) (hv : v.1 ∈ H.inc e.1) :
    let r := TauCeti.residualCapacity 0 (lawlerCap H ω) f.toLawlerFlow.toFun
    0 < pushCap (ω e.1) (f.edgeFlow e.1) (f.pinFlow u.1 e.1) (f.pinFlow v.1 e.1) ↔
      (0 < r (Sum.inr (.extOut e u hu)) ∧ 0 < r (Sum.inr (.bridge e)) ∧
          0 < r (Sum.inr (.extIn v e hv))) ∨
      (0 < r (Sum.inr (.extOut e u hu)) ∧ 0 < r (Sum.inl (.extOut e v hv))) ∨
      (0 < r (Sum.inl (.extIn u e hu)) ∧ 0 < r (Sum.inr (.extIn v e hv))) ∨
      (0 < r (Sum.inl (.extIn u e hu)) ∧ 0 < r (Sum.inl (.bridge e)) ∧
          0 < r (Sum.inl (.extOut e v hv))) := by
  intro r
  have h1 : 0 < r (Sum.inl (.extIn u e hu)) := lawlerFlow_resCap_extIn_pos f.toLawlerFlow u e hu
  have h2 : 0 < r (Sum.inl (.extOut e v hv)) := lawlerFlow_resCap_extOut_pos f.toLawlerFlow e v hv
  have hcap := f.edgeFlow_le e.2
  have hne : negPart (f.pinFlow u.1 e.1) ≤ f.edgeFlow e.1 := by
    rw [f.edgeFlow_eq_sum_negPart e.2]
    exact Finset.single_le_sum (fun w _ ↦ negPart_nonneg _) hu
  simp only [h1, h2, true_and, and_true]
  simp only [r, TauCeti.residualCapacity_inl, TauCeti.residualCapacity_inr,
    lawlerCap_bridgeArrow, toLawlerFlow_extIn, toLawlerFlow_extOut, toLawlerFlow_bridge,
    Pi.zero_apply, sub_zero]
  rw [pushCap_pos_iff_unrestricted_or_restricted hcap]
  unfold posPart negPart at hne ⊢
  omega

/-- **Exact residual reachability equivalence (`main.tex:346-356, 383`)**:
vertex `v` is reachable from vertex `u` in the direct hypergraph residual graph of `f` if and only
if `vert v` is positively reachable from `vert u` in the residual Lawler network of
`f.toLawlerFlow`. -/
theorem hyperResReachable_iff_lawler_positiveReachable {H : MultiHypergraph V E} {ω : E → ℕ}
    {S T : Finset V} (f : HypergraphFlow H ω S T) (u v : H.verts) :
    Relation.ReflTransGen (HyperResStep f) u.1 v.1 ↔
      TauCeti.PositiveReachable
        (TauCeti.residualCapacity 0 (lawlerCap H ω) f.toLawlerFlow.toFun)
        (.vert u) (.vert v) := by
  constructor
  · intro h
    suffices ∀ x y : V, Relation.ReflTransGen (HyperResStep f) x y →
        ∀ (hx : x ∈ H.verts) (hy : y ∈ H.verts),
        TauCeti.PositiveReachable
          (TauCeti.residualCapacity 0 (lawlerCap H ω) f.toLawlerFlow.toFun)
          (.vert ⟨x, hx⟩) (.vert ⟨y, hy⟩) from this u.1 v.1 h u.2 v.2
    intro x y hxy
    induction hxy with
    | refl => intro hx _; exact .refl _ _
    | @tail b c _ hbc ih =>
      intro hx hc
      obtain ⟨e, he, hbInc, hcInc, _, hcap⟩ := hbc
      have hbV : b ∈ H.verts := H.inc_subset_verts he hbInc
      have hxb := ih hx hbV
      have hstep : TauCeti.PositiveReachable
          (TauCeti.residualCapacity 0 (lawlerCap H ω) f.toLawlerFlow.toFun)
          (.vert ⟨b, hbV⟩) (.vert ⟨c, hc⟩) := by
        have h4 :=
          (pushCap_pos_iff_lawler_four_paths f ⟨e, he⟩ ⟨b, hbV⟩ ⟨c, hc⟩ hbInc hcInc).mp hcap
        rcases h4 with ⟨r1, r2, r3⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2, r3⟩
        · exact ((TauCeti.PositiveReachable.single _ r1).trans
            (TauCeti.PositiveReachable.single _ r2)).trans (TauCeti.PositiveReachable.single _ r3)
        · exact (TauCeti.PositiveReachable.single _ r1).trans
            (TauCeti.PositiveReachable.single _ r2)
        · exact (TauCeti.PositiveReachable.single _ r1).trans
            (TauCeti.PositiveReachable.single _ r2)
        · exact ((TauCeti.PositiveReachable.single _ r1).trans
            (TauCeti.PositiveReachable.single _ r2)).trans (TauCeti.PositiveReachable.single _ r3)
      exact hxb.trans hstep
  · intro hreach
    rw [TauCeti.positiveReachable_iff_reflTransGen] at hreach
    let P : LawlerNode H → Prop := fun x ↦
      match x with
      | .vert w => Relation.ReflTransGen (HyperResStep f) w.1 v.1
      | .inNode e => ∃ w : H.verts, w.1 ∈ H.inc e.1 ∧
          (f.edgeFlow e.1 < (ω e.1 : ℤ) ∨ 0 < posPart (f.pinFlow w.1 e.1)) ∧
          Relation.ReflTransGen (HyperResStep f) w.1 v.1
      | .outNode e => ∃ w : H.verts, w.1 ∈ H.inc e.1 ∧
          Relation.ReflTransGen (HyperResStep f) w.1 v.1
    have hP : ∀ x : LawlerNode H,
        Relation.ReflTransGen
          (fun a b ↦ ∃ arr : TauCeti.ResidualHom (LawlerHom H) a b,
            0 < TauCeti.residualCapacity 0 (lawlerCap H ω) f.toLawlerFlow.toFun arr)
          x (.vert v) → P x := by
      intro x hx
      induction hx using Relation.ReflTransGen.head_induction_on with
      | refl => exact Relation.ReflTransGen.refl
      | head hxy _ ih =>
        obtain ⟨r, hrpos⟩ := hxy
        rcases r with a | a
        · cases a with
          | extIn w e hwInc =>
            obtain ⟨z, hzInc, hcond, hzv⟩ := ih
            by_cases hwz : w.1 = z.1
            · dsimp only [P]; rw [hwz]; exact hzv
            · have hpush : 0 < pushCap (ω e.1) (f.edgeFlow e.1) (f.pinFlow w.1 e.1)
                  (f.pinFlow z.1 e.1) := by
                have hcap := f.edgeFlow_le e.2
                have hnn := negPart_nonneg (f.pinFlow w.1 e.1)
                have hpn := posPart_nonneg (f.pinFlow z.1 e.1)
                rcases hcond with hlt | hpw
                · unfold pushCap; omega
                · unfold pushCap; omega
              exact Relation.ReflTransGen.head ⟨e.1, e.2, hwInc, hzInc, hwz, hpush⟩ hzv
          | extOut e z hzInc => exact ⟨z, hzInc, ih⟩
          | bridge e =>
            have hbr : f.edgeFlow e.1 < (ω e.1 : ℤ) := by
              simp only [TauCeti.residualCapacity_inl, lawlerCap_bridgeArrow,
                toLawlerFlow_bridge, sub_pos] at hrpos
              exact hrpos
            obtain ⟨z, hzInc, hzv⟩ := ih
            exact ⟨z, hzInc, Or.inl hbr, hzv⟩
        · cases a with
          | extIn z e hzInc =>
            have hpz : 0 < posPart (f.pinFlow z.1 e.1) := by
              simpa [TauCeti.residualCapacity_inr, toLawlerFlow_extIn] using hrpos
            exact ⟨z, hzInc, Or.inr hpz, ih⟩
          | extOut e w hwInc =>
            have hneg : 0 < negPart (f.pinFlow w.1 e.1) := by
              simpa [TauCeti.residualCapacity_inr, toLawlerFlow_extOut] using hrpos
            obtain ⟨z, hzInc, hzv⟩ := ih
            by_cases hwz : w.1 = z.1
            · dsimp only [P]; rw [hwz]; exact hzv
            · have hpush : 0 < pushCap (ω e.1) (f.edgeFlow e.1) (f.pinFlow w.1 e.1)
                  (f.pinFlow z.1 e.1) := by
                have hcap := f.edgeFlow_le e.2
                have hpn := posPart_nonneg (f.pinFlow z.1 e.1)
                unfold pushCap; omega
              exact Relation.ReflTransGen.head ⟨e.1, e.2, hwInc, hzInc, hwz, hpush⟩ hzv
          | bridge e =>
            obtain ⟨z, hzInc, _, hzv⟩ := ih
            exact ⟨z, hzInc, hzv⟩
    exact hP (.vert u) hreach

end ResidualEquivalence

end PushCapacityAndReachability

/-! ### Section 4 (`L363-375`): The Four-Step Hyperedge Flow Routing Algorithm -/

section FlowRouting

/-- Local flow state `(Δ, f̃(u, e), f̃(v, e), f(e))` tracked during the four-step push of `Δ`
units of flow from pin `u` to pin `v` across hyperedge `e` (`main.tex:364-375`). -/
@[ext]
structure RoutingState where
  /-- Remaining flow `Δ` to push. -/
  delta : ℤ
  /-- Current net flow `f̃(u, e)` sent by `u` into `e`. -/
  fu : ℤ
  /-- Current net flow `f̃(v, e)` sent by `v` into `e`. -/
  fv : ℤ
  /-- Current total bridge flow `f(e)` across `e`. -/
  fe : ℤ

/-- Step 1 (`p₁ = (u, e_o, e_i, v)`, `main.tex:368`): push `Δ' = min(Δ, f̃(u,e)⁻, f̃(v,e)⁺)`
backward across the bridge, decrementing `f(e)`. -/
def routeStep1 (s : RoutingState) : RoutingState :=
  let d := min s.delta (min (negPart s.fu) (posPart s.fv))
  ⟨s.delta - d, s.fu + d, s.fv - d, s.fe - d⟩

/-- Step 2 (`p₂ = (u, e_o, v)`, `main.tex:369-370`): push `Δ' = min(Δ, f̃(u,e)⁻)` bypassing the
bridge, leaving `f(e)` unchanged. -/
def routeStep2 (s : RoutingState) : RoutingState :=
  let d := min s.delta (negPart s.fu)
  ⟨s.delta - d, s.fu + d, s.fv - d, s.fe⟩

/-- Step 3 (`p₃ = (u, e_i, v)`, `main.tex:371`): push `Δ' = min(Δ, f̃(v,e)⁺)` bypassing the
bridge, leaving `f(e)` unchanged. -/
def routeStep3 (s : RoutingState) : RoutingState :=
  let d := min s.delta (posPart s.fv)
  ⟨s.delta - d, s.fu + d, s.fv - d, s.fe⟩

/-- Step 4 (`p₄ = (u, e_i, e_o, v)`, `main.tex:372`, repaired bridge sign): push the remaining `Δ`
forward across the bridge, *incrementing* `f(e) := f(e) + Δ`. -/
def routeStep4 (s : RoutingState) : RoutingState :=
  ⟨0, s.fu + s.delta, s.fv - s.delta, s.fe + s.delta⟩

/-- Full four-step hyperedge flow routing procedure (`p₁ → p₂ → p₃ → p₄`, `main.tex:364-375`). -/
def routeFlow (s : RoutingState) : RoutingState :=
  routeStep4 (routeStep3 (routeStep2 (routeStep1 s)))

/-- After `routeFlow`, the remaining flow `Δ` is `0`. -/
@[simp]
theorem routeFlow_delta (s : RoutingState) : (routeFlow s).delta = 0 := by
  rfl

/-- After `routeFlow`, the net pin flow at `u` increases by exactly `s.delta`. -/
theorem routeFlow_fu (s : RoutingState) : (routeFlow s).fu = s.fu + s.delta := by
  have h1 : (routeStep1 s).fu + (routeStep1 s).delta = s.fu + s.delta := by
    unfold routeStep1; dsimp only; omega
  have h2 : (routeStep2 (routeStep1 s)).fu + (routeStep2 (routeStep1 s)).delta =
      (routeStep1 s).fu + (routeStep1 s).delta := by
    unfold routeStep2; dsimp only; omega
  have h3 : (routeStep3 (routeStep2 (routeStep1 s))).fu +
      (routeStep3 (routeStep2 (routeStep1 s))).delta =
      (routeStep2 (routeStep1 s)).fu + (routeStep2 (routeStep1 s)).delta := by
    unfold routeStep3; dsimp only; omega
  have h4 : (routeFlow s).fu =
      (routeStep3 (routeStep2 (routeStep1 s))).fu +
        (routeStep3 (routeStep2 (routeStep1 s))).delta := rfl
  omega

/-- After `routeFlow`, the net pin flow at `v` decreases by exactly `s.delta`. -/
theorem routeFlow_fv (s : RoutingState) : (routeFlow s).fv = s.fv - s.delta := by
  have h1 : (routeStep1 s).fv - (routeStep1 s).delta = s.fv - s.delta := by
    unfold routeStep1; dsimp only; omega
  have h2 : (routeStep2 (routeStep1 s)).fv - (routeStep2 (routeStep1 s)).delta =
      (routeStep1 s).fv - (routeStep1 s).delta := by
    unfold routeStep2; dsimp only; omega
  have h3 : (routeStep3 (routeStep2 (routeStep1 s))).fv -
      (routeStep3 (routeStep2 (routeStep1 s))).delta =
      (routeStep2 (routeStep1 s)).fv - (routeStep2 (routeStep1 s)).delta := by
    unfold routeStep3; dsimp only; omega
  have h4 : (routeFlow s).fv =
      (routeStep3 (routeStep2 (routeStep1 s))).fv -
        (routeStep3 (routeStep2 (routeStep1 s))).delta := rfl
  omega

/-- **Exact bridge-flow update theorem (`main.tex:365-372`, repaired Step 4)**:
for any `0 ≤ s.delta`, `routeFlow` updates `f(e)` to
`s.fe + max 0 (s.delta - s.fu⁻) - min s.delta s.fv⁺`, matching the exact change in
`∑ w ∈ e, f̃(w, e)⁺`. -/
theorem routeFlow_fe (s : RoutingState) (hΔ : 0 ≤ s.delta) :
    (routeFlow s).fe = s.fe + max 0 (s.delta - negPart s.fu) - min s.delta (posPart s.fv) := by
  rcases s with ⟨Δ, fu, fv, fe⟩
  dsimp only at hΔ ⊢
  set d₁ : ℤ := min Δ (min (negPart fu) (posPart fv))
  have hs1 : routeStep1 ⟨Δ, fu, fv, fe⟩ = ⟨Δ - d₁, fu + d₁, fv - d₁, fe - d₁⟩ := rfl
  set d₂ : ℤ := min (Δ - d₁) (negPart (fu + d₁))
  have hs2 : routeStep2 ⟨Δ - d₁, fu + d₁, fv - d₁, fe - d₁⟩ =
      ⟨Δ - d₁ - d₂, fu + d₁ + d₂, fv - d₁ - d₂, fe - d₁⟩ := rfl
  set d₃ : ℤ := min (Δ - d₁ - d₂) (posPart (fv - d₁ - d₂))
  have hs3 : routeStep3 ⟨Δ - d₁ - d₂, fu + d₁ + d₂, fv - d₁ - d₂, fe - d₁⟩ =
      ⟨Δ - d₁ - d₂ - d₃, fu + d₁ + d₂ + d₃, fv - d₁ - d₂ - d₃, fe - d₁⟩ := rfl
  have hfe : (routeFlow ⟨Δ, fu, fv, fe⟩).fe = fe - d₁ + (Δ - d₁ - d₂ - d₃) := by
    rw [routeFlow, hs1, hs2, hs3, routeStep4]
  rw [hfe]
  have hd1 : d₁ = min Δ (min (max (-fu) 0) (max fv 0)) := rfl
  have hd2 : d₂ = min (Δ - d₁) (max (-(fu + d₁)) 0) := rfl
  have hd3 : d₃ = min (Δ - d₁ - d₂) (max (fv - d₁ - d₂) 0) := rfl
  unfold posPart negPart
  omega

/-- **Hyperedge flow invariant preservation (`main.tex:352, 365-372`)**:
applying `routeFlow` to two distinct pins `u, v ∈ S_e` preserves both
`f'(e) = ∑ w ∈ S_e, f̃'(w, e)⁺` and the capacity bound `f'(e) ≤ cap` whenever
`0 ≤ Δ ≤ pushCap cap fe (pf u) (pf v)`. -/
theorem routeFlow_preserves_invariant {V : Type*} [DecidableEq V] {S_e : Finset V} (pf : V → ℤ)
    {u v : V} (hu : u ∈ S_e) (hv : v ∈ S_e) (huv : u ≠ v)
    {cap Δ : ℤ} (hΔ : 0 ≤ Δ)
    (hcap : (∑ w ∈ S_e, posPart (pf w)) ≤ cap)
    (hpush : Δ ≤ pushCap cap (∑ w ∈ S_e, posPart (pf w)) (pf u) (pf v)) :
    let res := routeFlow ⟨Δ, pf u, pf v, ∑ w ∈ S_e, posPart (pf w)⟩
    let pf' := fun w ↦ if w = u then res.fu else if w = v then res.fv else pf w
    res.fe = ∑ w ∈ S_e, posPart (pf' w) ∧ res.fe ≤ cap := by
  intro res pf'
  have hfu : res.fu = pf u + Δ := routeFlow_fu _
  have hfv : res.fv = pf v - Δ := routeFlow_fv _
  have hfe : res.fe = (∑ w ∈ S_e, posPart (pf w)) +
      max 0 (Δ - negPart (pf u)) - min Δ (posPart (pf v)) := routeFlow_fe _ hΔ
  have hsum : (∑ w ∈ S_e, posPart (pf' w)) =
      (∑ w ∈ S_e, posPart (pf w)) + max 0 (Δ - negPart (pf u)) - min Δ (posPart (pf v)) := by
    have hcongr : ∀ w ∈ S_e, pf' w = if w = u then pf u + Δ else if w = v then pf v - Δ else pf w :=
      fun w _ ↦ by simp only [pf', hfu, hfv]
    rw [Finset.sum_congr rfl fun w hw ↦ congrArg posPart (hcongr w hw)]
    exact edgeFlow_update_pins_eq pf hu hv huv hΔ
  refine ⟨hfe.trans hsum.symm, ?_⟩
  rw [hfe]
  exact (pushPinFlow_feasible_iff hcap hΔ).mpr hpush

/-- **Step-by-step Lawler residual validity (`main.tex:366-372`)**:
for any valid state with `0 ≤ Δ ≤ pushCap cap fe fu fv` and `negPart fu ≤ fe`, `posPart fv ≤ fe`,
each of the four step amounts `d₁, d₂, d₃, d₄` is nonnegative and satisfies the exact bottleneck
residual capacities along `p₁, p₂, p₃, p₄` in the Lawler network while maintaining pin-cycle-free
flow states after every step (`d₂ > 0 → s₁.fv ≤ 0`, `d₃ > 0 → 0 ≤ s₂.fu`,
`d₄ > 0 → 0 ≤ s₃.fu ∧ s₃.fv ≤ 0`). -/
theorem routeFlow_lawler_steps_valid {cap fe fu fv Δ : ℤ}
    (hΔ : 0 ≤ Δ) (hcap : fe ≤ cap) (hneg : negPart fu ≤ fe) (hpos : posPart fv ≤ fe)
    (hpush : Δ ≤ pushCap cap fe fu fv) :
    let s₀ : RoutingState := ⟨Δ, fu, fv, fe⟩
    let d₁ := min s₀.delta (min (negPart s₀.fu) (posPart s₀.fv))
    let s₁ := routeStep1 s₀
    let d₂ := min s₁.delta (negPart s₁.fu)
    let s₂ := routeStep2 s₁
    let d₃ := min s₂.delta (posPart s₂.fv)
    let s₃ := routeStep3 s₂
    let d₄ := s₃.delta
    (0 ≤ d₁ ∧ d₁ ≤ negPart s₀.fu ∧ d₁ ≤ s₀.fe ∧ d₁ ≤ posPart s₀.fv) ∧
    (0 ≤ d₂ ∧ d₂ ≤ negPart s₁.fu ∧ (0 < d₂ → s₁.fv ≤ 0)) ∧
    (0 ≤ d₃ ∧ d₃ ≤ posPart s₂.fv ∧ (0 < d₃ → 0 ≤ s₂.fu)) ∧
    (0 ≤ d₄ ∧ d₄ ≤ cap - s₃.fe ∧ (0 < d₄ → 0 ≤ s₃.fu ∧ s₃.fv ≤ 0)) := by
  dsimp only
  set d₁ : ℤ := min Δ (min (negPart fu) (posPart fv))
  have hs1 : routeStep1 ⟨Δ, fu, fv, fe⟩ = ⟨Δ - d₁, fu + d₁, fv - d₁, fe - d₁⟩ := rfl
  rw [hs1]
  set d₂ : ℤ := min (Δ - d₁) (negPart (fu + d₁))
  have hs2 : routeStep2 ⟨Δ - d₁, fu + d₁, fv - d₁, fe - d₁⟩ =
      ⟨Δ - d₁ - d₂, fu + d₁ + d₂, fv - d₁ - d₂, fe - d₁⟩ := rfl
  rw [hs2]
  set d₃ : ℤ := min (Δ - d₁ - d₂) (posPart (fv - d₁ - d₂))
  have hs3 : routeStep3 ⟨Δ - d₁ - d₂, fu + d₁ + d₂, fv - d₁ - d₂, fe - d₁⟩ =
      ⟨Δ - d₁ - d₂ - d₃, fu + d₁ + d₂ + d₃, fv - d₁ - d₂ - d₃, fe - d₁⟩ := rfl
  rw [hs3]
  have hd1 : d₁ = min Δ (min (max (-fu) 0) (max fv 0)) := rfl
  have hd2 : d₂ = min (Δ - d₁) (max (-(fu + d₁)) 0) := rfl
  have hd3 : d₃ = min (Δ - d₁ - d₂) (max (fv - d₁ - d₂) 0) := rfl
  unfold pushCap at hpush
  simp only [posPart, negPart] at hneg hpos hpush ⊢
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  all_goals omega

/-! ### Counterexample to Literal Step 4 (`main.tex:372`) and Step-Order Witness (`main.tex:367`) -/

/-- Literal Step 4 from `main.tex:372` ("update `f(e), f̃(u,e), f̃(v,e),` and `Δ` as for `p₁`",
which decrements `f(e)` instead of incrementing it). -/
def routeStep4Literal (s : RoutingState) : RoutingState :=
  ⟨0, s.fu + s.delta, s.fv - s.delta, s.fe - s.delta⟩

/-- Four-step routing using the literal Step 4 formula from `main.tex:372`. -/
def routeFlowLiteral (s : RoutingState) : RoutingState :=
  routeStep4Literal (routeStep3 (routeStep2 (routeStep1 s)))

/-- **Counterexample to literal Step 4 at `main.tex:372`**:
on a 3-pin hyperedge `e = {u, v, w}` of capacity `20` with initial pin flows
`(f̃(u,e), f̃(v,e), f̃(w,e)) = (-4, 6, -2)` (so `f(e) = 6 = ∑ f̃⁺ = ∑ f̃⁻`) and push amount `Δ = 19`
(matching Figure 2 of `main.tex:338`), `Δ = 19 ≤ 20 - 6 + 4 + 6 = 24`:
- the repaired `routeFlow` computes `f'(e) = 15 = posPart 15 + posPart (-13) + posPart (-2)`,
- whereas the literal Step 4 decrement computes `f'(e) = -11 < 0`, violating `f(e) = ∑ f̃⁺` and
  nonnegativity of `f(e)`. -/
theorem routeFlowLiteral_counterexample :
    let s₀ : RoutingState := ⟨19, -4, 6, 6⟩
    19 ≤ pushCap 20 6 (-4) 6 ∧
    (routeFlow s₀).fe = 15 ∧
    (routeFlow s₀).fe = posPart (routeFlow s₀).fu + posPart (routeFlow s₀).fv + posPart (-2) ∧
    (routeFlowLiteral s₀).fe = -11 ∧
    (routeFlowLiteral s₀).fe ≠
      posPart (routeFlowLiteral s₀).fu + posPart (routeFlowLiteral s₀).fv + posPart (-2) := by
  decide

/-- Alternative routing that swaps Step 1 (`p₁`) and Step 2 (`p₂`), used to witness `main.tex:367`.
-/
def routeFlowSwapped12 (s : RoutingState) : RoutingState :=
  routeStep4 (routeStep3 (routeStep1 (routeStep2 s)))

/-- **Witness that step order matters (`main.tex:367`)**:
starting from `(Δ, f̃(u,e), f̃(v,e), f(e)) = (5, -5, 5, 5)`, pushing along `p₁` first (`routeFlow`)
gives the true bridge flow `f'(e) = 0 = posPart 0 + posPart 0`, whereas executing `p₂` before `p₁`
(`routeFlowSwapped12`) leaves `f'(e) = 5 ≠ 0`. -/
theorem routeFlow_order_matters_witness :
    let s₀ : RoutingState := ⟨5, -5, 5, 5⟩
    (routeFlow s₀).fe = 0 ∧
    (routeFlow s₀).fe = posPart (routeFlow s₀).fu + posPart (routeFlow s₀).fv ∧
    (routeFlowSwapped12 s₀).fe = 5 ∧
    (routeFlowSwapped12 s₀).fe ≠
      posPart (routeFlowSwapped12 s₀).fu + posPart (routeFlowSwapped12 s₀).fv := by
  decide

end FlowRouting

end Papers.arxiv_2003_12110
