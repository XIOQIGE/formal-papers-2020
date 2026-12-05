module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkatesan Guruswami and Sai Sandeep,
   "$\boldsymbol{d}$-To-1 Hardness of Coloring $\mathbf{3}$-Colorable Graphs with $O(1)$ Colors",
   lipics-icalp-2020-62, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2020.62. Original paper
   copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2020_62.MarkovChain
public import Papers.lipics_icalp_2020_62.NoiseCorrelation
public import Papers.lipics_icalp_2020_62.ArcColoring
public import Papers.lipics_icalp_2020_62.LabelCover
public import CslibFrontier.Computability.Complexity.Problems.IndependentSet
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Results: Long Code Reduction, Theorem 9, and Theorem 1

This file completes the formalization of Guruswami and Sandeep (ICALP 2020):

* `GapColoringIndepSet q ε`: the promise problem separating `q`-colorable graphs from graphs with
  no independent set of relative size `min ε (1 / q)`.
* `longCodeGraph`: the polynomial-time Long Code reduction from `d`-to-`d` Label Cover using a
  symmetric disjoint-support Markov chain `T` on `Fin d → Fin q`.
* **Theorem 9** (`theorem9_gapColoringIndepSet_two_mul`, `theorem9_gapColoringIndepSet`):
  assuming Conjecture 4 (`DToDConjecture d`), for every `ε > 0`, `GapColoringIndepSet (2 * d) ε`
  is NP-hard for `d ≥ 2` (and `GapColoringIndepSet 3 ε` is NP-hard for `d = 1`).
* **Theorem 1** (`theorem1_threeColoring_npHard`, `theorem1_threeColoring_npHard_of_multigraph`):
  assuming Conjecture 3 (`ExactDTo1Conjecture d` or `MultigraphExactDTo1Conjecture d`) for any
  constant `d ≥ 1`, `GapColoring 3 t` is NP-hard for every `t ≥ 3`.
* Intended-domain non-vacuity witnesses showing both `yes` and `no` classes are inhabited for all
  headline promise problems.
-/

public section

namespace Papers.lipics_icalp_2020_62

open Cslib.Complexity Cslib.PCP Cslib.PCP.Encoded Turing.MultiTapeTM
open scoped BigOperators Matrix

/-! ### Coloring vs. Independent Set gap problem -/

/-- Any `q`-colorable graph satisfies `|V| ≤ q * α(G)`, by partitioning its declared vertices into
`q` independent color classes. -/
theorem card_le_mul_indepNum_of_mem_KColoring {q : ℕ} {G : Cslib.Complexity.Graph}
    (hG : G ∈ KColoring q) : G.vertices.toFinset.card ≤ q * G.indepNum := by
  classical
  obtain ⟨c, hc_lt, hc_valid⟩ := mem_KColoring_iff.mp hG
  let V := G.vertices.toFinset
  have hpart : V.card = ∑ r : Fin q, (V.filter fun v => c v = r.1).card := by
    by_cases hV : V = ∅
    · simp [hV]
    · obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr hV
      have hqpos : 0 < q := Nat.zero_lt_of_lt (hc_lt u₀ (List.mem_toFinset.mp hu₀))
      have hfib' := Finset.card_eq_sum_card_fiberwise
        (s := V) (t := (Finset.univ : Finset (Fin q)))
        (f := fun v => if h : v ∈ G.vertices then (⟨c v, hc_lt v h⟩ : Fin q) else ⟨0, hqpos⟩)
        (fun _ _ => Finset.mem_univ _)
      rw [hfib']
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1; ext v
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hv, hfeq⟩
        have hv' : v ∈ G.vertices := List.mem_toFinset.mp hv
        simp only [hv', ↓reduceDIte] at hfeq
        exact ⟨hv, congrArg Fin.val hfeq⟩
      · rintro ⟨hv, hceq⟩
        have hv' : v ∈ G.vertices := List.mem_toFinset.mp hv
        exact ⟨hv, by simp only [hv', ↓reduceDIte]; exact Fin.ext hceq⟩
  rw [hpart]
  calc ∑ r : Fin q, (V.filter fun v => c v = r.1).card
      ≤ ∑ _r : Fin q, G.indepNum := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [Cslib.Complexity.Graph.le_indepNum_iff, mem_IndependentSet_iff_mk]
        refine ⟨V.filter fun v => c v = r.1,
          fun v hv => List.mem_toFinset.mp (Finset.mem_filter.mp hv).1, ⟨?_, rfl⟩⟩
        intro u hu v hv _ hadj
        have hu' := Finset.mem_filter.mp hu
        have hv' := Finset.mem_filter.mp hv
        exact hc_valid u (List.mem_toFinset.mp hu'.1) v (List.mem_toFinset.mp hv'.1) hadj
          (hu'.2.trans hv'.2.symm)
    _ = q * G.indepNum := by simp [Finset.sum_const, Fintype.card_fin]

/-- The promise problem of distinguishing `q`-colorable graphs from nonempty graphs with no
independent set of relative size `min ε (1 / q)` (Theorem 9). When `0 < q` and `ε ≤ 1 / q`, the
no-instances are precisely the nonempty graphs with `α(G) < ε * |V(G)|`. -/
noncomputable def GapColoringIndepSet (q : ℕ) (ε : ℝ) : PromiseProblem Cslib.Complexity.Graph where
  yes := KColoring q
  no := {G | 0 < G.vertices.toFinset.card ∧
    (G.indepNum : ℝ) < min ε (1 / (q : ℝ)) * (G.vertices.toFinset.card : ℝ)}
  disjoint := Set.disjoint_left.mpr fun G hyes hno => by
    obtain ⟨hVpos, hlt⟩ := hno
    have hcard := card_le_mul_indepNum_of_mem_KColoring hyes
    have hVposR : (0 : ℝ) < (G.vertices.toFinset.card : ℝ) := by exact_mod_cast hVpos
    by_cases hq : q = 0
    · subst hq
      have hmin : min ε (1 / (0 : ℝ)) ≤ 0 := by simp
      have hnn : (0 : ℝ) ≤ (G.indepNum : ℝ) := Nat.cast_nonneg _
      nlinarith
    · have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hq
      have hcardR : (G.vertices.toFinset.card : ℝ) ≤ (q : ℝ) * (G.indepNum : ℝ) := by
        exact_mod_cast hcard
      have hmin : min ε (1 / (q : ℝ)) ≤ 1 / (q : ℝ) := min_le_right _ _
      have hlt2 : (G.indepNum : ℝ) < (1 / (q : ℝ)) * (G.vertices.toFinset.card : ℝ) :=
        hlt.trans_le (mul_le_mul_of_nonneg_right hmin hVposR.le)
      have hmul : (q : ℝ) * (G.indepNum : ℝ) < (G.vertices.toFinset.card : ℝ) := by
        have := mul_lt_mul_of_pos_left hlt2 hqpos
        have hsimp : (q : ℝ) * ((1 / (q : ℝ)) * (G.vertices.toFinset.card : ℝ)) =
            (G.vertices.toFinset.card : ℝ) := by field_simp [hqpos.ne']
        linarith
      linarith

/-- Any NP-hardness of `GapColoringIndepSet q ε` for all `ε > 0` implies NP-hardness of
`GapColoring q t` for all `t ≥ q` (with `q ≥ 1`). -/
theorem gapColoring_npHard_of_gapColoringIndepSet {q : ℕ} (hq : 0 < q)
    (hHard : ∀ ε : ℝ, 0 < ε → PromiseProblem.NPHard encGraph (GapColoringIndepSet q ε)) :
    ∀ t : ℕ, q ≤ t → PromiseProblem.NPHard encGraph (GapColoring q t) := by
  intro t ht
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (lt_of_lt_of_le hq ht)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hqt : (q : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hinv_le : 1 / (t : ℝ) ≤ 1 / (q : ℝ) := one_div_le_one_div_of_le hqpos hqt
  refine (hHard (1 / (t : ℝ)) (by positivity)).mono
    (fun _ h => mem_yes_GapColoring.mpr h) fun G hno => ?_
  rw [mem_no_GapColoring_of_le ht]
  intro hGt
  obtain ⟨hVpos, hlt⟩ := hno
  rw [min_eq_left hinv_le] at hlt
  have hcard : (G.vertices.toFinset.card : ℝ) ≤ (t : ℝ) * (G.indepNum : ℝ) := by
    exact_mod_cast card_le_mul_indepNum_of_mem_KColoring hGt
  have hmul := mul_lt_mul_of_pos_left hlt htpos
  have hsimp : (t : ℝ) * ((1 / (t : ℝ)) * (G.vertices.toFinset.card : ℝ)) =
      (G.vertices.toFinset.card : ℝ) := by field_simp [htpos.ne']
  linarith

/-! ### Long Code reduction from `d`-to-`d` Label Cover (Section 3.3) -/

/-- Block indexing equivalence `Fin R × Fin d ≃ Fin (d * R)` sending `(i, j)` to `d * i + j`. -/
def blockEquiv (d R : ℕ) (hd : 0 < d) : Fin R × Fin d ≃ Fin (d * R) where
  toFun p := ⟨d * p.1.1 + p.2.1, by nlinarith [p.1.2, p.2.2]⟩
  invFun a := (⟨a.1 / d, Nat.div_lt_of_lt_mul a.2⟩, ⟨a.1 % d, Nat.mod_lt _ hd⟩)
  left_inv p := by
    ext
    · simp only [Nat.mul_add_div hd, Nat.div_eq_of_lt p.2.2, add_zero]
    · simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]
  right_inv a := Fin.ext (Nat.div_add_mod a.1 d)

/-- Parametric Long Code graph builder (abstract constraint type and alphabet size for fast
polynomial-time compilation). -/
private def longCodeGraphGen {C : Type} (K : ℕ) (adj : C → Fin K → Fin K → Bool)
    (g : Encoded.Graph C) : Cslib.Complexity.Graph where
  vertices := (List.range g.vertices).flatMap fun w =>
    (List.finRange K).map fun idx => Nat.pair w idx.1
  edges := g.edges.flatMap fun e =>
    (List.finRange K).flatMap fun idx₁ =>
      (List.finRange K).flatMap fun idx₂ =>
        if adj e.constraint idx₁ idx₂ then [(Nat.pair e.src idx₁.1, Nat.pair e.dst idx₂.1)] else []

private theorem computableInPolyTime_longCodeGraphGen {C : Type} {encC : C ↪ List Bool}
    (K : ℕ) {adj : C → Fin K → Fin K → Bool}
    (hadj : ∀ idx₁ idx₂ : Fin K, ComputableInPolyTime (fun c => adj c idx₁ idx₂) encC encBool) :
    ComputableInPolyTime (longCodeGraphGen K adj) (Encoded.Graph.encoding encC) encGraph := by
  let encG := Encoded.Graph.encoding encC
  let encE := Encoded.Edge.encoding encC
  unfold longCodeGraphGen
  refine encGraph_mk_polyTime ?_ ?_
  · refine ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.range.comp (Encoded.Graph.isPolyTime_vertices .id')) ?_
    refine ComputableInPolyTime.mapConst (List.finRange K) fun idx _ => ?_
    exact ComputableInPolyTime.binary_pair'
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encG encUnary))
      (.const idx.1)
  · refine ComputableInPolyTime.flatMapWithInput (Encoded.Graph.isPolyTime_edges .id') ?_
    have hedge : ComputableInPolyTime (fun p : Encoded.Graph C × Encoded.Edge C => p.2)
        (encPair encG encE) encE := .snd encG encE
    have hsrc : ComputableInPolyTime (fun p : Encoded.Graph C × Encoded.Edge C => p.2.src)
        (encPair encG encE) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (Encoded.Edge.isPolyTime_src hedge)
    have hdst : ComputableInPolyTime (fun p : Encoded.Graph C × Encoded.Edge C => p.2.dst)
        (encPair encG encE) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (Encoded.Edge.isPolyTime_dst hedge)
    have hcon := Encoded.Edge.isPolyTime_constraint hedge
    refine ComputableInPolyTime.flatMapConst (List.finRange K) fun idx₁ _ => ?_
    refine ComputableInPolyTime.flatMapConst (List.finRange K) fun idx₂ _ => ?_
    have hpair : ComputableInPolyTime
        (fun p : Encoded.Graph C × Encoded.Edge C =>
          (Nat.pair p.2.src idx₁.1, Nat.pair p.2.dst idx₂.1))
        (encPair encG encE) (encPair encNat encNat) :=
      (ComputableInPolyTime.binary_pair' hsrc (.const idx₁.1)).prod
        (ComputableInPolyTime.binary_pair' hdst (.const idx₂.1))
    have hsingle := (ComputableInPolyTime.cons (encPair encNat encNat)).comp
      (hpair.prod (.const []))
    exact ((hadj idx₁ idx₂).comp hcon).ite hsingle (.const [])

/-- Long Code adjacency predicate for a `d`-to-`d` constraint `c = (π₁, π₂)` and a Markov chain `T`
on `Fin d → Fin q`: `(x, y)` gets an edge iff `T` assigns positive transition probability to every
aligned `d`-tuple block `(x ∘ π₁, y ∘ π₂)`. -/
noncomputable def longCodeAdj {d R q : ℕ} (hd : 0 < d)
    (T : Matrix (Fin d → Fin q) (Fin d → Fin q) ℝ)
    (c : DToDConstraint d R) (x y : Fin (d * R) → Fin q) : Bool :=
  @decide (∀ i : Fin R,
    0 < T (fun j : Fin d => x (c.1 (blockEquiv d R hd (i, j))))
      (fun j : Fin d => y (c.2 (blockEquiv d R hd (i, j)))))
    (Classical.propDecidable _)

/-- The Long Code reduction mapping a `d`-to-`d` Label Cover instance `g` to an undirected graph
with vertices `Nat.pair w (rank x)` (`w < g.vertices`, `x : Fin (d * R) → Fin q`). -/
noncomputable def longCodeGraph {d R q : ℕ} (hd : 0 < d)
    (T : Matrix (Fin d → Fin q) (Fin d → Fin q) ℝ) :
    Encoded.Graph (DToDConstraint d R) → Cslib.Complexity.Graph :=
  let rankX := Fintype.equivFin (Fin (d * R) → Fin q)
  longCodeGraphGen (Fintype.card (Fin (d * R) → Fin q))
    (fun c idx₁ idx₂ => longCodeAdj hd T c (rankX.symm idx₁) (rankX.symm idx₂))

/-- `longCodeGraph` is computable in polynomial time for fixed `d`, `R`, `q`, `T`. -/
theorem computableInPolyTime_longCodeGraph {d R q : ℕ} (hd : 0 < d)
    (T : Matrix (Fin d → Fin q) (Fin d → Fin q) ℝ) :
    ComputableInPolyTime (longCodeGraph (R := R) hd T)
      (Encoded.Graph.encoding (encFinite (DToDConstraint d R))) encGraph := by
  unfold longCodeGraph
  exact computableInPolyTime_longCodeGraphGen
    (encC := encFinite (DToDConstraint d R))
    (Fintype.card (Fin (d * R) → Fin q))
    (fun _ _ => ComputableInPolyTime.of_finite _)

private theorem mem_vertices_longCodeGraph_iff {d R q : ℕ} (hd : 0 < d)
    (T : Matrix (Fin d → Fin q) (Fin d → Fin q) ℝ)
    (g : Encoded.Graph (DToDConstraint d R)) (v : ℕ) :
    v ∈ (longCodeGraph (R := R) hd T g).vertices ↔
      ∃ w < g.vertices, ∃ x : Fin (d * R) → Fin q,
        v = Nat.pair w (Fintype.equivFin (Fin (d * R) → Fin q) x).1 := by
  let rankX := Fintype.equivFin (Fin (d * R) → Fin q)
  simp only [longCodeGraph, longCodeGraphGen, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_finRange, true_and]
  constructor
  · rintro ⟨w, hw, idx, rfl⟩
    exact ⟨w, hw, rankX.symm idx, by simp [rankX]⟩
  · rintro ⟨w, hw, x, rfl⟩
    exact ⟨w, hw, rankX x, rfl⟩

private theorem card_vertices_longCodeGraph {d R q : ℕ} (hd : 0 < d)
    (T : Matrix (Fin d → Fin q) (Fin d → Fin q) ℝ)
    (g : Encoded.Graph (DToDConstraint d R)) :
    (longCodeGraph (R := R) hd T g).vertices.toFinset.card =
      g.vertices * Fintype.card (Fin (d * R) → Fin q) := by
  let X := Fin (d * R) → Fin q
  let rankX := Fintype.equivFin X
  let V := (longCodeGraph (R := R) hd T g).vertices.toFinset
  have hbij : V.card = ((Finset.range g.vertices) ×ˢ (Finset.univ : Finset X)).card := by
    refine Finset.card_bij (fun v hv => (Nat.unpair v).1 |> fun w =>
      (w, rankX.symm ⟨(Nat.unpair v).2, by
        obtain ⟨w', hw', x, hv_eq⟩ :=
          (mem_vertices_longCodeGraph_iff hd T g v).mp (List.mem_toFinset.mp hv)
        rw [hv_eq, Nat.unpair_pair]
        exact (rankX x).2⟩)) ?_ ?_ ?_
    · intro v hv
      obtain ⟨w', hw', x, hv_eq⟩ :=
        (mem_vertices_longCodeGraph_iff hd T g v).mp (List.mem_toFinset.mp hv)
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_univ _⟩
      simpa [hv_eq] using hw'
    · intro v₁ hv₁ v₂ hv₂ heq
      obtain ⟨w₁, _, x₁, rfl⟩ :=
        (mem_vertices_longCodeGraph_iff hd T g v₁).mp (List.mem_toFinset.mp hv₁)
      obtain ⟨w₂, _, x₂, rfl⟩ :=
        (mem_vertices_longCodeGraph_iff hd T g v₂).mp (List.mem_toFinset.mp hv₂)
      simp only [Nat.unpair_pair] at heq
      have hw : w₁ = w₂ := congrArg Prod.fst heq
      have hx : rankX.symm (rankX x₁) = rankX.symm (rankX x₂) := by
        simpa using congrArg Prod.snd heq
      have hx' : x₁ = x₂ := by simpa using hx
      rw [hw, hx']
    · rintro ⟨w, x⟩ hwx
      have hw : w < g.vertices := Finset.mem_range.mp (Finset.mem_product.mp hwx).1
      refine ⟨Nat.pair w (rankX x).1, List.mem_toFinset.mpr
        ((mem_vertices_longCodeGraph_iff hd T g _).mpr ⟨w, hw, x, rfl⟩), ?_⟩
      ext
      · simp
      · simp [rankX]
  rw [hbij, Finset.card_product, Finset.card_range, Finset.card_univ]

private theorem mem_edges_longCodeGraph_iff {d R q : ℕ} (hd : 0 < d)
    (T : Matrix (Fin d → Fin q) (Fin d → Fin q) ℝ)
    (g : Encoded.Graph (DToDConstraint d R)) (u v : ℕ) :
    (u, v) ∈ (longCodeGraph (R := R) hd T g).edges ↔
      ∃ e ∈ g.edges, ∃ x y : Fin (d * R) → Fin q,
        longCodeAdj hd T e.constraint x y = true ∧
        u = Nat.pair e.src (Fintype.equivFin (Fin (d * R) → Fin q) x).1 ∧
        v = Nat.pair e.dst (Fintype.equivFin (Fin (d * R) → Fin q) y).1 := by
  let rankX := Fintype.equivFin (Fin (d * R) → Fin q)
  simp only [longCodeGraph, longCodeGraphGen, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨e, he, idx₁, idx₂, hmem⟩
    split_ifs at hmem with hadj
    · have hp := List.mem_singleton.mp hmem
      refine ⟨e, he, rankX.symm idx₁, rankX.symm idx₂, hadj, ?_, ?_⟩
      · simpa [rankX] using congrArg Prod.fst hp
      · simpa [rankX] using congrArg Prod.snd hp
    · cases hmem
  · rintro ⟨e, he, x, y, hadj, rfl, rfl⟩
    refine ⟨e, he, rankX x, rankX y, ?_⟩
    simp [rankX, hadj]

/-- **Completeness of `longCodeGraph`**: if `g` is a satisfiable `d`-to-`d` Label Cover instance
and `T` is supported on disjoint tuples, then `longCodeGraph hd T g` is `q`-colorable. -/
theorem longCodeGraph_completeness {d R q : ℕ} (hd : 0 < d) (hq : 0 < q)
    {T : Matrix (Fin d → Fin q) (Fin d → Fin q) ℝ}
    (hT_disj : ∀ u v : Fin d → Fin q, 0 < T u v → Disjoint (tupleSupport u) (tupleSupport v))
    {g : Encoded.Graph (DToDConstraint d R)}
    (hsat : (g.toGraph (dToDEval d R)).Satisfiable) :
    longCodeGraph (R := R) hd T g ∈ KColoring q := by
  classical
  obtain ⟨σ, hσ⟩ := hsat
  let X := Fin (d * R) → Fin q
  let rankX := Fintype.equivFin X
  rw [mem_KColoring_iff]
  let color : ℕ → ℕ := fun v =>
    if h : (Nat.unpair v).2 < Fintype.card X then
      (rankX.symm ⟨(Nat.unpair v).2, h⟩ (σ (Nat.unpair v).1)).1
    else 0
  refine ⟨color, fun v _ => ?_, fun u _ v _ hadj => ?_⟩
  · dsimp only [color]
    split_ifs
    · exact (rankX.symm _ _).2
    · exact hq
  · have hpair_ne {u' v' : ℕ} (he : (u', v') ∈ (longCodeGraph (R := R) hd T g).edges) :
        color u' ≠ color v' := by
      rw [mem_edges_longCodeGraph_iff hd T g] at he
      obtain ⟨e, he_mem, x, y, hadj_xy, rfl, rfl⟩ := he
      obtain ⟨k, hk⟩ := List.mem_iff_get.mp he_mem
      have hsat_e := hσ k
      simp only [ConstraintGraph.Satisfies, Encoded.Graph.toGraph, hk] at hsat_e
      rw [dToDEval_eq_dToDRel] at hsat_e
      obtain ⟨i, p, r, hp_eq, hr_eq⟩ := (dToDRel_eq_true_iff hd _ _).mp hsat_e
      have hpos_i : 0 < T (fun j : Fin d => x (e.constraint.1 (blockEquiv d R hd (i, j))))
          (fun j : Fin d => y (e.constraint.2 (blockEquiv d R hd (i, j)))) := by
        simp only [longCodeAdj, decide_eq_true_eq] at hadj_xy
        exact hadj_xy i
      have hdisj := hT_disj _ _ hpos_i
      have ha_eq : σ e.src = e.constraint.1 (blockEquiv d R hd (i, p)) := by
        have h1 : e.constraint.1.symm (σ e.src) = blockEquiv d R hd (i, p) :=
          Fin.ext hp_eq
        rw [← h1, Equiv.apply_symm_apply]
      have hb_eq : σ e.dst = e.constraint.2 (blockEquiv d R hd (i, r)) := by
        have h2 : e.constraint.2.symm (σ e.dst) = blockEquiv d R hd (i, r) :=
          Fin.ext hr_eq
        rw [← h2, Equiv.apply_symm_apply]
      have hmem1 : x (σ e.src) ∈
          tupleSupport (fun j : Fin d => x (e.constraint.1 (blockEquiv d R hd (i, j)))) := by
        rw [ha_eq]
        exact mem_tupleSupport.mpr ⟨p, rfl⟩
      have hmem2 : y (σ e.dst) ∈
          tupleSupport (fun j : Fin d => y (e.constraint.2 (blockEquiv d R hd (i, j)))) := by
        rw [hb_eq]
        exact mem_tupleSupport.mpr ⟨r, rfl⟩
      have hne_val : x (σ e.src) ≠ y (σ e.dst) := fun heq =>
        Finset.disjoint_left.mp hdisj hmem1 (heq ▸ hmem2)
      have hcu : color (Nat.pair e.src (rankX x).1) = (x (σ e.src)).1 := by
        dsimp only [color]
        simp only [Nat.unpair_pair, (rankX x).2, ↓reduceDIte, Fin.eta]
        simp [rankX]
      have hcv : color (Nat.pair e.dst (rankX y).1) = (y (σ e.dst)).1 := by
        dsimp only [color]
        simp only [Nat.unpair_pair, (rankX y).2, ↓reduceDIte, Fin.eta]
        simp [rankX]
      rw [hcu, hcv]
      exact Fin.val_ne_of_ne hne_val
    rcases (Cslib.Complexity.Graph.toSimpleGraph_adj.mp hadj).2 with h1 | h2
    · exact hpair_ne h1
    · exact (hpair_ne h2).symm

/-- **Soundness of `longCodeGraph`** (Section 3.3): given a symmetric doubly stochastic Markov chain
`T` on `Fin d → Fin q` with `r(T) < 1` and `ε₀ > 0`, there exists `t > 0` such that whenever `g` is
a loopless `d`-to-`d` Label Cover instance with `isat_t(g) < ε₀ / 2`, `longCodeGraph hd T g` has
independence number `< ε₀ * |V|`. -/
theorem exists_t_longCodeGraph_soundness {d q : ℕ} (hd : 0 < d) (hq : 0 < q)
    {T : Matrix (Fin d → Fin q) (Fin d → Fin q) ℝ}
    (hT_symm : Tᵀ = T) (hT_ds : T ∈ doublyStochastic ℝ (Fin d → Fin q))
    (hT_rho : markovSpectralRadius T < 1)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ t : ℕ, 0 < t ∧
      ∀ (R : ℕ) (g : Encoded.Graph (DToDConstraint d R)),
        g.WellFormed → 0 < g.vertices → (∀ e ∈ g.edges, e.src ≠ e.dst) →
        isatVal d R t g < ε₀ / 2 →
        ((longCodeGraph (R := R) hd T g).indepNum : ℝ) <
          ε₀ * ((longCodeGraph (R := R) hd T g).vertices.toFinset.card : ℝ) := by
  have : NeZero q := ⟨hq.ne'⟩
  obtain ⟨δ, k, hδ, hk, hdmr⟩ := dinur_mossel_regev_theorem hT_symm hT_ds hT_rho
    (show 0 < ε₀ / 2 by linarith)
  let t : ℕ := Nat.floor ((d : ℝ) ^ 2 * (k : ℝ) / δ) + 1
  have ht : 0 < t := Nat.succ_pos _
  refine ⟨t, ht, fun R g _ hVpos hloopless hisat => ?_⟩
  by_contra hge
  push Not at hge
  classical
  let G' := longCodeGraph (R := R) hd T g
  let X := Fin (d * R) → Fin q
  let rankX := Fintype.equivFin X
  obtain ⟨S, hSV, hSind, hScard⟩ := mem_IndependentSet_iff_mk.mp G'.indepNum_mem_IndependentSet
  have hSge : ε₀ * (G'.vertices.toFinset.card : ℝ) ≤ (S.card : ℝ) := by
    rw [hScard]; exact hge
  have hVcard : G'.vertices.toFinset.card = g.vertices * Fintype.card X :=
    card_vertices_longCodeGraph hd T g
  have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := by
    have : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨fun _ => 0⟩
    exact_mod_cast this
  have hVposR : (0 : ℝ) < (g.vertices : ℝ) := by exact_mod_cast hVpos
  -- Indicator functions g_w : X → {0, 1} for each vertex w of g
  let gw (w : ℕ) (x : X) : ℝ := if Nat.pair w (rankX x).1 ∈ S then 1 else 0
  have hgw01 (w : ℕ) (x : X) : gw w x ∈ Set.Icc 0 1 := by
    dsimp only [gw]; split_ifs <;> norm_num
  have hgw_exp (w : ℕ) :
      expectFin (gw w) =
        ((Finset.univ.filter fun x : X => Nat.pair w (rankX x).1 ∈ S).card : ℝ) /
          (Fintype.card X : ℝ) := by
    rw [expectFin_eq_sum_div]
    congr 1
    simp [gw, Finset.sum_boole]
  have hSsum : S.card = ∑ w ∈ Finset.range g.vertices,
      (Finset.univ.filter fun x : X => Nat.pair w (rankX x).1 ∈ S).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij
      (fun v hv =>
        (⟨(Nat.unpair v).1, rankX.symm ⟨(Nat.unpair v).2, by
          obtain ⟨_, _, x, hv_eq⟩ := (mem_vertices_longCodeGraph_iff hd T g v).mp (hSV v hv)
          rw [hv_eq, Nat.unpair_pair]; exact (rankX x).2⟩⟩ : Σ _ : ℕ, X))
      ?_ ?_ ?_
    · intro v hv
      obtain ⟨w, hw, x, hv_eq⟩ := (mem_vertices_longCodeGraph_iff hd T g v).mp (hSV v hv)
      refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by simpa [hv_eq] using hw),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simpa [hv_eq, rankX] using hv
    · intro v₁ hv₁ v₂ hv₂ heq
      obtain ⟨w₁, _, x₁, rfl⟩ := (mem_vertices_longCodeGraph_iff hd T g v₁).mp (hSV v₁ hv₁)
      obtain ⟨w₂, _, x₂, rfl⟩ := (mem_vertices_longCodeGraph_iff hd T g v₂).mp (hSV v₂ hv₂)
      have hw : w₁ = w₂ := by simpa using congrArg Sigma.fst heq
      have hx : x₁ = x₂ := by
        have h2 := congrArg (fun p : Σ _ : ℕ, X => p.2) heq
        simpa [rankX] using h2
      rw [hw, hx]
    · rintro ⟨w, x⟩ hwx
      have hw := Finset.mem_range.mp (Finset.mem_sigma.mp hwx).1
      have hxS := (Finset.mem_filter.mp (Finset.mem_sigma.mp hwx).2).2
      refine ⟨Nat.pair w (rankX x).1, hxS, ?_⟩
      refine Sigma.ext (by simp) (heq_of_eq (by simp [rankX]))
  -- Heavy blocks Z = {w < g.vertices | ε₀ / 2 ≤ expectFin (gw w)}
  let Z : Finset ℕ := (Finset.range g.vertices).filter fun w => ε₀ / 2 ≤ expectFin (gw w)
  have hZ_ge : (ε₀ / 2) * (g.vertices : ℝ) ≤ (Z.card : ℝ) := by
    have hsum_exp : ε₀ * (g.vertices : ℝ) ≤ ∑ w ∈ Finset.range g.vertices, expectFin (gw w) := by
      have h1 : ε₀ * ((g.vertices : ℝ) * (Fintype.card X : ℝ)) ≤ (S.card : ℝ) := by
        rwa [hVcard, Nat.cast_mul] at hSge
      have h2 : (S.card : ℝ) = (∑ w ∈ Finset.range g.vertices, expectFin (gw w)) *
          (Fintype.card X : ℝ) := by
        rw [Finset.sum_mul]
        have h3 : (S.card : ℝ) = ∑ w ∈ Finset.range g.vertices,
            ((Finset.univ.filter fun x : X => Nat.pair w (rankX x).1 ∈ S).card : ℝ) := by
          exact_mod_cast hSsum
        rw [h3]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [hgw_exp, div_mul_cancel₀ _ hXpos.ne']
      nlinarith
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.range g.vertices)
      (fun w => ε₀ / 2 ≤ expectFin (gw w)) (fun w => expectFin (gw w))).symm
    have hgood_le : ∑ w ∈ Z, expectFin (gw w) ≤ (Z.card : ℝ) := by
      calc ∑ w ∈ Z, expectFin (gw w)
          ≤ ∑ _w ∈ Z, (1 : ℝ) := Finset.sum_le_sum fun w _ =>
            (expectFin_mono fun x => (hgw01 w x).2).trans (expectFin_const 1).le
        _ = (Z.card : ℝ) := by simp
    have hbad_le : ∑ w ∈ (Finset.range g.vertices).filter (fun w => ¬(ε₀ / 2 ≤ expectFin (gw w))),
        expectFin (gw w) ≤ (ε₀ / 2) * (g.vertices : ℝ) := by
      calc ∑ w ∈ (Finset.range g.vertices).filter (fun w => ¬(ε₀ / 2 ≤ expectFin (gw w))),
              expectFin (gw w)
          ≤ ∑ _w ∈ (Finset.range g.vertices).filter (fun w => ¬(ε₀ / 2 ≤ expectFin (gw w))),
              (ε₀ / 2) := Finset.sum_le_sum fun w hw => by
                have := (Finset.mem_filter.mp hw).2; linarith
        _ = (((Finset.range g.vertices).filter
              (fun w => ¬(ε₀ / 2 ≤ expectFin (gw w)))).card : ℝ) * (ε₀ / 2) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (g.vertices : ℝ) * (ε₀ / 2) := by
              refine mul_le_mul_of_nonneg_right ?_ (by linarith)
              have : ((Finset.range g.vertices).filter
                (fun w => ¬(ε₀ / 2 ≤ expectFin (gw w)))).card ≤ g.vertices :=
                (Finset.card_filter_le _ _).trans (by simp)
              exact_mod_cast this
        _ = (ε₀ / 2) * (g.vertices : ℝ) := mul_comm _ _
    linarith
  -- Construct t-valid labeling L on Z using degree-(d * k) influences
  obtain ⟨B⟩ := exists_orthonormalBasisFin (A := Fin q)
  let L (w : ℕ) : Finset (Fin (d * R)) :=
    Finset.univ.filter fun a : Fin (d * R) => δ / (d : ℝ) ≤ lowDegInfluence B (d * k) (gw w) a
  have hdposR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hL_card (w : ℕ) : (L w).card ≤ t := by
    have hsum_le := sum_lowDegInfluence_le B (d * k) (hgw01 w)
    have hmarkov : ((L w).card : ℝ) * (δ / (d : ℝ)) ≤ (d * k : ℕ) := by
      calc ((L w).card : ℝ) * (δ / (d : ℝ))
          = ∑ _a ∈ L w, (δ / (d : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ L w, lowDegInfluence B (d * k) (gw w) a :=
            Finset.sum_le_sum fun a ha => (Finset.mem_filter.mp ha).2
        _ ≤ ∑ a : Fin (d * R), lowDegInfluence B (d * k) (gw w) a :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun a _ _ => lowDegInfluence_nonneg B (d * k) (gw w) a
        _ ≤ ((d * k : ℕ) : ℝ) := hsum_le
    have hbound : ((L w).card : ℝ) ≤ (d : ℝ) ^ 2 * (k : ℝ) / δ := by
      rw [le_div_iff₀ hδ]
      rw [Nat.cast_mul] at hmarkov
      have hmul := mul_le_mul_of_nonneg_right hmarkov hdposR.le
      have hsimp : ((L w).card : ℝ) * (δ / (d : ℝ)) * (d : ℝ) = ((L w).card : ℝ) * δ := by
        field_simp [hdposR.ne']
      nlinarith
    have hlt_t : ((L w).card : ℝ) < (t : ℝ) :=
      hbound.trans_lt (by
        dsimp only [t]
        push_cast
        exact Nat.lt_floor_add_one _)
    exact Nat.le_of_lt (by exact_mod_cast hlt_t)
  -- Show (Z, L) is a t-valid partial labeling of g
  have hvalid : IsTValidLabeling d R t g Z L := by
    refine ⟨Finset.filter_subset _ _, fun w _ => hL_card w, fun e he hu hv => ?_⟩
    let σ₁ : Fin R × Fin d ≃ Fin (d * R) := (blockEquiv d R hd).trans e.constraint.1
    let σ₂ : Fin R × Fin d ≃ Fin (d * R) := (blockEquiv d R hd).trans e.constraint.2
    let f : (Fin R × Fin d → Fin q) → ℝ := fun z => gw e.src (fun a => z (σ₁.symm a))
    let h : (Fin R × Fin d → Fin q) → ℝ := fun z => gw e.dst (fun a => z (σ₂.symm a))
    let fbar : (Fin R → Fin d → Fin q) → ℝ := groupFunc f
    let hbar : (Fin R → Fin d → Fin q) → ℝ := groupFunc h
    let e₁ : (Fin R → Fin d → Fin q) ≃ X :=
      (Equiv.curry (Fin R) (Fin d) (Fin q)).symm.trans (Equiv.arrowCongr σ₁ (Equiv.refl (Fin q)))
    let e₂ : (Fin R → Fin d → Fin q) ≃ X :=
      (Equiv.curry (Fin R) (Fin d) (Fin q)).symm.trans (Equiv.arrowCongr σ₂ (Equiv.refl (Fin q)))
    have hfbar_eq : fbar = fun y => gw e.src (e₁ y) := by
      funext y; exact groupFunc_apply f y
    have hhbar_eq : hbar = fun y => gw e.dst (e₂ y) := by
      funext y; exact groupFunc_apply h y
    have hfbar01 (y : Fin R → Fin d → Fin q) : fbar y ∈ Set.Icc 0 1 := by
      rw [hfbar_eq]; exact hgw01 e.src _
    have hhbar01 (y : Fin R → Fin d → Fin q) : hbar y ∈ Set.Icc 0 1 := by
      rw [hhbar_eq]; exact hgw01 e.dst _
    have hEf : ε₀ / 2 ≤ expectFin fbar := by
      rw [hfbar_eq, expectFin_comp_equiv e₁ (gw e.src)]
      exact (Finset.mem_filter.mp hu).2
    have hEh : ε₀ / 2 ≤ expectFin hbar := by
      rw [hhbar_eq, expectFin_comp_equiv e₂ (gw e.dst)]
      exact (Finset.mem_filter.mp hv).2
    -- Inner product ⟨fbar, T^{⊗R} hbar⟩ = 0 by independence of S
    have hinner0 : innerFin fbar (markovTensorOp T hbar) = 0 := by
      rw [innerFin_eq_expectFin, expectFin_eq_sum_div]
      refine div_eq_zero_iff.mpr (Or.inl ?_)
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [markovTensorOp_eq_sum, Finset.mul_sum]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hprod : ∏ i : Fin R, T (y i) (z i) = 0
      · rw [hprod, zero_mul, mul_zero]
      · have hTnn : ∀ u v, 0 ≤ T u v := (mem_doublyStochastic.mp hT_ds).1
        have hpos_all : ∀ i : Fin R, 0 < T (y i) (z i) := fun i => by
          have hne_i : T (y i) (z i) ≠ 0 := fun h0 =>
            hprod (Finset.prod_eq_zero (Finset.mem_univ i) h0)
          exact lt_of_le_of_ne (hTnn _ _) hne_i.symm
        -- Show fbar y * hbar z = 0 since (e₁ y, e₂ z) is an edge of G'
        have hadj_yz : longCodeAdj hd T e.constraint (e₁ y) (e₂ z) = true := by
          simp only [longCodeAdj, decide_eq_true_eq]
          intro i
          have h1 : (fun j : Fin d => e₁ y (e.constraint.1 (blockEquiv d R hd (i, j)))) = y i := by
            funext j
            change y (σ₁.symm (σ₁ (i, j))).1 (σ₁.symm (σ₁ (i, j))).2 = y i j
            simp
          have h2 : (fun j : Fin d => e₂ z (e.constraint.2 (blockEquiv d R hd (i, j)))) = z i := by
            funext j
            change z (σ₂.symm (σ₂ (i, j))).1 (σ₂.symm (σ₂ (i, j))).2 = z i j
            simp
          rw [h1, h2]
          exact hpos_all i
        have hedge_G' :
            (Nat.pair e.src (rankX (e₁ y)).1, Nat.pair e.dst (rankX (e₂ z)).1) ∈ G'.edges :=
          (mem_edges_longCodeGraph_iff hd T g _ _).mpr ⟨e, he, e₁ y, e₂ z, hadj_yz, rfl, rfl⟩
        have hne_pair :
            Nat.pair e.src (rankX (e₁ y)).1 ≠ Nat.pair e.dst (rankX (e₂ z)).1 := fun hEq =>
          hloopless e he (Nat.pair_eq_pair.mp hEq).1
        have hadj_G' : G'.toSimpleGraph.Adj
            (Nat.pair e.src (rankX (e₁ y)).1) (Nat.pair e.dst (rankX (e₂ z)).1) :=
          Cslib.Complexity.Graph.toSimpleGraph_adj.mpr ⟨hne_pair, Or.inl hedge_G'⟩
        have hprod_ind : fbar y * hbar z = 0 := by
          rw [hfbar_eq, hhbar_eq]
          dsimp only [gw]
          split_ifs with h1 h2
          · exact False.elim (hSind h1 h2 hne_pair hadj_G')
          · ring
          · ring
          · ring
        calc fbar y * ((∏ i : Fin R, T (y i) (z i)) * hbar z)
            = (∏ i : Fin R, T (y i) (z i)) * (fbar y * hbar z) := by ring
          _ = 0 := by rw [hprod_ind, mul_zero]
    -- Apply Theorem 7 (Dinur–Mossel–Regev) to fbar and hbar with basis B.pow d
    obtain ⟨i, hIf, hIh⟩ := hdmr (Fin R) (B.pow d) fbar hbar hfbar01 hhbar01 hEf hEh hinner0
    -- Apply Lemma 6 to find coordinates (i, j₁) and (i, j₂) with influence ≥ δ / d
    have hsum_f : δ ≤ ∑ j : Fin d, lowDegInfluence B (d * k) f (i, j) :=
      hIf.trans (lowDegInfluence_groupFunc_le B k f i)
    have hsum_h : δ ≤ ∑ j : Fin d, lowDegInfluence B (d * k) h (i, j) :=
      hIh.trans (lowDegInfluence_groupFunc_le B k h i)
    have hex_j {F : Fin d → ℝ} (hF : δ ≤ ∑ j : Fin d, F j) : ∃ j : Fin d, δ / (d : ℝ) ≤ F j := by
      by_contra hall
      push Not at hall
      have hlt : ∑ j : Fin d, F j < ∑ _j : Fin d, (δ / (d : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
          fun j _ => hall j
      have hconst : ∑ _j : Fin d, (δ / (d : ℝ)) = δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_div_cancel₀ _ hdposR.ne']
      linarith
    obtain ⟨j₁, hj₁⟩ := hex_j hsum_f
    obtain ⟨j₂, hj₂⟩ := hex_j hsum_h
    -- Relate influences of f, h back to gw e.src, gw e.dst via σ₁, σ₂
    have hinf₁ : lowDegInfluence B (d * k) (gw e.src) (σ₁ (i, j₁)) =
        lowDegInfluence B (d * k) f (i, j₁) :=
      (lowDegInfluence_comp_equiv B (d * k) σ₁ (gw e.src) (i, j₁)).symm
    have hinf₂ : lowDegInfluence B (d * k) (gw e.dst) (σ₂ (i, j₂)) =
        lowDegInfluence B (d * k) h (i, j₂) :=
      (lowDegInfluence_comp_equiv B (d * k) σ₂ (gw e.dst) (i, j₂)).symm
    refine ⟨σ₁ (i, j₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinf₁.symm ▸ hj₁⟩,
      σ₂ (i, j₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinf₂.symm ▸ hj₂⟩, ?_⟩
    rw [dToDEval_eq_dToDRel]
    simp only [σ₁, σ₂, Equiv.trans_apply, Equiv.symm_apply_apply]
    exact (dToDRel_eq_true_iff hd _ _).mpr ⟨i, j₁, j₂, rfl, rfl⟩
  -- Contradiction with isatVal d R t g < ε₀ / 2
  have hlt := (isatVal_lt_iff hVpos).mp hisat Z L hvalid
  linarith

/-- General Long Code NP-hardness transfer from `DToDConjecture d` using any symmetric doubly
stochastic disjoint-support Markov chain `T` on `Fin d → Fin q` with `r(T) < 1`. -/
theorem gapColoringIndepSet_npHard_of_markovChain {d q : ℕ} (hd : 0 < d) (hq : 0 < q)
    {T : Matrix (Fin d → Fin q) (Fin d → Fin q) ℝ}
    (hT_symm : Tᵀ = T) (hT_ds : T ∈ doublyStochastic ℝ (Fin d → Fin q))
    (hT_rho : markovSpectralRadius T < 1)
    (hT_disj : ∀ u v : Fin d → Fin q, 0 < T u v → Disjoint (tupleSupport u) (tupleSupport v))
    (hConj : DToDConjecture d) :
    ∀ ε : ℝ, 0 < ε → PromiseProblem.NPHard encGraph (GapColoringIndepSet q ε) := by
  intro ε hε
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  let ε₀ : ℝ := min ε (1 / (q : ℝ))
  have hε₀_pos : 0 < ε₀ := lt_min hε (by positivity)
  have hε₀_le_one : ε₀ ≤ 1 := by
    have h1q : 1 / (q : ℝ) ≤ 1 := by
      rw [div_le_one hqpos]; exact_mod_cast hq
    exact (min_le_right _ _).trans h1q
  obtain ⟨t, ht, hsound⟩ := exists_t_longCodeGraph_soundness hd hq hT_symm hT_ds hT_rho hε₀_pos
  obtain ⟨R, hR, hhard⟩ := hConj (ε₀ / 2) (by linarith) (by linarith) t ht
  refine hhard.trans ⟨longCodeGraph (R := R) hd T, computableInPolyTime_longCodeGraph hd T, ?_, ?_⟩
  · intro g hg
    obtain ⟨_, _, _, hsat⟩ := mem_yes_GapDToDLabelCover.mp hg
    exact longCodeGraph_completeness hd hq hT_disj hsat
  · intro g hg
    obtain ⟨hwf, hVpos, hloopless, _, hisat⟩ := mem_no_GapDToDLabelCover.mp hg
    have hε' : min (ε₀ / 2) 1 = ε₀ / 2 := min_eq_left (by linarith)
    rw [hε'] at hisat
    refine ⟨?_, hsound R g hwf hVpos hloopless hisat⟩
    rw [card_vertices_longCodeGraph hd T g]
    have hXpos : 0 < Fintype.card (Fin (d * R) → Fin q) :=
      Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0, hq⟩⟩
    positivity

/-! ### Theorem 9 and Theorem 1 -/

/-- **Theorem 9** (explicit `q = 2 * d` for `d ≥ 2`): assuming Conjecture 4 (`DToDConjecture d`)
for `d ≥ 2`, for every `ε > 0` it is NP-hard to distinguish `(2 * d)`-colorable graphs from graphs
with no independent set of relative size `min ε (1 / (2 * d))`. -/
theorem theorem9_gapColoringIndepSet_two_mul {d : ℕ} (hd : 2 ≤ d)
    (hConj : DToDConjecture d) :
    ∀ ε : ℝ, 0 < ε → PromiseProblem.NPHard encGraph (GapColoringIndepSet (2 * d) ε) := by
  obtain ⟨T, hsymm, hds, hrho, hdisj⟩ := exists_disjoint_symmetric_markovChain hd le_rfl
  exact gapColoringIndepSet_npHard_of_markovChain (by omega) (by omega)
    hsymm hds hrho hdisj hConj

/-- **Theorem 9** (unified for all `d ≥ 1`): assuming Conjecture 4 (`DToDConjecture d`) for a
constant `d ≥ 1`, there exists `q > 0` (`q = 2 * d` for `d ≥ 2`, `q = 3` for `d = 1`) such that for
every `ε > 0`, `GapColoringIndepSet q ε` is NP-hard. -/
theorem theorem9_gapColoringIndepSet {d : ℕ} (hd : 1 ≤ d) (hConj : DToDConjecture d) :
    ∃ q : ℕ, 0 < q ∧ ∀ ε : ℝ, 0 < ε →
      PromiseProblem.NPHard encGraph (GapColoringIndepSet q ε) := by
  by_cases hd2 : 2 ≤ d
  · exact ⟨2 * d, by omega, theorem9_gapColoringIndepSet_two_mul hd2 hConj⟩
  · have hd1 : d = 1 := by omega
    subst hd1
    obtain ⟨T, hsymm, hds, hrho, hdisj⟩ := exists_disjoint_symmetric_markovChain_one
    exact ⟨3, by norm_num,
      gapColoringIndepSet_npHard_of_markovChain (by norm_num) (by norm_num)
        hsymm hds hrho hdisj hConj⟩

/-- **Theorem 1** (multigraph variant): assuming the multigraph exact `d`-to-1 Conjecture for any
constant `d ≥ 1`, for every integer `t ≥ 3`, distinguishing `3`-colorable graphs from non-`t`-
colorable graphs (`GapColoring 3 t`) is NP-hard. -/
theorem theorem1_threeColoring_npHard_of_multigraph {d : ℕ} (hd : 1 ≤ d)
    (hConj : MultigraphExactDTo1Conjecture d) :
    ∀ t : ℕ, 3 ≤ t → PromiseProblem.NPHard encGraph (GapColoring 3 t) := by
  have hDToD := multigraphExactDTo1Conjecture_imp_dToDConjecture hd hConj
  obtain ⟨q, hq, hIndep⟩ := theorem9_gapColoringIndepSet hd hDToD
  exact gapColoring_three_npHard_of_exists_q
    ⟨q, gapColoring_npHard_of_gapColoringIndepSet hq hIndep⟩

/-- **Theorem 1**: assuming the (Exact) `d`-to-1 Conjecture (`ExactDTo1Conjecture d`, Conjecture 3)
for some constant `d ≥ 1`, for every positive integer `t ≥ 3`, it is NP-hard to color a
`3`-colorable graph with `t` colors (`GapColoring 3 t`). -/
theorem theorem1_threeColoring_npHard {d : ℕ} (hd : 1 ≤ d)
    (hConj : ExactDTo1Conjecture d) :
    ∀ t : ℕ, 3 ≤ t → PromiseProblem.NPHard encGraph (GapColoring 3 t) :=
  theorem1_threeColoring_npHard_of_multigraph hd (exactDTo1Conjecture_imp_multigraph hConj)

/-! ### Intended-domain non-vacuity witnesses -/

/-- The complete graph `K_n` on vertices `0, ..., n - 1` as a `Cslib.Complexity.Graph`. -/
def completeGraph (n : ℕ) : Cslib.Complexity.Graph where
  vertices := List.range n
  edges := (List.range n).flatMap fun u =>
    ((List.range n).filter fun v => !(u == v)).map fun v => (u, v)

private theorem completeGraph_adj_iff (n u v : ℕ) (hu : u < n) (hv : v < n) :
    (completeGraph n).toSimpleGraph.Adj u v ↔ u ≠ v := by
  rw [Cslib.Complexity.Graph.toSimpleGraph_adj]
  simp only [completeGraph, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Bool.not_eq_true', beq_eq_false_iff_ne, Prod.mk.injEq]
  constructor
  · exact fun h => h.1
  · intro hne
    exact ⟨hne, Or.inl ⟨u, hu, v, ⟨hv, hne⟩, rfl, rfl⟩⟩

/-- Non-vacuity of `GapColoring 3 t`: for every `t ≥ 3`, `K_3` is a `yes`-instance and `K_{t + 1}`
is a `no`-instance. -/
theorem gapColoring_three_nonvacuous {t : ℕ} (ht : 3 ≤ t) :
    completeGraph 3 ∈ (GapColoring 3 t).yes ∧ completeGraph (t + 1) ∈ (GapColoring 3 t).no := by
  constructor
  · rw [mem_yes_GapColoring, mem_KColoring_iff]
    refine ⟨id, fun v hv => by simpa [completeGraph] using hv, fun u hu v hv hadj => ?_⟩
    simp only [completeGraph, List.mem_range] at hu hv
    exact (completeGraph_adj_iff 3 u v hu hv).mp hadj
  · rw [mem_no_GapColoring_of_le ht]
    intro hcol
    obtain ⟨c, hc_lt, hc_valid⟩ := mem_KColoring_iff.mp hcol
    have hinj : Function.Injective (fun u : Fin (t + 1) =>
        (⟨c u.1, hc_lt u.1 (by simp [completeGraph, u.2])⟩ : Fin t)) := by
      intro u v huv
      by_contra hne
      have hne' : u.1 ≠ v.1 := Fin.val_ne_of_ne hne
      have hadj := (completeGraph_adj_iff (t + 1) u.1 v.1 u.2 v.2).mpr hne'
      exact hc_valid u.1 (by simp [completeGraph, u.2]) v.1 (by simp [completeGraph, v.2]) hadj
        (congrArg Fin.val huv)
    have hcard := Fintype.card_le_of_injective _ hinj
    simp at hcard

/-- Non-vacuity of `GapColoringIndepSet q ε`: for `q ≥ 1` and `ε > 0`, `K_1` is a `yes`-instance
and `K_n` (for sufficiently large `n`) is a `no`-instance. -/
theorem gapColoringIndepSet_nonvacuous {q : ℕ} (hq : 0 < q) {ε : ℝ} (hε : 0 < ε) :
    completeGraph 1 ∈ (GapColoringIndepSet q ε).yes ∧
      ∃ n : ℕ, completeGraph n ∈ (GapColoringIndepSet q ε).no := by
  constructor
  · change completeGraph 1 ∈ KColoring q
    rw [mem_KColoring_iff]
    refine ⟨fun _ => 0, fun _ _ => hq, fun u hu v hv hadj => ?_⟩
    simp only [completeGraph, List.mem_range] at hu hv
    have := (completeGraph_adj_iff 1 u v hu hv).mp hadj
    omega
  · have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    let δ := min ε (1 / (q : ℝ))
    have hδ : 0 < δ := lt_min hε (by positivity)
    let n : ℕ := Nat.ceil (1 / δ) + 2
    refine ⟨n, ?_, ?_⟩
    · have hcard : (completeGraph n).vertices.toFinset.card = n := by
        simp [completeGraph, List.toFinset_range]
      rw [hcard]; omega
    · have hindep_le : (completeGraph n).indepNum ≤ 1 := by
        obtain ⟨S, hSV, hSind, hScard⟩ :=
          mem_IndependentSet_iff_mk.mp (completeGraph n).indepNum_mem_IndependentSet
        rw [← hScard]
        refine Finset.card_le_one.mpr fun u hu v hv => ?_
        by_contra hne
        have hu' : u < n := by simpa [completeGraph] using hSV u hu
        have hv' : v < n := by simpa [completeGraph] using hSV v hv
        exact hSind hu hv hne ((completeGraph_adj_iff n u v hu' hv').mpr hne)
      have hcard : (completeGraph n).vertices.toFinset.card = n := by
        simp [completeGraph, List.toFinset_range]
      rw [hcard]
      have h1 : ((completeGraph n).indepNum : ℝ) ≤ 1 := by exact_mod_cast hindep_le
      have hn : 1 / δ + 1 < (n : ℝ) := by
        have hceil : 1 / δ ≤ (Nat.ceil (1 / δ) : ℝ) := Nat.le_ceil _
        dsimp only [n]; push_cast; linarith
      have hmul : 1 < δ * (n : ℝ) := by
        have := mul_lt_mul_of_pos_left hn hδ
        have hsimp : δ * (1 / δ + 1) = 1 + δ := by field_simp [hδ.ne']
        linarith
      exact h1.trans_lt hmul

/-- Non-vacuity of `GapExactDTo1 d R ε` and `GapDToDLabelCover d R t ε` on concrete multi-vertex
instances (`d ≥ 1`, `R ≥ 2`). -/
theorem labelCover_yes_nonvacuous {d R : ℕ} (hd : 0 < d) (hR : 0 < R) (ε : ℝ) (t : ℕ) :
    (⟨2, [⟨0, 1, fun a : Fin (d * R) => ⟨a.1 / d, Nat.div_lt_of_lt_mul a.2⟩⟩]⟩ :
      Encoded.Graph (Fin (d * R) → Fin R)) ∈ (GapExactDTo1 d R ε).yes ∧
    (⟨2, [⟨0, 1, (Equiv.refl _, Equiv.refl _)⟩]⟩ :
      Encoded.Graph (DToDConstraint d R)) ∈ (GapDToDLabelCover d R t ε).yes := by
  constructor
  · rw [mem_yes_GapExactDTo1]
    refine ⟨⟨?_, ?_, ?_⟩, isSimpleBipartite_singleton 2 _⟩
    · have : Nonempty (Fin (d * R) × Fin R) := ⟨⟨⟨0, by positivity⟩, ⟨0, hR⟩⟩⟩
      have h0 : ((⟨2, [⟨0, 1, fun a : Fin (d * R) =>
          ⟨a.1 / d, Nat.div_lt_of_lt_mul a.2⟩⟩]⟩ :
          Encoded.Graph (Fin (d * R) → Fin R)).toGraph projectionEval).unsatVal = 0 := by
        rw [ConstraintGraph.unsatVal_eq_zero_iff, satisfiable_toGraph_projectionEval_iff]
        refine ⟨fun _ => ⟨0, by positivity⟩, fun _ => ⟨0, hR⟩, fun e he => ?_⟩
        rw [List.mem_singleton.mp he]
        simp
      change 1 ≤ 1 - _
      linarith
    · intro e he
      rw [List.mem_singleton.mp he]
      simp
    · intro e he b
      rw [List.mem_singleton.mp he]
      dsimp only
      conv_rhs => rw [← Fintype.card_fin d, ← Finset.card_univ]
      refine Finset.card_bij
        (fun (a : Fin (d * R)) _ => (⟨a.1 % d, Nat.mod_lt _ hd⟩ : Fin d)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a₁ ha₁ a₂ ha₂ heq
        have h1 : a₁.1 / d = b.1 := congrArg Fin.val (Finset.mem_filter.mp ha₁).2
        have h2 : a₂.1 / d = b.1 := congrArg Fin.val (Finset.mem_filter.mp ha₂).2
        have h3 : a₁.1 % d = a₂.1 % d := congrArg Fin.val heq
        exact Fin.ext (by
          have hm1 := Nat.div_add_mod a₁.1 d
          have hm2 := Nat.div_add_mod a₂.1 d
          rw [h1, h3] at hm1; rw [h2] at hm2; omega)
      · intro r _
        refine ⟨⟨d * b.1 + r.1, by nlinarith [b.2, r.2]⟩, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩
          simp [Nat.mul_add_div hd, Nat.div_eq_of_lt r.2]
        · exact Fin.ext (by simp [Nat.mod_eq_of_lt r.2])
  · rw [mem_yes_GapDToDLabelCover]
    refine ⟨fun e he => by rw [List.mem_singleton.mp he]; simp, by norm_num,
      fun e he => by rw [List.mem_singleton.mp he]; simp, ?_⟩
    refine ⟨fun _ => ⟨0, by positivity⟩, fun i => ?_⟩
    have hi : i.1 = 0 := Nat.lt_one_iff.mp i.2
    simp only [ConstraintGraph.Satisfies, Encoded.Graph.toGraph, List.get_eq_getElem, hi,
      List.getElem_cons_zero]
    rw [dToDEval_eq_dToDRel]
    exact (dToDRel_eq_true_iff hd _ _).mpr ⟨⟨0, hR⟩, ⟨0, hd⟩, ⟨0, hd⟩, rfl, rfl⟩

end Papers.lipics_icalp_2020_62
