module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesús García Díaz, "A 3-2/b(G)-approximation
   algorithm for the graph burning problem", arXiv:2011.15019v1,
   https://arxiv.org/abs/2011.15019v1. Original paper copyright (c) 2020 the author, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2011_15019.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Approximation Algorithms for Graph Burning (Algorithms 1, 2 / BGP, and BGP+)

This module formalizes Algorithms 1 and 2 (BGP), the repeated-start variant BGP+, and the main
approximation guarantees (Theorems 1 and 2) of `arXiv:2011.15019v1` (*A $3-2/b(G)$-approximation
algorithm for the graph burning problem*, compiled `main.tex`):

- **Covering lemma (`farthestFirst_exists_edist_le_two_mul_sub_one`, `eq_6_radius_bound`)**: using
  `Cslib.Algorithms.Lean.KCenter.IsFarthestFirst.centerDist_le_two_mul` on `SimpleGraph.edist`, any
  farthest-first traversal of length at least `b(G)` places every vertex of `G` within extended
  distance `2 * (b(G) - 1)`, which is covered by positions `i < b(G)` in any sequence of length at
  least `3 * b(G) - 2` (`eq:6`).
- **Algorithm 1 (`alg:1`, `IsAlg1Output`, `alg1Exec`) and Theorem 1 (`theo:1`, `theorem_1`)**:
  every execution of Algorithm 1 produces a valid burning sequence of length `3 * b(G) - 2` with
  at most `3 * b(G) - 2` distinct vertices and exact approximation ratio `3 - 2 / b(G)` (`eq:7`).
- **Frontier-tracking burned state (`BgpBurnState`, `bgpBurnStep`, `bgpBurnTrace`)**: exact
  formalization of Algorithm 2 lines 12–14 (`E = N(B_c \ B_p)`, `B_p = B_c`,
  `B_c = B_c ∪ E ∪ {v_i}`), proved equivalent to `SimpleGraph.burnedFinset` and `burnRoundSet`.
- **Algorithm 2 / BGP (`alg:2`, `IsBgpOutput`, `bgpExec`) and Theorem 2 (`theo:2`, `theorem_2`)**:
  every execution of BGP terminates with a valid burning sequence of pairwise distinct vertices
  (`L.Nodup`, so `|S| = L.length`) of length at most `3 * b(G) - 2` and approximation ratio at most
  `3 - 2 / b(G)`.
- **BGP+ (`bgpPlusExec`, `bgpPlusExec_spec`)**: running BGP from every initial vertex and returning
  a shortest burning sequence preserves the `3 - 2 / b(G)` guarantee while matching or improving
  every single-start BGP execution.
-/

public section

open Cslib.Algorithms.Lean.KCenter

namespace Papers.arxiv_2011_15019

/-! ### Core Covering Bound via Farthest-First Traversal -/

section CoreCovering

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Key `2 * (b(G) - 1)` covering lemma (proof of Theorem 1, `eq:4`–`eq:5`): in any finite simple
graph `G`, if `L` is a farthest-first traversal of length at least `b(G)`, then every vertex `v`
lies at extended distance at most `2 * (b(G) - 1)` from some vertex in `L`. -/
theorem farthestFirst_exists_edist_le_two_mul_sub_one {G : SimpleGraph V} {L : List V}
    (hL : IsFarthestFirstTraversal G L) (hlen : G.burningNumber ≤ L.length) (v : V) :
    ∃ u ∈ L, G.edist u v ≤ ((2 * (G.burningNumber - 1) : ℕ) : ℕ∞) := by
  let P : List V := (Finset.univ : Finset V).toList
  have hP : ∀ w : V, w ∈ P := fun w ↦ Finset.mem_toList.mpr (Finset.mem_univ w)
  have hff : IsFarthestFirst G.edist P L := (isFarthestFirstTraversal_iff G hP).mp hL
  obtain ⟨s, hs⟩ := G.exists_isBurningSeq_burningNumber
  let C : Finset V := Finset.univ.image s
  have hC : C.card ≤ L.length := by
    calc
      C.card ≤ (Finset.univ : Finset (Fin G.burningNumber)).card := Finset.card_image_le
      _ = G.burningNumber := Fintype.card_fin G.burningNumber
      _ ≤ L.length := hlen
  have hcov : ∀ w ∈ P, ∃ c ∈ C, G.edist w c ≤ ((G.burningNumber - 1 : ℕ) : ℕ∞) := by
    intro w _
    have hdist := definition_6_distToSet_le_burningNumber_sub_one hs w
    exact centerDist_le_coe_iff.mp hdist
  have htwo := hff.centerDist_le_two_mul (fun _ _ ↦ G.edist_comm) (fun _ _ _ ↦ G.edist_triangle)
    hC hcov (hP v)
  obtain ⟨u, hu, hvu⟩ := centerDist_le_coe_iff.mp htwo
  refine ⟨u, List.mem_toFinset.mp hu, ?_⟩
  rw [G.edist_comm]
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hvu

/-- Equation (6) (`eq:6`) arithmetic: for `1 ≤ b` and `i < b`, any sequence of length `m ≥ 3*b - 2`
gives position `i` a covering radius `m - 1 - i ≥ 2 * (b - 1)`. -/
theorem eq_6_radius_bound {b m i : ℕ} (hb : 1 ≤ b) (hm : 3 * b - 2 ≤ m) (hi : i < b) :
    2 * (b - 1) ≤ m - 1 - i := by
  omega

/-- Any sequence `M` of length at least `3 * b(G) - 2` whose first `b(G)` vertices form a
farthest-first traversal of `G` is a valid burning sequence of `G`. -/
theorem isBurningSeq_of_farthestFirst_prefix [Nonempty V] {G : SimpleGraph V} {M : List V}
    (hff : IsFarthestFirstTraversal G (M.take G.burningNumber))
    (hlen : 3 * G.burningNumber - 2 ≤ M.length) :
    G.IsBurningSeq M.length M.get := by
  have hb : 1 ≤ G.burningNumber := G.one_le_burningNumber
  have hb_le : G.burningNumber ≤ M.length := by omega
  have htake_len : (M.take G.burningNumber).length = G.burningNumber :=
    List.length_take_of_le hb_le
  rw [SimpleGraph.isBurningSeq_iff]
  intro v
  obtain ⟨u, hu, huv⟩ := farthestFirst_exists_edist_le_two_mul_sub_one hff htake_len.ge v
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  have hi_b : i < G.burningNumber := by rwa [htake_len] at hi
  have hi_M : i < M.length := lt_of_lt_of_le hi_b hb_le
  refine ⟨⟨i, hi_M⟩, ?_⟩
  have hget : M.get ⟨i, hi_M⟩ = (M.take G.burningNumber)[i] := by
    simp [List.getElem_take]
  rw [hget]
  exact huv.trans (Nat.cast_le.mpr (eq_6_radius_bound hb hlen hi_b))

/-- Equation (7) (`eq:7`): algebraic identity `(3 * b - 2) / b = 3 - 2 / b` for `1 ≤ b`. -/
theorem eq_7_approx_factor {b : ℕ} (hb : 1 ≤ b) :
    ((3 * b - 2 : ℕ) : ℝ) / (b : ℝ) = 3 - 2 / (b : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hb_ne : (b : ℝ) ≠ 0 := hb_pos.ne'
  have hsub : ((3 * b - 2 : ℕ) : ℝ) = 3 * (b : ℝ) - 2 := by
    have hle : 2 ≤ 3 * b := by omega
    rw [Nat.cast_sub hle]
    push_cast
    rfl
  rw [hsub]
  field_simp [hb_ne]

end CoreCovering

/-! ### Algorithm 1 (`alg:1`) and Theorem 1 (`theo:1`) -/

section FarthestFirstFrom

variable {V : Type*} [DecidableEq V]

/-- Farthest-first traversal of length `k` starting from a chosen initial vertex `v₁ ∈ V`,
iterating `Cslib.Algorithms.Lean.KCenter.farthestStep`. -/
def farthestFirstFrom (d : V → V → ℕ∞) (P : List V) (v₁ : V) : ℕ → List V
  | 0 => []
  | k + 1 => (farthestStep d P)^[k] [v₁]

/-- Length of `farthestFirstFrom` on a nonempty vertex list `P`. -/
theorem length_farthestFirstFrom {d : V → V → ℕ∞} {P : List V} (hP : P ≠ []) (v₁ : V) (k : ℕ) :
    (farthestFirstFrom d P v₁ k).length = k := by
  cases k with
  | zero => rfl
  | succ m =>
    change ((farthestStep d P)^[m] [v₁]).length = m + 1
    induction m with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply', length_farthestStep hP, ih]

/-- `farthestFirstFrom` produces a valid `Cslib.Algorithms.Lean.KCenter.IsFarthestFirst` traversal
whenever `v₁ ∈ P`. -/
theorem isFarthestFirst_farthestFirstFrom {d : V → V → ℕ∞} {P : List V} {v₁ : V}
    (hv₁ : v₁ ∈ P) (k : ℕ) :
    IsFarthestFirst d P (farthestFirstFrom d P v₁ k) := by
  cases k with
  | zero => exact .nil
  | succ m =>
    change IsFarthestFirst d P ((farthestStep d P)^[m] [v₁])
    induction m with
    | zero => exact IsFarthestFirst.nil.snoc hv₁ fun _ _ ↦ le_rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact ih.farthestStep

/-- Relational specification of Algorithm 1 (`alg:1`) on input `(G, k)` (covering every choice of
initial vertex `v₁ ∈ V`, every tie-breaking in `argmax`, and every choice of the `2 * k - 2`
padding vertices): `L` has length `3 * k - 2` and its length-`k` prefix is a farthest-first
traversal of `G`. -/
def IsAlg1Output (G : SimpleGraph V) (k : ℕ) (L : List V) : Prop :=
  L.length = 3 * k - 2 ∧ IsFarthestFirstTraversal G (L.take k)

/-- Characterization of `IsAlg1Output`. -/
theorem isAlg1Output_iff {G : SimpleGraph V} {k : ℕ} {L : List V} :
    IsAlg1Output G k L ↔ L.length = 3 * k - 2 ∧ IsFarthestFirstTraversal G (L.take k) :=
  Iff.rfl

/-- Every `IsAlg1Output G k L` has length `3 * k - 2`. -/
theorem IsAlg1Output.length_eq {G : SimpleGraph V} {k : ℕ} {L : List V}
    (hL : IsAlg1Output G k L) : L.length = 3 * k - 2 :=
  hL.1

/-- Computable realization of Algorithm 1 (`alg:1`): computes all-pairs shortest distances via
Floyd–Warshall (`fwDist G P`), performs `k` farthest-first steps starting from `v₁`, and pads with
`2 * k - 2` copies of `v₀` (Figure 3 `fig:2`). -/
def alg1Exec (G : SimpleGraph V) [DecidableRel G.Adj] (P : List V) (k : ℕ) (v₁ v₀ : V) : List V :=
  farthestFirstFrom (fwDist G P) P v₁ k ++ List.replicate (2 * k - 2) v₀

/-- Computable realization of Algorithm 1 directly using `Cslib.Algorithms.Lean.KCenter.gonzalez`
for lines 2–9 and padding by `2 * k - 2` vertices for lines 10–14. -/
def alg1GonzalezExec (G : SimpleGraph V) [DecidableRel G.Adj] (P : List V) (k : ℕ) (v₀ : V) :
    List V :=
  gonzalez (fwDist G P) P k ++ List.replicate (2 * k - 2) v₀

/-- `alg1Exec` satisfies the Algorithm 1 specification `IsAlg1Output` whenever `P` enumerates `V`
and `1 ≤ k`. -/
theorem isAlg1Output_alg1Exec (G : SimpleGraph V) [DecidableRel G.Adj]
    {P : List V} (hP : ∀ v : V, v ∈ P) {k : ℕ} (hk : 1 ≤ k) (v₁ v₀ : V) :
    IsAlg1Output G k (alg1Exec G P k v₁ v₀) := by
  have hPne : P ≠ [] := List.ne_nil_of_mem (hP v₁)
  have hfw : fwDist G P = G.edist := by
    funext u v
    exact fwDist_eq_edist G hP u v
  have hlen_ff : (farthestFirstFrom (fwDist G P) P v₁ k).length = k :=
    length_farthestFirstFrom hPne v₁ k
  refine ⟨?_, ?_⟩
  · rw [alg1Exec, List.length_append, hlen_ff, List.length_replicate]
    omega
  · rw [alg1Exec, List.take_left' hlen_ff, isFarthestFirstTraversal_iff G hP, hfw]
    exact isFarthestFirst_farthestFirstFrom (hP v₁) k

/-- `alg1GonzalezExec` satisfies `IsAlg1Output` whenever `P` enumerates `V` and `1 ≤ k`. -/
theorem isAlg1Output_alg1GonzalezExec (G : SimpleGraph V) [DecidableRel G.Adj]
    {P : List V} (hP : ∀ v : V, v ∈ P) {k : ℕ} (hk : 1 ≤ k) (v₀ : V) :
    IsAlg1Output G k (alg1GonzalezExec G P k v₀) := by
  have hPne : P ≠ [] := List.ne_nil_of_mem (hP v₀)
  have hfw : fwDist G P = G.edist := by
    funext u v
    exact fwDist_eq_edist G hP u v
  have hlen_g : (gonzalez (fwDist G P) P k).length = k := length_gonzalez hPne k
  refine ⟨?_, ?_⟩
  · rw [alg1GonzalezExec, List.length_append, hlen_g, List.length_replicate]
    omega
  · rw [alg1GonzalezExec, List.take_left' hlen_g, isFarthestFirstTraversal_iff G hP, hfw]
    exact isFarthestFirst_gonzalez G.edist P k

end FarthestFirstFrom

section Algorithm1

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Theorem 1 (`theo:1`)**: Every valid output `L` of Algorithm 1 (`alg:1`) on a finite nonempty
simple graph `G` with known burning number `b(G)` is a valid burning sequence of length
`3 * b(G) - 2`, uses at most `3 * b(G) - 2` distinct vertices (`|S| ≤ 3 * b(G) - 2`), and achieves
the exact approximation factor `3 - 2 / b(G)` (`eq:7`). -/
theorem theorem_1 [Nonempty V] {G : SimpleGraph V} {L : List V}
    (hL : IsAlg1Output G G.burningNumber L) :
    G.IsBurningSeq L.length L.get ∧
      L.length = 3 * G.burningNumber - 2 ∧
      L.toFinset.card ≤ 3 * G.burningNumber - 2 ∧
      (L.length : ℝ) / (G.burningNumber : ℝ) = 3 - 2 / (G.burningNumber : ℝ) := by
  obtain ⟨hlen, hff⟩ := hL
  have hburn : G.IsBurningSeq L.length L.get :=
    isBurningSeq_of_farthestFirst_prefix hff hlen.ge
  have hcard : L.toFinset.card ≤ 3 * G.burningNumber - 2 :=
    (List.toFinset_card_le L).trans hlen.le
  have hratio : (L.length : ℝ) / (G.burningNumber : ℝ) = 3 - 2 / (G.burningNumber : ℝ) := by
    rw [hlen]
    exact eq_7_approx_factor G.one_le_burningNumber
  exact ⟨hburn, hlen, hcard, hratio⟩

/-- Executable corollary of Theorem 1 (`theo:1`): `alg1Exec G P G.burningNumber v₁ v₀` satisfies
all conclusions of Theorem 1 for any complete vertex list `P` and any vertices `v₁, v₀ ∈ V`. -/
theorem theorem_1_exec [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {P : List V} (hP : ∀ v : V, v ∈ P) (v₁ v₀ : V) :
    let L := alg1Exec G P G.burningNumber v₁ v₀
    G.IsBurningSeq L.length L.get ∧
      L.length = 3 * G.burningNumber - 2 ∧
      L.toFinset.card ≤ 3 * G.burningNumber - 2 ∧
      (L.length : ℝ) / (G.burningNumber : ℝ) = 3 - 2 / (G.burningNumber : ℝ) :=
  theorem_1 (isAlg1Output_alg1Exec G hP G.one_le_burningNumber v₁ v₀)

end Algorithm1

/-! ### Algorithm 2 (BGP, `alg:2`), Frontier Tracking, Theorem 2 (`theo:2`), and BGP+ -/

section BgpBurnStateInit

variable {V : Type*}

/-- Burned-vertex tracking state `(B_p, B_c)` of Algorithm 2 (BGP, lines 6–7 and 12–14), storing
the vertices burned in the previous iteration (`prevBurned`) and the currently burned vertices
(`currBurned`). -/
@[ext]
structure BgpBurnState (V : Type*) where
  /-- Vertices burned at previous iterations (`B_p`). -/
  prevBurned : Finset V
  /-- Currently burned vertices (`B_c`). -/
  currBurned : Finset V

/-- Initial burned state of Algorithm 2 (lines 6–7): `B_p = ∅` and `B_c = {v₁}`. -/
def bgpBurnInit (v₁ : V) : BgpBurnState V where
  prevBurned := ∅
  currBurned := {v₁}

/-- `prevBurned` of `bgpBurnInit` is `∅`. -/
@[simp]
theorem bgpBurnInit_prevBurned (v₁ : V) : (bgpBurnInit v₁).prevBurned = ∅ := by
  rfl

/-- `currBurned` of `bgpBurnInit` is `{v₁}`. -/
@[simp]
theorem bgpBurnInit_currBurned (v₁ : V) : (bgpBurnInit v₁).currBurned = {v₁} := by
  rfl

end BgpBurnStateInit

section Algorithm2BGP

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Union of open neighborhoods `N(A) = ⋃_{u ∈ A} N(u)` of a finite vertex set `A`. -/
def openNeighborUnion (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : Finset V :=
  A.biUnion fun u ↦ G.neighborFinset u

/-- Membership characterization for `openNeighborUnion`. -/
theorem mem_openNeighborUnion {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V} {w : V} :
    w ∈ openNeighborUnion G A ↔ ∃ u ∈ A, G.Adj u w := by
  simp [openNeighborUnion, SimpleGraph.mem_neighborFinset]

/-- One iteration of Algorithm 2's incremental burned-set update (lines 12–14):
`E = N(B_c \ B_p)`, `B_p ← B_c`, `B_c ← B_c ∪ E ∪ {v}`. -/
def bgpBurnStep (G : SimpleGraph V) [DecidableRel G.Adj] (st : BgpBurnState V) (v : V) :
    BgpBurnState V where
  prevBurned := st.currBurned
  currBurned := st.currBurned ∪ openNeighborUnion G (st.currBurned \ st.prevBurned) ∪ {v}

/-- After one `bgpBurnStep`, `prevBurned` equals the previous `currBurned`. -/
@[simp]
theorem bgpBurnStep_prevBurned (G : SimpleGraph V) [DecidableRel G.Adj] (st : BgpBurnState V)
    (v : V) :
    (bgpBurnStep G st v).prevBurned = st.currBurned := by
  rfl

/-- After one `bgpBurnStep`, `currBurned` expands `st.currBurned` by `N(B_c \ B_p)` and `{v}`. -/
theorem bgpBurnStep_currBurned (G : SimpleGraph V) [DecidableRel G.Adj] (st : BgpBurnState V)
    (v : V) :
    (bgpBurnStep G st v).currBurned =
      st.currBurned ∪ openNeighborUnion G (st.currBurned \ st.prevBurned) ∪ {v} := by
  rfl

/-- One `bgpBurnStep` preserves all previously burned vertices. -/
theorem subset_bgpBurnStep_currBurned (G : SimpleGraph V) [DecidableRel G.Adj]
    (st : BgpBurnState V) (v : V) :
    st.currBurned ⊆ (bgpBurnStep G st v).currBurned := by
  intro y hy
  exact Finset.mem_union_left _ (Finset.mem_union_left _ hy)

/-- Running Algorithm 2's incremental burned-set updates along a nonempty sequence `v₁ :: rest`. -/
def bgpBurnTrace (G : SimpleGraph V) [DecidableRel G.Adj] (v₁ : V) (rest : List V) :
    BgpBurnState V :=
  rest.foldl (bgpBurnStep G) (bgpBurnInit v₁)

/-- `bgpBurnTrace` on an empty tail returns `bgpBurnInit v₁`. -/
@[simp]
theorem bgpBurnTrace_nil (G : SimpleGraph V) [DecidableRel G.Adj] (v₁ : V) :
    bgpBurnTrace G v₁ [] = bgpBurnInit v₁ := by
  rfl

/-- `bgpBurnTrace` on an appended step `rest ++ [v]`. -/
theorem bgpBurnTrace_append_singleton (G : SimpleGraph V) [DecidableRel G.Adj] (v₁ : V)
    (rest : List V) (v : V) :
    bgpBurnTrace G v₁ (rest ++ [v]) = bgpBurnStep G (bgpBurnTrace G v₁ rest) v := by
  simp [bgpBurnTrace, List.foldl_append]

private lemma list_get_snoc_burnRoundSet (G : SimpleGraph V) (L : List V) (v : V) :
    G.burnedFinset (L ++ [v]).length (L ++ [v]).get =
      {v} ∪ burnStep G (G.burnedFinset L.length L.get) := by
  rw [← dynamic_burning_eq_static, ← dynamic_burning_eq_static]
  have hlen : (L ++ [v]).length = L.length + 1 := by simp
  have hcongr : ∀ t ≤ L.length,
      burnRoundSet G (L ++ [v]).get t = burnRoundSet G L.get t := by
    intro t ht
    rw [burnRoundSet_eq_burnedFinset G (L ++ [v]).get (by omega),
      burnRoundSet_eq_burnedFinset G L.get ht]
    ext y
    simp only [SimpleGraph.mem_burnedFinset]
    refine exists_congr fun j ↦ ?_
    have hj : j.val < L.length := lt_of_lt_of_le j.isLt ht
    have hget : (L ++ [v]).get ⟨j.val, by omega⟩ = L.get ⟨j.val, hj⟩ := by
      simp [List.getElem_append_left hj]
    rw [hget]
  ext y
  have hlhs : burnRoundSet G (L ++ [v]).get (L ++ [v]).length =
      burnRoundSet G (L ++ [v]).get (L.length + 1) := congrArg _ hlen
  rw [hlhs, mem_burnRoundSet_succ, Finset.mem_union, Finset.mem_singleton, hcongr L.length le_rfl]
  simp

/-- Exact loop invariant of Algorithm 2's frontier tracking (`bgpBurnTrace`, lines 6–7 & 12–14):
at every step along `L = v₁ :: rest`,
1. `B_p ⊆ B_c`,
2. every neighbor of a vertex in `B_p` is already in `B_c` (justifying `E = N(B_c \ B_p)`), and
3. `B_c` equals the exact burned vertex set `G.burnedFinset L.length L.get`. -/
theorem bgpBurnTrace_invariant (G : SimpleGraph V) [DecidableRel G.Adj] (v₁ : V) (rest : List V) :
    let st := bgpBurnTrace G v₁ rest
    st.prevBurned ⊆ st.currBurned ∧
      (∀ u ∈ st.prevBurned, ∀ w : V, G.Adj u w → w ∈ st.currBurned) ∧
      st.currBurned = G.burnedFinset (v₁ :: rest).length (v₁ :: rest).get := by
  induction rest using List.reverseRecOn with
  | nil =>
    refine ⟨Finset.empty_subset _, fun _ hu ↦ (Finset.notMem_empty _ hu).elim, ?_⟩
    change ({v₁} : Finset V) = G.burnedFinset 1 ([v₁].get)
    rw [SimpleGraph.burnedFinset_one]
    rfl
  | append_singleton xs x ih =>
    obtain ⟨hsub, hnbr, hburn⟩ := ih
    have hstep_eq : (bgpBurnTrace G v₁ (xs ++ [x])).currBurned =
        {x} ∪ burnStep G (bgpBurnTrace G v₁ xs).currBurned := by
      rw [bgpBurnTrace_append_singleton]
      dsimp only [bgpBurnStep]
      ext y
      simp only [Finset.mem_union, Finset.mem_singleton, mem_openNeighborUnion, Finset.mem_sdiff,
        mem_burnStep]
      constructor
      · rintro ((hy | ⟨u, ⟨hu, -⟩, hadj⟩) | rfl)
        · exact Or.inr (Or.inl hy)
        · exact Or.inr (Or.inr ⟨u, hu, hadj⟩)
        · exact Or.inl rfl
      · rintro (rfl | hy | ⟨u, hu, hadj⟩)
        · exact Or.inr rfl
        · exact Or.inl (Or.inl hy)
        · by_cases hup : u ∈ (bgpBurnTrace G v₁ xs).prevBurned
          · exact Or.inl (Or.inl (hnbr u hup y hadj))
          · exact Or.inl (Or.inr ⟨u, ⟨hu, hup⟩, hadj⟩)
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      rw [bgpBurnTrace_append_singleton] at hy ⊢
      dsimp only [bgpBurnStep] at hy ⊢
      exact Finset.mem_union_left _ (Finset.mem_union_left _ hy)
    · intro u hu w hadj
      rw [hstep_eq, Finset.mem_union, mem_burnStep]
      rw [bgpBurnTrace_append_singleton] at hu
      exact Or.inr (Or.inr ⟨u, hu, hadj⟩)
    · rw [hstep_eq, hburn]
      have hcons : v₁ :: (xs ++ [x]) = (v₁ :: xs) ++ [x] := rfl
      rw [hcons, list_get_snoc_burnRoundSet]

/-- Relational specification of Algorithm 2 (BGP, `alg:2`) covering every choice of initial vertex
`v₁ ∈ V` and every tie-breaking in `argmax`: `L` is a nonempty farthest-first traversal of `G` that
burns `G` and stops at the first length where all vertices are burned (`B_c = V`). -/
def IsBgpOutput (G : SimpleGraph V) (L : List V) : Prop :=
  L ≠ [] ∧
    IsFarthestFirstTraversal G L ∧
    G.IsBurningSeq L.length L.get ∧
    ∀ m : ℕ, 0 < m → m < L.length → ¬ G.IsBurningSeq (L.take m).length (L.take m).get

/-- Characterization of `IsBgpOutput`. -/
theorem isBgpOutput_iff {G : SimpleGraph V} {L : List V} :
    IsBgpOutput G L ↔
      L ≠ [] ∧
        IsFarthestFirstTraversal G L ∧
        G.IsBurningSeq L.length L.get ∧
        ∀ m : ℕ, 0 < m → m < L.length → ¬ G.IsBurningSeq (L.take m).length (L.take m).get :=
  Iff.rfl

/-- Every `IsBgpOutput G L` is a valid burning sequence of `G`. -/
theorem IsBgpOutput.isBurningSeq {G : SimpleGraph V} {L : List V} (hL : IsBgpOutput G L) :
    G.IsBurningSeq L.length L.get :=
  hL.2.2.1

/-- If a prefix `M` does not yet burn `G`, then any vertex `x` maximizing `distToSet G M.toFinset`
is strictly outside `M`. -/
theorem notMem_of_farthest_of_not_isBurningSeq {G : SimpleGraph V} {M : List V}
    (hnot : ¬ G.IsBurningSeq M.length M.get) {x : V}
    (hmax : ∀ y : V, distToSet G M.toFinset y ≤ distToSet G M.toFinset x) :
    x ∉ M := by
  intro hxM
  have hne_univ : G.burnedFinset M.length M.get ≠ Finset.univ := hnot
  obtain ⟨w, hw⟩ : ∃ w : V, w ∉ G.burnedFinset M.length M.get := by
    by_contra hall
    push Not at hall
    exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
  have hw_not_mem : w ∉ M.toFinset := by
    intro hwM
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hwM)
    exact hw (G.center_mem_burnedFinset M.get ⟨i, hi⟩)
  have hx_dist : distToSet G M.toFinset x ≤ ((0 : ℕ∞) : WithTop ℕ∞) := by
    have hle := centerDist_le_of_mem (d := G.edist) (List.mem_toFinset.mpr hxM) (v := x)
    simpa only [G.edist_self] using hle
  have hw_le : distToSet G M.toFinset w ≤ ((0 : ℕ∞) : WithTop ℕ∞) :=
    (hmax w).trans hx_dist
  obtain ⟨c, hc, hwc⟩ := centerDist_le_coe_iff.mp hw_le
  have hEq : w = c := G.edist_eq_zero_iff.mp (le_antisymm hwc bot_le)
  exact hw_not_mem (hEq ▸ hc)

/-- Every valid execution of Algorithm 2 (BGP) selects pairwise distinct vertices (`L.Nodup`), so
`|S| = L.length` (matching Algorithm 2's output signature `f : {1, ..., |S|} → S`). -/
theorem IsBgpOutput.nodup {G : SimpleGraph V} {L : List V} (hL : IsBgpOutput G L) : L.Nodup := by
  obtain ⟨-, hff_trav, -, hmin⟩ := hL
  let P : List V := (Finset.univ : Finset V).toList
  have hP : ∀ w : V, w ∈ P := fun w ↦ Finset.mem_toList.mpr (Finset.mem_univ w)
  have hff : IsFarthestFirst G.edist P L := (isFarthestFirstTraversal_iff G hP).mp hff_trav
  have haux : ∀ {M : List V}, IsFarthestFirst G.edist P M →
      (∀ m : ℕ, 0 < m → m < M.length → ¬ G.IsBurningSeq (M.take m).length (M.take m).get) →
      M.Nodup := by
    intro M hM
    induction hM with
    | nil => intro _; exact List.nodup_nil
    | @snoc K x hK _ hmax ih =>
      intro hminK
      have hKmin : ∀ m : ℕ, 0 < m → m < K.length →
          ¬ G.IsBurningSeq (K.take m).length (K.take m).get := by
        intro m hm hmlt
        have hlt' : m < (K ++ [x]).length := by simp; omega
        have htake : (K ++ [x]).take m = K.take m := List.take_append_of_le_length hmlt.le
        have h := hminK m hm hlt'
        rwa [htake] at h
      have hKnd : K.Nodup := ih hKmin
      cases K with
      | nil => exact List.nodup_singleton x
      | cons a rest =>
        have hlen_pos : 0 < (a :: rest).length := by simp
        have hlen_lt : (a :: rest).length < ((a :: rest) ++ [x]).length := by simp
        have hnot : ¬ G.IsBurningSeq (a :: rest).length (a :: rest).get := by
          have h := hminK (a :: rest).length hlen_pos hlen_lt
          have htake : ((a :: rest) ++ [x]).take (a :: rest).length = a :: rest := List.take_left
          rwa [htake] at h
        have hx_not : x ∉ a :: rest :=
          notMem_of_farthest_of_not_isBurningSeq hnot fun y ↦ hmax y (hP y)
        exact List.nodup_append.mpr ⟨hKnd, List.nodup_singleton x, fun b hb c hc hbc ↦
          hx_not (List.mem_singleton.mp hc ▸ hbc ▸ hb)⟩
  exact haux hff hmin

/-- **Theorem 2 (`theo:2`)**: Every valid output `L` of Algorithm 2 (BGP, `alg:2`) on a finite
nonempty simple graph `G` is a valid burning sequence of pairwise distinct vertices (`|S| = |L|`),
has length at most `3 * b(G) - 2`, and achieves approximation ratio at most `3 - 2 / b(G)`. -/
theorem theorem_2 [Nonempty V] {G : SimpleGraph V} {L : List V} (hL : IsBgpOutput G L) :
    G.IsBurningSeq L.length L.get ∧
      L.Nodup ∧
      L.toFinset.card = L.length ∧
      L.length ≤ 3 * G.burningNumber - 2 ∧
      (L.length : ℝ) / (G.burningNumber : ℝ) ≤ 3 - 2 / (G.burningNumber : ℝ) := by
  have hnd : L.Nodup := hL.nodup
  have hcard : L.toFinset.card = L.length := List.toFinset_card_of_nodup hnd
  obtain ⟨-, hff, hburn, hmin⟩ := hL
  have hb : 1 ≤ G.burningNumber := G.one_le_burningNumber
  have hlen : L.length ≤ 3 * G.burningNumber - 2 := by
    by_contra hgt
    push Not at hgt
    set m := 3 * G.burningNumber - 2
    have hm_pos : 0 < m := by omega
    have htake_len : (L.take m).length = m := List.length_take_of_le hgt.le
    have htake_ff : IsFarthestFirstTraversal G ((L.take m).take G.burningNumber) := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
      exact hff.take G.burningNumber
    have hm_burn : G.IsBurningSeq (L.take m).length (L.take m).get :=
      isBurningSeq_of_farthestFirst_prefix htake_ff htake_len.ge
    exact hmin m hm_pos hgt hm_burn
  have hratio : (L.length : ℝ) / (G.burningNumber : ℝ) ≤ 3 - 2 / (G.burningNumber : ℝ) := by
    rw [← eq_7_approx_factor hb]
    have hb_pos : (0 : ℝ) < (G.burningNumber : ℝ) := by exact_mod_cast hb
    exact div_le_div_of_nonneg_right (by exact_mod_cast hlen) hb_pos.le
  exact ⟨hburn, hnd, hcard, hlen, hratio⟩

/-- Fuel-bounded `while`-loop kernel for Algorithm 2 (BGP, lines 8–16): repeatedly picks a farthest
vertex from `L.toFinset` and updates `(B_p, B_c)` via `bgpBurnStep` until `B_c = V`. -/
def bgpLoop (G : SimpleGraph V) [DecidableRel G.Adj] (d : V → V → ℕ∞) (P : List V) :
    ℕ → List V → BgpBurnState V → List V
  | 0, L, _ => L
  | fuel + 1, L, st =>
    if st.currBurned = Finset.univ then L
    else
      match P.argmax (centerDist d L.toFinset) with
      | some x => bgpLoop G d P fuel (L ++ [x]) (bgpBurnStep G st x)
      | none => L

/-- One step reduction of `bgpLoop` when `st.currBurned = Finset.univ`. -/
theorem bgpLoop_succ_of_eq_univ (G : SimpleGraph V) [DecidableRel G.Adj] (d : V → V → ℕ∞)
    (P : List V) (fuel : ℕ) (L : List V) {st : BgpBurnState V}
    (h : st.currBurned = Finset.univ) :
    bgpLoop G d P (fuel + 1) L st = L := by
  simp [bgpLoop, h]

/-- One step reduction of `bgpLoop` when `st.currBurned ≠ Finset.univ` and `argmax` selects `x`. -/
theorem bgpLoop_succ_of_ne_univ (G : SimpleGraph V) [DecidableRel G.Adj] (d : V → V → ℕ∞)
    (P : List V) (fuel : ℕ) (L : List V) {st : BgpBurnState V} {x : V}
    (h : st.currBurned ≠ Finset.univ) (hx : P.argmax (centerDist d L.toFinset) = some x) :
    bgpLoop G d P (fuel + 1) L st = bgpLoop G d P fuel (L ++ [x]) (bgpBurnStep G st x) := by
  simp [bgpLoop, h, hx]

/-- Computable realization of Algorithm 2 (BGP, `alg:2`) from initial vertex `v₁ ∈ V`: computes
all-pairs shortest distances via Floyd–Warshall (`fwDist G P`), initializes `B_p = ∅, B_c = {v₁}`,
and iterates `bgpLoop` for at most `|V|` steps (which always suffices to burn `G`). -/
def bgpExec (G : SimpleGraph V) [DecidableRel G.Adj] (P : List V) (v₁ : V) : List V :=
  bgpLoop G (fwDist G P) P (Fintype.card V) [v₁] (bgpBurnInit v₁)

/-- When `P` enumerates `V`, `bgpExec G P v₁` runs `bgpLoop` with the exact graph distance
`G.edist`. -/
theorem bgpExec_eq_bgpLoop_edist (G : SimpleGraph V) [DecidableRel G.Adj] {P : List V}
    (hP : ∀ v : V, v ∈ P) (v₁ : V) :
    bgpExec G P v₁ = bgpLoop G G.edist P (Fintype.card V) [v₁] (bgpBurnInit v₁) := by
  have hfw : fwDist G P = G.edist := by
    funext u v
    exact fwDist_eq_edist G hP u v
  rw [bgpExec, hfw]

private lemma bgpLoop_spec (G : SimpleGraph V) [DecidableRel G.Adj] {P : List V}
    (hP : ∀ v : V, v ∈ P) (fuel : ℕ) (v₁ : V) (rest : List V)
    (hff : IsFarthestFirst G.edist P (v₁ :: rest))
    (hmin : ∀ m : ℕ, 0 < m → m < (v₁ :: rest).length →
      ¬ G.IsBurningSeq ((v₁ :: rest).take m).length ((v₁ :: rest).take m).get)
    (hfuel : Fintype.card V - (v₁ :: rest).toFinset.card < fuel) :
    IsBgpOutput G (bgpLoop G G.edist P fuel (v₁ :: rest) (bgpBurnTrace G v₁ rest)) := by
  induction fuel generalizing rest with
  | zero => omega
  | succ n ih =>
    dsimp only [bgpLoop]
    have hinv := bgpBurnTrace_invariant G v₁ rest
    have hburn_eq : (bgpBurnTrace G v₁ rest).currBurned =
        G.burnedFinset (v₁ :: rest).length (v₁ :: rest).get := hinv.2.2
    by_cases hdone : (bgpBurnTrace G v₁ rest).currBurned = Finset.univ
    · simp only [hdone, ↓reduceIte]
      refine ⟨List.cons_ne_nil v₁ rest, (isFarthestFirstTraversal_iff G hP).mpr hff, ?_, hmin⟩
      rw [SimpleGraph.isBurningSeq_def, ← hburn_eq]
      exact hdone
    · simp only [hdone, ↓reduceIte]
      have hPne : P ≠ [] := List.ne_nil_of_mem (hP v₁)
      match harg : P.argmax (centerDist G.edist (v₁ :: rest).toFinset) with
      | none => exact absurd (List.argmax_eq_none.mp harg) hPne
      | some x =>
        dsimp only
        have hxP : x ∈ P := List.argmax_mem harg
        have hmax : ∀ y ∈ P, centerDist G.edist (v₁ :: rest).toFinset y ≤
            centerDist G.edist (v₁ :: rest).toFinset x :=
          fun y hy ↦ List.le_of_mem_argmax hy harg
        have hnot_burn : ¬ G.IsBurningSeq (v₁ :: rest).length (v₁ :: rest).get := by
          rw [SimpleGraph.isBurningSeq_def, ← hburn_eq]
          exact hdone
        have hx_not : x ∉ v₁ :: rest :=
          notMem_of_farthest_of_not_isBurningSeq hnot_burn fun y ↦ hmax y (hP y)
        have hcard_next : ((v₁ :: rest) ++ [x]).toFinset.card = (v₁ :: rest).toFinset.card + 1 := by
          have hset : ((v₁ :: rest) ++ [x]).toFinset = insert x (v₁ :: rest).toFinset := by
            ext z
            simp only [List.mem_toFinset, List.mem_append, List.mem_singleton, Finset.mem_insert,
              or_comm]
          rw [hset, Finset.card_insert_of_notMem (by simpa using hx_not)]
        have hcons : (v₁ :: rest) ++ [x] = v₁ :: (rest ++ [x]) := rfl
        have hff' : IsFarthestFirst G.edist P (v₁ :: (rest ++ [x])) :=
          hcons ▸ hff.snoc hxP hmax
        have hmin' : ∀ m : ℕ, 0 < m → m < (v₁ :: (rest ++ [x])).length →
            ¬ G.IsBurningSeq ((v₁ :: (rest ++ [x])).take m).length
                ((v₁ :: (rest ++ [x])).take m).get := by
          intro m hm hmlt
          have hlen_eq : (v₁ :: (rest ++ [x])).length = (v₁ :: rest).length + 1 := by simp
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ (hlen_eq ▸ hmlt)) with hlt | heq
          · have htake : (v₁ :: (rest ++ [x])).take m = (v₁ :: rest).take m := by
              rw [← hcons, List.take_append_of_le_length hlt.le]
            rw [htake]
            exact hmin m hm hlt
          · subst heq
            have htake : (v₁ :: (rest ++ [x])).take (v₁ :: rest).length = v₁ :: rest := by
              rw [← hcons, List.take_left]
            rw [htake]
            exact hnot_burn
        have hfuel' : Fintype.card V - (v₁ :: (rest ++ [x])).toFinset.card < n := by
          rw [← hcons, hcard_next]
          have hle : (v₁ :: rest).toFinset.card + 1 ≤ Fintype.card V := by
            rw [← hcard_next]
            exact Finset.card_le_univ _
          omega
        rw [hcons, ← bgpBurnTrace_append_singleton G v₁ rest x]
        exact ih (rest ++ [x]) hff' hmin' hfuel'

/-- `bgpExec` terminates and satisfies the exact BGP specification `IsBgpOutput` whenever `P`
enumerates `V`. -/
theorem isBgpOutput_bgpExec (G : SimpleGraph V) [DecidableRel G.Adj]
    {P : List V} (hP : ∀ v : V, v ∈ P) (v₁ : V) :
    IsBgpOutput G (bgpExec G P v₁) := by
  have hfw : fwDist G P = G.edist := by
    funext u v
    exact fwDist_eq_edist G hP u v
  rw [bgpExec, hfw]
  have hff : IsFarthestFirst G.edist P [v₁] :=
    IsFarthestFirst.nil.snoc (hP v₁) fun _ _ ↦ le_rfl
  have hmin : ∀ m : ℕ, 0 < m → m < ([v₁] : List V).length →
      ¬ G.IsBurningSeq (([v₁] : List V).take m).length (([v₁] : List V).take m).get := by
    intro m hm hlt
    simp at hlt
    omega
  have hfuel : Fintype.card V - ([v₁] : List V).toFinset.card < Fintype.card V := by
    have hcard : ([v₁] : List V).toFinset.card = 1 := by simp
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₁⟩
    omega
  exact bgpLoop_spec G hP (Fintype.card V) v₁ [] hff hmin hfuel

/-- Executable corollary of Theorem 2 (`theo:2`): `bgpExec G P v₁` returns a valid burning
sequence of pairwise distinct vertices of length at most `3 * b(G) - 2` and approximation ratio at
most `3 - 2 / b(G)`. -/
theorem theorem_2_exec [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {P : List V} (hP : ∀ v : V, v ∈ P) (v₁ : V) :
    let L := bgpExec G P v₁
    G.IsBurningSeq L.length L.get ∧
      L.Nodup ∧
      L.toFinset.card = L.length ∧
      L.length ≤ 3 * G.burningNumber - 2 ∧
      (L.length : ℝ) / (G.burningNumber : ℝ) ≤ 3 - 2 / (G.burningNumber : ℝ) :=
  theorem_2 (isBgpOutput_bgpExec G hP v₁)

/-- The **BGP+** algorithm (Section 3.1 / 3.3, `main.tex` L349, L416, L421): computes all-pairs
shortest distances once via Floyd–Warshall, runs BGP from every starting vertex in `P`, and returns
a shortest burning sequence among the obtained solutions. -/
def bgpPlusExec (G : SimpleGraph V) [DecidableRel G.Adj] (P : List V) : List V :=
  let d := fwDist G P
  let runs := P.map fun v₁ ↦ bgpLoop G d P (Fintype.card V) [v₁] (bgpBurnInit v₁)
  (runs.argmax fun L ↦ OrderDual.toDual L.length).getD []

/-- Correctness and dominance of **BGP+**: when `P` enumerates `V` on a nonempty finite graph `G`,
`bgpPlusExec G P` satisfies `IsBgpOutput` (hence Theorem 2's `3 - 2 / b(G)` bound) and is at most
as long as `bgpExec G P v₁` for every starting vertex `v₁ ∈ V`. -/
theorem bgpPlusExec_spec [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {P : List V} (hP : ∀ v : V, v ∈ P) :
    let L := bgpPlusExec G P
    IsBgpOutput G L ∧
      (∀ v₁ : V, L.length ≤ (bgpExec G P v₁).length) ∧
      L.length ≤ 3 * G.burningNumber - 2 ∧
      (L.length : ℝ) / (G.burningNumber : ℝ) ≤ 3 - 2 / (G.burningNumber : ℝ) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let runs := P.map fun v₁ ↦ bgpExec G P v₁
  have hruns_ne : runs ≠ [] := List.ne_nil_of_mem (List.mem_map_of_mem (hP v₀))
  have hdef : bgpPlusExec G P = (runs.argmax fun L ↦ OrderDual.toDual L.length).getD [] := rfl
  match harg : runs.argmax (fun L ↦ OrderDual.toDual L.length) with
  | none => exact absurd (List.argmax_eq_none.mp harg) hruns_ne
  | some L =>
    have hLeq : bgpPlusExec G P = L := by rw [hdef, harg]; rfl
    have hLmem : L ∈ runs := List.argmax_mem harg
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hLmem
    have hbgp : IsBgpOutput G (bgpExec G P u) := isBgpOutput_bgpExec G hP u
    have hthm := theorem_2 hbgp
    rw [hLeq]
    refine ⟨hbgp, fun v₁ ↦ ?_, hthm.2.2.2.1, hthm.2.2.2.2⟩
    have hmem : bgpExec G P v₁ ∈ runs := List.mem_map_of_mem (hP v₁)
    exact OrderDual.toDual_le_toDual.mp
      (List.le_of_mem_argmax (f := fun M : List V ↦ OrderDual.toDual M.length) hmem harg)

end Algorithm2BGP

end Papers.arxiv_2011_15019
