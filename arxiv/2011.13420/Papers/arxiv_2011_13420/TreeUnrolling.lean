module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bravyi, Alexander Kliesch, Robert
   Koenig, Eugene Tang, "Hybrid quantum-classical algorithms for approximate graph coloring",
   arXiv:2011.13420, https://arxiv.org/abs/2011.13420, DOI:
   https://doi.org/10.22331/q-2022-03-30-678. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_13420.GraphDefs
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Positivity

/-!
# Deterministic Tree-Unrolling and Minimal-Cycle Extraction

Deterministic graph-theoretic core for Lemma 3.2 (`lem:tree`, `main.tex:550-567`):

- Cyclic indexing (`cycNext`, `cycPrev`, `cycShift`), rooted simple cycles (`IsRootedCycle`,
  `rootedCycleCount`), and isomorphism invariance of `nonTreeEdgeCount` (`nonTreeEdgeCount_congr`).
- $d$-regular ball and nearby-edge cardinality bounds (`card_edistBall_le`, `card_edgesNear_le`).
- Canonical recursive non-backtracking tree-unrolling map `unrollStep` / `unrollVert` from
  `T_{p,d}` into any $d$-regular simple graph, explicit tree paths, sharp minimal-cycle extraction
  (`exists_rootedCycle_of_not_isTreeNeighborhood`), and deterministic upper bound
  `nonTreeEdgeCount_le_sum_rootedCycleCount`.
-/

public section

namespace Papers.arxiv_2011_13420

open SimpleGraph
open scoped BigOperators

/-! ### Cyclic Indexing, Rooted Simple Cycles, and Isomorphism Invariance -/

/-- Cyclic successor on `Fin ℓ`. -/
def cycNext {ℓ : ℕ} (i : Fin ℓ) : Fin ℓ :=
  ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- Cyclic predecessor on `Fin ℓ`. -/
def cycPrev {ℓ : ℕ} (i : Fin ℓ) : Fin ℓ :=
  ⟨(i.1 + ℓ - 1) % ℓ, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- Cyclic shift by `k` on `Fin ℓ`. -/
def cycShift {ℓ : ℕ} (k : ℕ) (i : Fin ℓ) : Fin ℓ :=
  ⟨(i.1 + k) % ℓ, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- Value of `cycNext i`. -/
theorem cycNext_val {ℓ : ℕ} (i : Fin ℓ) : (cycNext i).1 = (i.1 + 1) % ℓ := by rfl

/-- Value of `cycPrev i`. -/
theorem cycPrev_val {ℓ : ℕ} (i : Fin ℓ) : (cycPrev i).1 = (i.1 + ℓ - 1) % ℓ := by rfl

/-- Value of `cycShift k i`. -/
theorem cycShift_val {ℓ : ℕ} (k : ℕ) (i : Fin ℓ) : (cycShift k i).1 = (i.1 + k) % ℓ := by rfl

/-- `cycPrev (cycNext i) = i`. -/
theorem cycPrev_cycNext {ℓ : ℕ} (i : Fin ℓ) : cycPrev (cycNext i) = i := by
  ext
  dsimp [cycPrev, cycNext]
  by_cases h : i.1 + 1 < ℓ
  · rw [Nat.mod_eq_of_lt h]
    have hsub : i.1 + 1 + ℓ - 1 = i.1 + ℓ := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · have hi : i.1 + 1 = ℓ := by omega
    rw [hi, Nat.mod_self, zero_add]
    have hlt : ℓ - 1 < ℓ := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega

/-- `cycNext (cycPrev i) = i`. -/
theorem cycNext_cycPrev {ℓ : ℕ} (i : Fin ℓ) : cycNext (cycPrev i) = i := by
  ext
  dsimp [cycNext, cycPrev]
  by_cases h : i.1 = 0
  · rw [h, zero_add]
    have hlt : ℓ - 1 < ℓ := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hadd : ℓ - 1 + 1 = ℓ := by omega
    rw [hadd, Nat.mod_self]
  · have hsub : i.1 + ℓ - 1 = (i.1 - 1) + ℓ := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (show i.1 - 1 < ℓ by omega)]
    have hadd : i.1 - 1 + 1 = i.1 := by omega
    rw [hadd, Nat.mod_eq_of_lt i.isLt]

/-- For `3 ≤ ℓ`, `cycNext i ≠ cycPrev i`. -/
theorem cycNext_ne_cycPrev {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (i : Fin ℓ) : cycNext i ≠ cycPrev i := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [cycNext, cycPrev] at hv
  by_cases h0 : i.1 = 0
  · rw [h0, zero_add, Nat.mod_eq_of_lt (show 1 < ℓ by omega), zero_add,
      Nat.mod_eq_of_lt (show ℓ - 1 < ℓ by omega)] at hv
    omega
  · have hsub : i.1 + ℓ - 1 = (i.1 - 1) + ℓ := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (show i.1 - 1 < ℓ by omega)] at hv
    by_cases h1 : i.1 + 1 < ℓ
    · rw [Nat.mod_eq_of_lt h1] at hv; omega
    · have hi : i.1 + 1 = ℓ := by omega
      rw [hi, Nat.mod_self] at hv; omega

/-- `cycNext` is injective on `Fin ℓ`. -/
theorem cycNext_injective (ℓ : ℕ) : Function.Injective (cycNext (ℓ := ℓ)) :=
  Function.LeftInverse.injective cycPrev_cycNext

/-- `cycPrev` is injective on `Fin ℓ`. -/
theorem cycPrev_injective (ℓ : ℕ) : Function.Injective (cycPrev (ℓ := ℓ)) :=
  Function.LeftInverse.injective cycNext_cycPrev

/-- `cycShift k` is injective on `Fin ℓ`. -/
theorem cycShift_injective {ℓ : ℕ} (k : ℕ) : Function.Injective (cycShift (ℓ := ℓ) k) := by
  intro i j h
  have hℓ : 0 < ℓ := Nat.zero_lt_of_lt i.isLt
  have hv : (i.1 + k) % ℓ = (j.1 + k) % ℓ := congrArg Fin.val h
  have hback : ∀ x : Fin ℓ, ((x.1 + k) % ℓ + (ℓ - k % ℓ)) % ℓ = x.1 := by
    intro x
    have hk : k % ℓ ≤ ℓ := (Nat.mod_lt k hℓ).le
    calc ((x.1 + k) % ℓ + (ℓ - k % ℓ)) % ℓ
        = (x.1 + k + (ℓ - k % ℓ)) % ℓ := by rw [Nat.mod_add_mod]
      _ = (x.1 + (k + (ℓ - k % ℓ))) % ℓ := by rw [Nat.add_assoc]
      _ = (x.1 + (k % ℓ + (ℓ - k % ℓ))) % ℓ := by
          simp [Nat.add_mod]
      _ = (x.1 + ℓ) % ℓ := by rw [Nat.add_sub_of_le hk]
      _ = x.1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
  ext
  rw [← hback i, hv, hback j]

/-- `cycShift k` commutes with `cycNext`. -/
theorem cycShift_cycNext {ℓ : ℕ} (k : ℕ) (i : Fin ℓ) :
    cycShift k (cycNext i) = cycNext (cycShift k i) := by
  ext
  dsimp [cycShift, cycNext]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod ((i.1 + k) % ℓ), Nat.mod_mod,
    ← Nat.add_mod]
  congr 1; omega

/-- A rooted simple cycle of length `ℓ` in `G`: an injective map `c : Fin ℓ → V` with cyclic
adjacency `G.Adj (c i) (c (cycNext i))`. -/
def IsRootedCycle {V : Type*} (G : SimpleGraph V) (ℓ : ℕ) (c : Fin ℓ → V) : Prop :=
  Function.Injective c ∧ ∀ i : Fin ℓ, G.Adj (c i) (c (cycNext i))

/-- Characterization of `IsRootedCycle`. -/
theorem isRootedCycle_iff {V : Type*} (G : SimpleGraph V) (ℓ : ℕ) (c : Fin ℓ → V) :
    IsRootedCycle G ℓ c ↔
      Function.Injective c ∧ ∀ i : Fin ℓ, G.Adj (c i) (c (cycNext i)) := by
  exact Iff.rfl

/-- Cyclically shifting a rooted simple cycle preserves `IsRootedCycle`. -/
theorem isRootedCycle_comp_cycShift {V : Type*} {G : SimpleGraph V} {ℓ : ℕ}
    {c : Fin ℓ → V} (hc : IsRootedCycle G ℓ c) (k : ℕ) :
    IsRootedCycle G ℓ (c ∘ cycShift k) := by
  refine ⟨hc.1.comp (cycShift_injective k), fun i ↦ ?_⟩
  dsimp only [Function.comp_apply]
  rw [cycShift_cycNext]
  exact hc.2 (cycShift k i)

/-- Number of rooted simple cycles of length `ℓ` in a finite simple graph `G`. -/
noncomputable def rootedCycleCount {V : Type*} [Fintype V] (G : SimpleGraph V) (ℓ : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun c : Fin ℓ → V ↦ IsRootedCycle G ℓ c).card

/-- Evaluation of `rootedCycleCount`. -/
theorem rootedCycleCount_eq {V : Type*} [Fintype V] (G : SimpleGraph V) (ℓ : ℕ)
    [DecidablePred (IsRootedCycle G ℓ)] :
    rootedCycleCount G ℓ = (Finset.univ.filter fun c : Fin ℓ → V ↦ IsRootedCycle G ℓ c).card := by
  unfold rootedCycleCount
  congr 1; ext c; simp

/-- `rootedCycleCount G ℓ = 0` whenever `Fintype.card V < ℓ`. -/
theorem rootedCycleCount_eq_zero_of_lt {V : Type*} [Fintype V] (G : SimpleGraph V) {ℓ : ℕ}
    (h : Fintype.card V < ℓ) : rootedCycleCount G ℓ = 0 := by
  classical
  rw [rootedCycleCount_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c _ hc
  have hle := Fintype.card_le_of_injective c hc.1
  rw [Fintype.card_fin] at hle
  omega

/-- `nonTreeEdgeCount` is invariant under graph isomorphisms. -/
theorem nonTreeEdgeCount_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (p d : ℕ) :
    nonTreeEdgeCount G p d = nonTreeEdgeCount H p d := by
  classical
  rw [nonTreeEdgeCount_eq_card, nonTreeEdgeCount_eq_card]
  have hiso_nbhd : ∀ u v : V,
      Nonempty (edgeNeighborhood G p u v ≃g edgeNeighborhood H p (e u) (e v)) := by
    intro u v
    refine ⟨{
      toEquiv :=
        { toFun := fun ⟨x, hx⟩ ↦ ⟨e x, by
            rw [mem_edgeNeighborhoodVerts_iff] at hx ⊢
            simpa [SimpleGraph.Iso.edist_eq] using hx⟩
          invFun := fun ⟨y, hy⟩ ↦ ⟨e.symm y, by
            rw [mem_edgeNeighborhoodVerts_iff] at hy ⊢
            have h1 := SimpleGraph.Iso.edist_eq e (e.symm y) u
            have h2 := SimpleGraph.Iso.edist_eq e (e.symm y) v
            rw [e.apply_symm_apply] at h1 h2
            simpa [← h1, ← h2] using hy⟩
          left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x)
          right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e.apply_symm_apply y) }
      map_rel_iff' := by
        intro ⟨x, _⟩ ⟨y, _⟩
        exact e.map_rel_iff }⟩
  have htree_iff : ∀ u v : V,
      isTreeNeighborhood G p d s(u, v) ↔ isTreeNeighborhood H p d s(e u, e v) := by
    intro u v
    rw [isTreeNeighborhood_mk, isTreeNeighborhood_mk]
    obtain ⟨φ⟩ := hiso_nbhd u v
    exact ⟨fun ⟨ψ⟩ ↦ ⟨φ.symm.trans ψ⟩, fun ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩⟩
  refine Finset.card_bij (fun edge _ ↦ Sym2.map e edge) ?_ ?_ ?_
  · intro edge hedge
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at hedge ⊢
    induction edge using Sym2.ind with
    | _ u v =>
      have hmap : Sym2.map e s(u, v) = s(e u, e v) := rfl
      rw [hmap]
      refine ⟨?_, ?_⟩
      · change H.Adj (e u) (e v)
        exact e.map_rel_iff.mpr hedge.1
      · intro hH; exact hedge.2 ((htree_iff u v).mpr hH)
  · intro e₁ _ e₂ _ hEq
    exact Sym2.map.injective e.injective hEq
  · intro edge hedge
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at hedge
    induction edge using Sym2.ind with
    | _ x y =>
      refine ⟨s(e.symm x, e.symm y), ?_, ?_⟩
      · simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
        refine ⟨?_, ?_⟩
        · change G.Adj (e.symm x) (e.symm y)
          exact e.symm.map_rel_iff.mpr hedge.1
        · intro hG
          have hH := (htree_iff (e.symm x) (e.symm y)).mp hG
          rw [e.apply_symm_apply, e.apply_symm_apply] at hH
          exact hedge.2 hH
      · change s(e (e.symm x), e (e.symm y)) = s(x, y)
        rw [e.apply_symm_apply, e.apply_symm_apply]

/-! ### Ball and Nearby-Edge Cardinality Bounds in $d$-Regular Graphs -/

/-- Closed ball of radius `r` around `w` in `G` (using `SimpleGraph.edist`). -/
noncomputable def edistBall {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V) (r : ℕ) :
    Finset V := by
  classical
  exact Finset.univ.filter fun x : V ↦ G.edist w x ≤ (r : ℕ∞)

/-- Distance-`r` sphere around `w` in `G`. -/
noncomputable def sphereFinset {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V) (r : ℕ) :
    Finset V := by
  classical
  exact Finset.univ.filter fun x : V ↦ G.edist w x = (r : ℕ∞)

/-- Every vertex at distance `r + 1` from `w` is adjacent to some vertex at distance `r`. -/
private theorem exists_adj_of_edist_eq_succ {V : Type*} {G : SimpleGraph V} {w x : V} {r : ℕ}
    (h : G.edist w x = ((r + 1 : ℕ) : ℕ∞)) :
    ∃ y : V, G.edist w y = (r : ℕ∞) ∧ G.Adj y x := by
  obtain ⟨W, hW⟩ := SimpleGraph.exists_walk_of_edist_eq_coe h
  let y := W.getVert r
  have hadj : G.Adj y x := by
    have h1 := W.adj_getVert_succ (i := r) (by omega)
    have h2 : W.getVert (r + 1) = x := by
      rw [← hW]; exact W.getVert_length
    rwa [h2] at h1
  have hget_le : ∀ j : ℕ, j ≤ W.length → G.edist w (W.getVert j) ≤ (j : ℕ∞) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j' ih =>
      intro hj
      calc G.edist w (W.getVert (j' + 1))
          ≤ G.edist w (W.getVert j') + G.edist (W.getVert j') (W.getVert (j' + 1)) :=
            G.edist_triangle
        _ ≤ (j' : ℕ∞) + 1 := by
            rw [SimpleGraph.edist_eq_one_iff_adj.mpr (W.adj_getVert_succ (by omega))]
            exact add_le_add (ih (by omega)) le_rfl
        _ = ((j' + 1 : ℕ) : ℕ∞) := by push_cast; rfl
  have hle : G.edist w y ≤ (r : ℕ∞) := hget_le r (by omega)
  have hge : (r : ℕ∞) ≤ G.edist w y := by
    have htri := G.edist_triangle (u := w) (v := y) (w := x)
    rw [h, SimpleGraph.edist_eq_one_iff_adj.mpr hadj] at htri
    cases hwy : G.edist w y with
    | top => simp
    | coe k =>
      rw [hwy] at htri
      have hk : r + 1 ≤ k + 1 := by exact_mod_cast htri
      exact_mod_cast (show r ≤ k by omega)
  exact ⟨y, le_antisymm hle hge, hadj⟩

/-- In a $d$-regular graph, `|sphereFinset G w (r + 1)| ≤ d * (d - 1) ^ r`. -/
theorem card_sphereFinset_succ_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (w : V) :
    ∀ r : ℕ, (sphereFinset G w (r + 1)).card ≤ d * (d - 1) ^ r
  | 0 => by
    classical
    unfold sphereFinset
    have hsub : (Finset.univ.filter fun x : V ↦ G.edist w x = ((0 + 1 : ℕ) : ℕ∞)) ⊆
        G.neighborFinset w := by
      intro x hx
      have h1 : G.edist w x = 1 := by simpa using (Finset.mem_filter.mp hx).2
      exact (SimpleGraph.mem_neighborFinset G w x).mpr (SimpleGraph.edist_eq_one_iff_adj.mp h1)
    calc _ ≤ (G.neighborFinset w).card := Finset.card_le_card hsub
      _ = d * (d - 1) ^ 0 := by rw [← SimpleGraph.degree, hreg w]; simp
  | r + 1 => by
    classical
    have hih := card_sphereFinset_succ_le hreg w r
    unfold sphereFinset at hih ⊢
    let Sprev := Finset.univ.filter fun y : V ↦ G.edist w y = ((r + 1 : ℕ) : ℕ∞)
    let Scur := Finset.univ.filter fun x : V ↦ G.edist w x = ((r + 2 : ℕ) : ℕ∞)
    have hsub : Scur ⊆ Sprev.biUnion fun y ↦ (G.neighborFinset y) ∩ Scur := by
      intro x hx
      have hdist : G.edist w x = ((r + 1 + 1 : ℕ) : ℕ∞) := (Finset.mem_filter.mp hx).2
      obtain ⟨y, hy, hadj⟩ := exists_adj_of_edist_eq_succ hdist
      exact Finset.mem_biUnion.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩,
        Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G y x).mpr hadj, hx⟩⟩
    have hstep : ∀ y ∈ Sprev, ((G.neighborFinset y) ∩ Scur).card ≤ d - 1 := by
      intro y hy
      have hydist : G.edist w y = ((r + 1 : ℕ) : ℕ∞) := (Finset.mem_filter.mp hy).2
      obtain ⟨z, hz, hadj_zy⟩ := exists_adj_of_edist_eq_succ hydist
      have hz_mem : z ∈ G.neighborFinset y :=
        (SimpleGraph.mem_neighborFinset G y z).mpr hadj_zy.symm
      have hz_not : z ∉ Scur := by
        intro hmem
        have hz2 : G.edist w z = ((r + 2 : ℕ) : ℕ∞) := (Finset.mem_filter.mp hmem).2
        rw [hz] at hz2
        have hnat : r = r + 2 := Nat.cast_injective hz2
        omega
      have hsub_y : (G.neighborFinset y) ∩ Scur ⊆ (G.neighborFinset y).erase z := by
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxn, hxs⟩
        exact Finset.mem_erase.mpr ⟨fun hxz ↦ hz_not (hxz ▸ hxs), hxn⟩
      calc ((G.neighborFinset y) ∩ Scur).card
          ≤ ((G.neighborFinset y).erase z).card := Finset.card_le_card hsub_y
        _ = (G.neighborFinset y).card - 1 := Finset.card_erase_of_mem hz_mem
        _ = d - 1 := by rw [← SimpleGraph.degree, hreg y]
    calc Scur.card
        ≤ (Sprev.biUnion fun y ↦ (G.neighborFinset y) ∩ Scur).card := Finset.card_le_card hsub
      _ ≤ ∑ y ∈ Sprev, ((G.neighborFinset y) ∩ Scur).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ Sprev, (d - 1) := Finset.sum_le_sum hstep
      _ = Sprev.card * (d - 1) := by simp
      _ ≤ (d * (d - 1) ^ r) * (d - 1) := Nat.mul_le_mul_right _ hih
      _ = d * (d - 1) ^ (r + 1) := by rw [pow_succ, mul_assoc]

/-- In a $d$-regular graph with `3 ≤ d`, `|edistBall G w r| ≤ 3 * (d - 1) ^ r`. -/
theorem card_edistBall_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 3 ≤ d)
    (hreg : G.IsRegularOfDegree d) (w : V) :
    ∀ r : ℕ, (edistBall G w r).card ≤ 3 * (d - 1) ^ r
  | 0 => by
    classical
    unfold edistBall
    have hsub : (Finset.univ.filter fun x : V ↦ G.edist w x ≤ (0 : ℕ∞)) ⊆ {w} := by
      intro x hx
      have h0 : G.edist w x = 0 := le_antisymm (Finset.mem_filter.mp hx).2 (OrderBot.bot_le _)
      exact Finset.mem_singleton.mpr (SimpleGraph.edist_eq_zero_iff.mp h0).symm
    calc _ ≤ ({w} : Finset V).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton w
      _ ≤ 3 * (d - 1) ^ 0 := by simp
  | r + 1 => by
    classical
    have hih := card_edistBall_le hd hreg w r
    have hsp := card_sphereFinset_succ_le hreg w r
    have hsub : edistBall G w (r + 1) ⊆ edistBall G w r ∪ sphereFinset G w (r + 1) := by
      intro x hx
      unfold edistBall at hx ⊢
      unfold sphereFinset
      have hle : G.edist w x ≤ ((r + 1 : ℕ) : ℕ∞) := (Finset.mem_filter.mp hx).2
      rcases lt_or_eq_of_le hle with hlt | heq
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩)
        cases hwx : G.edist w x with
        | top => rw [hwx] at hlt; simp at hlt
        | coe k =>
          rw [hwx] at hlt
          have hk : k < r + 1 := by exact_mod_cast hlt
          exact_mod_cast (show k ≤ r by omega)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, heq⟩)
    have h3d : 3 + d ≤ 3 * (d - 1) := by omega
    calc (edistBall G w (r + 1)).card
        ≤ (edistBall G w r ∪ sphereFinset G w (r + 1)).card := Finset.card_le_card hsub
      _ ≤ (edistBall G w r).card + (sphereFinset G w (r + 1)).card := Finset.card_union_le _ _
      _ ≤ 3 * (d - 1) ^ r + d * (d - 1) ^ r := Nat.add_le_add hih hsp
      _ = (3 + d) * (d - 1) ^ r := by ring
      _ ≤ (3 * (d - 1)) * (d - 1) ^ r := Nat.mul_le_mul_right _ h3d
      _ = 3 * (d - 1) ^ (r + 1) := by rw [pow_succ]; ring

/-- Predicate that at least one endpoint of an edge `e : Sym2 V` lies within distance `r` of `w`. -/
def edgeNear {V : Type*} (G : SimpleGraph V) (w : V) (r : ℕ) (e : Sym2 V) : Prop :=
  Sym2.lift ⟨fun u v ↦ G.edist w u ≤ (r : ℕ∞) ∨ G.edist w v ≤ (r : ℕ∞),
    fun _ _ ↦ propext or_comm⟩ e

/-- Evaluation of `edgeNear` on `s(u, v)`. -/
theorem edgeNear_mk {V : Type*} (G : SimpleGraph V) (w : V) (r : ℕ) (u v : V) :
    edgeNear G w r s(u, v) ↔ G.edist w u ≤ (r : ℕ∞) ∨ G.edist w v ≤ (r : ℕ∞) := by
  exact Iff.rfl

/-- Number of edges of a $d$-regular graph (`3 ≤ d`) having an endpoint within distance `r` of `w`
is at most `3 * d * (d - 1) ^ r`. -/
theorem card_edgesNear_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 3 ≤ d)
    (hreg : G.IsRegularOfDegree d) (w : V) (r : ℕ) [DecidablePred (edgeNear G w r)] :
    (G.edgeFinset.filter (edgeNear G w r)).card ≤ 3 * d * (d - 1) ^ r := by
  classical
  have hsub : G.edgeFinset.filter (edgeNear G w r) ⊆
      (edistBall G w r).biUnion fun x ↦ (G.neighborFinset x).image fun y ↦ s(x, y) := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨hedge, hnear⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeFinset.mp hedge
      rw [edgeNear_mk] at hnear
      rcases hnear with hu | hv
      · exact Finset.mem_biUnion.mpr ⟨u, by unfold edistBall; simp [hu],
          Finset.mem_image.mpr ⟨v, (SimpleGraph.mem_neighborFinset G u v).mpr huv, rfl⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨v, by unfold edistBall; simp [hv],
          Finset.mem_image.mpr ⟨u, (SimpleGraph.mem_neighborFinset G v u).mpr huv.symm,
            Sym2.eq_swap⟩⟩
  calc (G.edgeFinset.filter (edgeNear G w r)).card
      ≤ ((edistBall G w r).biUnion fun x ↦ (G.neighborFinset x).image fun y ↦ s(x, y)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ x ∈ edistBall G w r, ((G.neighborFinset x).image fun y ↦ s(x, y)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ x ∈ edistBall G w r, (G.neighborFinset x).card :=
        Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
    _ = ∑ _x ∈ edistBall G w r, d :=
        Finset.sum_congr rfl fun x _ ↦ by rw [← SimpleGraph.degree, hreg x]
    _ = (edistBall G w r).card * d := by simp
    _ ≤ (3 * (d - 1) ^ r) * d := Nat.mul_le_mul_right d (card_edistBall_le hd hreg w r)
    _ = 3 * d * (d - 1) ^ r := by ring

/-! ### Recursive Tree-Unrolling Map, Tree Paths, and Minimal-Cycle Extraction -/

/-- Prefix of depth `k ≤ x.2.1.1` of a vertex `x : RegularEdgeTreeVert p d`. -/
def treePrefix {p d : ℕ} (x : RegularEdgeTreeVert p d) (k : ℕ) (hk : k ≤ x.2.1.1) :
    RegularEdgeTreeVert p d :=
  (x.1, ⟨⟨k, by omega⟩, fun i ↦ x.2.2 ⟨i.1, lt_of_lt_of_le i.isLt hk⟩⟩)

/-- Parent of a vertex `x : RegularEdgeTreeVert p d` toward the opposite side of the central
edge (the opposite root when `x.2.1.1 = 0`). -/
def treeParentRoot {p d : ℕ} (x : RegularEdgeTreeVert p d) : RegularEdgeTreeVert p d :=
  if hx : 0 < x.2.1.1 then treePrefix x (x.2.1.1 - 1) (by omega)
  else if x.1 then regularEdgeTreeLeft p d else regularEdgeTreeRight p d

/-- The `a`-th child of a non-leaf vertex `x` (`x.2.1.1 < p`) in `T_{p,d}`. -/
def treeChild {p d : ℕ} (x : RegularEdgeTreeVert p d) (hx : x.2.1.1 < p) (a : Fin (d - 1)) :
    RegularEdgeTreeVert p d :=
  (x.1, ⟨⟨x.2.1.1 + 1, by omega⟩,
    fun i ↦ if hi : i.1 < x.2.1.1 then x.2.2 ⟨i.1, hi⟩ else a⟩)

private theorem treePrefix_self {p d : ℕ} (x : RegularEdgeTreeVert p d) :
    treePrefix x x.2.1.1 le_rfl = x := by
  rcases x with ⟨s, ⟨r, w⟩⟩
  rfl

private theorem treePrefix_zero {p d : ℕ} (x : RegularEdgeTreeVert p d) :
    treePrefix x 0 (Nat.zero_le _) =
      if x.1 then regularEdgeTreeRight p d else regularEdgeTreeLeft p d := by
  rcases x with ⟨s, ⟨r, w⟩⟩
  cases s <;>
    · simp only [treePrefix, regularEdgeTreeLeft_eq, regularEdgeTreeRight_eq, Bool.false_eq_true,
        ↓reduceIte]
      refine Prod.ext rfl (Sigma.ext rfl (heq_of_eq ?_))
      ext i; exact i.elim0

private theorem isTreeChild_treePrefix {p d : ℕ} (x : RegularEdgeTreeVert p d) {k : ℕ}
    (hk : k + 1 ≤ x.2.1.1) :
    isTreeChild (treePrefix x k (by omega)) (treePrefix x (k + 1) hk) :=
  (isTreeChild_iff _ _).mpr ⟨rfl, rfl, fun _ ↦ rfl⟩

private theorem isTreeChild_treeChild {p d : ℕ} (x : RegularEdgeTreeVert p d)
    (hx : x.2.1.1 < p) (a : Fin (d - 1)) :
    isTreeChild x (treeChild x hx a) := by
  rw [isTreeChild_iff]
  refine ⟨rfl, rfl, fun i ↦ ?_⟩
  simp [treeChild, i.isLt]

private theorem adj_treeParentRoot {p d : ℕ} (x : RegularEdgeTreeVert p d) :
    (regularEdgeTree p d).Adj (treeParentRoot x) x := by
  rw [regularEdgeTree_adj_iff]
  unfold treeParentRoot
  split_ifs with hx hs
  · refine Or.inr (Or.inr (Or.inl ?_))
    rw [isTreeChild_iff]
    refine ⟨rfl, by dsimp [treePrefix]; omega, fun i ↦ ?_⟩
    rfl
  · have hx0 : x = regularEdgeTreeRight p d := by
      rcases x with ⟨sx, ⟨⟨rx, hrx⟩, wx⟩⟩
      dsimp only at hx hs
      have hrx0 : rx = 0 := by omega
      subst hrx0; subst hs
      rw [regularEdgeTreeRight_eq]
      refine Prod.ext rfl (Sigma.ext rfl (heq_of_eq ?_))
      ext i; exact i.elim0
    rw [hx0]; exact Or.inl ⟨rfl, rfl⟩
  · have hx0 : x = regularEdgeTreeLeft p d := by
      rcases x with ⟨sx, ⟨⟨rx, hrx⟩, wx⟩⟩
      dsimp only at hx hs
      have hrx0 : rx = 0 := by omega
      have hs' : sx = false := by cases sx <;> simp_all
      subst hrx0; subst hs'
      rw [regularEdgeTreeLeft_eq]
      refine Prod.ext rfl (Sigma.ext rfl (heq_of_eq ?_))
      ext i; exact i.elim0
    rw [hx0]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)

private theorem eq_treeParentRoot_or_treeChild_of_adj {p d : ℕ}
    {x y : RegularEdgeTreeVert p d} (h : (regularEdgeTree p d).Adj x y) :
    y = treeParentRoot x ∨ ∃ (hx : x.2.1.1 < p) (a : Fin (d - 1)), y = treeChild x hx a := by
  rw [regularEdgeTree_adj_iff] at h
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩ | hch | hpar
  · left; rw [hx, hy]; unfold treeParentRoot; simp [regularEdgeTreeLeft_eq]
  · left; rw [hx, hy]; unfold treeParentRoot; simp [regularEdgeTreeRight_eq]
  · right
    rw [isTreeChild_iff] at hch
    rcases hch with ⟨hs, hlen, hpre⟩
    have hxlt : x.2.1.1 < p := by have := y.2.1.2; omega
    refine ⟨hxlt, y.2.2 ⟨x.2.1.1, by omega⟩, ?_⟩
    rcases x with ⟨sx, ⟨⟨rx, hrx⟩, wx⟩⟩
    rcases y with ⟨sy, ⟨⟨ry, hry⟩, wy⟩⟩
    dsimp only at hs hlen hpre hxlt ⊢
    subst hs
    have hreq : ry = rx + 1 := hlen.symm
    subst hreq
    refine Prod.ext rfl (Sigma.ext (Fin.ext rfl) (heq_of_eq ?_))
    funext i
    dsimp only [treeChild]
    by_cases hi : i.1 < rx
    · simp only [hi, ↓reduceDIte]
      exact (hpre ⟨i.1, hi⟩).symm
    · simp only [hi, ↓reduceDIte]
      have hieq : i.1 = rx := by have hi2 : i.1 < rx + 1 := i.isLt; omega
      exact congrArg wy (Fin.ext hieq)
  · left
    rw [isTreeChild_iff] at hpar
    rcases hpar with ⟨hs, hlen, hpre⟩
    have hxpos : 0 < x.2.1.1 := by omega
    unfold treeParentRoot
    simp only [hxpos, ↓reduceDIte]
    rcases x with ⟨sx, ⟨⟨rx, hrx⟩, wx⟩⟩
    rcases y with ⟨sy, ⟨⟨ry, hry⟩, wy⟩⟩
    dsimp only at hs hlen hpre hxpos ⊢
    subst hs
    have hreq : ry = rx - 1 := by omega
    subst hreq
    refine Prod.ext rfl (Sigma.ext (Fin.ext rfl) (heq_of_eq ?_))
    funext i
    exact hpre i

/-- Canonical bijection from `Fin (d - 1)` onto `(G.neighborFinset cur).erase par` for any
adjacent pair `(par, cur)` in a $d$-regular graph. -/
private noncomputable def unrollChildEquiv {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (p : { pair : V × V // G.Adj pair.1 pair.2 }) :
    Fin (d - 1) ≃ ((G.neighborFinset p.1.2).erase p.1.1) :=
  Fintype.equivOfCardEq (by
    have hpar_mem : p.1.1 ∈ G.neighborFinset p.1.2 :=
      (SimpleGraph.mem_neighborFinset G p.1.2 p.1.1).mpr p.2.symm
    rw [Fintype.card_fin, Fintype.card_coe, Finset.card_erase_of_mem hpar_mem,
      ← SimpleGraph.degree, hreg p.1.2])

/-- Recursive non-backtracking unrolling step from `T_{p,d}` into a $d$-regular graph `G` rooted
at an oriented edge `(u, v)`. Returns `⟨(parent, current), G.Adj parent current⟩`. -/
noncomputable def unrollStep {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    {u v : V} (huv : G.Adj u v) :
    (r : ℕ) → Bool → (Fin r → Fin (d - 1)) → { pair : V × V // G.Adj pair.1 pair.2 }
  | 0, false, _ => ⟨(v, u), huv.symm⟩
  | 0, true, _ => ⟨(u, v), huv⟩
  | r + 1, side, w =>
    let prev := unrollStep hreg huv r side (fun i ↦ w i.castSucc)
    let nxt := unrollChildEquiv hreg prev (w (Fin.last r))
    have hadj : G.Adj prev.1.2 nxt.1 :=
      (SimpleGraph.mem_neighborFinset G prev.1.2 nxt.1).mp (Finset.mem_of_mem_erase nxt.2)
    ⟨(prev.1.2, nxt.1), hadj⟩

/-- Vertex map `RegularEdgeTreeVert p d → V` induced by `unrollStep`. -/
noncomputable def unrollVert {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {p d : ℕ} (hreg : G.IsRegularOfDegree d)
    {u v : V} (huv : G.Adj u v) (x : RegularEdgeTreeVert p d) : V :=
  (unrollStep hreg huv x.2.1.1 x.1 x.2.2).1.2

private theorem unrollStep_fst_eq_parent {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {p d : ℕ} (hreg : G.IsRegularOfDegree d)
    {u v : V} (huv : G.Adj u v) (x : RegularEdgeTreeVert p d) :
    (unrollStep hreg huv x.2.1.1 x.1 x.2.2).1.1 =
      unrollVert hreg huv (treeParentRoot x) := by
  rcases x with ⟨side, ⟨⟨r, hr⟩, w⟩⟩
  cases r with
  | zero =>
    cases side
    · have hpr : treeParentRoot (false, ⟨⟨0, hr⟩, w⟩) = regularEdgeTreeRight p d := by
        unfold treeParentRoot; simp
      rw [hpr, unrollVert, regularEdgeTreeRight_eq]; rfl
    · have hpr : treeParentRoot (true, ⟨⟨0, hr⟩, w⟩) = regularEdgeTreeLeft p d := by
        unfold treeParentRoot; simp
      rw [hpr, unrollVert, regularEdgeTreeLeft_eq]; rfl
  | succ r' =>
    have hpos : 0 < r' + 1 := Nat.succ_pos r'
    simp only [unrollStep, unrollVert, treeParentRoot, hpos, ↓reduceDIte, treePrefix]
    rfl

private theorem unrollVert_adj_of_treeAdj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {p d : ℕ} (hreg : G.IsRegularOfDegree d)
    {u v : V} (huv : G.Adj u v) {x y : RegularEdgeTreeVert p d}
    (h : (regularEdgeTree p d).Adj x y) :
    G.Adj (unrollVert hreg huv x) (unrollVert hreg huv y) := by
  rcases eq_treeParentRoot_or_treeChild_of_adj h with rfl | ⟨hx, a, rfl⟩
  · have hpar := unrollStep_fst_eq_parent hreg huv x
    have hadj := (unrollStep hreg huv x.2.1.1 x.1 x.2.2).2
    rw [hpar] at hadj
    exact hadj.symm
  · have hpar := unrollStep_fst_eq_parent hreg huv (treeChild x hx a)
    have hback : treeParentRoot (treeChild x hx a) = x := by
      rcases x with ⟨sx, ⟨⟨rx, hrx⟩, wx⟩⟩
      simp only [treeParentRoot, treeChild, Nat.succ_pos, ↓reduceDIte, treePrefix]
      refine Prod.ext rfl (Sigma.ext rfl (heq_of_eq ?_))
      ext i; simp
    rw [hback] at hpar
    have hadj := (unrollStep hreg huv (treeChild x hx a).2.1.1
      (treeChild x hx a).1 (treeChild x hx a).2.2).2
    rw [hpar] at hadj
    exact hadj

private theorem unrollVert_child_bijective {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {p d : ℕ} (hreg : G.IsRegularOfDegree d)
    {u v : V} (huv : G.Adj u v) (x : RegularEdgeTreeVert p d) (hx : x.2.1.1 < p) :
    (∀ a : Fin (d - 1),
      unrollVert hreg huv (treeChild x hx a) ∈
        (G.neighborFinset (unrollVert hreg huv x)).erase
          (unrollVert hreg huv (treeParentRoot x))) ∧
    (∀ a b : Fin (d - 1),
      unrollVert hreg huv (treeChild x hx a) = unrollVert hreg huv (treeChild x hx b) → a = b) ∧
    (∀ w ∈ (G.neighborFinset (unrollVert hreg huv x)).erase
        (unrollVert hreg huv (treeParentRoot x)),
      ∃ a : Fin (d - 1), unrollVert hreg huv (treeChild x hx a) = w) := by
  have hpar := unrollStep_fst_eq_parent hreg huv x
  rcases x with ⟨sx, ⟨⟨rx, hrx⟩, wx⟩⟩
  set prev := unrollStep hreg huv rx sx wx
  set e := unrollChildEquiv hreg prev
  have heval : ∀ a : Fin (d - 1),
      unrollVert hreg huv (treeChild (sx, ⟨⟨rx, hrx⟩, wx⟩) hx a) = (e a).1 := by
    intro a
    unfold unrollVert
    dsimp only [treeChild, unrollStep]
    have hfun : (fun i : Fin rx ↦ if hi : (i.castSucc : Fin (rx + 1)).1 < rx then
        wx ⟨(i.castSucc : Fin (rx + 1)).1, hi⟩ else a) = wx := by
      funext i; simp [i.isLt]
    have hlast : (if hi : (Fin.last rx : Fin (rx + 1)).1 < rx then
        wx ⟨(Fin.last rx : Fin (rx + 1)).1, hi⟩ else a) = a := by simp
    have hcast : ∀ (f : Fin rx → Fin (d - 1)), f = wx →
        (unrollChildEquiv hreg (unrollStep hreg huv rx sx f) a).1 = (e a).1 := by
      rintro _ rfl; rfl
    rw [hlast]
    exact hcast _ hfun
  refine ⟨fun a ↦ ?_, fun a b hab ↦ ?_, fun w hw ↦ ?_⟩
  · rw [heval a]
    change (e a).1 ∈ (G.neighborFinset prev.1.2).erase _
    rw [← hpar]
    exact (e a).2
  · rw [heval a, heval b] at hab
    exact e.injective (Subtype.ext hab)
  · have hw' : w ∈ (G.neighborFinset prev.1.2).erase prev.1.1 := by
      change w ∈ (G.neighborFinset prev.1.2).erase _ at hw
      rwa [← hpar] at hw
    refine ⟨e.symm ⟨w, hw'⟩, ?_⟩
    rw [heval]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨w, hw'⟩)

/-- Local injectivity (no backtracking): distinct tree neighbors of `x` map to distinct vertices
in `G`. -/
private theorem unrollVert_locally_injective {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {p d : ℕ} (hreg : G.IsRegularOfDegree d)
    {u v : V} (huv : G.Adj u v) {x y z : RegularEdgeTreeVert p d}
    (hxy : (regularEdgeTree p d).Adj x y) (hxz : (regularEdgeTree p d).Adj x z) (hyz : y ≠ z) :
    unrollVert hreg huv y ≠ unrollVert hreg huv z := by
  rcases eq_treeParentRoot_or_treeChild_of_adj hxy with rfl | ⟨hx, a, rfl⟩
  · rcases eq_treeParentRoot_or_treeChild_of_adj hxz with rfl | ⟨hx, b, rfl⟩
    · exact absurd rfl hyz
    · have hmem := (unrollVert_child_bijective hreg huv x hx).1 b
      exact (Finset.mem_erase.mp hmem).1.symm
  · rcases eq_treeParentRoot_or_treeChild_of_adj hxz with rfl | ⟨_, b, rfl⟩
    · have hmem := (unrollVert_child_bijective hreg huv x hx).1 a
      exact (Finset.mem_erase.mp hmem).1
    · intro hEq
      have hab := (unrollVert_child_bijective hreg huv x hx).2.1 a b hEq
      exact hyz (by subst hab; rfl)

/-- Local surjectivity: every graph neighbor of `unrollVert x` (for a non-leaf `x`) is the image
of some tree neighbor of `x`. -/
private theorem unrollVert_locally_surjective {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {p d : ℕ} (hreg : G.IsRegularOfDegree d)
    {u v : V} (huv : G.Adj u v) (x : RegularEdgeTreeVert p d) (hx : x.2.1.1 < p)
    {w : V} (hw : G.Adj (unrollVert hreg huv x) w) :
    ∃ y : RegularEdgeTreeVert p d, (regularEdgeTree p d).Adj x y ∧ unrollVert hreg huv y = w := by
  by_cases hpar : w = unrollVert hreg huv (treeParentRoot x)
  · exact ⟨treeParentRoot x, (adj_treeParentRoot x).symm, hpar.symm⟩
  · have hmem : w ∈ (G.neighborFinset (unrollVert hreg huv x)).erase
        (unrollVert hreg huv (treeParentRoot x)) :=
      Finset.mem_erase.mpr ⟨hpar, (SimpleGraph.mem_neighborFinset G _ _).mpr hw⟩
    obtain ⟨a, ha⟩ := (unrollVert_child_bijective hreg huv x hx).2.2 w hmem
    exact ⟨treeChild x hx a,
      (regularEdgeTree_adj_iff _ _).mpr (Or.inr (Or.inr (Or.inl (isTreeChild_treeChild x hx a)))),
      ha⟩

/-- Distance bound from the central edge: every `x : RegularEdgeTreeVert p d` maps to a vertex
at distance at most `x.2.1.1` from `u` or `v`. -/
private theorem unrollVert_edist_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {p d : ℕ} (hreg : G.IsRegularOfDegree d)
    {u v : V} (huv : G.Adj u v) (x : RegularEdgeTreeVert p d) :
    G.edist (unrollVert hreg huv x) u ≤ (x.2.1.1 : ℕ∞) ∨
      G.edist (unrollVert hreg huv x) v ≤ (x.2.1.1 : ℕ∞) := by
  have haux : ∀ (r : ℕ) (side : Bool) (w : Fin r → Fin (d - 1)),
      G.edist (unrollStep hreg huv r side w).1.2 (if side then v else u) ≤ (r : ℕ∞) := by
    intro r
    induction r with
    | zero =>
      intro side w
      cases side <;> simp [unrollStep]
    | succ r' ih =>
      intro side w
      have hih := ih side (fun i ↦ w i.castSucc)
      have hadj : G.Adj (unrollStep hreg huv r' side (fun i ↦ w i.castSucc)).1.2
          (unrollStep hreg huv (r' + 1) side w).1.2 :=
        (unrollStep hreg huv (r' + 1) side w).2
      calc G.edist (unrollStep hreg huv (r' + 1) side w).1.2 (if side then v else u)
          ≤ G.edist (unrollStep hreg huv (r' + 1) side w).1.2
              (unrollStep hreg huv r' side (fun i ↦ w i.castSucc)).1.2 +
            G.edist (unrollStep hreg huv r' side (fun i ↦ w i.castSucc)).1.2
              (if side then v else u) := G.edist_triangle
        _ ≤ 1 + (r' : ℕ∞) := by
            rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj.symm]
            exact add_le_add le_rfl hih
        _ = ((r' + 1 : ℕ) : ℕ∞) := by push_cast; ring
  have h := haux x.2.1.1 x.1 x.2.2
  cases hs : x.1
  · left; simpa [unrollVert, hs] using h
  · right; simpa [unrollVert, hs] using h

/-- `unrollVert` maps surjectively onto `edgeNeighborhoodVerts G p u v`. -/
private theorem unrollVert_surj_edgeNeighborhood {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {p d : ℕ} (hreg : G.IsRegularOfDegree d)
    {u v : V} (huv : G.Adj u v) {h : V} (hh : h ∈ edgeNeighborhoodVerts G p u v) :
    ∃ x : RegularEdgeTreeVert p d, unrollVert hreg huv x = h := by
  have hwalk : ∀ {s : V} (x0 : RegularEdgeTreeVert p d), x0.2.1.1 = 0 →
      unrollVert hreg huv x0 = s →
      G.edist h s ≤ (p : ℕ∞) → ∃ x : RegularEdgeTreeVert p d, unrollVert hreg huv x = h := by
    intro s x0 hx0 hux0 hdist
    have hne_top : G.edist s h ≠ ⊤ := by
      rw [SimpleGraph.edist_comm]
      intro htop; rw [htop] at hdist; simp at hdist
    obtain ⟨W, hW⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne_top
    have hlen : W.length ≤ p := by
      rw [SimpleGraph.edist_comm] at hW
      have hcast : (W.length : ℕ∞) ≤ (p : ℕ∞) := hW ▸ hdist
      exact_mod_cast hcast
    have hind : ∀ j : ℕ, j ≤ W.length →
        ∃ x : RegularEdgeTreeVert p d, x.2.1.1 ≤ j ∧ unrollVert hreg huv x = W.getVert j := by
      intro j
      induction j with
      | zero =>
        intro _
        exact ⟨x0, by omega, by simpa using hux0⟩
      | succ j' ih =>
        intro hj
        obtain ⟨x, hxle, hxeq⟩ := ih (by omega)
        have hadj : G.Adj (unrollVert hreg huv x) (W.getVert (j' + 1)) := by
          rw [hxeq]; exact W.adj_getVert_succ (by omega)
        obtain ⟨y, hxy, hy⟩ := unrollVert_locally_surjective hreg huv x (by omega) hadj
        have hyd : y.2.1.1 ≤ j' + 1 := by
          rcases eq_treeParentRoot_or_treeChild_of_adj hxy with rfl | ⟨_, _, rfl⟩
          · unfold treeParentRoot
            split_ifs
            · dsimp [treePrefix]; omega
            · rw [regularEdgeTreeLeft_eq]; dsimp; omega
            · rw [regularEdgeTreeRight_eq]; dsimp; omega
          · dsimp [treeChild]; omega
        exact ⟨y, hyd, hy⟩
    obtain ⟨x, _, hx⟩ := hind W.length le_rfl
    exact ⟨x, by simpa using hx⟩
  rw [mem_edgeNeighborhoodVerts_iff] at hh
  rcases hh with hu | hv
  · exact hwalk (regularEdgeTreeLeft p d) (by rw [regularEdgeTreeLeft_eq])
      (by rw [unrollVert, regularEdgeTreeLeft_eq]; rfl) hu
  · exact hwalk (regularEdgeTreeRight p d) (by rw [regularEdgeTreeRight_eq])
      (by rw [unrollVert, regularEdgeTreeRight_eq]; rfl) hv

/-- Explicit unique simple path between any two vertices `a, b` of `T_{p,d}` with V-shaped depth
profile guaranteeing `L' ≤ 2 * p + 1 - 2 * r'` on every sub-interval `[s, t]`. -/
private theorem exists_treePath {p d : ℕ} (a b : RegularEdgeTreeVert p d) :
    ∃ (L : ℕ) (P : Fin (L + 1) → RegularEdgeTreeVert p d),
      P ⟨0, Nat.zero_lt_succ L⟩ = a ∧
      P ⟨L, Nat.lt_succ_self L⟩ = b ∧
      Function.Injective P ∧
      (∀ i : Fin L, (regularEdgeTree p d).Adj (P i.castSucc) (P i.succ)) ∧
      (∀ (s t : ℕ), s < t → (ht : t ≤ L) →
        ∃ (k : ℕ), s ≤ k ∧ ∃ (hkt : k ≤ t),
          (t - s) + 2 * (P ⟨k, by omega⟩).2.1.1 ≤ 2 * p + 1) := by
  by_cases hside : a.1 ≠ b.1
  · -- Opposite sides: descend from `a` to its root, cross central edge, ascend to `b`.
    let da := a.2.1.1
    let db := b.2.1.1
    let L := da + 1 + db
    let P : Fin (L + 1) → RegularEdgeTreeVert p d := fun i ↦
      if hi : i.1 ≤ da then treePrefix a (da - i.1) (by omega)
      else treePrefix b (i.1 - (da + 1)) (by omega)
    have hP0 : P ⟨0, Nat.zero_lt_succ L⟩ = a := by
      simp only [P, Nat.zero_le, ↓reduceDIte, Nat.sub_zero]
      exact treePrefix_self a
    have hPL : P ⟨L, Nat.lt_succ_self L⟩ = b := by
      have hnot : ¬ L ≤ da := by omega
      simp only [P, hnot, ↓reduceDIte]
      have hsub : L - (da + 1) = db := by omega
      simpa [hsub, db] using treePrefix_self b
    have hPinj : Function.Injective P := by
      intro i j hEq
      dsimp only [P] at hEq
      by_cases hi : i.1 ≤ da <;> by_cases hj : j.1 ≤ da
      · simp only [hi, hj, ↓reduceDIte] at hEq
        have hd := congrArg (fun z : RegularEdgeTreeVert p d ↦ z.2.1.1) hEq
        dsimp [treePrefix] at hd
        ext; omega
      · simp only [hi, hj, ↓reduceDIte] at hEq
        have hs := congrArg Prod.fst hEq
        dsimp [treePrefix] at hs
        exact absurd hs hside
      · simp only [hi, hj, ↓reduceDIte] at hEq
        have hs := congrArg Prod.fst hEq
        dsimp [treePrefix] at hs
        exact absurd hs.symm hside
      · simp only [hi, hj, ↓reduceDIte] at hEq
        have hd := congrArg (fun z : RegularEdgeTreeVert p d ↦ z.2.1.1) hEq
        dsimp [treePrefix] at hd
        ext; omega
    have hPadj : ∀ i : Fin L, (regularEdgeTree p d).Adj (P i.castSucc) (P i.succ) := by
      intro i
      rw [regularEdgeTree_adj_iff]
      dsimp only [P, Fin.val_castSucc, Fin.val_succ]
      by_cases hi : i.1 + 1 ≤ da
      · have hi0 : i.1 ≤ da := by omega
        simp only [hi0, hi, ↓reduceDIte]
        refine Or.inr (Or.inr (Or.inr ?_))
        have hstep : da - (i.1 + 1) + 1 = da - i.1 := by omega
        have hch := isTreeChild_treePrefix a (k := da - (i.1 + 1)) (by omega)
        simpa [hstep] using hch
      · by_cases hi0 : i.1 ≤ da
        · have heq : i.1 = da := by omega
          simp only [hi0, hi, ↓reduceDIte]
          have h1 : da - i.1 = 0 := by omega
          have h2 : i.1 + 1 - (da + 1) = 0 := by omega
          have hl := treePrefix_zero a
          have hr := treePrefix_zero b
          have hP1 : treePrefix a (da - i.1) (by omega) =
              if a.1 then regularEdgeTreeRight p d else regularEdgeTreeLeft p d := by
            simpa [h1] using hl
          have hP2 : treePrefix b (i.1 + 1 - (da + 1)) (by omega) =
              if b.1 then regularEdgeTreeRight p d else regularEdgeTreeLeft p d := by
            simpa [h2] using hr
          rw [hP1, hP2]
          cases ha : a.1 <;> cases hb : b.1
          · exact absurd (ha.trans hb.symm) hside
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact absurd (ha.trans hb.symm) hside
        · simp only [hi0, hi, ↓reduceDIte]
          refine Or.inr (Or.inr (Or.inl ?_))
          have hstep : i.1 - (da + 1) + 1 = i.1 + 1 - (da + 1) := by omega
          have hch := isTreeChild_treePrefix b (k := i.1 - (da + 1)) (by omega)
          simpa [hstep] using hch
    have hPdepth : ∀ (s t : ℕ), s < t → (ht : t ≤ L) →
        ∃ (k : ℕ), s ≤ k ∧ ∃ (hkt : k ≤ t),
          (t - s) + 2 * (P ⟨k, by omega⟩).2.1.1 ≤ 2 * p + 1 := by
      intro s t hst ht
      have hda_le : da ≤ p := Nat.lt_succ_iff.mp a.2.1.2
      have hdb_le : db ≤ p := Nat.lt_succ_iff.mp b.2.1.2
      by_cases htd : t ≤ da
      · refine ⟨t, hst.le, le_rfl, ?_⟩
        simp only [P, htd, ↓reduceDIte, treePrefix]; omega
      · by_cases hsd : s ≤ da
        · refine ⟨da, hsd, by omega, ?_⟩
          simp only [P, le_rfl, ↓reduceDIte, treePrefix]; omega
        · refine ⟨s, le_rfl, hst.le, ?_⟩
          simp only [P, hsd, ↓reduceDIte, treePrefix]; omega
    exact ⟨L, P, hP0, hPL, hPinj, hPadj, hPdepth⟩
  · -- Same side: find deepest common prefix `m` of `a` and `b`.
    push Not at hside
    let da := a.2.1.1
    let db := b.2.1.1
    let Mset : Finset ℕ := (Finset.range (min da db + 1)).filter fun k ↦
      ∀ i : ℕ, i < k → (ha : i < da) → (hb : i < db) → a.2.2 ⟨i, ha⟩ = b.2.2 ⟨i, hb⟩
    have h0mem : 0 ∈ Mset := by
      simp only [Mset, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.zero_lt_succ _, fun _ hi _ _ ↦ absurd hi (Nat.not_lt_zero _)⟩
    let m := Mset.max' ⟨0, h0mem⟩
    have hm_mem : m ∈ Mset := Finset.max'_mem Mset ⟨0, h0mem⟩
    have hm_le_min : m ≤ min da db :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1)
    have hm_da : m ≤ da := le_trans hm_le_min (min_le_left _ _)
    have hm_db : m ≤ db := le_trans hm_le_min (min_le_right _ _)
    have hm_eq : ∀ i : ℕ, i < m → (ha : i < da) → (hb : i < db) → a.2.2 ⟨i, ha⟩ = b.2.2 ⟨i, hb⟩ :=
      (Finset.mem_filter.mp hm_mem).2
    have hm_max : ∀ k, k ≤ min da db →
        (∀ i : ℕ, i < k → (ha : i < da) → (hb : i < db) → a.2.2 ⟨i, ha⟩ = b.2.2 ⟨i, hb⟩) →
        k ≤ m := by
      intro k hk heq
      exact Finset.le_max' Mset k
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), heq⟩)
    have hpre_m : treePrefix a m hm_da = treePrefix b m hm_db := by
      unfold treePrefix
      refine Prod.ext hside (Sigma.ext rfl (heq_of_eq ?_))
      funext i
      exact hm_eq i.1 i.isLt (lt_of_lt_of_le i.isLt hm_da) (lt_of_lt_of_le i.isLt hm_db)
    let L := (da - m) + (db - m)
    let P : Fin (L + 1) → RegularEdgeTreeVert p d := fun i ↦
      if hi : i.1 ≤ da - m then treePrefix a (da - i.1) (by omega)
      else treePrefix b (m + (i.1 - (da - m))) (by omega)
    have hP0 : P ⟨0, Nat.zero_lt_succ L⟩ = a := by
      simp only [P, Nat.zero_le, ↓reduceDIte, Nat.sub_zero]
      exact treePrefix_self a
    have hPL : P ⟨L, Nat.lt_succ_self L⟩ = b := by
      by_cases hbm : db = m
      · have hL : L = da - m := by omega
        have hle : L ≤ da - m := by omega
        simp only [P, hle, ↓reduceDIte]
        have h1 : da - L = m := by omega
        calc treePrefix a (da - L) (by omega)
            = treePrefix a m hm_da := by congr 1
          _ = treePrefix b m hm_db := hpre_m
          _ = b := by simpa [hbm, db] using treePrefix_self b
      · have hnot : ¬ L ≤ da - m := by omega
        simp only [P, hnot, ↓reduceDIte]
        have hsub : m + (L - (da - m)) = db := by omega
        simpa [hsub, db] using treePrefix_self b
    have hcast_fn : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂)
        {f₁ : Fin n₁ → Fin (d - 1)} {f₂ : Fin n₂ → Fin (d - 1)},
        HEq f₁ f₂ → ∀ (r : ℕ) (h1 : r < n₁) (h2 : r < n₂),
          f₁ ⟨r, h1⟩ = f₂ ⟨r, h2⟩ := by
      rintro n _ rfl f₁ f₂ hheq r h1 h2
      cases eq_of_heq hheq; rfl
    have hPinj : Function.Injective P := by
      intro i j hEq
      dsimp only [P] at hEq
      by_cases hi : i.1 ≤ da - m <;> by_cases hj : j.1 ≤ da - m
      · simp only [hi, hj, ↓reduceDIte] at hEq
        have hd := congrArg (fun z : RegularEdgeTreeVert p d ↦ z.2.1.1) hEq
        dsimp [treePrefix] at hd; ext; omega
      · simp only [hi, hj, ↓reduceDIte] at hEq
        have hd := congrArg (fun z : RegularEdgeTreeVert p d ↦ z.2.1.1) hEq
        dsimp [treePrefix] at hd
        have hkgt : m < da - i.1 := by omega
        have hkle : da - i.1 ≤ min da db := by omega
        have hall : ∀ r : ℕ, r < da - i.1 → (ha : r < da) → (hb : r < db) →
            a.2.2 ⟨r, ha⟩ = b.2.2 ⟨r, hb⟩ := by
          intro r hr ha hb
          have hfn : HEq (treePrefix a (da - i.1) (by omega)).2.2
              (treePrefix b (m + (j.1 - (da - m))) (by omega)).2.2 := by
            have hsig := congrArg Prod.snd hEq
            exact (Sigma.ext_iff.mp hsig).2
          exact hcast_fn hd hfn r hr (by omega)
        have hle_m := hm_max (da - i.1) hkle hall
        omega
      · simp only [hi, hj, ↓reduceDIte] at hEq
        have hd := congrArg (fun z : RegularEdgeTreeVert p d ↦ z.2.1.1) hEq
        dsimp [treePrefix] at hd
        have hkgt : m < da - j.1 := by omega
        have hkle : da - j.1 ≤ min da db := by omega
        have hall : ∀ r : ℕ, r < da - j.1 → (ha : r < da) → (hb : r < db) →
            a.2.2 ⟨r, ha⟩ = b.2.2 ⟨r, hb⟩ := by
          intro r hr ha hb
          have hfn : HEq (treePrefix a (da - j.1) (by omega)).2.2
              (treePrefix b (m + (i.1 - (da - m))) (by omega)).2.2 := by
            have hsig := congrArg Prod.snd hEq.symm
            exact (Sigma.ext_iff.mp hsig).2
          exact hcast_fn hd.symm hfn r hr (by omega)
        have hle_m := hm_max (da - j.1) hkle hall
        omega
      · simp only [hi, hj, ↓reduceDIte] at hEq
        have hd := congrArg (fun z : RegularEdgeTreeVert p d ↦ z.2.1.1) hEq
        dsimp [treePrefix] at hd; ext; omega
    have hPadj : ∀ i : Fin L, (regularEdgeTree p d).Adj (P i.castSucc) (P i.succ) := by
      intro i
      rw [regularEdgeTree_adj_iff]
      dsimp only [P, Fin.val_castSucc, Fin.val_succ]
      by_cases hi : i.1 + 1 ≤ da - m
      · have hi0 : i.1 ≤ da - m := by omega
        simp only [hi0, hi, ↓reduceDIte]
        refine Or.inr (Or.inr (Or.inr ?_))
        have hstep : da - (i.1 + 1) + 1 = da - i.1 := by omega
        simpa [hstep] using isTreeChild_treePrefix a (k := da - (i.1 + 1)) (by omega)
      · by_cases hi0 : i.1 ≤ da - m
        · have heq : i.1 = da - m := by omega
          simp only [hi0, hi, ↓reduceDIte]
          have h1 : da - i.1 = m := by omega
          have h2 : m + (i.1 + 1 - (da - m)) = m + 1 := by omega
          have hleft : treePrefix a (da - i.1) (by omega) = treePrefix b m hm_db := by
            calc treePrefix a (da - i.1) (by omega) = treePrefix a m hm_da := by congr 1
              _ = treePrefix b m hm_db := hpre_m
          rw [hleft]
          refine Or.inr (Or.inr (Or.inl ?_))
          simpa [h2] using isTreeChild_treePrefix b (k := m) (by omega)
        · simp only [hi0, hi, ↓reduceDIte]
          refine Or.inr (Or.inr (Or.inl ?_))
          have hstep : m + (i.1 - (da - m)) + 1 = m + (i.1 + 1 - (da - m)) := by omega
          simpa [hstep] using isTreeChild_treePrefix b (k := m + (i.1 - (da - m))) (by omega)
    have hPdepth : ∀ (s t : ℕ), s < t → (ht : t ≤ L) →
        ∃ (k : ℕ), s ≤ k ∧ ∃ (hkt : k ≤ t),
          (t - s) + 2 * (P ⟨k, by omega⟩).2.1.1 ≤ 2 * p + 1 := by
      intro s t hst ht
      have hda_le : da ≤ p := Nat.lt_succ_iff.mp a.2.1.2
      have hdb_le : db ≤ p := Nat.lt_succ_iff.mp b.2.1.2
      by_cases htd : t ≤ da - m
      · refine ⟨t, hst.le, le_rfl, ?_⟩
        simp only [P, htd, ↓reduceDIte, treePrefix]; omega
      · by_cases hsd : s ≤ da - m
        · refine ⟨da - m, hsd, by omega, ?_⟩
          simp only [P, le_rfl, ↓reduceDIte, treePrefix]; omega
        · refine ⟨s, le_rfl, hst.le, ?_⟩
          simp only [P, hsd, ↓reduceDIte, treePrefix]; omega
    exact ⟨L, P, hP0, hPL, hPinj, hPadj, hPdepth⟩

/-- Sharp minimal-cycle extraction: if an edge `(u, v)` of a $d$-regular graph `G` does not have
a $T_{p,d}$-isomorphic $p$-local neighborhood, then there exist `r ≤ p`,
`ℓ ∈ [3, 2 * p + 2 - 2 * r]`, and a rooted simple cycle `c` of length `ℓ` whose root `c 0` lies
within distance `r` of `{u, v}`. -/
theorem exists_rootedCycle_of_not_isTreeNeighborhood {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {p d : ℕ} (hreg : G.IsRegularOfDegree d)
    {u v : V} (huv : G.Adj u v) (hnot : ¬ isTreeNeighborhood G p d s(u, v)) :
    ∃ r ≤ p, ∃ (ℓ : ℕ) (hℓ : ℓ ∈ Finset.Icc 3 (2 * p + 2 - 2 * r)),
      ∃ c : Fin ℓ → V, IsRootedCycle G ℓ c ∧
        edgeNear G (c ⟨0, by have := (Finset.mem_Icc.mp hℓ).1; omega⟩) r s(u, v) := by
  classical
  let φ : RegularEdgeTreeVert p d → V := unrollVert hreg huv
  by_cases hinj : Function.Injective φ
  · -- Case B: `φ` is injective, hence a bijection onto `edgeNeighborhoodVerts G p u v`;
    -- since `N_p(u, v) ≇ T_{p,d}`, there must be a non-tree edge `(φ a, φ b)` in `G`.
    have hextra : ∃ a b : RegularEdgeTreeVert p d, G.Adj (φ a) (φ b) ∧
        ¬ (regularEdgeTree p d).Adj a b := by
      by_contra hall
      push Not at hall
      have hbi : Function.Bijective (fun x : RegularEdgeTreeVert p d ↦
          (⟨φ x, by
            rw [mem_edgeNeighborhoodVerts_iff]
            have hxp : (x.2.1.1 : ℕ∞) ≤ (p : ℕ∞) := by
              exact_mod_cast Nat.lt_succ_iff.mp x.2.1.2
            exact (unrollVert_edist_le hreg huv x).imp (·.trans hxp) (·.trans hxp)⟩ :
            edgeNeighborhoodVerts G p u v)) := by
        refine ⟨fun x y h ↦ hinj (congrArg Subtype.val h), fun ⟨h, hh⟩ ↦ ?_⟩
        obtain ⟨x, hx⟩ := unrollVert_surj_edgeNeighborhood hreg huv hh
        exact ⟨x, Subtype.ext hx⟩
      let iso : regularEdgeTree p d ≃g edgeNeighborhood G p u v :=
        { toEquiv := Equiv.ofBijective _ hbi
          map_rel_iff' := by
            intro a b
            exact ⟨fun h ↦ hall a b h, fun h ↦ unrollVert_adj_of_treeAdj hreg huv h⟩ }
      exact hnot ((isTreeNeighborhood_mk G p d u v).mpr ⟨iso.symm⟩)
    obtain ⟨a, b, hadj, hnadj⟩ := hextra
    obtain ⟨L, P, hP0, hPL, hPinj, hPadj, hPdepth⟩ := exists_treePath a b
    have hL2 : 2 ≤ L := by
      by_contra hlt
      rcases (show L = 0 ∨ L = 1 by omega) with rfl | rfl
      · have hab : a = b := hP0.symm.trans hPL
        exact G.ne_of_adj (hab ▸ hadj) rfl
      · have htab : (regularEdgeTree p d).Adj a b := by
          have h01 := hPadj ⟨0, by omega⟩
          have hc0 : (⟨0, by omega⟩ : Fin 1).castSucc = ⟨0, Nat.zero_lt_succ 1⟩ := Fin.ext rfl
          have hs0 : (⟨0, by omega⟩ : Fin 1).succ = ⟨1, Nat.lt_succ_self 1⟩ := Fin.ext rfl
          rw [hc0, hs0, hP0, hPL] at h01
          exact h01
        exact hnadj htab
    obtain ⟨k, _, hk_le, hk_bnd⟩ := hPdepth 0 L (by omega) le_rfl
    let ℓ := L + 1
    let c₀ : Fin ℓ → V := fun j ↦ φ (P j)
    have hc₀ : IsRootedCycle G ℓ c₀ := by
      refine ⟨hinj.comp hPinj, fun i ↦ ?_⟩
      dsimp only [c₀, cycNext]
      by_cases hi : i.1 + 1 < ℓ
      · have hmod : (i.1 + 1) % ℓ = i.1 + 1 := Nat.mod_eq_of_lt hi
        have hltL : i.1 < L := by omega
        have hadj_i := unrollVert_adj_of_treeAdj hreg huv (hPadj ⟨i.1, hltL⟩)
        have h1 : (⟨(i.1 + 1) % ℓ, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ : Fin ℓ) =
            (⟨i.1, hltL⟩ : Fin L).succ := Fin.ext hmod
        have h2 : i = (⟨i.1, hltL⟩ : Fin L).castSucc := Fin.ext rfl
        rw [h1]
        simpa [← h2] using hadj_i
      · have hiL : i.1 = L := by omega
        have hmod : (i.1 + 1) % ℓ = 0 := by rw [hiL]; exact Nat.mod_self ℓ
        have h1 : (⟨(i.1 + 1) % ℓ, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ : Fin ℓ) =
            ⟨0, Nat.zero_lt_succ L⟩ := Fin.ext hmod
        have h2 : i = ⟨L, Nat.lt_succ_self L⟩ := Fin.ext hiL
        rw [h1, h2, hPL, hP0]
        exact hadj.symm
    let c : Fin ℓ → V := c₀ ∘ cycShift k
    have hc : IsRootedCycle G ℓ c := isRootedCycle_comp_cycShift hc₀ k
    let r := (P ⟨k, by omega⟩).2.1.1
    have hrp : r ≤ p := Nat.lt_succ_iff.mp (P ⟨k, by omega⟩).2.1.2
    have hℓ_mem : ℓ ∈ Finset.Icc 3 (2 * p + 2 - 2 * r) := by
      rw [Finset.mem_Icc]; omega
    have hc0_eq : c ⟨0, by omega⟩ = φ (P ⟨k, by omega⟩) := by
      dsimp only [c, c₀, Function.comp_apply, cycShift]
      congr 2; ext; simp [Nat.mod_eq_of_lt (show k < ℓ by omega)]
    have hnear : edgeNear G (c ⟨0, by omega⟩) r s(u, v) := by
      rw [edgeNear_mk, hc0_eq]
      exact unrollVert_edist_le hreg huv (P ⟨k, by omega⟩)
    exact ⟨r, hrp, ℓ, hℓ_mem, c, hc, hnear⟩
  · -- Case A: `φ` is not injective; extract shortest colliding sub-segment along `treePath a b`.
    have hpair : ∃ a b : RegularEdgeTreeVert p d, a ≠ b ∧ φ a = φ b := by
      by_contra hall
      push Not at hall
      exact hinj fun a b hab ↦ by_contra fun hne ↦ hall a b hne hab
    obtain ⟨a, b, hab, hφab⟩ := hpair
    obtain ⟨L, P, hP0, hPL, hPinj, hPadj, hPdepth⟩ := exists_treePath a b
    have hLpos : 0 < L := by
      by_contra h0
      have hL0 : L = 0 := by omega
      subst hL0
      exact hab (hP0.symm.trans hPL)
    let Coll : Finset (Fin (L + 1) × Fin (L + 1)) :=
      Finset.univ.filter fun st ↦ st.1.1 < st.2.1 ∧ φ (P st.1) = φ (P st.2)
    have hColl_ne : Coll.Nonempty := by
      refine ⟨(⟨0, Nat.zero_lt_succ L⟩, ⟨L, Nat.lt_succ_self L⟩), ?_⟩
      simp only [Coll, Finset.mem_filter, Finset.mem_univ, true_and, hP0, hPL]
      exact ⟨hLpos, hφab⟩
    obtain ⟨⟨s, t⟩, hst_mem, hst_min⟩ := Coll.exists_min_image (fun st ↦ st.2.1 - st.1.1) hColl_ne
    have hst_lt : s.1 < t.1 := (Finset.mem_filter.mp hst_mem).2.1
    have hst_eq : φ (P s) = φ (P t) := (Finset.mem_filter.mp hst_mem).2.2
    let ℓ := t.1 - s.1
    have hℓ_ge3 : 3 ≤ ℓ := by
      by_contra hlt
      rcases (show ℓ = 1 ∨ ℓ = 2 by omega) with h1 | h2
      · have hs1 : t = (⟨s.1, by omega⟩ : Fin L).succ := Fin.ext (by dsimp; omega)
        have hs0 : s = (⟨s.1, by omega⟩ : Fin L).castSucc := Fin.ext rfl
        have hadj := unrollVert_adj_of_treeAdj hreg huv (hPadj ⟨s.1, by omega⟩)
        rw [← hs0, ← hs1] at hadj
        change G.Adj (φ (P s)) (φ (P t)) at hadj
        rw [hst_eq] at hadj
        exact G.ne_of_adj hadj rfl
      · let mid : Fin (L + 1) := ⟨s.1 + 1, by omega⟩
        have hadj1 : (regularEdgeTree p d).Adj (P mid) (P s) := by
          have := hPadj ⟨s.1, by omega⟩
          have h1 : (⟨s.1, by omega⟩ : Fin L).castSucc = s := Fin.ext rfl
          have h2 : (⟨s.1, by omega⟩ : Fin L).succ = mid := Fin.ext rfl
          rw [h1, h2] at this; exact this.symm
        have hadj2 : (regularEdgeTree p d).Adj (P mid) (P t) := by
          have := hPadj ⟨s.1 + 1, by omega⟩
          have h1 : (⟨s.1 + 1, by omega⟩ : Fin L).castSucc = mid := Fin.ext rfl
          have h2 : (⟨s.1 + 1, by omega⟩ : Fin L).succ = t := Fin.ext (by dsimp; omega)
          rw [h1, h2] at this; exact this
        have hne : P s ≠ P t := hPinj.ne (by intro h; have := congrArg Fin.val h; omega)
        exact unrollVert_locally_injective hreg huv hadj1 hadj2 hne hst_eq
    let c₀ : Fin ℓ → V := fun j ↦ φ (P ⟨s.1 + j.1, by omega⟩)
    have hc₀ : IsRootedCycle G ℓ c₀ := by
      refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
      · by_contra hne
        have hord : i.1 < j.1 ∨ j.1 < i.1 := lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h))
        rcases hord with hlt | hgt
        · have hmem : (⟨s.1 + i.1, by omega⟩, ⟨s.1 + j.1, by omega⟩) ∈ Coll := by
            simp only [Coll, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨by omega, hij⟩
          have hle := hst_min _ hmem
          dsimp only at hle; omega
        · have hmem : (⟨s.1 + j.1, by omega⟩, ⟨s.1 + i.1, by omega⟩) ∈ Coll := by
            simp only [Coll, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨by omega, hij.symm⟩
          have hle := hst_min _ hmem
          dsimp only at hle; omega
      · dsimp only [c₀, cycNext]
        by_cases hi : i.1 + 1 < ℓ
        · have hmod : (i.1 + 1) % ℓ = i.1 + 1 := Nat.mod_eq_of_lt hi
          have hltL : s.1 + i.1 < L := by omega
          have hadj_i := hPadj ⟨s.1 + i.1, hltL⟩
          have h1 : (⟨s.1 + (i.1 + 1) % ℓ, by omega⟩ : Fin (L + 1)) =
              (⟨s.1 + i.1, hltL⟩ : Fin L).succ := Fin.ext (by dsimp; omega)
          have h2 : (⟨s.1 + i.1, by omega⟩ : Fin (L + 1)) =
              (⟨s.1 + i.1, hltL⟩ : Fin L).castSucc := Fin.ext rfl
          rw [h1, h2]
          exact unrollVert_adj_of_treeAdj hreg huv hadj_i
        · have hiL : i.1 + 1 = ℓ := by omega
          have hmod : (i.1 + 1) % ℓ = 0 := by rw [hiL]; exact Nat.mod_self ℓ
          have hltL : s.1 + i.1 < L := by omega
          have hadj_i := hPadj ⟨s.1 + i.1, hltL⟩
          have h1 : (⟨s.1 + i.1, hltL⟩ : Fin L).succ = t := Fin.ext (by dsimp; omega)
          have h2 : (⟨s.1 + (i.1 + 1) % ℓ, by omega⟩ : Fin (L + 1)) = s :=
            Fin.ext (by dsimp; rw [hmod, add_zero])
          have h3 : (⟨s.1 + i.1, by omega⟩ : Fin (L + 1)) =
              (⟨s.1 + i.1, hltL⟩ : Fin L).castSucc := Fin.ext rfl
          rw [h2, h3, hst_eq, ← h1]
          exact unrollVert_adj_of_treeAdj hreg huv hadj_i
    obtain ⟨k, hsk, hkt, hk_bnd⟩ := hPdepth s.1 t.1 hst_lt (Nat.lt_succ_iff.mp t.isLt)
    let r := (P ⟨k, by omega⟩).2.1.1
    have hrp : r ≤ p := Nat.lt_succ_iff.mp (P ⟨k, by omega⟩).2.1.2
    have hℓ_mem : ℓ ∈ Finset.Icc 3 (2 * p + 2 - 2 * r) := by
      rw [Finset.mem_Icc]; omega
    let shift := (k - s.1) % ℓ
    let c : Fin ℓ → V := c₀ ∘ cycShift shift
    have hc : IsRootedCycle G ℓ c := isRootedCycle_comp_cycShift hc₀ shift
    have hc0_eq : c ⟨0, by omega⟩ = φ (P ⟨k, by omega⟩) := by
      dsimp only [c, c₀, Function.comp_apply, cycShift]
      by_cases hkt_eq : k = t.1
      · have hsh : shift = 0 := by
          dsimp only [shift]; rw [hkt_eq]; exact Nat.mod_self ℓ
        have h0 : (0 + shift) % ℓ = 0 := by rw [hsh]; simp
        have hidx : (⟨s.1 + (0 + shift) % ℓ, by omega⟩ : Fin (L + 1)) = s :=
          Fin.ext (by dsimp; rw [h0, add_zero])
        have hkidx : (⟨k, by omega⟩ : Fin (L + 1)) = t := Fin.ext hkt_eq
        rw [hidx, hkidx, hst_eq]
      · have hklt : k - s.1 < ℓ := by omega
        have hsh : (0 + shift) % ℓ = k - s.1 := by
          dsimp only [shift]
          rw [zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hklt]
        have hidx : (⟨s.1 + (0 + shift) % ℓ, by omega⟩ : Fin (L + 1)) = ⟨k, by omega⟩ :=
          Fin.ext (by dsimp; rw [hsh]; omega)
        rw [hidx]
    have hnear : edgeNear G (c ⟨0, by omega⟩) r s(u, v) := by
      rw [edgeNear_mk, hc0_eq]
      exact unrollVert_edist_le hreg huv (P ⟨k, by omega⟩)
    exact ⟨r, hrp, ℓ, hℓ_mem, c, hc, hnear⟩

/-- Deterministic upper bound on `nonTreeEdgeCount G p d` in terms of rooted simple cycle counts
for any $d$-regular simple graph `G` with `3 ≤ d`. -/
theorem nonTreeEdgeCount_le_sum_rootedCycleCount {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 3 ≤ d)
    (hreg : G.IsRegularOfDegree d) (p : ℕ) :
    nonTreeEdgeCount G p d ≤
      ∑ r ∈ Finset.range (p + 1), ∑ ℓ ∈ Finset.Icc 3 (2 * p + 2 - 2 * r),
        3 * d * (d - 1) ^ r * rootedCycleCount G ℓ := by
  classical
  rw [nonTreeEdgeCount_eq_card]
  let E_bad := G.edgeFinset.filter fun e ↦ ¬ isTreeNeighborhood G p d e
  let Cov (r ℓ : ℕ) : Finset (Sym2 V) :=
    (Finset.univ.filter fun c : Fin ℓ → V ↦ IsRootedCycle G ℓ c).biUnion fun c ↦
      if hℓ : 0 < ℓ then G.edgeFinset.filter (edgeNear G (c ⟨0, hℓ⟩) r) else ∅
  have hsub : E_bad ⊆ (Finset.range (p + 1)).biUnion fun r ↦
      (Finset.Icc 3 (2 * p + 2 - 2 * r)).biUnion fun ℓ ↦ Cov r ℓ := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨hedge, hnot⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeFinset.mp hedge
      obtain ⟨r, hrp, ℓ, hℓ_mem, c, hc, hnear⟩ :=
        exists_rootedCycle_of_not_isTreeNeighborhood hreg huv hnot
      have hℓpos : 0 < ℓ := by have := (Finset.mem_Icc.mp hℓ_mem).1; omega
      refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr (Nat.lt_succ_of_le hrp), ?_⟩
      refine Finset.mem_biUnion.mpr ⟨ℓ, hℓ_mem, ?_⟩
      refine Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩, ?_⟩
      simp only [hℓpos, ↓reduceDIte, Finset.mem_filter]
      exact ⟨hedge, hnear⟩
  calc E_bad.card
      ≤ ((Finset.range (p + 1)).biUnion fun r ↦
          (Finset.Icc 3 (2 * p + 2 - 2 * r)).biUnion fun ℓ ↦ Cov r ℓ).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ r ∈ Finset.range (p + 1),
          ((Finset.Icc 3 (2 * p + 2 - 2 * r)).biUnion fun ℓ ↦ Cov r ℓ).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ r ∈ Finset.range (p + 1), ∑ ℓ ∈ Finset.Icc 3 (2 * p + 2 - 2 * r), (Cov r ℓ).card :=
        Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le
    _ ≤ ∑ r ∈ Finset.range (p + 1), ∑ ℓ ∈ Finset.Icc 3 (2 * p + 2 - 2 * r),
          3 * d * (d - 1) ^ r * rootedCycleCount G ℓ := by
        refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun ℓ hℓ ↦ ?_
        have hℓpos : 0 < ℓ := by have := (Finset.mem_Icc.mp hℓ).1; omega
        calc (Cov r ℓ).card
            ≤ ∑ c ∈ Finset.univ.filter (fun c : Fin ℓ → V ↦ IsRootedCycle G ℓ c),
                (if hℓ' : 0 < ℓ then G.edgeFinset.filter (edgeNear G (c ⟨0, hℓ'⟩) r)
                  else ∅).card := Finset.card_biUnion_le
          _ ≤ ∑ _c ∈ Finset.univ.filter (fun c : Fin ℓ → V ↦ IsRootedCycle G ℓ c),
                (3 * d * (d - 1) ^ r) := by
              refine Finset.sum_le_sum fun c _ ↦ ?_
              simp only [hℓpos, ↓reduceDIte]
              exact card_edgesNear_le hd hreg (c ⟨0, hℓpos⟩) r
          _ = rootedCycleCount G ℓ * (3 * d * (d - 1) ^ r) := by
              rw [Finset.sum_const, smul_eq_mul, rootedCycleCount_eq]
          _ = 3 * d * (d - 1) ^ r * rootedCycleCount G ℓ := mul_comm _ _

end Papers.arxiv_2011_13420

end
