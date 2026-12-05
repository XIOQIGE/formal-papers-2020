module

public import PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian
public import PaperLib.Combinatorics.FailedZeroForcing.Products

/-!
# Wheel and Helm Graphs, Block Indexings, and All-Pairs Distances

Graph-theoretic foundations for wheel graphs $W_n$ and helm graphs $H_n$ on $2n - 1$ vertices,
providing both `(Unit ⊕ Fin m)` / `((Unit ⊕ Fin m) ⊕ Fin m)` block-structured models and
0-indexed `Fin n` / `Fin (2 * n - 1)` vertex models, explicit graph isomorphisms between them,
connectivity and exact vertex/edge counts, exact all-pairs shortest-path distance formulas across
hub, rim, and pendant blocks, and the concrete $7 \times 7$ and $11 \times 11$ distance matrices
of $H_4$ and $H_6$.

## Main declarations

- **Block-to-`Fin` index equivalences (`SimpleGraph`)**:
  `SimpleGraph.wheelBlockEquiv`, `SimpleGraph.wheelBlockEquiv_def`,
  `SimpleGraph.wheelBlockEquiv_inl`, `SimpleGraph.wheelBlockEquiv_inr`,
  `SimpleGraph.wheelBlockEquiv_symm_zero`, `SimpleGraph.wheelBlockEquiv_symm_of_pos`,
  `SimpleGraph.helmBlockEquiv`, `SimpleGraph.helmBlockEquiv_def`,
  `SimpleGraph.helmBlockEquiv_inl_inl`, `SimpleGraph.helmBlockEquiv_inl_inr`,
  `SimpleGraph.helmBlockEquiv_inr`, `SimpleGraph.helmBlockEquiv_inl`,
  `SimpleGraph.helmBlockEquiv_symm_zero`, `SimpleGraph.helmBlockEquiv_symm_of_pos_of_lt`,
  `SimpleGraph.helmBlockEquiv_symm_of_le`.
- **Wheel graphs (`SimpleGraph`)**:
  `SimpleGraph.wheelGraphBlock`, `SimpleGraph.wheelGraphBlock_def`,
  `SimpleGraph.wheelGraphBlock_adj_inl_inl`, `SimpleGraph.wheelGraphBlock_adj_inl_inr`,
  `SimpleGraph.wheelGraphBlock_adj_inr_inl`, `SimpleGraph.wheelGraphBlock_adj_inr_inr`,
  `SimpleGraph.instDecidableRelWheelGraphBlockAdj`, `SimpleGraph.wheelGraphBlockIsoWheel`,
  `SimpleGraph.connected_wheelGraphBlock`, `SimpleGraph.wheelGraphFin`,
  `SimpleGraph.wheelGraphFin_def`, `SimpleGraph.wheelGraphFin_adj`,
  `SimpleGraph.instDecidableRelWheelGraphFinAdj`, `SimpleGraph.wheelGraphBlockIso`,
  `SimpleGraph.wheelGraphFinIso`, `SimpleGraph.connected_wheelGraphFin`,
  `SimpleGraph.card_edgeFinset_wheelGraphFin`,
  `SimpleGraph.reindex_wheelBlockEquiv_distanceMatrix`.
- **Helm graphs (`SimpleGraph`)**:
  `SimpleGraph.helmGraphBlock`, `SimpleGraph.helmGraphBlock_def`,
  `SimpleGraph.helmGraphBlock_adj_inl_inl`, `SimpleGraph.helmGraphBlock_adj_hub_pendant`,
  `SimpleGraph.helmGraphBlock_adj_pendant_hub`, `SimpleGraph.helmGraphBlock_adj_rim_pendant`,
  `SimpleGraph.helmGraphBlock_adj_pendant_rim`, `SimpleGraph.helmGraphBlock_adj_inr_inr`,
  `SimpleGraph.instDecidableRelHelmGraphBlockAdj`, `SimpleGraph.connected_helmGraphBlock`,
  `SimpleGraph.helmGraph`, `SimpleGraph.helmGraph_def`, `SimpleGraph.helmGraph_adj`,
  `SimpleGraph.instDecidableRelHelmGraphAdj`, `SimpleGraph.helmGraphBlockIso`,
  `SimpleGraph.connected_helmGraph`, `SimpleGraph.card_vert_helmGraph`,
  `SimpleGraph.card_edgeFinset_helmGraph`,
  `SimpleGraph.reindex_helmBlockEquiv_distanceMatrix`.
- **Shortest-path distances (`SimpleGraph`)**:
  `SimpleGraph.wheelGraphBlock_dist_inl_inl`, `SimpleGraph.wheelGraphBlock_dist_inl_inr`,
  `SimpleGraph.wheelGraphBlock_dist_inr_inl`, `SimpleGraph.wheelGraphBlock_dist_inr_inr`,
  `SimpleGraph.helmGraphBlock_dist_hub_hub`, `SimpleGraph.helmGraphBlock_dist_hub_rim`,
  `SimpleGraph.helmGraphBlock_dist_rim_hub`, `SimpleGraph.helmGraphBlock_dist_hub_pendant`,
  `SimpleGraph.helmGraphBlock_dist_pendant_hub`, `SimpleGraph.helmGraphBlock_dist_rim_rim`,
  `SimpleGraph.helmGraphBlock_dist_rim_pendant`, `SimpleGraph.helmGraphBlock_dist_pendant_rim`,
  `SimpleGraph.helmGraphBlock_dist_pendant_pendant`.
- **Explicit small distance matrices (`SimpleGraph`)**:
  `SimpleGraph.helmFourExplicitDist`, `SimpleGraph.helmFourExplicitDist_def`,
  `SimpleGraph.distanceMatrix_helmGraph_four_nat`, `SimpleGraph.distanceMatrix_helmGraph_four`,
  `SimpleGraph.helmSixExplicitDist`, `SimpleGraph.helmSixExplicitDist_def`,
  `SimpleGraph.distanceMatrix_helmGraph_six_nat`, `SimpleGraph.distanceMatrix_helmGraph_six`.

## Source correspondence

Corresponds to `main.tex` (Shivani Goel, *On distance matrices of
helm graphs obtained from wheel graphs with an even number of vertices*):
- Preliminary `(P4)` (Section 2, line 171) and Figure 1:
  `wheelBlockEquiv`, `helmBlockEquiv`, `wheelGraphBlock`, `wheelGraphFin`,
  `wheelGraphBlockIsoWheel`, `wheelGraphBlockIso`, `wheelGraphFinIso`, `connected_wheelGraphFin`,
  `card_edgeFinset_wheelGraphFin`, `helmGraphBlock`, `helmGraph`, `helmGraphBlockIso`,
  `connected_helmGraph`, `card_vert_helmGraph`, `card_edgeFinset_helmGraph`.
- Preliminary `(P7)` and Eq. `(1)` (Section 2, lines 186--193):
  `wheelGraphBlock_dist_inl_inl`, `wheelGraphBlock_dist_inl_inr`, `wheelGraphBlock_dist_inr_inl`,
  `wheelGraphBlock_dist_inr_inr`, `helmGraphBlock_dist_hub_hub`, `helmGraphBlock_dist_hub_rim`,
  `helmGraphBlock_dist_rim_hub`, `helmGraphBlock_dist_hub_pendant`,
  `helmGraphBlock_dist_pendant_hub`, `helmGraphBlock_dist_rim_rim`,
  `helmGraphBlock_dist_rim_pendant`, `helmGraphBlock_dist_pendant_rim`,
  `helmGraphBlock_dist_pendant_pendant`, `reindex_wheelBlockEquiv_distanceMatrix`,
  `reindex_helmBlockEquiv_distanceMatrix`.
- Section 3.1 (`H_4` and `H_6` distance matrices, lines 250--283):
  `helmFourExplicitDist`, `distanceMatrix_helmGraph_four_nat`, `distanceMatrix_helmGraph_four`,
  `helmSixExplicitDist`, `distanceMatrix_helmGraph_six_nat`, `distanceMatrix_helmGraph_six`.

## Formalization notes

None.
-/

@[expose] public section

open SimpleGraph

namespace Papers.«arxiv_2012_12705»

/-! ### 1. Block-to-`Fin` Index Equivalences -/

section BlockEquiv

/-- Equivalence between the `(hub ⊕ rim)` block type `Unit ⊕ Fin (n - 1)` and `Fin n` for
`1 ≤ n`, sending the central hub `Sum.inl ()` to `0` and each rim index `Sum.inr i` to
`i.val + 1`. -/
def wheelBlockEquiv {n : ℕ} (hn : 1 ≤ n) : Unit ⊕ Fin (n - 1) ≃ Fin n where
  toFun := Sum.elim (fun _ ↦ ⟨0, hn⟩) (fun i ↦ ⟨i.val + 1, by omega⟩)
  invFun k := if hk : k.val = 0 then Sum.inl () else Sum.inr ⟨k.val - 1, by omega⟩
  left_inv
    | Sum.inl () => by simp
    | Sum.inr i => by simp
  right_inv k := by
    dsimp only
    split_ifs with hk
    · ext
      change 0 = k.val
      omega
    · ext
      change k.val - 1 + 1 = k.val
      omega

/-- Definitional unfolding of `SimpleGraph.wheelBlockEquiv`. -/
theorem wheelBlockEquiv_def {n : ℕ} (hn : 1 ≤ n) (x : Unit ⊕ Fin (n - 1)) :
    wheelBlockEquiv hn x =
      Sum.elim (fun _ ↦ ⟨0, hn⟩) (fun i : Fin (n - 1) ↦ ⟨i.val + 1, by omega⟩) x := rfl

@[simp, grind =]
theorem wheelBlockEquiv_inl {n : ℕ} (hn : 1 ≤ n) :
    wheelBlockEquiv hn (Sum.inl ()) = ⟨0, hn⟩ := rfl

@[simp, grind =]
theorem wheelBlockEquiv_inr {n : ℕ} (hn : 1 ≤ n) (i : Fin (n - 1)) :
    wheelBlockEquiv hn (Sum.inr i) = ⟨i.val + 1, by omega⟩ := rfl

@[simp, grind =]
theorem wheelBlockEquiv_symm_zero {n : ℕ} (hn : 1 ≤ n) :
    (wheelBlockEquiv hn).symm ⟨0, hn⟩ = Sum.inl () := rfl

@[simp, grind =]
theorem wheelBlockEquiv_symm_of_pos {n : ℕ} (hn : 1 ≤ n) {k : Fin n} (hk : 0 < k.val) :
    (wheelBlockEquiv hn).symm k = Sum.inr ⟨k.val - 1, by omega⟩ := by
  have hk0 : k.val ≠ 0 := by omega
  simp [wheelBlockEquiv, hk0]

/-- Equivalence between the `((hub ⊕ rim) ⊕ pendant)` block type
`(Unit ⊕ Fin (n - 1)) ⊕ Fin (n - 1)` and `Fin (2 * n - 1)` for `1 ≤ n`, sending the hub
`Sum.inl (Sum.inl ())` to `0`, each rim vertex `Sum.inl (Sum.inr i)` to `i.val + 1`, and each
pendant vertex `Sum.inr i` to `n + i.val`. -/
def helmBlockEquiv {n : ℕ} (hn : 1 ≤ n) :
    (Unit ⊕ Fin (n - 1)) ⊕ Fin (n - 1) ≃ Fin (2 * n - 1) where
  toFun := Sum.elim
    (Sum.elim (fun _ ↦ ⟨0, by omega⟩) (fun i ↦ ⟨i.val + 1, by omega⟩))
    (fun i ↦ ⟨n + i.val, by omega⟩)
  invFun k :=
    if hk0 : k.val = 0 then Sum.inl (Sum.inl ())
    else if hkn : k.val < n then Sum.inl (Sum.inr ⟨k.val - 1, by omega⟩)
    else Sum.inr ⟨k.val - n, by omega⟩
  left_inv
    | Sum.inl (Sum.inl ()) => by simp
    | Sum.inl (Sum.inr i) => by
      have hlt : i.val + 1 < n := by omega
      simp [hlt]
    | Sum.inr i => by
      have hn0 : n ≠ 0 := by omega
      have hlt : ¬ n + i.val < n := by omega
      simp [hn0, hlt]
  right_inv k := by
    dsimp only
    split_ifs with hk0 hkn
    · ext
      change 0 = k.val
      omega
    · ext
      change k.val - 1 + 1 = k.val
      omega
    · ext
      change n + (k.val - n) = k.val
      omega

/-- Definitional unfolding of `SimpleGraph.helmBlockEquiv`. -/
theorem helmBlockEquiv_def {n : ℕ} (hn : 1 ≤ n)
    (x : (Unit ⊕ Fin (n - 1)) ⊕ Fin (n - 1)) :
    helmBlockEquiv hn x = Sum.elim
      (Sum.elim (fun _ ↦ ⟨0, by omega⟩) (fun i : Fin (n - 1) ↦ ⟨i.val + 1, by omega⟩))
      (fun i : Fin (n - 1) ↦ ⟨n + i.val, by omega⟩) x := rfl

@[simp, grind =]
theorem helmBlockEquiv_inl_inl {n : ℕ} (hn : 1 ≤ n) :
    helmBlockEquiv hn (Sum.inl (Sum.inl ())) = ⟨0, by omega⟩ := rfl

@[simp, grind =]
theorem helmBlockEquiv_inl_inr {n : ℕ} (hn : 1 ≤ n) (i : Fin (n - 1)) :
    helmBlockEquiv hn (Sum.inl (Sum.inr i)) = ⟨i.val + 1, by omega⟩ := rfl

@[simp, grind =]
theorem helmBlockEquiv_inr {n : ℕ} (hn : 1 ≤ n) (i : Fin (n - 1)) :
    helmBlockEquiv hn (Sum.inr i) = ⟨n + i.val, by omega⟩ := rfl

/-- On the wheel block `Sum.inl x`, `helmBlockEquiv hn` has the same underlying natural index as
`wheelBlockEquiv hn x`. -/
theorem helmBlockEquiv_inl {n : ℕ} (hn : 1 ≤ n) (x : Unit ⊕ Fin (n - 1)) :
    helmBlockEquiv hn (Sum.inl x) = ⟨(wheelBlockEquiv hn x).val, by omega⟩ := by
  rcases x with ⟨⟨⟩⟩ | i <;> rfl

@[simp, grind =]
theorem helmBlockEquiv_symm_zero {n : ℕ} (hn : 1 ≤ n) :
    (helmBlockEquiv hn).symm ⟨0, by omega⟩ = Sum.inl (Sum.inl ()) := rfl

@[simp, grind =]
theorem helmBlockEquiv_symm_of_pos_of_lt {n : ℕ} (hn : 1 ≤ n) {k : Fin (2 * n - 1)}
    (hk0 : 0 < k.val) (hkn : k.val < n) :
    (helmBlockEquiv hn).symm k = Sum.inl (Sum.inr ⟨k.val - 1, by omega⟩) := by
  have hne : k.val ≠ 0 := by omega
  simp [helmBlockEquiv, hne, hkn]

@[simp, grind =]
theorem helmBlockEquiv_symm_of_le {n : ℕ} (hn : 1 ≤ n) {k : Fin (2 * n - 1)}
    (hkn : n ≤ k.val) :
    (helmBlockEquiv hn).symm k = Sum.inr ⟨k.val - n, by omega⟩ := by
  have hne : k.val ≠ 0 := by omega
  have hlt : ¬ k.val < n := by omega
  simp [helmBlockEquiv, hne, hlt]

end BlockEquiv

/-! ### 2. Block and `Fin`-Indexed Wheel Graphs -/

section WheelGraphs

/-- The wheel graph on `Unit ⊕ Fin m` (`m + 1` vertices): the central hub `Sum.inl ()` is adjacent
to every rim vertex `Sum.inr i`, and rim vertices form `cycleGraph m`. -/
def wheelGraphBlock (m : ℕ) : SimpleGraph (Unit ⊕ Fin m) where
  Adj
    | Sum.inl _, Sum.inl _ => False
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | Sum.inr i, Sum.inr j => (cycleGraph m).Adj i j
  symm.symm
    | Sum.inl _, Sum.inl _ => id
    | Sum.inl _, Sum.inr _ => id
    | Sum.inr _, Sum.inl _ => id
    | Sum.inr _, Sum.inr _ => (cycleGraph m).adj_symm
  loopless.irrefl
    | Sum.inl _ => id
    | Sum.inr i => (cycleGraph m).loopless.irrefl i

/-- Definitional unfolding of adjacency in `SimpleGraph.wheelGraphBlock`. -/
theorem wheelGraphBlock_def (m : ℕ) :
    (wheelGraphBlock m).Adj = fun x y ↦ match x, y with
      | Sum.inl _, Sum.inl _ => False
      | Sum.inl _, Sum.inr _ => True
      | Sum.inr _, Sum.inl _ => True
      | Sum.inr i, Sum.inr j => (cycleGraph m).Adj i j := rfl

/-- The hub `Sum.inl ()` is not adjacent to itself in `wheelGraphBlock m`. -/
@[grind .]
theorem wheelGraphBlock_adj_inl_inl (m : ℕ) :
    ¬ (wheelGraphBlock m).Adj (Sum.inl ()) (Sum.inl ()) := id

@[simp, grind .]
theorem wheelGraphBlock_adj_inl_inr (m : ℕ) (i : Fin m) :
    (wheelGraphBlock m).Adj (Sum.inl ()) (Sum.inr i) := trivial

@[simp, grind .]
theorem wheelGraphBlock_adj_inr_inl (m : ℕ) (i : Fin m) :
    (wheelGraphBlock m).Adj (Sum.inr i) (Sum.inl ()) := trivial

@[simp, grind =]
theorem wheelGraphBlock_adj_inr_inr (m : ℕ) (i j : Fin m) :
    (wheelGraphBlock m).Adj (Sum.inr i) (Sum.inr j) ↔ (cycleGraph m).Adj i j := Iff.rfl

/-- Adjacency in `wheelGraphBlock m` is decidable. -/
instance instDecidableRelWheelGraphBlockAdj (m : ℕ) : DecidableRel (wheelGraphBlock m).Adj
  | Sum.inl _, Sum.inl _ => isFalse id
  | Sum.inl _, Sum.inr _ => isTrue trivial
  | Sum.inr _, Sum.inl _ => isTrue trivial
  | Sum.inr i, Sum.inr j => inferInstanceAs <| Decidable ((cycleGraph m).Adj i j)

/-- Graph isomorphism identifying `wheelGraphBlock m` on `Unit ⊕ Fin m` with
`SimpleGraph.wheelGraph m` on `Option (Fin m)`, mapping `Sum.inl ()` to `none` and `Sum.inr i` to
`some i`. -/
def wheelGraphBlockIsoWheel (m : ℕ) : wheelGraphBlock m ≃g SimpleGraph.wheelGraph m where
  toFun := Sum.elim (fun _ ↦ none) some
  invFun o := Option.casesOn o (Sum.inl ()) Sum.inr
  left_inv
    | Sum.inl () => rfl
    | Sum.inr _ => rfl
  right_inv
    | none => rfl
    | some _ => rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨⟨⟩⟩ | i <;> rcases y with ⟨⟨⟩⟩ | j <;> simp

@[simp, grind =]
theorem wheelGraphBlockIsoWheel_inl (m : ℕ) :
    wheelGraphBlockIsoWheel m (Sum.inl ()) = none := rfl

@[simp, grind =]
theorem wheelGraphBlockIsoWheel_inr (m : ℕ) (i : Fin m) :
    wheelGraphBlockIsoWheel m (Sum.inr i) = some i := rfl

@[simp, grind =]
theorem wheelGraphBlockIsoWheel_symm_none (m : ℕ) :
    (wheelGraphBlockIsoWheel m).symm none = Sum.inl () := rfl

@[simp, grind =]
theorem wheelGraphBlockIsoWheel_symm_some (m : ℕ) (i : Fin m) :
    (wheelGraphBlockIsoWheel m).symm (some i) = Sum.inr i := rfl

/-- Every block wheel graph `wheelGraphBlock m` is connected. -/
theorem connected_wheelGraphBlock (m : ℕ) : (wheelGraphBlock m).Connected := by
  have hhub : ∀ x : Unit ⊕ Fin m, (wheelGraphBlock m).Reachable x (Sum.inl ()) := fun x ↦ by
    rcases x with ⟨⟨⟩⟩ | i
    · exact Reachable.refl _
    · exact Adj.reachable (wheelGraphBlock_adj_inr_inl m i)
  exact ⟨fun x y ↦ (hhub x).trans (hhub y).symm⟩

/-- The `Fin n`-indexed wheel graph $W_n$: vertex `0` is the central hub adjacent to all positive
indices, and positive vertices `u, v` are adjacent iff `u.val - 1` and `v.val - 1` are adjacent in
`cycleGraph (n - 1)`. -/
def wheelGraphFin (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    (u.val = 0 ∧ 0 < v.val) ∨ (0 < u.val ∧ v.val = 0) ∨
      ∃ (hu : 0 < u.val) (hv : 0 < v.val),
        (cycleGraph (n - 1)).Adj ⟨u.val - 1, by omega⟩ ⟨v.val - 1, by omega⟩
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv, hadj⟩
    · exact Or.inr (Or.inl ⟨hv, hu⟩)
    · exact Or.inl ⟨hv, hu⟩
    · exact Or.inr (Or.inr ⟨hv, hu, hadj.symm⟩)⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, _, hadj⟩
    · omega
    · omega
    · exact (cycleGraph (n - 1)).loopless.irrefl _ hadj⟩

/-- Definitional unfolding of adjacency in `SimpleGraph.wheelGraphFin`. -/
theorem wheelGraphFin_def (n : ℕ) (u v : Fin n) :
    (wheelGraphFin n).Adj u v =
      ((u.val = 0 ∧ 0 < v.val) ∨ (0 < u.val ∧ v.val = 0) ∨
        ∃ (hu : 0 < u.val) (hv : 0 < v.val),
          (cycleGraph (n - 1)).Adj ⟨u.val - 1, by omega⟩ ⟨v.val - 1, by omega⟩) := rfl

@[simp, grind =]
theorem wheelGraphFin_adj {n : ℕ} {u v : Fin n} :
    (wheelGraphFin n).Adj u v ↔
      (u.val = 0 ∧ 0 < v.val) ∨ (0 < u.val ∧ v.val = 0) ∨
        ∃ (hu : 0 < u.val) (hv : 0 < v.val),
          (cycleGraph (n - 1)).Adj ⟨u.val - 1, by omega⟩ ⟨v.val - 1, by omega⟩ := Iff.rfl

/-- Adjacency in `wheelGraphFin n` is decidable. -/
instance instDecidableRelWheelGraphFinAdj (n : ℕ) : DecidableRel (wheelGraphFin n).Adj :=
  fun u v ↦
    if hu : 0 < u.val then
      if hv : 0 < v.val then
        decidable_of_iff
          ((cycleGraph (n - 1)).Adj ⟨u.val - 1, by omega⟩ ⟨v.val - 1, by omega⟩)
          ⟨fun h ↦ Or.inr (Or.inr ⟨hu, hv, h⟩), fun h ↦ by
            rcases h with ⟨h0, _⟩ | ⟨_, h0⟩ | ⟨_, _, hadj⟩
            · omega
            · omega
            · exact hadj⟩
      else
        decidable_of_iff (v.val = 0)
          ⟨fun hv0 ↦ Or.inr (Or.inl ⟨hu, hv0⟩), fun h ↦ by omega⟩
    else
      decidable_of_iff (u.val = 0 ∧ 0 < v.val)
        ⟨Or.inl, fun h ↦ by
          rcases h with h1 | ⟨hu', _⟩ | ⟨hu', _, _⟩
          · exact h1
          · omega
          · omega⟩

/-- Graph isomorphism `wheelGraphBlock (n - 1) ≃g wheelGraphFin n` for `1 ≤ n`, whose underlying
equivalence is `wheelBlockEquiv hn`. -/
def wheelGraphBlockIso {n : ℕ} (hn : 1 ≤ n) : wheelGraphBlock (n - 1) ≃g wheelGraphFin n where
  toEquiv := wheelBlockEquiv hn
  map_rel_iff' {x y} := by
    rcases x with ⟨⟨⟩⟩ | i <;> rcases y with ⟨⟨⟩⟩ | j
    · change (wheelGraphFin n).Adj (wheelBlockEquiv hn (Sum.inl ()))
          (wheelBlockEquiv hn (Sum.inl ())) ↔ _
      rw [wheelBlockEquiv_inl]
      simp
    · change (wheelGraphFin n).Adj (wheelBlockEquiv hn (Sum.inl ()))
          (wheelBlockEquiv hn (Sum.inr j)) ↔ _
      rw [wheelBlockEquiv_inl, wheelBlockEquiv_inr, wheelGraphFin_adj]
      simp
    · change (wheelGraphFin n).Adj (wheelBlockEquiv hn (Sum.inr i))
          (wheelBlockEquiv hn (Sum.inl ())) ↔ _
      rw [wheelBlockEquiv_inr, wheelBlockEquiv_inl, wheelGraphFin_adj]
      simp
    · rw [wheelBlockEquiv_inr, wheelBlockEquiv_inr, wheelGraphFin_adj, wheelGraphBlock_adj_inr_inr]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases h with ⟨h0, _⟩ | ⟨_, h0⟩ | ⟨_, _, hadj⟩
        · simp at h0
        · simp at h0
        · convert hadj <;> simp
      · refine Or.inr (Or.inr ⟨Nat.succ_pos _, Nat.succ_pos _, ?_⟩)
        convert h <;> simp

@[simp]
theorem toEquiv_wheelGraphBlockIso {n : ℕ} (hn : 1 ≤ n) :
    (wheelGraphBlockIso hn : Unit ⊕ Fin (n - 1) ≃ Fin n) = wheelBlockEquiv hn := rfl

@[simp]
theorem coe_wheelGraphBlockIso {n : ℕ} (hn : 1 ≤ n) :
    (wheelGraphBlockIso hn : Unit ⊕ Fin (n - 1) → Fin n) = wheelBlockEquiv hn := rfl

@[simp]
theorem coe_wheelGraphBlockIso_symm {n : ℕ} (hn : 1 ≤ n) :
    ((wheelGraphBlockIso hn).symm : Fin n → Unit ⊕ Fin (n - 1)) = (wheelBlockEquiv hn).symm := rfl

/-- Evaluation of `wheelGraphBlockIso hn` via `wheelBlockEquiv hn`. -/
theorem wheelGraphBlockIso_apply {n : ℕ} (hn : 1 ≤ n) (x : Unit ⊕ Fin (n - 1)) :
    wheelGraphBlockIso hn x = wheelBlockEquiv hn x := rfl

/-- Evaluation of `(wheelGraphBlockIso hn).symm` via `(wheelBlockEquiv hn).symm`. -/
theorem wheelGraphBlockIso_symm_apply {n : ℕ} (hn : 1 ≤ n) (u : Fin n) :
    (wheelGraphBlockIso hn).symm u = (wheelBlockEquiv hn).symm u := rfl

/-- Graph isomorphism identifying `SimpleGraph.wheelGraph (n - 1)` on `Option (Fin (n - 1))` with
`wheelGraphFin n` on `Fin n` for `1 ≤ n`. -/
def wheelGraphFinIso {n : ℕ} (hn : 1 ≤ n) : SimpleGraph.wheelGraph (n - 1) ≃g wheelGraphFin n :=
  (wheelGraphBlockIsoWheel (n - 1)).symm.trans (wheelGraphBlockIso hn)

@[simp, grind =]
theorem wheelGraphFinIso_none {n : ℕ} (hn : 1 ≤ n) :
    wheelGraphFinIso hn none = ⟨0, hn⟩ := rfl

@[simp, grind =]
theorem wheelGraphFinIso_some {n : ℕ} (hn : 1 ≤ n) (i : Fin (n - 1)) :
    wheelGraphFinIso hn (some i) = ⟨i.val + 1, by omega⟩ := rfl

/-- For `1 ≤ n`, the `Fin n`-indexed wheel graph `wheelGraphFin n` is connected. -/
theorem connected_wheelGraphFin {n : ℕ} (hn : 1 ≤ n) : (wheelGraphFin n).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨p⟩ := (connected_wheelGraphBlock (n - 1)).preconnected
    ((wheelGraphBlockIso hn).symm u) ((wheelGraphBlockIso hn).symm v)
  rw [← (wheelGraphBlockIso hn).apply_symm_apply u,
    ← (wheelGraphBlockIso hn).apply_symm_apply v]
  exact ⟨p.map (wheelGraphBlockIso hn).toHom⟩

private lemma degree_wheelGraphBlock_inl (m : ℕ) :
    (wheelGraphBlock m).degree (Sum.inl ()) = m := by
  have hset : (wheelGraphBlock m).neighborFinset (Sum.inl ()) =
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x
    rcases x with ⟨⟨⟩⟩ | i <;> simp [mem_neighborFinset]
  rw [SimpleGraph.degree, hset, Finset.card_map, Finset.card_fin]

private lemma degree_wheelGraphBlock_inr {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    (wheelGraphBlock m).degree (Sum.inr i) = 3 := by
  have hset : (wheelGraphBlock m).neighborFinset (Sum.inr i) =
      insert (Sum.inl ()) (((cycleGraph m).neighborFinset i).map ⟨Sum.inr, Sum.inr_injective⟩) := by
    ext x
    rcases x with ⟨⟨⟩⟩ | j <;> simp [mem_neighborFinset]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  rw [SimpleGraph.degree, hset, Finset.card_insert_of_notMem (by simp), Finset.card_map,
    ← SimpleGraph.degree, cycleGraph_degree_three_le]

/-- For `4 ≤ n`, the wheel graph `wheelGraphFin n` on `Fin n` has `2 * (n - 1)` edges. -/
theorem card_edgeFinset_wheelGraphFin {n : ℕ} (hn : 4 ≤ n) :
    (wheelGraphFin n).edgeFinset.card = 2 * (n - 1) := by
  rw [← (wheelGraphBlockIso (by omega : 1 ≤ n)).card_edgeFinset_eq]
  have hm : 3 ≤ n - 1 := by omega
  have hdeg := (wheelGraphBlock (n - 1)).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton] at hdeg
  have hhub : (wheelGraphBlock (n - 1)).degree (Sum.inl default) = n - 1 :=
    degree_wheelGraphBlock_inl (n - 1)
  have hrim : ∑ i : Fin (n - 1), (wheelGraphBlock (n - 1)).degree (Sum.inr i) =
      3 * (n - 1) := by
    trans ∑ _i : Fin (n - 1), 3
    · exact Finset.sum_congr rfl fun i _ ↦ degree_wheelGraphBlock_inr hm i
    · simp [mul_comm]
  rw [hhub, hrim] at hdeg
  omega

/-- Reindexing `(wheelGraphBlock (n - 1)).distanceMatrix R` along `wheelBlockEquiv hn` yields
`(wheelGraphFin n).distanceMatrix R`. -/
theorem reindex_wheelBlockEquiv_distanceMatrix {n : ℕ} (hn : 1 ≤ n) (R : Type*) [NatCast R] :
    ((wheelGraphBlock (n - 1)).distanceMatrix R).reindex
      (wheelBlockEquiv hn) (wheelBlockEquiv hn) = (wheelGraphFin n).distanceMatrix R :=
  (wheelGraphBlockIso hn).reindex_distanceMatrix R

end WheelGraphs

/-! ### 3. Block and `Fin`-Indexed Helm Graphs -/

section HelmGraphs

/-- The block helm graph on `(Unit ⊕ Fin m) ⊕ Fin m` (`2 * m + 1` vertices), obtained from
`wheelGraphBlock m` on `Sum.inl` by attaching a pendant vertex `Sum.inr i` to each rim vertex
`Sum.inl (Sum.inr i)`. -/
def helmGraphBlock (m : ℕ) : SimpleGraph ((Unit ⊕ Fin m) ⊕ Fin m) where
  Adj
    | Sum.inl x, Sum.inl y => (wheelGraphBlock m).Adj x y
    | Sum.inl (Sum.inl _), Sum.inr _ => False
    | Sum.inl (Sum.inr i), Sum.inr j => i = j
    | Sum.inr _, Sum.inl (Sum.inl _) => False
    | Sum.inr i, Sum.inl (Sum.inr j) => i = j
    | Sum.inr _, Sum.inr _ => False
  symm.symm
    | Sum.inl _, Sum.inl _ => (wheelGraphBlock m).adj_symm
    | Sum.inl (Sum.inl _), Sum.inr _ => id
    | Sum.inl (Sum.inr _), Sum.inr _ => Eq.symm
    | Sum.inr _, Sum.inl (Sum.inl _) => id
    | Sum.inr _, Sum.inl (Sum.inr _) => Eq.symm
    | Sum.inr _, Sum.inr _ => id
  loopless.irrefl
    | Sum.inl x => (wheelGraphBlock m).loopless.irrefl x
    | Sum.inr _ => id

/-- Definitional unfolding of adjacency in `SimpleGraph.helmGraphBlock`. -/
theorem helmGraphBlock_def (m : ℕ) :
    (helmGraphBlock m).Adj = fun x y ↦ match x, y with
      | Sum.inl x, Sum.inl y => (wheelGraphBlock m).Adj x y
      | Sum.inl (Sum.inl _), Sum.inr _ => False
      | Sum.inl (Sum.inr i), Sum.inr j => i = j
      | Sum.inr _, Sum.inl (Sum.inl _) => False
      | Sum.inr i, Sum.inl (Sum.inr j) => i = j
      | Sum.inr _, Sum.inr _ => False := rfl

@[simp, grind =]
theorem helmGraphBlock_adj_inl_inl (m : ℕ) (x y : Unit ⊕ Fin m) :
    (helmGraphBlock m).Adj (Sum.inl x) (Sum.inl y) ↔ (wheelGraphBlock m).Adj x y := Iff.rfl

@[simp, grind .]
theorem helmGraphBlock_adj_hub_pendant (m : ℕ) (j : Fin m) :
    ¬ (helmGraphBlock m).Adj (Sum.inl (Sum.inl ())) (Sum.inr j) := id

@[simp, grind .]
theorem helmGraphBlock_adj_pendant_hub (m : ℕ) (i : Fin m) :
    ¬ (helmGraphBlock m).Adj (Sum.inr i) (Sum.inl (Sum.inl ())) := id

@[simp, grind =]
theorem helmGraphBlock_adj_rim_pendant (m : ℕ) (i j : Fin m) :
    (helmGraphBlock m).Adj (Sum.inl (Sum.inr i)) (Sum.inr j) ↔ i = j := Iff.rfl

@[simp, grind =]
theorem helmGraphBlock_adj_pendant_rim (m : ℕ) (i j : Fin m) :
    (helmGraphBlock m).Adj (Sum.inr i) (Sum.inl (Sum.inr j)) ↔ i = j := Iff.rfl

@[simp, grind .]
theorem helmGraphBlock_adj_inr_inr (m : ℕ) (i j : Fin m) :
    ¬ (helmGraphBlock m).Adj (Sum.inr i) (Sum.inr j) := id

/-- Adjacency in `helmGraphBlock m` is decidable. -/
instance instDecidableRelHelmGraphBlockAdj (m : ℕ) : DecidableRel (helmGraphBlock m).Adj
  | Sum.inl x, Sum.inl y => inferInstanceAs <| Decidable ((wheelGraphBlock m).Adj x y)
  | Sum.inl (Sum.inl _), Sum.inr _ => isFalse id
  | Sum.inl (Sum.inr i), Sum.inr j => inferInstanceAs <| Decidable (i = j)
  | Sum.inr _, Sum.inl (Sum.inl _) => isFalse id
  | Sum.inr i, Sum.inl (Sum.inr j) => inferInstanceAs <| Decidable (i = j)
  | Sum.inr _, Sum.inr _ => isFalse id

/-- Every block helm graph `helmGraphBlock m` is connected. -/
theorem connected_helmGraphBlock (m : ℕ) : (helmGraphBlock m).Connected := by
  have hhub : ∀ z : (Unit ⊕ Fin m) ⊕ Fin m,
      (helmGraphBlock m).Reachable (Sum.inl (Sum.inl ())) z := fun z ↦ by
    rcases z with (⟨⟨⟩⟩ | i) | i
    · exact Reachable.refl _
    · exact Adj.reachable (by simp)
    · exact (Adj.reachable (v := Sum.inl (Sum.inr i)) (by simp)).trans (Adj.reachable (by simp))
  exact ⟨fun x y ↦ (hhub x).symm.trans (hhub y)⟩

/-- The `Fin (2 * n - 1)`-indexed helm graph $H_n$: vertices `< n` induce `wheelGraphFin n`, and
each rim vertex `u` with `0 < u.val < n` is joined to its corresponding pendant vertex `v`
satisfying `v.val + 1 = n + u.val`. -/
def helmGraph (n : ℕ) : SimpleGraph (Fin (2 * n - 1)) where
  Adj u v :=
    (∃ (hu : u.val < n) (hv : v.val < n), (wheelGraphFin n).Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩) ∨
      (0 < u.val ∧ u.val < n ∧ v.val + 1 = n + u.val) ∨
      (0 < v.val ∧ v.val < n ∧ u.val + 1 = n + v.val)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hu, hv, hadj⟩ | h | h
    · exact Or.inl ⟨hv, hu, hadj.symm⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨hu, _, hadj⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩
    · exact (wheelGraphFin n).loopless.irrefl ⟨u.val, hu⟩ hadj
    · omega
    · omega⟩

/-- Definitional unfolding of adjacency in `SimpleGraph.helmGraph`. -/
theorem helmGraph_def (n : ℕ) (u v : Fin (2 * n - 1)) :
    (helmGraph n).Adj u v =
      ((∃ (hu : u.val < n) (hv : v.val < n), (wheelGraphFin n).Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩) ∨
        (0 < u.val ∧ u.val < n ∧ v.val + 1 = n + u.val) ∨
        (0 < v.val ∧ v.val < n ∧ u.val + 1 = n + v.val)) := rfl

@[simp, grind =]
theorem helmGraph_adj {n : ℕ} {u v : Fin (2 * n - 1)} :
    (helmGraph n).Adj u v ↔
      (∃ (hu : u.val < n) (hv : v.val < n), (wheelGraphFin n).Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩) ∨
        (0 < u.val ∧ u.val < n ∧ v.val + 1 = n + u.val) ∨
        (0 < v.val ∧ v.val < n ∧ u.val + 1 = n + v.val) := Iff.rfl

/-- Adjacency in `helmGraph n` is decidable. -/
instance instDecidableRelHelmGraphAdj (n : ℕ) : DecidableRel (helmGraph n).Adj :=
  fun u v ↦
    let p2 := (0 < u.val ∧ u.val < n ∧ v.val + 1 = n + u.val) ∨
      (0 < v.val ∧ v.val < n ∧ u.val + 1 = n + v.val)
    if hu : u.val < n then
      if hv : v.val < n then
        decidable_of_iff ((wheelGraphFin n).Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ ∨ p2)
          ⟨fun h ↦ h.elim (fun hw ↦ Or.inl ⟨hu, hv, hw⟩) Or.inr,
           fun h ↦ h.elim (fun ⟨_, _, hw⟩ ↦ Or.inl hw) Or.inr⟩
      else
        decidable_of_iff p2
          ⟨Or.inr, fun h ↦ h.elim (fun ⟨_, hv', _⟩ ↦ absurd hv' hv) id⟩
    else
      decidable_of_iff p2
        ⟨Or.inr, fun h ↦ h.elim (fun ⟨hu', _, _⟩ ↦ absurd hu' hu) id⟩

/-- Graph isomorphism `helmGraphBlock (n - 1) ≃g helmGraph n` for `1 ≤ n`, whose underlying
equivalence is `helmBlockEquiv hn`. -/
def helmGraphBlockIso {n : ℕ} (hn : 1 ≤ n) : helmGraphBlock (n - 1) ≃g helmGraph n where
  toEquiv := helmBlockEquiv hn
  map_rel_iff' {x y} := by
    rcases x with a | i <;> rcases y with b | j
    · rw [helmBlockEquiv_inl, helmBlockEquiv_inl, helmGraph_adj, helmGraphBlock_adj_inl_inl]
      have ha : (wheelBlockEquiv hn a).val < n := (wheelBlockEquiv hn a).isLt
      have hb : (wheelBlockEquiv hn b).val < n := (wheelBlockEquiv hn b).isLt
      refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨ha, hb, (wheelGraphBlockIso hn).map_adj_iff.mpr h⟩⟩
      rcases h with ⟨_, _, hw⟩ | ⟨hpos, _, heq⟩ | ⟨hpos, _, heq⟩
      · exact (wheelGraphBlockIso hn).map_adj_iff.mp hw
      · change 0 < (wheelBlockEquiv hn a).val at hpos
        change (wheelBlockEquiv hn b).val + 1 = n + (wheelBlockEquiv hn a).val at heq
        omega
      · change 0 < (wheelBlockEquiv hn b).val at hpos
        change (wheelBlockEquiv hn a).val + 1 = n + (wheelBlockEquiv hn b).val at heq
        omega
    · rcases a with ⟨⟨⟩⟩ | i
      · change (helmGraph n).Adj (helmBlockEquiv hn (Sum.inl (Sum.inl ())))
            (helmBlockEquiv hn (Sum.inr j)) ↔ _
        rw [helmBlockEquiv_inl_inl, helmBlockEquiv_inr, helmGraph_adj]
        simp only [helmGraphBlock_adj_hub_pendant, iff_false]
        rintro (⟨_, hv, _⟩ | ⟨h0, _, _⟩ | ⟨_, hv, _⟩)
        · change n + j.val < n at hv; omega
        · change 0 < 0 at h0; omega
        · change n + j.val < n at hv; omega
      · rw [helmBlockEquiv_inl_inr, helmBlockEquiv_inr, helmGraph_adj,
          helmGraphBlock_adj_rim_pendant, Fin.ext_iff]
        refine ⟨fun h ↦ ?_, fun h ↦ Or.inr (Or.inl ⟨Nat.succ_pos _, by change i.val + 1 < n; omega,
          by change (n + j.val) + 1 = n + (i.val + 1); omega⟩)⟩
        rcases h with ⟨_, hv, _⟩ | ⟨_, _, heq⟩ | ⟨_, hv, _⟩
        · change n + j.val < n at hv; omega
        · change (n + j.val) + 1 = n + (i.val + 1) at heq; omega
        · change n + j.val < n at hv; omega
    · rcases b with ⟨⟨⟩⟩ | j
      · change (helmGraph n).Adj (helmBlockEquiv hn (Sum.inr i))
            (helmBlockEquiv hn (Sum.inl (Sum.inl ()))) ↔ _
        rw [helmBlockEquiv_inr, helmBlockEquiv_inl_inl, helmGraph_adj]
        simp only [helmGraphBlock_adj_pendant_hub, iff_false]
        rintro (⟨hu, _, _⟩ | ⟨_, hu, _⟩ | ⟨h0, _, _⟩)
        · change n + i.val < n at hu; omega
        · change n + i.val < n at hu; omega
        · change 0 < 0 at h0; omega
      · rw [helmBlockEquiv_inr, helmBlockEquiv_inl_inr, helmGraph_adj,
          helmGraphBlock_adj_pendant_rim, Fin.ext_iff]
        refine ⟨fun h ↦ ?_, fun h ↦ Or.inr (Or.inr ⟨Nat.succ_pos _, by change j.val + 1 < n; omega,
          by change (n + i.val) + 1 = n + (j.val + 1); omega⟩)⟩
        rcases h with ⟨hu, _, _⟩ | ⟨_, hu, _⟩ | ⟨_, _, heq⟩
        · change n + i.val < n at hu; omega
        · change n + i.val < n at hu; omega
        · change (n + i.val) + 1 = n + (j.val + 1) at heq; omega
    · rw [helmBlockEquiv_inr, helmBlockEquiv_inr, helmGraph_adj]
      simp only [helmGraphBlock_adj_inr_inr, iff_false]
      rintro (⟨hu, _, _⟩ | ⟨_, hu, _⟩ | ⟨_, hv, _⟩)
      · change n + i.val < n at hu; omega
      · change n + i.val < n at hu; omega
      · change n + j.val < n at hv; omega

@[simp]
theorem toEquiv_helmGraphBlockIso {n : ℕ} (hn : 1 ≤ n) :
    (helmGraphBlockIso hn : (Unit ⊕ Fin (n - 1)) ⊕ Fin (n - 1) ≃ Fin (2 * n - 1)) =
      helmBlockEquiv hn := rfl

@[simp]
theorem coe_helmGraphBlockIso {n : ℕ} (hn : 1 ≤ n) :
    (helmGraphBlockIso hn : (Unit ⊕ Fin (n - 1)) ⊕ Fin (n - 1) → Fin (2 * n - 1)) =
      helmBlockEquiv hn := rfl

@[simp]
theorem coe_helmGraphBlockIso_symm {n : ℕ} (hn : 1 ≤ n) :
    ((helmGraphBlockIso hn).symm : Fin (2 * n - 1) → (Unit ⊕ Fin (n - 1)) ⊕ Fin (n - 1)) =
      (helmBlockEquiv hn).symm := rfl

/-- Evaluation of `helmGraphBlockIso hn` via `helmBlockEquiv hn`. -/
theorem helmGraphBlockIso_apply {n : ℕ} (hn : 1 ≤ n)
    (x : (Unit ⊕ Fin (n - 1)) ⊕ Fin (n - 1)) :
    helmGraphBlockIso hn x = helmBlockEquiv hn x := rfl

/-- Evaluation of `(helmGraphBlockIso hn).symm` via `(helmBlockEquiv hn).symm`. -/
theorem helmGraphBlockIso_symm_apply {n : ℕ} (hn : 1 ≤ n) (u : Fin (2 * n - 1)) :
    (helmGraphBlockIso hn).symm u = (helmBlockEquiv hn).symm u := rfl

/-- For `1 ≤ n`, the helm graph `helmGraph n` on `Fin (2 * n - 1)` is connected. -/
theorem connected_helmGraph {n : ℕ} (hn : 1 ≤ n) : (helmGraph n).Connected := by
  have : Nonempty (Fin (2 * n - 1)) := ⟨⟨0, by omega⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨p⟩ := (connected_helmGraphBlock (n - 1)).preconnected
    ((helmGraphBlockIso hn).symm u) ((helmGraphBlockIso hn).symm v)
  rw [← (helmGraphBlockIso hn).apply_symm_apply u,
    ← (helmGraphBlockIso hn).apply_symm_apply v]
  exact ⟨p.map (helmGraphBlockIso hn).toHom⟩

/-- The vertex type `Fin (2 * n - 1)` of `helmGraph n` has cardinality `2 * n - 1`. -/
theorem card_vert_helmGraph (n : ℕ) : Fintype.card (Fin (2 * n - 1)) = 2 * n - 1 :=
  Fintype.card_fin _

private lemma degree_helmGraphBlock_hub (m : ℕ) :
    (helmGraphBlock m).degree (Sum.inl (Sum.inl ())) = m := by
  have hset : (helmGraphBlock m).neighborFinset (Sum.inl (Sum.inl ())) =
      Finset.univ.map ⟨fun i ↦ Sum.inl (Sum.inr i),
        Sum.inl_injective.comp Sum.inr_injective⟩ := by
    ext z
    rcases z with (⟨⟨⟩⟩ | i) | i <;> simp [mem_neighborFinset]
  rw [SimpleGraph.degree, hset, Finset.card_map, Finset.card_fin]

private lemma degree_helmGraphBlock_rim {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    (helmGraphBlock m).degree (Sum.inl (Sum.inr i)) = 4 := by
  have hset : (helmGraphBlock m).neighborFinset (Sum.inl (Sum.inr i)) =
      insert (Sum.inr i)
        (((wheelGraphBlock m).neighborFinset (Sum.inr i)).map ⟨Sum.inl, Sum.inl_injective⟩) := by
    ext z
    rcases z with (⟨⟨⟩⟩ | j) | j <;> simp [mem_neighborFinset, eq_comm]
  rw [SimpleGraph.degree, hset, Finset.card_insert_of_notMem (by simp), Finset.card_map,
    ← SimpleGraph.degree, degree_wheelGraphBlock_inr hm i]

private lemma degree_helmGraphBlock_pendant (m : ℕ) (i : Fin m) :
    (helmGraphBlock m).degree (Sum.inr i) = 1 := by
  have hset : (helmGraphBlock m).neighborFinset (Sum.inr i) = {Sum.inl (Sum.inr i)} := by
    ext z
    rcases z with (⟨⟨⟩⟩ | j) | j <;> simp [mem_neighborFinset, eq_comm]
  rw [SimpleGraph.degree, hset, Finset.card_singleton]

/-- For `4 ≤ n`, the helm graph `helmGraph n` on `Fin (2 * n - 1)` has `3 * (n - 1)` edges. -/
theorem card_edgeFinset_helmGraph {n : ℕ} (hn : 4 ≤ n) :
    (helmGraph n).edgeFinset.card = 3 * (n - 1) := by
  rw [← (helmGraphBlockIso (by omega : 1 ≤ n)).card_edgeFinset_eq]
  have hm : 3 ≤ n - 1 := by omega
  have hdeg := (helmGraphBlock (n - 1)).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton] at hdeg
  have hhub : (helmGraphBlock (n - 1)).degree (Sum.inl (Sum.inl default)) = n - 1 :=
    degree_helmGraphBlock_hub (n - 1)
  have hrim : ∑ i : Fin (n - 1), (helmGraphBlock (n - 1)).degree (Sum.inl (Sum.inr i)) =
      4 * (n - 1) := by
    trans ∑ _i : Fin (n - 1), 4
    · exact Finset.sum_congr rfl fun i _ ↦ degree_helmGraphBlock_rim hm i
    · simp [mul_comm]
  have hpend : ∑ i : Fin (n - 1), (helmGraphBlock (n - 1)).degree (Sum.inr i) = n - 1 := by
    trans ∑ _i : Fin (n - 1), 1
    · exact Finset.sum_congr rfl fun i _ ↦ degree_helmGraphBlock_pendant (n - 1) i
    · simp
  rw [hhub, hrim, hpend] at hdeg
  omega

/-- Reindexing `(helmGraphBlock (n - 1)).distanceMatrix R` along `helmBlockEquiv hn` yields
`(helmGraph n).distanceMatrix R`. -/
theorem reindex_helmBlockEquiv_distanceMatrix {n : ℕ} (hn : 1 ≤ n) (R : Type*) [NatCast R] :
    ((helmGraphBlock (n - 1)).distanceMatrix R).reindex
      (helmBlockEquiv hn) (helmBlockEquiv hn) = (helmGraph n).distanceMatrix R :=
  (helmGraphBlockIso hn).reindex_distanceMatrix R

end HelmGraphs

/-! ### 4. Exact All-Pairs Shortest-Path Distances -/

section Distances

/-- In any simple graph `G`, if `v` has unique neighbor `w` (`G.Adj w v` and every neighbor of `v`
equals `w`), then for every vertex `u ≠ v` with `G.Reachable u w`, the shortest-path distance from
`u` to `v` satisfies `G.dist u v = G.dist u w + 1`. -/
private lemma dist_eq_add_one_of_unique_adj {V : Type*} {G : SimpleGraph V} {u v w : V}
    (hadj : G.Adj w v) (huniq : ∀ z, G.Adj z v → z = w) (hr : G.Reachable u w) (hne : u ≠ v) :
    G.dist u v = G.dist u w + 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    calc G.dist u v ≤ (p.concat hadj).length := dist_le _
      _ = G.dist u w + 1 := by rw [Walk.length_concat, hp]
  · have hrv : G.Reachable u v := hr.trans hadj.reachable
    obtain ⟨q, hq⟩ := hrv.exists_walk_length_eq_dist
    have hqlen : q.reverse.length = G.dist u v := by rw [Walk.length_reverse, hq]
    rcases hrev : q.reverse with _ | @⟨_, z, _, hzv, r⟩
    · exact absurd rfl hne.symm
    · rw [hrev, Walk.length_cons] at hqlen
      have hzw : z = w := huniq z hzv.symm
      subst hzw
      have hrlen : G.dist u z ≤ r.length := by
        simpa only [Walk.length_reverse] using dist_le r.reverse
      omega

/-- The hub `Sum.inl ()` has distance `0` to itself in `wheelGraphBlock m`. -/
@[grind =]
theorem wheelGraphBlock_dist_inl_inl (m : ℕ) :
    (wheelGraphBlock m).dist (Sum.inl ()) (Sum.inl ()) = 0 := dist_self

/-- Distance from the hub `Sum.inl ()` to any rim vertex `Sum.inr i` in `wheelGraphBlock m` is
`1`. -/
@[simp, grind =]
theorem wheelGraphBlock_dist_inl_inr (m : ℕ) (i : Fin m) :
    (wheelGraphBlock m).dist (Sum.inl ()) (Sum.inr i) = 1 :=
  dist_eq_one_iff_adj.mpr (wheelGraphBlock_adj_inl_inr m i)

/-- Distance from any rim vertex `Sum.inr i` to the hub `Sum.inl ()` in `wheelGraphBlock m` is
`1`. -/
@[simp, grind =]
theorem wheelGraphBlock_dist_inr_inl (m : ℕ) (i : Fin m) :
    (wheelGraphBlock m).dist (Sum.inr i) (Sum.inl ()) = 1 :=
  dist_eq_one_iff_adj.mpr (wheelGraphBlock_adj_inr_inl m i)

private lemma reachable_wheelGraphBlock_rim {m : ℕ} (hm : 3 ≤ m) (i j : Fin m) :
    (wheelGraphBlock m).Reachable (Sum.inr i) (Sum.inr j) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  let emb : cycleGraph (k + 1) ↪g wheelGraphBlock (k + 1) :=
    { toFun := Sum.inr
      inj' := Sum.inr_injective
      map_rel_iff' := Iff.rfl }
  obtain ⟨p⟩ := connected_cycleGraph_add_one.preconnected i j
  exact ⟨p.map emb.toHom⟩

/-- Shortest-path distance between rim vertices `Sum.inr i` and `Sum.inr j` in `wheelGraphBlock m`
(`3 ≤ m`): `0` when `i = j`, `1` when adjacent on `cycleGraph m`, and `2` otherwise (via the
central hub). -/
theorem wheelGraphBlock_dist_inr_inr {m : ℕ} (hm : 3 ≤ m) (i j : Fin m) :
    (wheelGraphBlock m).dist (Sum.inr i) (Sum.inr j) =
      if i = j then 0 else if (cycleGraph m).Adj i j then 1 else 2 := by
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ↓reduceIte]
    by_cases hadj : (cycleGraph m).Adj i j
    · simp only [hadj, ↓reduceIte]
      exact dist_eq_one_iff_adj.mpr hadj
    · simp only [hadj, ↓reduceIte]
      have hgt : 1 < (wheelGraphBlock m).dist (Sum.inr i) (Sum.inr j) :=
        (reachable_wheelGraphBlock_rim hm i j).one_lt_dist_of_ne_of_not_adj
          (Sum.inr_injective.ne hij) (by simpa using hadj)
      have hle : (wheelGraphBlock m).dist (Sum.inr i) (Sum.inr j) ≤ 2 := by
        let p : (wheelGraphBlock m).Walk (Sum.inr i) (Sum.inr j) :=
          Walk.cons (wheelGraphBlock_adj_inr_inl m i)
            (Walk.cons (wheelGraphBlock_adj_inl_inr m j) Walk.nil)
        exact dist_le p
      omega

/-- The hub `Sum.inl (Sum.inl ())` has distance `0` to itself in `helmGraphBlock m`. -/
@[grind =]
theorem helmGraphBlock_dist_hub_hub (m : ℕ) :
    (helmGraphBlock m).dist (Sum.inl (Sum.inl ())) (Sum.inl (Sum.inl ())) = 0 := dist_self

/-- Distance from the hub `Sum.inl (Sum.inl ())` to rim vertex `Sum.inl (Sum.inr i)` in
`helmGraphBlock m` is `1`. -/
@[simp, grind =]
theorem helmGraphBlock_dist_hub_rim (m : ℕ) (i : Fin m) :
    (helmGraphBlock m).dist (Sum.inl (Sum.inl ())) (Sum.inl (Sum.inr i)) = 1 :=
  dist_eq_one_iff_adj.mpr (by simp)

/-- Distance from rim vertex `Sum.inl (Sum.inr i)` to the hub `Sum.inl (Sum.inl ())` in
`helmGraphBlock m` is `1`. -/
@[simp, grind =]
theorem helmGraphBlock_dist_rim_hub (m : ℕ) (i : Fin m) :
    (helmGraphBlock m).dist (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inl ())) = 1 :=
  dist_eq_one_iff_adj.mpr (by simp)

private lemma helmGraphBlock_adj_inr_unique (m : ℕ) (j : Fin m)
    (z : (Unit ⊕ Fin m) ⊕ Fin m) (hz : (helmGraphBlock m).Adj z (Sum.inr j)) :
    z = Sum.inl (Sum.inr j) := by
  rcases z with (⟨⟨⟩⟩ | k) | k
  · simp at hz
  · exact congrArg (Sum.inl ∘ Sum.inr) (by simpa using hz)
  · simp at hz

/-- Distance from the hub `Sum.inl (Sum.inl ())` to pendant vertex `Sum.inr i` in
`helmGraphBlock m` is `2`. -/
@[simp, grind =]
theorem helmGraphBlock_dist_hub_pendant (m : ℕ) (i : Fin m) :
    (helmGraphBlock m).dist (Sum.inl (Sum.inl ())) (Sum.inr i) = 2 := by
  rw [dist_eq_add_one_of_unique_adj (w := Sum.inl (Sum.inr i)) (by simp)
    (helmGraphBlock_adj_inr_unique m i) ((connected_helmGraphBlock m) _ _) (by simp),
    helmGraphBlock_dist_hub_rim]

/-- Distance from pendant vertex `Sum.inr i` to the hub `Sum.inl (Sum.inl ())` in
`helmGraphBlock m` is `2`. -/
@[simp, grind =]
theorem helmGraphBlock_dist_pendant_hub (m : ℕ) (i : Fin m) :
    (helmGraphBlock m).dist (Sum.inr i) (Sum.inl (Sum.inl ())) = 2 := by
  rw [dist_comm, helmGraphBlock_dist_hub_pendant]

/-- Shortest-path distance between rim vertices `Sum.inl (Sum.inr i)` and `Sum.inl (Sum.inr j)` in
`helmGraphBlock m` (`3 ≤ m`): `0` when `i = j`, `1` when adjacent on `cycleGraph m`, and `2`
otherwise. -/
theorem helmGraphBlock_dist_rim_rim {m : ℕ} (hm : 3 ≤ m) (i j : Fin m) :
    (helmGraphBlock m).dist (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr j)) =
      if i = j then 0 else if (cycleGraph m).Adj i j then 1 else 2 := by
  rw [← wheelGraphBlock_dist_inr_inr hm i j]
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hadj : (cycleGraph m).Adj i j
    · rw [wheelGraphBlock_dist_inr_inr hm]
      simp only [hij, hadj, ↓reduceIte]
      exact dist_eq_one_iff_adj.mpr (by simpa using hadj)
    · rw [wheelGraphBlock_dist_inr_inr hm]
      simp only [hij, hadj, ↓reduceIte]
      have hgt : 1 < (helmGraphBlock m).dist (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr j)) :=
        (connected_helmGraphBlock m).one_lt_dist_of_ne_of_not_adj
          (fun h ↦ hij (Sum.inr.inj (Sum.inl.inj h))) (by simp [hadj])
      have hle : (helmGraphBlock m).dist (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr j)) ≤ 2 := by
        let p : (helmGraphBlock m).Walk (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr j)) :=
          Walk.cons (v := Sum.inl (Sum.inl ())) (by simp) (Walk.cons (by simp) Walk.nil)
        exact dist_le p
      omega

private lemma reachable_helmGraphBlock_rim {m : ℕ} (hm : 3 ≤ m) (i j : Fin m) :
    (helmGraphBlock m).Reachable (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr j)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  let emb : cycleGraph (k + 1) ↪g helmGraphBlock (k + 1) :=
    { toFun := fun x ↦ Sum.inl (Sum.inr x)
      inj' := Sum.inl_injective.comp Sum.inr_injective
      map_rel_iff' := Iff.rfl }
  obtain ⟨p⟩ := connected_cycleGraph_add_one.preconnected i j
  exact ⟨p.map emb.toHom⟩

/-- Shortest-path distance from rim vertex `Sum.inl (Sum.inr i)` to pendant vertex `Sum.inr j` in
`helmGraphBlock m` (`3 ≤ m`) equals the rim-to-rim distance plus `1`. -/
theorem helmGraphBlock_dist_rim_pendant {m : ℕ} (hm : 3 ≤ m) (i j : Fin m) :
    (helmGraphBlock m).dist (Sum.inl (Sum.inr i)) (Sum.inr j) =
      (helmGraphBlock m).dist (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr j)) + 1 :=
  dist_eq_add_one_of_unique_adj (by simp) (helmGraphBlock_adj_inr_unique m j)
    (reachable_helmGraphBlock_rim hm i j) (by simp)

/-- Shortest-path distance from pendant vertex `Sum.inr i` to rim vertex `Sum.inl (Sum.inr j)` in
`helmGraphBlock m` (`3 ≤ m`) equals the rim-to-rim distance plus `1`. -/
theorem helmGraphBlock_dist_pendant_rim {m : ℕ} (hm : 3 ≤ m) (i j : Fin m) :
    (helmGraphBlock m).dist (Sum.inr i) (Sum.inl (Sum.inr j)) =
      (helmGraphBlock m).dist (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr j)) + 1 := by
  rw [dist_comm, helmGraphBlock_dist_rim_pendant hm j i, dist_comm]

/-- Shortest-path distance between pendant vertices `Sum.inr i` and `Sum.inr j` in
`helmGraphBlock m` (`3 ≤ m`): `0` when `i = j`, and the rim-to-rim distance plus `2` when
`i ≠ j`. -/
theorem helmGraphBlock_dist_pendant_pendant {m : ℕ} (hm : 3 ≤ m) (i j : Fin m) :
    (helmGraphBlock m).dist (Sum.inr i) (Sum.inr j) =
      if i = j then 0 else
        (helmGraphBlock m).dist (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr j)) + 2 := by
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ↓reduceIte]
    have hstep := dist_eq_add_one_of_unique_adj (G := helmGraphBlock m)
      (u := Sum.inr i) (v := Sum.inr j) (w := Sum.inl (Sum.inr j))
      (by simp) (helmGraphBlock_adj_inr_unique m j)
      ((Adj.reachable (v := Sum.inl (Sum.inr i)) (by simp)).trans
        (reachable_helmGraphBlock_rim hm i j))
      (Sum.inr_injective.ne hij)
    rw [hstep, helmGraphBlock_dist_pendant_rim hm i j]

end Distances

/-! ### 5. Explicit Distance Matrices of $H_4$ and $H_6$ -/

section SmallHelmDistanceMatrices

/-- Explicit `7 × 7` natural-number distance matrix of the helm graph $H_4$ (`helmGraph 4`). -/
def helmFourExplicitDist : Matrix (Fin 7) (Fin 7) ℕ :=
  Matrix.of fun i : Fin 7 ↦ match i with
    | 0 => ![0, 1, 1, 1, 2, 2, 2]
    | 1 => ![1, 0, 1, 1, 1, 2, 2]
    | 2 => ![1, 1, 0, 1, 2, 1, 2]
    | 3 => ![1, 1, 1, 0, 2, 2, 1]
    | 4 => ![2, 1, 2, 2, 0, 3, 3]
    | 5 => ![2, 2, 1, 2, 3, 0, 3]
    | 6 => ![2, 2, 2, 1, 3, 3, 0]

/-- Definitional unfolding of `SimpleGraph.helmFourExplicitDist`. -/
theorem helmFourExplicitDist_def :
    helmFourExplicitDist = Matrix.of fun i : Fin 7 ↦ match i with
      | 0 => ![0, 1, 1, 1, 2, 2, 2]
      | 1 => ![1, 0, 1, 1, 1, 2, 2]
      | 2 => ![1, 1, 0, 1, 2, 1, 2]
      | 3 => ![1, 1, 1, 0, 2, 2, 1]
      | 4 => ![2, 1, 2, 2, 0, 3, 3]
      | 5 => ![2, 2, 1, 2, 3, 0, 3]
      | 6 => ![2, 2, 2, 1, 3, 3, 0] := rfl

/-- The `ℕ`-valued distance matrix of `helmGraph 4` equals `helmFourExplicitDist`. -/
theorem distanceMatrix_helmGraph_four_nat :
    (helmGraph 4).distanceMatrix ℕ = helmFourExplicitDist := by
  rw [← (helmGraphBlockIso (by decide : 1 ≤ 4)).reindex_distanceMatrix ℕ]
  ext u v
  obtain ⟨x, rfl⟩ := (helmBlockEquiv (by decide : 1 ≤ 4)).surjective u
  obtain ⟨y, rfl⟩ := (helmBlockEquiv (by decide : 1 ≤ 4)).surjective v
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, toEquiv_helmGraphBlockIso,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, distanceMatrix_apply, Nat.cast_id]
  rcases x with (⟨⟨⟩⟩ | i) | i <;> rcases y with (⟨⟨⟩⟩ | j) | j
  · rw [helmGraphBlock_dist_hub_hub, helmBlockEquiv_inl_inl]; rfl
  · rw [helmGraphBlock_dist_hub_rim, helmBlockEquiv_inl_inl, helmBlockEquiv_inl_inr]
    revert j; decide
  · rw [helmGraphBlock_dist_hub_pendant, helmBlockEquiv_inl_inl, helmBlockEquiv_inr]
    revert j; decide
  · rw [helmGraphBlock_dist_rim_hub, helmBlockEquiv_inl_inr, helmBlockEquiv_inl_inl]
    revert i; decide
  · rw [helmGraphBlock_dist_rim_rim (by decide : 3 ≤ 3),
      helmBlockEquiv_inl_inr, helmBlockEquiv_inl_inr]
    revert i j; decide
  · rw [helmGraphBlock_dist_rim_pendant (by decide : 3 ≤ 3),
      helmGraphBlock_dist_rim_rim (by decide : 3 ≤ 3),
      helmBlockEquiv_inl_inr, helmBlockEquiv_inr]
    revert i j; decide
  · rw [helmGraphBlock_dist_pendant_hub, helmBlockEquiv_inr, helmBlockEquiv_inl_inl]
    revert i; decide
  · rw [helmGraphBlock_dist_pendant_rim (by decide : 3 ≤ 3),
      helmGraphBlock_dist_rim_rim (by decide : 3 ≤ 3),
      helmBlockEquiv_inr, helmBlockEquiv_inl_inr]
    revert i j; decide
  · rw [helmGraphBlock_dist_pendant_pendant (by decide : 3 ≤ 3),
      helmGraphBlock_dist_rim_rim (by decide : 3 ≤ 3),
      helmBlockEquiv_inr, helmBlockEquiv_inr]
    revert i j; decide

/-- The real distance matrix of `helmGraph 4` equals `helmFourExplicitDist.map Nat.cast`. -/
theorem distanceMatrix_helmGraph_four :
    (helmGraph 4).distanceMatrix ℝ = helmFourExplicitDist.map Nat.cast := by
  rw [← distanceMatrix_helmGraph_four_nat]
  ext i j
  simp only [distanceMatrix_apply, Matrix.map_apply, Nat.cast_id]

/-- Explicit `11 × 11` natural-number distance matrix of the helm graph $H_6$ (`helmGraph 6`). -/
def helmSixExplicitDist : Matrix (Fin 11) (Fin 11) ℕ :=
  Matrix.of fun i : Fin 11 ↦ match i with
    | 0 => ![0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2]
    | 1 => ![1, 0, 1, 2, 2, 1, 1, 2, 3, 3, 2]
    | 2 => ![1, 1, 0, 1, 2, 2, 2, 1, 2, 3, 3]
    | 3 => ![1, 2, 1, 0, 1, 2, 3, 2, 1, 2, 3]
    | 4 => ![1, 2, 2, 1, 0, 1, 3, 3, 2, 1, 2]
    | 5 => ![1, 1, 2, 2, 1, 0, 2, 3, 3, 2, 1]
    | 6 => ![2, 1, 2, 3, 3, 2, 0, 3, 4, 4, 3]
    | 7 => ![2, 2, 1, 2, 3, 3, 3, 0, 3, 4, 4]
    | 8 => ![2, 3, 2, 1, 2, 3, 4, 3, 0, 3, 4]
    | 9 => ![2, 3, 3, 2, 1, 2, 4, 4, 3, 0, 3]
    | 10 => ![2, 2, 3, 3, 2, 1, 3, 4, 4, 3, 0]

/-- Definitional unfolding of `SimpleGraph.helmSixExplicitDist`. -/
theorem helmSixExplicitDist_def :
    helmSixExplicitDist = Matrix.of fun i : Fin 11 ↦ match i with
      | 0 => ![0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2]
      | 1 => ![1, 0, 1, 2, 2, 1, 1, 2, 3, 3, 2]
      | 2 => ![1, 1, 0, 1, 2, 2, 2, 1, 2, 3, 3]
      | 3 => ![1, 2, 1, 0, 1, 2, 3, 2, 1, 2, 3]
      | 4 => ![1, 2, 2, 1, 0, 1, 3, 3, 2, 1, 2]
      | 5 => ![1, 1, 2, 2, 1, 0, 2, 3, 3, 2, 1]
      | 6 => ![2, 1, 2, 3, 3, 2, 0, 3, 4, 4, 3]
      | 7 => ![2, 2, 1, 2, 3, 3, 3, 0, 3, 4, 4]
      | 8 => ![2, 3, 2, 1, 2, 3, 4, 3, 0, 3, 4]
      | 9 => ![2, 3, 3, 2, 1, 2, 4, 4, 3, 0, 3]
      | 10 => ![2, 2, 3, 3, 2, 1, 3, 4, 4, 3, 0] := rfl

/-- The `ℕ`-valued distance matrix of `helmGraph 6` equals `helmSixExplicitDist`. -/
theorem distanceMatrix_helmGraph_six_nat :
    (helmGraph 6).distanceMatrix ℕ = helmSixExplicitDist := by
  rw [← (helmGraphBlockIso (by decide : 1 ≤ 6)).reindex_distanceMatrix ℕ]
  ext u v
  obtain ⟨x, rfl⟩ := (helmBlockEquiv (by decide : 1 ≤ 6)).surjective u
  obtain ⟨y, rfl⟩ := (helmBlockEquiv (by decide : 1 ≤ 6)).surjective v
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, toEquiv_helmGraphBlockIso,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, distanceMatrix_apply, Nat.cast_id]
  rcases x with (⟨⟨⟩⟩ | i) | i <;> rcases y with (⟨⟨⟩⟩ | j) | j
  · rw [helmGraphBlock_dist_hub_hub, helmBlockEquiv_inl_inl]; rfl
  · rw [helmGraphBlock_dist_hub_rim, helmBlockEquiv_inl_inl, helmBlockEquiv_inl_inr]
    revert j; decide
  · rw [helmGraphBlock_dist_hub_pendant, helmBlockEquiv_inl_inl, helmBlockEquiv_inr]
    revert j; decide
  · rw [helmGraphBlock_dist_rim_hub, helmBlockEquiv_inl_inr, helmBlockEquiv_inl_inl]
    revert i; decide
  · rw [helmGraphBlock_dist_rim_rim (by decide : 3 ≤ 5),
      helmBlockEquiv_inl_inr, helmBlockEquiv_inl_inr]
    revert i j; decide
  · rw [helmGraphBlock_dist_rim_pendant (by decide : 3 ≤ 5),
      helmGraphBlock_dist_rim_rim (by decide : 3 ≤ 5),
      helmBlockEquiv_inl_inr, helmBlockEquiv_inr]
    revert i j; decide
  · rw [helmGraphBlock_dist_pendant_hub, helmBlockEquiv_inr, helmBlockEquiv_inl_inl]
    revert i; decide
  · rw [helmGraphBlock_dist_pendant_rim (by decide : 3 ≤ 5),
      helmGraphBlock_dist_rim_rim (by decide : 3 ≤ 5),
      helmBlockEquiv_inr, helmBlockEquiv_inl_inr]
    revert i j; decide
  · rw [helmGraphBlock_dist_pendant_pendant (by decide : 3 ≤ 5),
      helmGraphBlock_dist_rim_rim (by decide : 3 ≤ 5),
      helmBlockEquiv_inr, helmBlockEquiv_inr]
    revert i j; decide

/-- The real distance matrix of `helmGraph 6` equals `helmSixExplicitDist.map Nat.cast`. -/
theorem distanceMatrix_helmGraph_six :
    (helmGraph 6).distanceMatrix ℝ = helmSixExplicitDist.map Nat.cast := by
  rw [← distanceMatrix_helmGraph_six_nat]
  ext i j
  simp only [distanceMatrix_apply, Matrix.map_apply, Nat.cast_id]

end SmallHelmDistanceMatrices

end Papers.«arxiv_2012_12705»
