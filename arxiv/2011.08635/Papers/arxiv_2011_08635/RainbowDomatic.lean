module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kijung Kim, "On $k$-rainbow domination in
   middle graphs", arXiv:2011.08635 (v1), https://arxiv.org/abs/2011.08635v1. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2011_08635.Defs

import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Papers.arxiv_2011_08635.PathBounds
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# 3-Rainbow Domatic Number of Middle Graphs of Paths and Cycles (`arXiv:2011.08635v1`, Section 5)

This module formalizes Section 5 of Kijung Kim's paper *"On $k$-rainbow
domination in middle graphs"* (`arXiv:2011.08635v1`), establishing the $3$-rainbow domatic number
$d_{r3}(M(G))$ for even path graphs $P_n$ ($n \ge 4$) and all cycle graphs $C_n$ ($n \ge 4$):

- **Theorems `upb` and `upb2` (Sheikholeslami–Volkmann bounds and middle-graph specializations):**
  $\gamma_{rk}(G) \cdot d_{rk}(G) \le k |V(G)|$,
  $\gamma_{rk}^\star(G) \cdot d_{rk}(M(G)) \le k (|V(G)| + |E(G)|)$,
  $d_{rk}(G) \le \delta(G) + k$, and $d_{rk}(M(G)) \le \delta(G) + k$.
- **Proposition `dr3:path-even`:** $d_{r3}(M(P_n)) = 4$ for every even $n \ge 4$.
- **Proposition `dr3:cycle1`:** $d_{r3}(M(C_n)) = 4$ for every $n \ge 4$.

## Main declarations

- `Papers.arxiv_2011_08635.rainbowDomNumber_mul_rainbowDomaticNumber_le_card`
- `Papers.arxiv_2011_08635.middleRainbowDomNumber_mul_rainbowDomaticNumber_middleGraph_le`
- `Papers.arxiv_2011_08635.rainbowDomaticNumber_le_minDegree_add_self`
- `Papers.arxiv_2011_08635.rainbowDomaticNumber_middleGraph_le_minDegree_add`
- `Papers.arxiv_2011_08635.rainbowDomaticNumber_middleGraph_pathGraph_even`
- `Papers.arxiv_2011_08635.rainbowDomaticNumber_middleGraph_cycleGraph`

## Source correspondence

- `main.tex` (`arXiv:2011.08635v1`), Section 5 (lines 1138–1262).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2011_08635

open SimpleGraph Finset

/-! ### 1. Sheikholeslami–Volkmann Upper Bounds (`upb`, `upb2`) -/

section UpperBounds

/-- Theorem (`upb`, Sheikholeslami–Volkmann): for every finite simple graph $G$ and
$k \in \mathbb{N}$, $\gamma_{rk}(G) \cdot d_{rk}(G) \le k |V(G)|$. -/
theorem rainbowDomNumber_mul_rainbowDomaticNumber_le_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) :
    G.rainbowDomNumber k * G.rainbowDomaticNumber k ≤ k * Fintype.card V :=
  G.rainbowDomNumber_mul_rainbowDomaticNumber_le k

/-- Middle-graph specialization of Theorem (`upb`):
$\gamma_{rk}^\star(G) \cdot d_{rk}(M(G)) \le k (|V(G)| + |E(G)|)$. -/
theorem middleRainbowDomNumber_mul_rainbowDomaticNumber_middleGraph_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (k : ℕ) :
    middleRainbowDomNumber G k * G.middleGraph.rainbowDomaticNumber k ≤
      k * (Fintype.card V + Fintype.card G.edgeSet) := by
  rw [middleRainbowDomNumber_eq_rainbowDomNumber_middleGraph, ← Fintype.card_sum]
  exact G.middleGraph.rainbowDomNumber_mul_rainbowDomaticNumber_le k

/-- Theorem (`upb2`, Sheikholeslami–Volkmann): for every nonempty finite simple graph $G$ and
$k \ge 1$, $d_{rk}(G) \le \delta(G) + k$. -/
theorem rainbowDomaticNumber_le_minDegree_add_self {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) :
    G.rainbowDomaticNumber k ≤ G.minDegree + k :=
  G.rainbowDomaticNumber_le_minDegree_add hk

/-- Middle-graph specialization of Theorem (`upb2`): for every nonempty finite simple graph $G$
and $k \ge 1$, $d_{rk}(M(G)) \le \delta(G) + k$. -/
theorem rainbowDomaticNumber_middleGraph_le_minDegree_add {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) :
    G.middleGraph.rainbowDomaticNumber k ≤ G.minDegree + k := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  have _ : Nonempty (V ⊕ G.edgeSet) := Nonempty.map Sum.inl ‹Nonempty V›
  rw [← G.minDegree_middleGraph_eq]
  exact G.middleGraph.rainbowDomaticNumber_le_minDegree_add hk

end UpperBounds

/-! ### 2. Even Paths: Proposition `dr3:path-even` -/

section EvenPath

/-- Starting vertex index `j` of an undirected edge `{j, j + 1}` in `pathGraph n`. -/
private def pathEdgeIdx {n : ℕ} (e : (pathGraph n).edgeSet) : ℕ :=
  e.1.lift ⟨fun u v ↦ min u.1 v.1, fun u v ↦ Nat.min_comm u.1 v.1⟩

private theorem pathEdgeIdx_pathEdge {n j : ℕ} (hj : j + 1 < n) :
    pathEdgeIdx (pathEdge n j hj) = j := by
  dsimp only [pathEdgeIdx]
  rw [pathEdge_coe, Sym2.lift_mk]
  dsimp only
  exact Nat.min_eq_left (by omega)

private theorem pathEdgeIdx_lt {n : ℕ} (e : (pathGraph n).edgeSet) :
    pathEdgeIdx e + 1 < n := by
  obtain ⟨j, hj, rfl⟩ := pathEdge_surj e
  rwa [pathEdgeIdx_pathEdge]

/-- First function $f_1$ in Proposition `dr3:path-even` (`main.tex` line 1169): assigns
`Finset.univ` to even-indexed edges `{2i, 2i + 1}` and `∅` elsewhere. -/
private def pathBaseFun (n : ℕ) : Fin n ⊕ (pathGraph n).edgeSet → Finset (Fin 3)
  | Sum.inl _ => ∅
  | Sum.inr e => if pathEdgeIdx e % 2 = 0 then Finset.univ else ∅

/-- Color-shifted function $f_{2+s}$ ($s \in \mathrm{Fin}\,3$) in Proposition `dr3:path-even`
(`main.tex` lines 1171–1175): assigns `{s}` to even vertices, `{s + 1}` to odd vertices,
`{s + 2}` to odd-indexed edges, and `∅` to even-indexed edges. -/
private def pathShiftFun (n : ℕ) (s : Fin 3) :
    Fin n ⊕ (pathGraph n).edgeSet → Finset (Fin 3)
  | Sum.inl v => if v.1 % 2 = 0 then {s} else {s + 1}
  | Sum.inr e => if pathEdgeIdx e % 2 = 1 then {s + 2} else ∅

/-- Indexed family $(f_1, f_2, f_3, f_4)$ on $M(P_n)$ from Proposition `dr3:path-even`. -/
private def pathEvenDomFamily (n : ℕ) (t : Fin 4) :
    Fin n ⊕ (pathGraph n).edgeSet → Finset (Fin 3) :=
  match t with
  | ⟨0, _⟩ => pathBaseFun n
  | ⟨1, _⟩ => pathShiftFun n 0
  | ⟨2, _⟩ => pathShiftFun n 1
  | ⟨3, _⟩ => pathShiftFun n 2

private theorem isMiddleRainbowDomFun_pathBaseFun {n : ℕ} (heven : n % 2 = 0) :
    IsMiddleRainbowDomFun (pathGraph n) 3 (pathBaseFun n) := by
  rw [isMiddleRainbowDomFun_iff]
  refine ⟨fun v _ c ↦ ?_, fun e he c ↦ ?_⟩
  · have hj_lt : 2 * (v.1 / 2) + 1 < n := by omega
    refine ⟨pathEdge n (2 * (v.1 / 2)) hj_lt, ?_, ?_⟩
    · simp only [mem_pathEdge_iff]; omega
    · simp [pathBaseFun, pathEdgeIdx_pathEdge]
  · obtain ⟨j, hj, rfl⟩ := pathEdge_surj e
    simp only [pathBaseFun, pathEdgeIdx_pathEdge] at he
    have hj_odd : j % 2 = 1 := by
      by_cases h0 : j % 2 = 0
      · simp only [h0, ↓reduceIte] at he
        exact absurd he Finset.univ_nonempty.ne_empty
      · omega
    let e' := pathEdge n (j - 1) (by omega)
    have hne : e' ≠ pathEdge n j hj := fun h ↦ by
      have := pathEdge_inj _ _ h; omega
    refine Or.inr ⟨e', hne, ⟨⟨j, by omega⟩, by simp, ?_⟩, ?_⟩
    · simp only [e', mem_pathEdge_iff]; omega
    · have hev : (j - 1) % 2 = 0 := by omega
      simp [e', pathBaseFun, pathEdgeIdx_pathEdge, hev]

private theorem pathShiftFun_eq_map_colors (n : ℕ) (s : Fin 3) :
    pathShiftFun n s =
      fun x ↦ (pathShiftFun n 0 x).map (Equiv.addRight s).toEmbedding := by
  funext x
  cases x with
  | inl v =>
    dsimp only [pathShiftFun]
    split_ifs <;> (fin_cases s <;> decide)
  | inr e =>
    dsimp only [pathShiftFun]
    split_ifs <;> (fin_cases s <;> decide)

private theorem isMiddleRainbowDomFun_pathShiftFun_zero {n : ℕ} (hn : 4 ≤ n)
    (heven : n % 2 = 0) :
    IsMiddleRainbowDomFun (pathGraph n) 3 (pathShiftFun n 0) := by
  rw [isMiddleRainbowDomFun_iff]
  refine ⟨fun v hv ↦ ?_, fun e he c ↦ ?_⟩
  · dsimp only [pathShiftFun] at hv
    split_ifs at hv <;> simp at hv
  · obtain ⟨j, hj, rfl⟩ := pathEdge_surj e
    dsimp only [pathShiftFun] at he
    rw [pathEdgeIdx_pathEdge] at he
    have hj_even : j % 2 = 0 := by
      by_cases h1 : j % 2 = 1
      · simp [h1] at he
      · omega
    fin_cases c
    · refine Or.inl ⟨⟨j, by omega⟩, by simp, ?_⟩
      simp [pathShiftFun, hj_even]
    · refine Or.inl ⟨⟨j + 1, hj⟩, by simp, ?_⟩
      have hodd : (j + 1) % 2 ≠ 0 := by omega
      simp [pathShiftFun, hodd]
    · by_cases hj0 : j = 0
      · subst hj0
        let e' := pathEdge n 1 (by omega)
        have hne : e' ≠ pathEdge n 0 hj := fun h ↦ by
          have := pathEdge_inj _ _ h; omega
        refine Or.inr ⟨e', hne, ⟨⟨1, by omega⟩, by simp, by simp [e']⟩, ?_⟩
        simp [e', pathShiftFun, pathEdgeIdx_pathEdge]
      · let e' := pathEdge n (j - 1) (by omega)
        have hne : e' ≠ pathEdge n j hj := fun h ↦ by
          have := pathEdge_inj _ _ h; omega
        refine Or.inr ⟨e', hne, ⟨⟨j, by omega⟩, by simp, ?_⟩, ?_⟩
        · simp only [e', mem_pathEdge_iff]; omega
        · have hodd : (j - 1) % 2 = 1 := by omega
          simp [e', pathShiftFun, pathEdgeIdx_pathEdge, hodd]

private theorem isRainbowDomFun_pathEvenDomFamily {n : ℕ} (hn : 4 ≤ n) (heven : n % 2 = 0)
    (t : Fin 4) :
    (pathGraph n).middleGraph.IsRainbowDomFun 3 (pathEvenDomFamily n t) := by
  rw [← isMiddleRainbowDomFun_iff_middleGraph]
  fin_cases t
  · exact isMiddleRainbowDomFun_pathBaseFun heven
  · exact isMiddleRainbowDomFun_pathShiftFun_zero hn heven
  · change IsMiddleRainbowDomFun (pathGraph n) 3 (pathShiftFun n 1)
    rw [pathShiftFun_eq_map_colors]
    exact (isMiddleRainbowDomFun_pathShiftFun_zero hn heven).map_colors (Equiv.addRight 1)
  · change IsMiddleRainbowDomFun (pathGraph n) 3 (pathShiftFun n 2)
    rw [pathShiftFun_eq_map_colors]
    exact (isMiddleRainbowDomFun_pathShiftFun_zero hn heven).map_colors (Equiv.addRight 2)

private theorem sum_card_pathEvenDomFamily (n : ℕ) (x : Fin n ⊕ (pathGraph n).edgeSet) :
    ∑ t : Fin 4, (pathEvenDomFamily n t x).card = 3 := by
  rw [Fin.sum_univ_four]
  cases x with
  | inl v =>
    dsimp only [pathEvenDomFamily, pathBaseFun, pathShiftFun]
    split_ifs <;> decide
  | inr e =>
    dsimp only [pathEvenDomFamily, pathBaseFun, pathShiftFun]
    by_cases h0 : pathEdgeIdx e % 2 = 0
    · simp [h0]
    · have h1 : pathEdgeIdx e % 2 = 1 := by omega
      simp [h1]

private theorem injective_pathEvenDomFamily {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (pathEvenDomFamily n) := by
  intro t₁ t₂ h
  have h0 := congr_fun h (Sum.inl ⟨0, hn⟩)
  fin_cases t₁ <;> fin_cases t₂ <;>
    simp [pathEvenDomFamily, pathBaseFun, pathShiftFun] at h0 ⊢

/-- Proposition (`dr3:path-even`): for every even $n \ge 4$, the $3$-rainbow domatic number of
the middle graph of $P_n$ is $d_{r3}(M(P_n)) = 4$. -/
theorem rainbowDomaticNumber_middleGraph_pathGraph_even {n : ℕ} (hn : 4 ≤ n)
    (heven : n % 2 = 0) :
    (pathGraph n).middleGraph.rainbowDomaticNumber 3 = 4 := by
  classical
  let _ : Fintype (pathGraph n).edgeSet := Fintype.ofFinite _
  have _ : Nonempty (Fin n ⊕ (pathGraph n).edgeSet) := ⟨Sum.inl ⟨0, by omega⟩⟩
  apply le_antisymm
  · calc
      (pathGraph n).middleGraph.rainbowDomaticNumber 3
          ≤ (pathGraph n).middleGraph.minDegree + 3 :=
            (pathGraph n).middleGraph.rainbowDomaticNumber_le_minDegree_add (by decide)
      _ = 1 + 3 := by rw [minDegree_middleGraph_pathGraph (by omega)]
      _ = 4 := rfl
  · exact le_rainbowDomaticNumber_of_indexed (pathEvenDomFamily n)
      (isRainbowDomFun_pathEvenDomFamily hn heven)
      (injective_pathEvenDomFamily (by omega))
      (fun x ↦ (sum_card_pathEvenDomFamily n x).le)

end EvenPath

/-! ### 3. Cycle Graph Parameterization, Rotation, and Domination Lower Bound -/

section CycleUpper

private theorem val_add_one_fin {n : ℕ} [NeZero n] (hn : 2 ≤ n) (u : Fin n) :
    (u + 1).1 = if u.1 + 1 < n then u.1 + 1 else 0 := by
  have hu : u.1 < n := u.2
  have h1 : (1 : Fin n).1 = 1 := Fin.val_one_of_two_le hn
  rw [Fin.val_add, h1]
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · have heq : u.1 + 1 = n := by omega
    rw [heq, Nat.mod_self]

/-- Canonical edge `{i, i + 1}` of `cycleGraph n` for `3 ≤ n` and `i : Fin n`. -/
private def cycleEdge {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) : (cycleGraph n).edgeSet :=
  ⟨s(i, i + 1), TauCeti.cycleGraph_adj_add_one hn i⟩

@[simp]
private theorem mem_cycleEdge_iff {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i v : Fin n) :
    v ∈ (cycleEdge hn i : Sym2 (Fin n)) ↔ v = i ∨ v = i + 1 := by
  simp [cycleEdge]

private theorem cycleEdge_inj {n : ℕ} [NeZero n] (hn : 3 ≤ n) {i j : Fin n}
    (heq : cycleEdge hn i = cycleEdge hn j) : i = j := by
  have hval : s(i, i + 1) = s(j, j + 1) := by
    simpa [cycleEdge] using congrArg Subtype.val heq
  rw [Sym2.eq_iff] at hval
  rcases hval with ⟨h, _⟩ | ⟨h1, h2⟩
  · exact h
  · have hi_lt : i.1 < n := i.2
    have hj_lt : j.1 < n := j.2
    have hi := congrArg Fin.val h1
    have hj := congrArg Fin.val h2
    rw [val_add_one_fin (by omega)] at hi hj
    split_ifs at hi hj <;> omega

private theorem cycleEdge_surj {n : ℕ} [NeZero n] (hn : 3 ≤ n) (e : (cycleGraph n).edgeSet) :
    ∃ i : Fin n, e = cycleEdge hn i := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with | _ u v =>
  rw [mem_edgeSet] at hs
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hs with rfl | rfl
  · exact ⟨u, Subtype.ext rfl⟩
  · exact ⟨v, Subtype.ext Sym2.eq_swap⟩

/-- Canonical equivalence `Fin n ≃ (cycleGraph n).edgeSet` for `3 ≤ n`. -/
private noncomputable def cycleEdgeEquiv {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    Fin n ≃ (cycleGraph n).edgeSet :=
  Equiv.ofBijective (cycleEdge hn)
    ⟨fun _ _ h ↦ cycleEdge_inj hn h,
      fun e ↦ let ⟨i, hi⟩ := cycleEdge_surj hn e; ⟨i, hi.symm⟩⟩

@[simp]
private theorem cycleEdgeEquiv_apply {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    cycleEdgeEquiv hn i = cycleEdge hn i := rfl

@[simp]
private theorem cycleEdgeEquiv_symm_cycleEdge {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    (cycleEdgeEquiv hn).symm (cycleEdge hn i) = i :=
  (cycleEdgeEquiv hn).symm_apply_apply i

private theorem card_cycleGraph_edgeSet {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    Fintype.card (cycleGraph n).edgeSet = n := by
  rw [← Fintype.card_congr (cycleEdgeEquiv hn), Fintype.card_fin]

private theorem sum_cycleGraph_edgeSet {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {M : Type*} [AddCommMonoid M] (φ : (cycleGraph n).edgeSet → M) :
    ∑ e : (cycleGraph n).edgeSet, φ e = ∑ i : Fin n, φ (cycleEdge hn i) :=
  (Fintype.sum_equiv (cycleEdgeEquiv hn) (fun i ↦ φ (cycleEdge hn i)) φ fun _ ↦ rfl).symm

/-- Cyclic rotation `u ↦ u + a` as an automorphism of `cycleGraph n` (`3 ≤ n`). -/
private def cycleRotIso {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a : Fin n) :
    cycleGraph n ≃g cycleGraph n where
  toFun u := u + a
  invFun u := u - a
  left_inv u := add_sub_cancel_right u a
  right_inv u := sub_add_cancel u a
  map_rel_iff' := by
    have hadj_iff : ∀ x y : Fin n, (cycleGraph n).Adj x y ↔ y = x + 1 ∨ x = y + 1 := by
      intro x y
      refine ⟨TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj, ?_⟩
      rintro (rfl | rfl)
      · exact TauCeti.cycleGraph_adj_add_one hn x
      · exact (TauCeti.cycleGraph_adj_add_one hn y).symm
    intro u v
    dsimp only [Equiv.coe_fn_mk]
    rw [hadj_iff, hadj_iff, add_right_comm u a 1, add_right_comm v a 1]
    simp only [add_left_inj]

/-- If vertex `i` of `cycleGraph n` (`3 ≤ n`) is uncolored, its two incident edges `i - 1` and
`i` carry at least `3` colors in total. -/
private theorem card_cycleEdge_pred_add_ge_of_eq_zero {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n)
    {f : Fin n ⊕ (cycleGraph n).edgeSet → Finset (Fin 3)}
    (hf : IsMiddleRainbowDomFun (cycleGraph n) 3 f)
    (hi : (f (Sum.inl i)).card = 0) :
    3 ≤ (f (Sum.inr (cycleEdge hn (i - 1)))).card +
      (f (Sum.inr (cycleEdge hn i))).card := by
  obtain ⟨hfv, _⟩ := (isMiddleRainbowDomFun_iff _ _ _).mp hf
  have hvi : f (Sum.inl i) = ∅ := Finset.card_eq_zero.mp hi
  have hsub : (Finset.univ : Finset (Fin 3)) ⊆
      f (Sum.inr (cycleEdge hn (i - 1))) ∪ f (Sum.inr (cycleEdge hn i)) := by
    intro c _
    obtain ⟨e, hve, hce⟩ := hfv i hvi c
    obtain ⟨j, rfl⟩ := cycleEdge_surj hn e
    rw [mem_cycleEdge_iff] at hve
    rcases hve with rfl | hij
    · exact Finset.mem_union_right _ hce
    · have hj : j = i - 1 := eq_sub_of_add_eq hij.symm
      subst hj
      exact Finset.mem_union_left _ hce
  calc
    3 = (Finset.univ : Finset (Fin 3)).card := (Finset.card_fin 3).symm
    _ ≤ (f (Sum.inr (cycleEdge hn (i - 1))) ∪ f (Sum.inr (cycleEdge hn i))).card :=
        Finset.card_le_card hsub
    _ ≤ (f (Sum.inr (cycleEdge hn (i - 1)))).card + (f (Sum.inr (cycleEdge hn i))).card :=
        Finset.card_union_le _ _

/-- If edge `cycleEdge hn i` (`3 ≤ n`) is uncolored, its incident vertices `i, i + 1` and
adjacent edges `i - 1, i + 1` carry at least `3` colors in total. -/
private theorem card_cycleEdge_dom_ge_of_eq_zero {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n)
    {f : Fin n ⊕ (cycleGraph n).edgeSet → Finset (Fin 3)}
    (hf : IsMiddleRainbowDomFun (cycleGraph n) 3 f)
    (hi : (f (Sum.inr (cycleEdge hn i))).card = 0) :
    3 ≤ (f (Sum.inl i)).card + (f (Sum.inl (i + 1))).card +
      (f (Sum.inr (cycleEdge hn (i - 1)))).card +
      (f (Sum.inr (cycleEdge hn (i + 1)))).card := by
  obtain ⟨_, hfe⟩ := (isMiddleRainbowDomFun_iff _ _ _).mp hf
  have hei : f (Sum.inr (cycleEdge hn i)) = ∅ := Finset.card_eq_zero.mp hi
  have hsub : (Finset.univ : Finset (Fin 3)) ⊆
      (f (Sum.inl i) ∪ f (Sum.inl (i + 1))) ∪
        (f (Sum.inr (cycleEdge hn (i - 1))) ∪ f (Sum.inr (cycleEdge hn (i + 1)))) := by
    intro c _
    rcases hfe (cycleEdge hn i) hei c with
      ⟨v, hve, hcv⟩ | ⟨e', hne, ⟨v, hv1, hv2⟩, hce'⟩
    · rw [mem_cycleEdge_iff] at hve
      rcases hve with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hcv)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hcv)
    · obtain ⟨j, rfl⟩ := cycleEdge_surj hn e'
      have hj_ne : j ≠ i := fun h ↦ hne (congrArg (cycleEdge hn) h)
      rw [mem_cycleEdge_iff] at hv1 hv2
      rcases hv1 with hv1 | hv1 <;> rw [hv1] at hv2 <;> rcases hv2 with h2 | h2
      · exact absurd h2.symm hj_ne
      · have hj : j = i - 1 := eq_sub_of_add_eq h2.symm
        subst hj
        exact Finset.mem_union_right _ (Finset.mem_union_left _ hce')
      · subst h2
        exact Finset.mem_union_right _ (Finset.mem_union_right _ hce')
      · exact absurd (add_right_cancel h2).symm hj_ne
  calc
    3 = (Finset.univ : Finset (Fin 3)).card := (Finset.card_fin 3).symm
    _ ≤ ((f (Sum.inl i) ∪ f (Sum.inl (i + 1))) ∪
          (f (Sum.inr (cycleEdge hn (i - 1))) ∪ f (Sum.inr (cycleEdge hn (i + 1))))).card :=
        Finset.card_le_card hsub
    _ ≤ (f (Sum.inl i) ∪ f (Sum.inl (i + 1))).card +
          (f (Sum.inr (cycleEdge hn (i - 1))) ∪ f (Sum.inr (cycleEdge hn (i + 1)))).card :=
        Finset.card_union_le _ _
    _ ≤ ((f (Sum.inl i)).card + (f (Sum.inl (i + 1))).card) +
          ((f (Sum.inr (cycleEdge hn (i - 1)))).card +
            (f (Sum.inr (cycleEdge hn (i + 1)))).card) :=
        Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
    _ = (f (Sum.inl i)).card + (f (Sum.inl (i + 1))).card +
          (f (Sum.inr (cycleEdge hn (i - 1)))).card +
          (f (Sum.inr (cycleEdge hn (i + 1)))).card := by omega

/-- On `cycleGraph 5`, every middle $3$-rainbow dominating function has weight at least `7`. -/
private theorem seven_le_weight_cycleGraph_five
    {f : Fin 5 ⊕ (cycleGraph 5).edgeSet → Finset (Fin 3)}
    (hf : IsMiddleRainbowDomFun (cycleGraph 5) 3 f) :
    7 ≤ middleRainbowDomWeight f := by
  have hn3 : 3 ≤ 5 := by decide
  rw [middleRainbowDomWeight_eq_add, sum_cycleGraph_edgeSet hn3]
  simp only [Fin.sum_univ_five]
  have hv0 := card_cycleEdge_pred_add_ge_of_eq_zero hn3 0 hf
  have hv1 := card_cycleEdge_pred_add_ge_of_eq_zero hn3 1 hf
  have hv2 := card_cycleEdge_pred_add_ge_of_eq_zero hn3 2 hf
  have hv3 := card_cycleEdge_pred_add_ge_of_eq_zero hn3 3 hf
  have hv4 := card_cycleEdge_pred_add_ge_of_eq_zero hn3 4 hf
  have he0 := card_cycleEdge_dom_ge_of_eq_zero hn3 0 hf
  have he1 := card_cycleEdge_dom_ge_of_eq_zero hn3 1 hf
  have he2 := card_cycleEdge_dom_ge_of_eq_zero hn3 2 hf
  have he3 := card_cycleEdge_dom_ge_of_eq_zero hn3 3 hf
  have he4 := card_cycleEdge_dom_ge_of_eq_zero hn3 4 hf
  have idx : ((0 : Fin 5) - 1 = 4) ∧ ((1 : Fin 5) - 1 = 0) ∧ ((2 : Fin 5) - 1 = 1) ∧
      ((3 : Fin 5) - 1 = 2) ∧ ((4 : Fin 5) - 1 = 3) ∧ ((0 : Fin 5) + 1 = 1) ∧
      ((1 : Fin 5) + 1 = 2) ∧ ((2 : Fin 5) + 1 = 3) ∧ ((3 : Fin 5) + 1 = 4) ∧
      ((4 : Fin 5) + 1 = 0) := by decide
  rcases idx with ⟨hm0, hm1, hm2, hm3, hm4, hp0, hp1, hp2, hp3, hp4⟩
  rw [hm0] at hv0 he0
  rw [hm1] at hv1 he1
  rw [hm2] at hv2 he2
  rw [hm3] at hv3 he3
  rw [hm4] at hv4 he4
  rw [hp0] at he0
  rw [hp1] at he1
  rw [hp2] at he2
  rw [hp3] at he3
  rw [hp4] at he4
  omega

/-- Cutting vertex `0` of `cycleGraph n` (`4 ≤ n`) and merging its two incident cycle edges into
vertices `1` and `n - 1` produces a middle $3$-rainbow dominating function `g` on
`pathGraph (n - 1)` with `ω(g) + |f(0)| ≤ ω(f)`. -/
private theorem exists_cut_zero_cycleGraph {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    [Fintype (pathGraph (n - 1)).edgeSet]
    {f : Fin n ⊕ (cycleGraph n).edgeSet → Finset (Fin 3)}
    (hf : IsMiddleRainbowDomFun (cycleGraph n) 3 f) :
    ∃ g : Fin (n - 1) ⊕ (pathGraph (n - 1)).edgeSet → Finset (Fin 3),
      IsMiddleRainbowDomFun (pathGraph (n - 1)) 3 g ∧
        middleRainbowDomWeight g + (f (Sum.inl ⟨0, by omega⟩)).card ≤
          middleRainbowDomWeight f := by
  have hn3 : 3 ≤ n := by omega
  obtain ⟨hf_vert, hf_edge⟩ := (isMiddleRainbowDomFun_iff _ _ _).mp hf
  let g : Fin (n - 1) ⊕ (pathGraph (n - 1)).edgeSet → Finset (Fin 3) := fun
    | Sum.inl u =>
        if u.1 = 0 then
          f (Sum.inl ⟨1, by omega⟩) ∪ f (Sum.inr (cycleEdge hn3 ⟨0, by omega⟩))
        else if u.1 = n - 2 then
          f (Sum.inl ⟨n - 1, by omega⟩) ∪ f (Sum.inr (cycleEdge hn3 ⟨n - 1, by omega⟩))
        else
          f (Sum.inl ⟨u.1 + 1, by omega⟩)
    | Sum.inr ep =>
        f (Sum.inr (cycleEdge hn3 ⟨pathEdgeIdx ep + 1, by
          have := pathEdgeIdx_lt ep; omega⟩))
  have hsub_inl : ∀ u : Fin (n - 1), f (Sum.inl ⟨u.1 + 1, by omega⟩) ⊆ g (Sum.inl u) := by
    intro u
    dsimp only [g]
    split_ifs with h0 hn2
    · have heq : (⟨u.1 + 1, by omega⟩ : Fin n) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq]
      exact Finset.subset_union_left
    · have heq : (⟨u.1 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq]
      exact Finset.subset_union_left
    · exact Subset.rfl
  refine ⟨g, ?_, ?_⟩
  · rw [isMiddleRainbowDomFun_iff]
    refine ⟨fun u hu c ↦ ?_, fun ep hep c ↦ ?_⟩
    · have hfu : f (Sum.inl ⟨u.1 + 1, by omega⟩) = ∅ :=
        Finset.subset_empty.mp (hu ▸ hsub_inl u)
      obtain ⟨ec, hvec, hcec⟩ := hf_vert ⟨u.1 + 1, by omega⟩ hfu c
      obtain ⟨k, rfl⟩ := cycleEdge_surj hn3 ec
      rw [mem_cycleEdge_iff] at hvec
      have hk_lt : k.1 < n := k.2
      have hu_lt : u.1 < n - 1 := u.2
      have hk_or : k.1 = u.1 ∨ k.1 = u.1 + 1 := by
        rcases hvec with hk | hk
        · have hk' := congrArg Fin.val hk
          dsimp at hk'
          exact Or.inr hk'.symm
        · have hk' := congrArg Fin.val hk
          dsimp at hk'
          rw [val_add_one_fin (by omega)] at hk'
          split_ifs at hk'; omega
      have hn0 : 0 < n := by omega
      have hn1 : n - 1 < n := by omega
      by_cases hk0 : k.1 = 0
      · have hu0 : u.1 = 0 := by omega
        have hk_eq : k = ⟨0, hn0⟩ := Fin.ext hk0
        subst hk_eq
        dsimp only [g] at hu
        simp only [hu0, ↓reduceIte, Finset.union_eq_empty] at hu
        exact absurd (hu.2 ▸ hcec) (Finset.notMem_empty c)
      · by_cases hkn1 : k.1 = n - 1
        · have hun2 : u.1 = n - 2 := by omega
          have hn2_ne0 : n - 2 ≠ 0 := by omega
          have hk_eq : k = ⟨n - 1, hn1⟩ := Fin.ext hkn1
          subst hk_eq
          dsimp only [g] at hu
          simp only [hun2, hn2_ne0, ↓reduceIte, Finset.union_eq_empty] at hu
          exact absurd (hu.2 ▸ hcec) (Finset.notMem_empty c)
        · let ep := pathEdge (n - 1) (k.1 - 1) (by omega)
          refine ⟨ep, ?_, ?_⟩
          · simp only [ep, mem_pathEdge_iff]; omega
          · dsimp only [g]
            have hk_eq : (⟨pathEdgeIdx ep + 1, by have := pathEdgeIdx_lt ep; omega⟩ : Fin n) =
                k := by
              apply Fin.ext
              dsimp only [ep]
              rw [pathEdgeIdx_pathEdge]
              omega
            rwa [hk_eq]
    · obtain ⟨j, hj, rfl⟩ := pathEdge_surj ep
      dsimp only [g] at hep
      have hj_eq : (⟨pathEdgeIdx (pathEdge (n - 1) j hj) + 1,
          by have := pathEdgeIdx_lt (pathEdge (n - 1) j hj); omega⟩ : Fin n) =
          ⟨j + 1, by omega⟩ := by
        apply Fin.ext
        dsimp only
        rw [pathEdgeIdx_pathEdge]
      rw [hj_eq] at hep
      let ec := cycleEdge hn3 ⟨j + 1, by omega⟩
      rcases hf_edge ec hep c with
        ⟨w, hwec, hcw⟩ | ⟨ec', hne, ⟨w, hw1, hw2⟩, hcec'⟩
      · rw [mem_cycleEdge_iff] at hwec
        have hw_or : w.1 = j + 1 ∨ w.1 = j + 2 := by
          rcases hwec with rfl | rfl
          · exact Or.inl rfl
          · right
            rw [val_add_one_fin (by omega)]
            simp [show j + 1 + 1 < n by omega]
        let u : Fin (n - 1) := ⟨w.1 - 1, by omega⟩
        refine Or.inl ⟨u, ?_, ?_⟩
        · simp only [mem_pathEdge_iff, u]; omega
        · have hw_eq : (⟨u.1 + 1, by omega⟩ : Fin n) = w := Fin.ext (by dsimp [u]; omega)
          exact hsub_inl u (hw_eq.symm ▸ hcw)
      · obtain ⟨k, rfl⟩ := cycleEdge_surj hn3 ec'
        have hk_lt : k.1 < n := k.2
        have hk_ne : k.1 ≠ j + 1 := fun h ↦ hne (congrArg (cycleEdge hn3) (Fin.ext h))
        rw [mem_cycleEdge_iff] at hw1 hw2
        have hw_or : w.1 = j + 1 ∨ w.1 = j + 2 := by
          rcases hw1 with rfl | rfl
          · exact Or.inl rfl
          · right
            rw [val_add_one_fin (by omega)]
            simp [show j + 1 + 1 < n by omega]
        have hk_rel : k.1 = w.1 ∨ (if k.1 + 1 < n then k.1 + 1 else 0) = w.1 := by
          rcases hw2 with rfl | rfl
          · exact Or.inl rfl
          · right
            exact (val_add_one_fin (by omega) k).symm
        have hn0 : 0 < n := by omega
        have hn1 : n - 1 < n := by omega
        by_cases hk0 : k.1 = 0
        · have hj0 : j = 0 := by split_ifs at hk_rel <;> omega
          subst hj0
          have hk_eq : k = ⟨0, hn0⟩ := Fin.ext hk0
          subst hk_eq
          refine Or.inl ⟨⟨0, by omega⟩, by simp, ?_⟩
          dsimp only [g]
          simp only [↓reduceIte]
          exact Finset.mem_union_right _ hcec'
        · by_cases hkn1 : k.1 = n - 1
          · have hjn3 : j = n - 3 := by split_ifs at hk_rel <;> omega
            have hn2_ne0 : n - 2 ≠ 0 := by omega
            have hk_eq : k = ⟨n - 1, hn1⟩ := Fin.ext hkn1
            subst hk_eq
            refine Or.inl ⟨⟨n - 2, by omega⟩, ?_, ?_⟩
            · simp only [mem_pathEdge_iff]; omega
            · dsimp only [g]
              simp only [hn2_ne0, ↓reduceIte]
              exact Finset.mem_union_right _ hcec'
          · have hkw : k.1 = w.1 ∨ k.1 + 1 = w.1 := by split_ifs at hk_rel <;> omega
            have hk_adj : k.1 = j ∨ k.1 = j + 2 := by omega
            let ep' := pathEdge (n - 1) (k.1 - 1) (by omega)
            have hep'_ne : ep' ≠ pathEdge (n - 1) j hj := fun h ↦ by
              have := pathEdge_inj _ _ h; omega
            let u : Fin (n - 1) := ⟨w.1 - 1, by omega⟩
            refine Or.inr ⟨ep', hep'_ne, ⟨u, ?_, ?_⟩, ?_⟩
            · simp only [mem_pathEdge_iff, u]; omega
            · simp only [ep', mem_pathEdge_iff, u]; omega
            · dsimp only [g]
              have hk_eq : (⟨pathEdgeIdx ep' + 1, by have := pathEdgeIdx_lt ep'; omega⟩ :
                  Fin n) = k := by
                apply Fin.ext
                dsimp only [ep']
                rw [pathEdgeIdx_pathEdge]
                omega
              rwa [hk_eq]
  · rw [middleRainbowDomWeight_eq_add, middleRainbowDomWeight_eq_add,
      sum_pathGraph_edgeSet, sum_cycleGraph_edgeSet hn3]
    let u₀ : Fin (n - 1) := ⟨0, by omega⟩
    let u₁ : Fin (n - 1) := ⟨n - 2, by omega⟩
    have hv_le : ∑ u : Fin (n - 1), (g (Sum.inl u)).card ≤
        (∑ u : Fin (n - 1), (f (Sum.inl ⟨u.1 + 1, by omega⟩)).card) +
          (f (Sum.inr (cycleEdge hn3 ⟨0, by omega⟩))).card +
          (f (Sum.inr (cycleEdge hn3 ⟨n - 1, by omega⟩))).card := by
      have hpt : ∀ u : Fin (n - 1), (g (Sum.inl u)).card ≤
          (f (Sum.inl ⟨u.1 + 1, by omega⟩)).card +
            (if u = u₀ then (f (Sum.inr (cycleEdge hn3 ⟨0, by omega⟩))).card else 0) +
            (if u = u₁ then (f (Sum.inr (cycleEdge hn3 ⟨n - 1, by omega⟩))).card else 0) := by
        intro u
        by_cases hu0 : u = u₀
        · subst hu0
          have hne : u₀ ≠ u₁ := fun h ↦ by
            have := congrArg Fin.val h; dsimp [u₀, u₁] at this; omega
          simp only [hne, ↓reduceIte, Nat.add_zero]
          dsimp only [g, u₀]
          simp only [↓reduceIte, Nat.zero_add]
          exact Finset.card_union_le _ _
        · by_cases hu1 : u = u₁
          · subst hu1
            have hn2_ne0 : n - 2 ≠ 0 := by omega
            simp only [hu0, ↓reduceIte, Nat.add_zero]
            dsimp only [g, u₁]
            simp only [hn2_ne0, ↓reduceIte]
            have heq : (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [heq]
            exact Finset.card_union_le _ _
          · have hu0_val : u.1 ≠ 0 := fun h ↦ hu0 (Fin.ext h)
            have hu1_val : u.1 ≠ n - 2 := fun h ↦ hu1 (Fin.ext h)
            simp only [hu0, hu1, ↓reduceIte, Nat.add_zero]
            dsimp only [g]
            simp only [hu0_val, hu1_val, ↓reduceIte]
            exact le_rfl
      calc
        ∑ u : Fin (n - 1), (g (Sum.inl u)).card
            ≤ ∑ u : Fin (n - 1), ((f (Sum.inl ⟨u.1 + 1, by omega⟩)).card +
                (if u = u₀ then (f (Sum.inr (cycleEdge hn3 ⟨0, by omega⟩))).card else 0) +
                (if u = u₁ then
                  (f (Sum.inr (cycleEdge hn3 ⟨n - 1, by omega⟩))).card else 0)) :=
              Finset.sum_le_sum fun u _ ↦ hpt u
        _ = (∑ u : Fin (n - 1), (f (Sum.inl ⟨u.1 + 1, by omega⟩)).card) +
              (f (Sum.inr (cycleEdge hn3 ⟨0, by omega⟩))).card +
              (f (Sum.inr (cycleEdge hn3 ⟨n - 1, by omega⟩))).card := by
              simp [Finset.sum_add_distrib]
    have he_eq : ∑ j : Fin (n - 1 - 1),
          (g (Sum.inr (pathEdge (n - 1) j.1 (by omega)))).card =
        ∑ j : Fin (n - 2), (f (Sum.inr (cycleEdge hn3 ⟨j.1 + 1, by omega⟩))).card := by
      refine Fintype.sum_equiv (finCongr (by omega)) _ _ fun j ↦ ?_
      dsimp only [g]
      congr 4
      apply Fin.ext
      dsimp only [finCongr_apply, Fin.val_cast]
      rw [pathEdgeIdx_pathEdge]
      rfl
    have hfv_split : ∑ v : Fin n, (f (Sum.inl v)).card =
        (f (Sum.inl ⟨0, by omega⟩)).card +
          ∑ u : Fin (n - 1), (f (Sum.inl ⟨u.1 + 1, by omega⟩)).card := by
      let φ : ℕ → ℕ := fun i ↦ if hi : i < n then (f (Sum.inl ⟨i, hi⟩)).card else 0
      calc
        ∑ v : Fin n, (f (Sum.inl v)).card = ∑ v : Fin n, φ v.1 :=
            Finset.sum_congr rfl fun v _ ↦ by simp [φ, v.2]
        _ = ∑ i ∈ Finset.range n, φ i := Fin.sum_univ_eq_sum_range φ n
        _ = ∑ i ∈ Finset.range ((n - 1) + 1), φ i :=
            congrArg (fun m ↦ ∑ i ∈ Finset.range m, φ i) (by omega)
        _ = (∑ i ∈ Finset.range (n - 1), φ (i + 1)) + φ 0 := Finset.sum_range_succ' φ (n - 1)
        _ = φ 0 + ∑ u : Fin (n - 1), φ (u.1 + 1) := by
            rw [Nat.add_comm, ← Fin.sum_univ_eq_sum_range (fun i ↦ φ (i + 1)) (n - 1)]
        _ = (f (Sum.inl ⟨0, by omega⟩)).card +
              ∑ u : Fin (n - 1), (f (Sum.inl ⟨u.1 + 1, by omega⟩)).card := by
            congr 1
            · simp [φ, show 0 < n by omega]
            · exact Finset.sum_congr rfl fun u _ ↦ by simp [φ, show u.1 + 1 < n by omega]
    have hfe_split : ∑ k : Fin n, (f (Sum.inr (cycleEdge hn3 k))).card =
        (f (Sum.inr (cycleEdge hn3 ⟨0, by omega⟩))).card +
          (∑ j : Fin (n - 2), (f (Sum.inr (cycleEdge hn3 ⟨j.1 + 1, by omega⟩))).card) +
          (f (Sum.inr (cycleEdge hn3 ⟨n - 1, by omega⟩))).card := by
      let ψ : ℕ → ℕ := fun i ↦
        if hi : i < n then (f (Sum.inr (cycleEdge hn3 ⟨i, hi⟩))).card else 0
      calc
        ∑ k : Fin n, (f (Sum.inr (cycleEdge hn3 k))).card = ∑ k : Fin n, ψ k.1 :=
            Finset.sum_congr rfl fun k _ ↦ by simp [ψ, k.2]
        _ = ∑ i ∈ Finset.range n, ψ i := Fin.sum_univ_eq_sum_range ψ n
        _ = ∑ i ∈ Finset.range ((n - 2) + 1 + 1), ψ i :=
            congrArg (fun m ↦ ∑ i ∈ Finset.range m, ψ i) (by omega)
        _ = (∑ i ∈ Finset.range ((n - 2) + 1), ψ i) + ψ ((n - 2) + 1) :=
            Finset.sum_range_succ ψ ((n - 2) + 1)
        _ = ((∑ i ∈ Finset.range (n - 2), ψ (i + 1)) + ψ 0) + ψ ((n - 2) + 1) := by
            rw [Finset.sum_range_succ' ψ (n - 2)]
        _ = ψ 0 + (∑ j : Fin (n - 2), ψ (j.1 + 1)) + ψ ((n - 2) + 1) := by
            rw [← Fin.sum_univ_eq_sum_range (fun i ↦ ψ (i + 1)) (n - 2)]
            omega
        _ = (f (Sum.inr (cycleEdge hn3 ⟨0, by omega⟩))).card +
              (∑ j : Fin (n - 2), (f (Sum.inr (cycleEdge hn3 ⟨j.1 + 1, by omega⟩))).card) +
              (f (Sum.inr (cycleEdge hn3 ⟨n - 1, by omega⟩))).card := by
            have hn21 : (n - 2) + 1 = n - 1 := by omega
            rw [hn21]
            congr 2
            · simp [ψ, show 0 < n by omega]
            · exact Finset.sum_congr rfl fun j _ ↦ by simp [ψ, show j.1 + 1 < n by omega]
            · simp [ψ, show n - 1 < n by omega]
    omega

/-- Strict inequality `6n < 5 \gamma_{r3}^\star(C_n)` for all `n ≥ 4`, giving
`d_{r3}(M(C_n)) ≤ 4` from Theorem `upb`. -/
private theorem six_mul_lt_five_mul_middleRainbowDomNumber_cycleGraph {n : ℕ} (hn : 4 ≤ n) :
    6 * n < 5 * middleRainbowDomNumber (cycleGraph n) 3 := by
  classical
  let _ : Fintype (pathGraph (n - 1)).edgeSet := Fintype.ofFinite _
  obtain ⟨f, hf, hw⟩ := exists_isMiddleRainbowDomFun_weight_eq (cycleGraph n) 3
  rw [← hw]
  by_cases hn5 : n = 5
  · subst hn5
    have h7 := seven_le_weight_cycleGraph_five hf
    omega
  · have : NeZero n := ⟨by omega⟩
    have hn3 : 3 ≤ n := by omega
    by_cases hall : ∀ v : Fin n, (f (Sum.inl v)).card = 0
    · have hsum_edges : 3 * n ≤ 2 * ∑ i : Fin n, (f (Sum.inr (cycleEdge hn3 i))).card := by
        have h1 : ∑ _i : Fin n, 3 ≤
            ∑ i : Fin n, ((f (Sum.inr (cycleEdge hn3 (i - 1)))).card +
              (f (Sum.inr (cycleEdge hn3 i))).card) :=
          Finset.sum_le_sum fun i _ ↦ card_cycleEdge_pred_add_ge_of_eq_zero hn3 i hf (hall i)
        have hshift : ∑ i : Fin n, (f (Sum.inr (cycleEdge hn3 (i - 1)))).card =
            ∑ i : Fin n, (f (Sum.inr (cycleEdge hn3 i))).card := by
          simpa using Equiv.sum_comp (Equiv.subRight (1 : Fin n))
            (fun i ↦ (f (Sum.inr (cycleEdge hn3 i))).card)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          Finset.sum_add_distrib, hshift] at h1
        omega
      have hw_edges : middleRainbowDomWeight f =
          ∑ i : Fin n, (f (Sum.inr (cycleEdge hn3 i))).card := by
        rw [middleRainbowDomWeight_eq_add, sum_cycleGraph_edgeSet hn3]
        have hv0 : ∑ v : Fin n, (f (Sum.inl v)).card = 0 :=
          Finset.sum_eq_zero fun v _ ↦ hall v
        omega
      omega
    · push Not at hall
      obtain ⟨v₀, hv₀⟩ := hall
      let iso := cycleRotIso hn3 v₀
      let f' : Fin n ⊕ (cycleGraph n).edgeSet → Finset (Fin 3) :=
        f ∘ iso.symm.middleGraph.symm
      have hf' : IsMiddleRainbowDomFun (cycleGraph n) 3 f' :=
        (Iso.isMiddleRainbowDomFun_iff iso.symm 3 f).mpr hf
      have hwf' : middleRainbowDomWeight f' = middleRainbowDomWeight f := by
        rw [middleRainbowDomWeight_eq_rainbowDomWeight,
          middleRainbowDomWeight_eq_rainbowDomWeight]
        exact iso.symm.middleGraph.rainbowDomWeight_comp_symm f
      have hf'0 : 1 ≤ (f' (Sum.inl ⟨0, by omega⟩)).card := by
        have heq : iso.symm.middleGraph.symm (Sum.inl ⟨0, by omega⟩) = Sum.inl v₀ := by
          simp only [Iso.middleGraph_symm_apply_inl]
          change Sum.inl ((⟨0, by omega⟩ : Fin n) + v₀) = Sum.inl v₀
          congr 1
          exact zero_add v₀
        change 1 ≤ (f (iso.symm.middleGraph.symm (Sum.inl ⟨0, by omega⟩))).card
        rw [heq]
        omega
      obtain ⟨g, hg, hgw⟩ := exists_cut_zero_cycleGraph hn hf'
      have hg_lb : middleRainbowDomNumber (pathGraph (n - 1)) 3 ≤ middleRainbowDomWeight g :=
        middleRainbowDomNumber_le_of_isMiddleRainbowDomFun hg
      have hpath :=
        four_mul_le_three_mul_middleRainbowDomNumber_pathGraph_add_one (n := n - 1) (by omega)
      omega

end CycleUpper

/-! ### 4. Cycle Graph Lower-Bound Constructions and Proposition `dr3:cycle1` -/

section CycleMain

/-- Embedding of `M(P_m)` (`m ≤ n`, `3 ≤ n`) into `M(C_n)` mapping vertex `u` to `u` and
`pathEdge m j hj` to `cycleEdge hn ⟨j, _⟩`. -/
private def castPathToCycleMiddle {m n : ℕ} [NeZero n] (hn : 3 ≤ n) (hmn : m ≤ n) :
    Fin m ⊕ (pathGraph m).edgeSet → Fin n ⊕ (cycleGraph n).edgeSet
  | Sum.inl u => Sum.inl ⟨u.1, Nat.lt_of_lt_of_le u.2 hmn⟩
  | Sum.inr e => Sum.inr (cycleEdge hn ⟨pathEdgeIdx e, by
      have := pathEdgeIdx_lt e; omega⟩)

private theorem castPathToCycleMiddle_adj {m n : ℕ} [NeZero n] (hn : 3 ≤ n) (hmn : m ≤ n)
    {y z : Fin m ⊕ (pathGraph m).edgeSet}
    (hadj : (pathGraph m).middleGraph.Adj y z) :
    (cycleGraph n).middleGraph.Adj (castPathToCycleMiddle hn hmn y)
      (castPathToCycleMiddle hn hmn z) := by
  have mem_edge : ∀ (u : Fin m) (e : (pathGraph m).edgeSet),
      u ∈ (e : Sym2 (Fin m)) →
        (⟨u.1, Nat.lt_of_lt_of_le u.2 hmn⟩ : Fin n) ∈
          (cycleEdge hn ⟨pathEdgeIdx e, by have := pathEdgeIdx_lt e; omega⟩ : Sym2 (Fin n)) := by
    intro u e hue
    obtain ⟨j, hj, rfl⟩ := pathEdge_surj e
    simp only [mem_pathEdge_iff] at hue
    simp only [pathEdgeIdx_pathEdge, mem_cycleEdge_iff]
    rcases hue with hu | hu
    · exact Or.inl (Fin.ext hu)
    · right
      apply Fin.ext
      dsimp only
      rw [val_add_one_fin (by omega)]
      simp [hu, show j + 1 < n by omega]
  cases y with
  | inl u =>
    cases z with
    | inl v => exact False.elim ((middleGraph_adj_inl_inl _ _ _).mp hadj)
    | inr e =>
      exact (middleGraph_adj_inl_inr _ _ _).mpr
        (mem_edge u e ((middleGraph_adj_inl_inr _ _ _).mp hadj))
  | inr e₁ =>
    cases z with
    | inl v =>
      exact (middleGraph_adj_inr_inl _ _ _).mpr
        (mem_edge v e₁ ((middleGraph_adj_inr_inl _ _ _).mp hadj))
    | inr e₂ =>
      obtain ⟨hne, u, hu₁, hu₂⟩ := (middleGraph_adj_inr_inr _ _ _).mp hadj
      refine (middleGraph_adj_inr_inr _ _ _).mpr ⟨?_,
        ⟨u.1, Nat.lt_of_lt_of_le u.2 hmn⟩, mem_edge u e₁ hu₁, mem_edge u e₂ hu₂⟩
      intro heq
      have hidx := congrArg Fin.val (cycleEdge_inj hn heq)
      dsimp only at hidx
      obtain ⟨j₁, hj₁, rfl⟩ := pathEdge_surj e₁
      obtain ⟨j₂, hj₂, rfl⟩ := pathEdge_surj e₂
      simp only [pathEdgeIdx_pathEdge] at hidx
      exact hne (pathEdge_congr hj₁ hj₂ hidx)

/-- Generic domination transfer along `castPathToCycleMiddle`: if `f` dominates `M(P_m)` and
`g` agrees with `f` along `castPathToCycleMiddle`, then every image element `cast y` is
dominated by `g` in `M(C_n)`. -/
private theorem dom_at_castPathToCycleMiddle {m n : ℕ} [NeZero n] (hn : 3 ≤ n) (hmn : m ≤ n)
    {f : Fin m ⊕ (pathGraph m).edgeSet → Finset (Fin 3)}
    {g : Fin n ⊕ (cycleGraph n).edgeSet → Finset (Fin 3)}
    (hf : (pathGraph m).middleGraph.IsRainbowDomFun 3 f)
    (hfg : ∀ y, g (castPathToCycleMiddle hn hmn y) = f y)
    (y : Fin m ⊕ (pathGraph m).edgeSet)
    (hgy : g (castPathToCycleMiddle hn hmn y) = ∅) (c : Fin 3) :
    ∃ z, (cycleGraph n).middleGraph.Adj (castPathToCycleMiddle hn hmn y) z ∧ c ∈ g z := by
  rw [hfg y] at hgy
  obtain ⟨u, hadj, hcu⟩ := hf y hgy c
  exact ⟨castPathToCycleMiddle hn hmn u, castPathToCycleMiddle_adj hn hmn hadj,
    (hfg u).symm ▸ hcu⟩

/-- Case 1 family (`main.tex` lines 1231–1240) on `M(C_n)` for even `n ≥ 4`. -/
private noncomputable def cycleEvenDomFamily {n : ℕ} [NeZero n] (hn : 3 ≤ n) (t : Fin 4) :
    Fin n ⊕ (cycleGraph n).edgeSet → Finset (Fin 3)
  | Sum.inl v => pathEvenDomFamily n t (Sum.inl v)
  | Sum.inr e =>
      let j := ((cycleEdgeEquiv hn).symm e).1
      if hj : j + 1 < n then
        pathEvenDomFamily n t (Sum.inr (pathEdge n j hj))
      else
        if t.1 = 0 then ∅ else {0}

private theorem cycleEvenDomFamily_cast {n : ℕ} [NeZero n] (hn : 3 ≤ n) (t : Fin 4)
    (y : Fin n ⊕ (pathGraph n).edgeSet) :
    cycleEvenDomFamily hn t (castPathToCycleMiddle hn le_rfl y) =
      pathEvenDomFamily n t y := by
  cases y with
  | inl u => rfl
  | inr e =>
    obtain ⟨j, hj, rfl⟩ := pathEdge_surj e
    dsimp only [castPathToCycleMiddle, cycleEvenDomFamily]
    simp only [pathEdgeIdx_pathEdge, cycleEdgeEquiv_symm_cycleEdge, hj, ↓reduceDIte]

private theorem isRainbowDomFun_cycleEvenDomFamily {n : ℕ} [NeZero n] (hn3 : 3 ≤ n)
    (hn : 4 ≤ n) (heven : n % 2 = 0) (t : Fin 4) :
    (cycleGraph n).middleGraph.IsRainbowDomFun 3 (cycleEvenDomFamily hn3 t) := by
  have hf := isRainbowDomFun_pathEvenDomFamily hn heven t
  intro x hx c
  cases x with
  | inl v =>
    exact dom_at_castPathToCycleMiddle hn3 le_rfl hf (cycleEvenDomFamily_cast hn3 t)
      (Sum.inl v) hx c
  | inr e =>
    obtain ⟨k, rfl⟩ := cycleEdge_surj hn3 e
    by_cases hk : k.1 + 1 < n
    · have hcast : Sum.inr (cycleEdge hn3 k) =
          castPathToCycleMiddle hn3 le_rfl (Sum.inr (pathEdge n k.1 hk)) := by
        simp [castPathToCycleMiddle, pathEdgeIdx_pathEdge]
      rw [hcast] at hx ⊢
      exact dom_at_castPathToCycleMiddle hn3 le_rfl hf (cycleEvenDomFamily_cast hn3 t)
        (Sum.inr (pathEdge n k.1 hk)) hx c
    · dsimp only [cycleEvenDomFamily] at hx
      simp only [cycleEdgeEquiv_symm_cycleEdge, hk, ↓reduceDIte] at hx
      by_cases ht0 : t.1 = 0
      · have ht_eq : t = 0 := Fin.ext ht0
        subst ht_eq
        have hk_lt : k.1 < n := k.2
        let e₀ := cycleEdge hn3 ⟨0, by omega⟩
        have hne : cycleEdge hn3 k ≠ e₀ := fun h ↦ by
          have := congrArg Fin.val (cycleEdge_inj hn3 h); dsimp at this; omega
        have hk1 : k + 1 = ⟨0, by omega⟩ := by
          apply Fin.ext
          rw [val_add_one_fin (by omega)]
          simp [hk]
        refine ⟨Sum.inr e₀, (middleGraph_adj_inr_inr _ _ _).mpr
          ⟨hne, ⟨0, by omega⟩, ?_, by simp [e₀]⟩, ?_⟩
        · rw [mem_cycleEdge_iff]; exact Or.inr hk1.symm
        · dsimp only [e₀, cycleEvenDomFamily]
          simp [cycleEdgeEquiv_symm_cycleEdge, show 0 + 1 < n by omega,
            pathEvenDomFamily, pathBaseFun, pathEdgeIdx_pathEdge]
      · simp [ht0] at hx

/-- Case 2 family (`main.tex` lines 1246–1257) on `M(C_n)` for odd `n ≥ 5`. -/
private noncomputable def cycleOddDomFamily {n : ℕ} [NeZero n] (hn : 3 ≤ n) (t : Fin 4) :
    Fin n ⊕ (cycleGraph n).edgeSet → Finset (Fin 3)
  | Sum.inl v =>
      if hv : v.1 < n - 1 then
        pathEvenDomFamily (n - 1) t (Sum.inl ⟨v.1, hv⟩)
      else
        if t.1 = 0 then {0}
        else if t.1 = 1 then {1}
        else if t.1 = 2 then {2}
        else ∅
  | Sum.inr e =>
      let j := ((cycleEdgeEquiv hn).symm e).1
      if hj : j + 1 < n - 1 then
        pathEvenDomFamily (n - 1) t (Sum.inr (pathEdge (n - 1) j hj))
      else if j = n - 2 then
        if t.1 = 1 then {2}
        else if t.1 = 2 then {0}
        else ∅
      else
        if t.1 = 3 then Finset.univ else ∅

private theorem cycleOddDomFamily_cast {n : ℕ} [NeZero n] (hn : 3 ≤ n) (t : Fin 4)
    (y : Fin (n - 1) ⊕ (pathGraph (n - 1)).edgeSet) :
    cycleOddDomFamily hn t (castPathToCycleMiddle hn (Nat.sub_le n 1) y) =
      pathEvenDomFamily (n - 1) t y := by
  cases y with
  | inl u =>
    dsimp only [castPathToCycleMiddle, cycleOddDomFamily]
    simp [u.2]
  | inr e =>
    obtain ⟨j, hj, rfl⟩ := pathEdge_surj e
    dsimp only [castPathToCycleMiddle, cycleOddDomFamily]
    simp only [pathEdgeIdx_pathEdge, cycleEdgeEquiv_symm_cycleEdge, hj, ↓reduceDIte]

private theorem isRainbowDomFun_cycleOddDomFamily {n : ℕ} [NeZero n] (hn3 : 3 ≤ n)
    (hn : 5 ≤ n) (hodd : n % 2 = 1) (t : Fin 4) :
    (cycleGraph n).middleGraph.IsRainbowDomFun 3 (cycleOddDomFamily hn3 t) := by
  have hm4 : 4 ≤ n - 1 := by omega
  have hmev : (n - 1) % 2 = 0 := by omega
  have hn1 : n - 1 < n := by omega
  have hn2 : n - 2 < n := by omega
  have hf := isRainbowDomFun_pathEvenDomFamily hm4 hmev t
  let e_last := cycleEdge hn3 ⟨n - 1, hn1⟩
  have he_last_succ : (⟨n - 1, hn1⟩ : Fin n) + 1 = ⟨0, by omega⟩ := by
    apply Fin.ext
    rw [val_add_one_fin (by omega)]
    simp [show ¬ (n - 1 + 1 < n) by omega]
  have he_pen_succ : (⟨n - 2, hn2⟩ : Fin n) + 1 = ⟨n - 1, hn1⟩ := by
    apply Fin.ext
    rw [val_add_one_fin (by omega)]
    simp only [show n - 2 + 1 < n by omega, ↓reduceIte]
    omega
  intro x hx c
  cases x with
  | inl v =>
    by_cases hv : v.1 < n - 1
    · have hcast : (Sum.inl v : Fin n ⊕ (cycleGraph n).edgeSet) =
          castPathToCycleMiddle hn3 (Nat.sub_le n 1) (Sum.inl ⟨v.1, hv⟩) := rfl
      rw [hcast] at hx ⊢
      exact dom_at_castPathToCycleMiddle hn3 (Nat.sub_le n 1) hf
        (cycleOddDomFamily_cast hn3 t) (Sum.inl ⟨v.1, hv⟩) hx c
    · have hv_lt : v.1 < n := v.2
      have hv_eq : v = ⟨n - 1, hn1⟩ := Fin.ext (by dsimp; omega)
      subst hv_eq
      dsimp only [cycleOddDomFamily] at hx
      simp only [lt_self_iff_false, ↓reduceDIte] at hx
      fin_cases t
      · simp at hx
      · simp at hx
      · simp at hx
      · refine ⟨Sum.inr e_last, (middleGraph_adj_inl_inr _ _ _).mpr (by simp [e_last]), ?_⟩
        dsimp only [e_last, cycleOddDomFamily]
        simp [cycleEdgeEquiv_symm_cycleEdge, show ¬ (n - 1 + 1 < n - 1) by omega,
          show n - 1 ≠ n - 2 by omega]
  | inr e =>
    obtain ⟨k, rfl⟩ := cycleEdge_surj hn3 e
    by_cases hk : k.1 + 1 < n - 1
    · have hcast : Sum.inr (cycleEdge hn3 k) =
          castPathToCycleMiddle hn3 (Nat.sub_le n 1) (Sum.inr (pathEdge (n - 1) k.1 hk)) := by
        simp [castPathToCycleMiddle, pathEdgeIdx_pathEdge]
      rw [hcast] at hx ⊢
      exact dom_at_castPathToCycleMiddle hn3 (Nat.sub_le n 1) hf
        (cycleOddDomFamily_cast hn3 t) (Sum.inr (pathEdge (n - 1) k.1 hk)) hx c
    · by_cases hkn2 : k.1 = n - 2
      · have hk_eq : k = ⟨n - 2, hn2⟩ := Fin.ext hkn2
        subst hk_eq
        dsimp only [cycleOddDomFamily] at hx
        simp only [cycleEdgeEquiv_symm_cycleEdge, show ¬ (n - 2 + 1 < n - 1) by omega,
          ↓reduceDIte, ↓reduceIte] at hx
        fin_cases t
        · let e_prev := cycleEdge hn3 ⟨n - 3, by omega⟩
          have hne : cycleEdge hn3 ⟨n - 2, hn2⟩ ≠ e_prev := fun h ↦ by
            have := congrArg Fin.val (cycleEdge_inj hn3 h); dsimp at this; omega
          have hprev_succ : (⟨n - 3, by omega⟩ : Fin n) + 1 = ⟨n - 2, hn2⟩ := by
            apply Fin.ext
            rw [val_add_one_fin (by omega)]
            simp only [show n - 3 + 1 < n by omega, ↓reduceIte]
            omega
          refine ⟨Sum.inr e_prev, (middleGraph_adj_inr_inr _ _ _).mpr
            ⟨hne, ⟨n - 2, hn2⟩, by simp, ?_⟩, ?_⟩
          · simp [e_prev, hprev_succ]
          · have hn3_ev : (n - 3) % 2 = 0 := by omega
            dsimp only [e_prev, cycleOddDomFamily]
            simp [cycleEdgeEquiv_symm_cycleEdge, show n - 3 + 1 < n - 1 by omega,
              pathEvenDomFamily, pathBaseFun, pathEdgeIdx_pathEdge, hn3_ev]
        · simp at hx
        · simp at hx
        · have hne : cycleEdge hn3 ⟨n - 2, hn2⟩ ≠ e_last := fun h ↦ by
            have := congrArg Fin.val (cycleEdge_inj hn3 h); dsimp [e_last] at this; omega
          refine ⟨Sum.inr e_last, (middleGraph_adj_inr_inr _ _ _).mpr
            ⟨hne, ⟨n - 1, hn1⟩, by simp [he_pen_succ], by simp [e_last]⟩, ?_⟩
          dsimp only [e_last, cycleOddDomFamily]
          simp [cycleEdgeEquiv_symm_cycleEdge, show ¬ (n - 1 + 1 < n - 1) by omega,
            show n - 1 ≠ n - 2 by omega]
      · have hk_lt : k.1 < n := k.2
        have hk_eq : k = ⟨n - 1, hn1⟩ := Fin.ext (by dsimp; omega)
        subst hk_eq
        dsimp only [cycleOddDomFamily] at hx
        simp only [cycleEdgeEquiv_symm_cycleEdge, show ¬ (n - 1 + 1 < n - 1) by omega,
          show n - 1 ≠ n - 2 by omega, ↓reduceDIte, ↓reduceIte] at hx
        have hpen_ne : cycleEdge hn3 ⟨n - 1, hn1⟩ ≠ cycleEdge hn3 ⟨n - 2, hn2⟩ :=
          fun h ↦ by have := congrArg Fin.val (cycleEdge_inj hn3 h); dsimp at this; omega
        fin_cases t
        · let e₀ := cycleEdge hn3 ⟨0, by omega⟩
          have hne : cycleEdge hn3 ⟨n - 1, hn1⟩ ≠ e₀ := fun h ↦ by
            have := congrArg Fin.val (cycleEdge_inj hn3 h); dsimp at this; omega
          refine ⟨Sum.inr e₀, (middleGraph_adj_inr_inr _ _ _).mpr
            ⟨hne, ⟨0, by omega⟩, by simp [he_last_succ], by simp [e₀]⟩, ?_⟩
          dsimp only [e₀, cycleOddDomFamily]
          simp [cycleEdgeEquiv_symm_cycleEdge, show 0 + 1 < n - 1 by omega,
            pathEvenDomFamily, pathBaseFun, pathEdgeIdx_pathEdge]
        · fin_cases c
          · refine ⟨Sum.inl ⟨0, by omega⟩, (middleGraph_adj_inr_inl _ _ _).mpr
              (by simp [he_last_succ]), ?_⟩
            simp [cycleOddDomFamily, show 0 < n - 1 by omega, pathEvenDomFamily, pathShiftFun]
          · refine ⟨Sum.inl ⟨n - 1, hn1⟩, (middleGraph_adj_inr_inl _ _ _).mpr (by simp), ?_⟩
            simp [cycleOddDomFamily]
          · refine ⟨Sum.inr (cycleEdge hn3 ⟨n - 2, hn2⟩),
              (middleGraph_adj_inr_inr _ _ _).mpr
                ⟨hpen_ne, ⟨n - 1, hn1⟩, by simp, by simp [he_pen_succ]⟩, ?_⟩
            dsimp only [cycleOddDomFamily]
            simp [cycleEdgeEquiv_symm_cycleEdge, show ¬ (n - 2 + 1 < n - 1) by omega]
        · fin_cases c
          · refine ⟨Sum.inr (cycleEdge hn3 ⟨n - 2, hn2⟩),
              (middleGraph_adj_inr_inr _ _ _).mpr
                ⟨hpen_ne, ⟨n - 1, hn1⟩, by simp, by simp [he_pen_succ]⟩, ?_⟩
            dsimp only [cycleOddDomFamily]
            simp [cycleEdgeEquiv_symm_cycleEdge, show ¬ (n - 2 + 1 < n - 1) by omega]
          · refine ⟨Sum.inl ⟨0, by omega⟩, (middleGraph_adj_inr_inl _ _ _).mpr
              (by simp [he_last_succ]), ?_⟩
            simp [cycleOddDomFamily, show 0 < n - 1 by omega, pathEvenDomFamily, pathShiftFun]
          · refine ⟨Sum.inl ⟨n - 1, hn1⟩, (middleGraph_adj_inr_inl _ _ _).mpr (by simp), ?_⟩
            simp [cycleOddDomFamily]
        · exact absurd (hx ▸ Finset.mem_univ c) (Finset.notMem_empty c)

/-- Proposition (`dr3:cycle1`): for every $n \ge 4$, the $3$-rainbow domatic number of the middle
graph of $C_n$ is $d_{r3}(M(C_n)) = 4$. -/
theorem rainbowDomaticNumber_middleGraph_cycleGraph {n : ℕ} (hn : 4 ≤ n) :
    (cycleGraph n).middleGraph.rainbowDomaticNumber 3 = 4 := by
  have : NeZero n := ⟨by omega⟩
  have hn3 : 3 ≤ n := by omega
  apply le_antisymm
  · have hprod := middleRainbowDomNumber_mul_rainbowDomaticNumber_middleGraph_le (cycleGraph n) 3
    rw [Fintype.card_fin, card_cycleGraph_edgeSet hn3] at hprod
    have hgt := six_mul_lt_five_mul_middleRainbowDomNumber_cycleGraph hn
    by_contra hlt
    have hd5 : 5 ≤ (cycleGraph n).middleGraph.rainbowDomaticNumber 3 := by omega
    have hmul : middleRainbowDomNumber (cycleGraph n) 3 * 5 ≤
        middleRainbowDomNumber (cycleGraph n) 3 *
          (cycleGraph n).middleGraph.rainbowDomaticNumber 3 :=
      Nat.mul_le_mul_left _ hd5
    omega
  · by_cases heven : n % 2 = 0
    · refine le_rainbowDomaticNumber_of_indexed (cycleEvenDomFamily hn3)
        (isRainbowDomFun_cycleEvenDomFamily hn3 hn heven) ?_ ?_
      · intro t₁ t₂ h
        have h0 := congr_fun h (Sum.inl ⟨0, by omega⟩)
        dsimp only [cycleEvenDomFamily] at h0
        fin_cases t₁ <;> fin_cases t₂ <;>
          simp [pathEvenDomFamily, pathBaseFun, pathShiftFun] at h0 ⊢
      · intro x
        cases x with
        | inl v => exact (sum_card_pathEvenDomFamily n (Sum.inl v)).le
        | inr e =>
          by_cases hj : ((cycleEdgeEquiv hn3).symm e).1 + 1 < n
          · have hcongr : ∑ t : Fin 4, (cycleEvenDomFamily hn3 t (Sum.inr e)).card =
                ∑ t : Fin 4,
                  (pathEvenDomFamily n t (Sum.inr (pathEdge n _ hj))).card :=
              Finset.sum_congr rfl fun t _ ↦ by simp [cycleEvenDomFamily, hj]
            rw [hcongr]
            exact (sum_card_pathEvenDomFamily n (Sum.inr (pathEdge n _ hj))).le
          · rw [Fin.sum_univ_four]
            simp [cycleEvenDomFamily, hj]
    · have hn5 : 5 ≤ n := by omega
      have hodd : n % 2 = 1 := by omega
      refine le_rainbowDomaticNumber_of_indexed (cycleOddDomFamily hn3)
        (isRainbowDomFun_cycleOddDomFamily hn3 hn5 hodd) ?_ ?_
      · intro t₁ t₂ h
        have h0 := congr_fun h (Sum.inl ⟨0, by omega⟩)
        simp only [cycleOddDomFamily, show 0 < n - 1 by omega, ↓reduceDIte] at h0
        fin_cases t₁ <;> fin_cases t₂ <;>
          simp [pathEvenDomFamily, pathBaseFun, pathShiftFun] at h0 ⊢
      · intro x
        cases x with
        | inl v =>
          by_cases hv : v.1 < n - 1
          · have hcongr : ∑ t : Fin 4, (cycleOddDomFamily hn3 t (Sum.inl v)).card =
                ∑ t : Fin 4, (pathEvenDomFamily (n - 1) t (Sum.inl ⟨v.1, hv⟩)).card :=
              Finset.sum_congr rfl fun t _ ↦ by simp [cycleOddDomFamily, hv]
            rw [hcongr]
            exact (sum_card_pathEvenDomFamily (n - 1) (Sum.inl ⟨v.1, hv⟩)).le
          · rw [Fin.sum_univ_four]
            simp [cycleOddDomFamily, hv]
        | inr e =>
          by_cases hj : ((cycleEdgeEquiv hn3).symm e).1 + 1 < n - 1
          · have hcongr : ∑ t : Fin 4, (cycleOddDomFamily hn3 t (Sum.inr e)).card =
                ∑ t : Fin 4,
                  (pathEvenDomFamily (n - 1) t (Sum.inr (pathEdge (n - 1) _ hj))).card :=
              Finset.sum_congr rfl fun t _ ↦ by simp [cycleOddDomFamily, hj]
            rw [hcongr]
            exact (sum_card_pathEvenDomFamily (n - 1)
              (Sum.inr (pathEdge (n - 1) _ hj))).le
          · by_cases hj2 : ((cycleEdgeEquiv hn3).symm e).1 = n - 2
            · rw [Fin.sum_univ_four]
              simp [cycleOddDomFamily, hj2, show ¬ (n - 2 + 1 < n - 1) by omega]
            · rw [Fin.sum_univ_four]
              simp [cycleOddDomFamily, hj, hj2]

end CycleMain

end Papers.arxiv_2011_08635

end
