module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Charbel Bou Hanna, "Paths in tournaments, a simple proof of Rosenfeld's Conjecture",
arXiv:2011.14394 (v1), https://arxiv.org/abs/2011.14394v1. Original paper copyright (c) 2020
Charbel Bou Hanna, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2011_14394.Lemmas

/-!
# Main Theorem, Case 1: $b_1 \ge 3$ and $b_1 = 1$ with $(x_i, x_{i-1}) \in E(P)$

Formalizes the first half of Case 1 ($T_1 \not\supseteq x_1 \dots x_i$) in the proof of Theorem 4
(Rosenfeld's conjecture) from Charbel Bou Hanna, "Paths in tournaments, a simple proof of
Rosenfeld's Conjecture" (`arXiv:2011.14394v1`), together with shared Grünbaum-prefix and
tail-extension helpers reused in the $b_1 = 2$ and forward-prefix subcases.

## Main declarations

- `Papers.arxiv_2011_14394.inDegree_le_outDegree_of_minInDegree`
- `Papers.arxiv_2011_14394.caseOne_prefix_antiDirected_and_grunbaum`
- `Papers.arxiv_2011_14394.exists_copy_insert_vertex_of_grunbaum_prefix`,
  `Papers.arxiv_2011_14394.exists_copy_insert_vertex_of_grunbaum_suffix`
- `Papers.arxiv_2011_14394.exists_copy_suffix_t2_erase_of_ge_three`
- `Papers.arxiv_2011_14394.exists_copy_prefix_end_at_of_grunbaum`
- `Papers.arxiv_2011_14394.exists_copy_tail_starting_at_v_or_vt`
- `Papers.arxiv_2011_14394.case_one_b1_ge_three`
- `Papers.arxiv_2011_14394.case_one_b1_eq_one_backward`

## Source correspondence

- `arXiv:2011.14394v1` (`Thesis.tex`, Section 2, Proof of Theorem 4, Case 1):
  - Deduction $T_1 \in \mathcal{T}_{3,5,7}$ and $x_1 \dots x_i$ antidirected
    (`caseOne_prefix_antiDirected_and_grunbaum`).
  - Subcase $b_1 \ge 3$ (`case_one_b1_ge_three`).
  - Subcase $b_1 = 1$ with $(x_i, x_{i-1}) \in E(P)$, covering both
    $T_2 \supseteq v_{i+2} \dots v_n$ (with $t \ge i + 3$ and all three $t = i + 2$ branches) and
    $T_2 \not\supseteq v_{i+2} \dots v_n$ (`case_one_b1_eq_one_backward`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2011_14394

open Digraph Finset Function

universe u

/-! ### Section 1: Internal Set, Degree, and Slice-Gluing Primitives -/

section Helpers

private lemma card_coe_eq_ncard {V : Type*} (S : Set V) [Fintype S] : Fintype.card S = S.ncard :=
  Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq S)

private lemma card_inNeighborSet_eq {V : Type*} [Fintype V] (D : Digraph V) (v : V)
    [Fintype ↑(D.inNeighborSet v)] : Fintype.card ↑(D.inNeighborSet v) = D.inDegree v := by
  classical
  rw [inDegree_eq_card_filter]
  exact Fintype.card_of_subtype (Finset.univ.filter fun u : V ↦ D.Adj u v) (by simp)

private lemma card_outNeighborSet_eq {V : Type*} [Fintype V] (D : Digraph V) (v : V)
    [Fintype ↑(D.outNeighborSet v)] : Fintype.card ↑(D.outNeighborSet v) = D.outDegree v := by
  classical
  rw [outDegree_eq_card_filter]
  exact Fintype.card_of_subtype (Finset.univ.filter fun u ↦ D.Adj v u) (by simp)

private lemma card_insert_of_notMem {V : Type*} {S : Set V} [Fintype S]
    {a : V} (ha : a ∉ S) [Fintype ↑(insert a S)] :
    Fintype.card ↑(insert a S) = Fintype.card S + 1 := by
  rw [card_coe_eq_ncard, card_coe_eq_ncard, Set.ncard_insert_of_notMem ha (Set.toFinite S)]

private lemma card_sdiff_singleton_eq {V : Type*} {S : Set V} [Fintype S]
    {a : V} (ha : a ∈ S) [Fintype ↑(S \ {a})] :
    Fintype.card ↑(S \ {a}) = Fintype.card S - 1 := by
  rw [card_coe_eq_ncard, card_coe_eq_ncard, Set.ncard_sdiff_singleton_of_mem ha]

private lemma not_mem_out_of_eq {V : Type*} {D : Digraph V} (hD : D.IsTournament)
    {v x : V} (hx : x ∈ D.outNeighborSet v) (h : x = v) : False :=
  hD.isLoopless.not_adj_self v (h ▸ hx)

private lemma not_mem_in_of_eq {V : Type*} {D : Digraph V} (hD : D.IsTournament)
    {v x : V} (hx : x ∈ D.inNeighborSet v) (h : x = v) : False :=
  hD.isLoopless.not_adj_self v (h ▸ hx)

private lemma not_mem_in_and_out {V : Type*} {D : Digraph V} (hD : D.IsTournament)
    {v x y : V} (hx : x ∈ D.inNeighborSet v) (hy : y ∈ D.outNeighborSet v) (h : x = y) : False :=
  hD.isOriented.not_adj_symm hy (h ▸ hx)

private def isoInduceComplInsert {V : Type*} (D : Digraph V) {S : Set V} {w : V} (hw : w ∉ S) :
    ((D.induce (insert w S)).induce ({⟨w, Set.mem_insert w S⟩}ᶜ : Set ↑(insert w S))).Iso
      (D.induce S) where
  toEquiv :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2.elim (fun hx ↦ (x.2 (Subtype.ext hx)).elim) id⟩
      invFun := fun y ↦ ⟨⟨y.1, Set.mem_insert_of_mem w y.2⟩, fun h ↦
        hw ((show y.1 = w from congrArg Subtype.val h) ▸ y.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := fun {_ _} ↦ by simp [induce_adj]

private def embInsert {V : Type*} (D : Digraph V) (S : Set V) (w : V) :
    (D.induce S).Embedding (D.induce (insert w S)) where
  toFun := fun y ↦ ⟨y.1, Set.mem_insert_of_mem w y.2⟩
  inj' := fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)
  map_rel_iff' := fun {_ _} ↦ by simp only [induce_adj]; rfl

private lemma comp_embInsert_val {V : Type*} {D : Digraph V} {S : Set V} {w : V}
    {m : ℕ} {d : Fin m → Bool} (g : (orientedPath m d).Copy (D.induce S)) (t : Fin (m + 1)) :
    (((Copy.ofEmbedding (embInsert D S w)).comp g) t).1 = (g t).1 := by
  simp [embInsert]; rfl

private lemma inDegree_insert_eq_zero {V : Type*} {D : Digraph V} (hD : D.IsTournament)
    {S : Set V} {w : V} (hw : ∀ u ∈ S, D.Adj w u) [Fintype ↑(insert w S)] :
    (D.induce (insert w S)).inDegree ⟨w, Set.mem_insert w S⟩ = 0 := by
  rw [inDegree_eq_zero_iff]; intro ⟨u, hu⟩ hadj; rw [induce_adj] at hadj
  rcases hu with huw | huS
  exacts [hD.isLoopless.not_adj_self w (huw ▸ hadj), hD.isOriented.not_adj_symm (hw u huS) hadj]

private lemma outDegree_insert_eq_zero {V : Type*} {D : Digraph V} (hD : D.IsTournament)
    {S : Set V} {w : V} (hw : ∀ u ∈ S, D.Adj u w) [Fintype ↑(insert w S)] :
    (D.induce (insert w S)).outDegree ⟨w, Set.mem_insert w S⟩ = 0 := by
  rw [outDegree_eq_zero_iff]; intro ⟨u, hu⟩ hadj; rw [induce_adj] at hadj
  rcases hu with huw | huS
  exacts [hD.isLoopless.not_adj_self w (huw ▸ hadj), hD.isOriented.not_adj_symm (hw u huS) hadj]

private lemma not_isGrunbaumException_of_outDegree_eq_zero {V : Type*} [Fintype V] {D : Digraph V}
    {w : V} (hw : D.outDegree w = 0) : ¬ D.IsGrunbaumException := fun hex ↦ by
  have := hex.two_mul_outDegree_add_one w; rcases hex.card_eq with h | h | h <;> omega

private lemma not_isGrunbaumException_of_card_even {V : Type*} [Fintype V] {D : Digraph V}
    (heven : Fintype.card V % 2 = 0) : ¬ D.IsGrunbaumException := fun hex ↦ by
  rcases hex.card_eq with h | h | h <;> omega

private lemma bool_not_injective {a b : Bool} (h : (!a) = (!b)) : a = b := by
  cases a <;> cases b <;> simp_all

private lemma cast_dir_apply {m n : ℕ} (h : m = n) (d : Fin m → Bool) (j : Fin n) :
    (h ▸ d) j = d (j.cast h.symm) := by subst h; rfl

private lemma isAntiDirected_slice_prefix {k i : ℕ} {dirs : Fin k → Bool} (hik : i ≤ k)
    (had : (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) (by omega))).IsAntiDirected) :
    (orientedPath (i - 1)
      (sliceDirs (sliceDirs dirs 0 i hik) 0 (i - 1) (by omega))).IsAntiDirected := by
  rw [isAntiDirected_orientedPath_iff] at had ⊢; intro j hj; simpa [sliceDirs_apply] using had j hj

section SliceOps
variable {V : Type*} {D : Digraph V} {k : ℕ} {dirs : Fin k → Bool}

private def sliceJoin {a m b : ℕ} (ham : a ≤ m) (hmb : m + 1 ≤ b) (hbk : b ≤ k)
    (f₁ : (orientedPath (m - a) (sliceDirs dirs a m (by omega))).Copy D)
    (f₂ : (orientedPath (b - (m + 1)) (sliceDirs dirs (m + 1) b hbk)).Copy D)
    (hbridge : D.orientedPathDirAdj (dirs ⟨m, by omega⟩) (f₁ (Fin.last (m - a))) (f₂ 0))
    (hdisj : Disjoint (Set.range f₁) (Set.range f₂)) :
    (orientedPath (b - a) (sliceDirs dirs a b hbk)).Copy D :=
  orientedPathJoin (by omega) f₁ f₂
    (by simpa [sliceDirs_apply, show a + (m - a) = m by omega] using hbridge)
    (fun i j h ↦ Set.disjoint_left.mp hdisj ⟨i, rfl⟩ ⟨j, h.symm⟩)
    (fun i ↦ by simp [sliceDirs_apply])
    (fun i ↦ by simp only [sliceDirs_apply]; congr 1; ext; dsimp; omega)

private lemma sliceJoin_last {a m b : ℕ} (ham : a ≤ m) (hmb : m + 1 ≤ b) (hbk : b ≤ k)
    {f₁ : (orientedPath (m - a) (sliceDirs dirs a m (by omega))).Copy D}
    {f₂ : (orientedPath (b - (m + 1)) (sliceDirs dirs (m + 1) b hbk)).Copy D}
    {hb : D.orientedPathDirAdj (dirs ⟨m, by omega⟩) (f₁ (Fin.last (m - a))) (f₂ 0)}
    {hd : Disjoint (Set.range f₁) (Set.range f₂)} :
    sliceJoin ham hmb hbk f₁ f₂ hb hd (Fin.last (b - a)) = f₂ (Fin.last (b - (m + 1))) := by
  simp [sliceJoin]

private lemma range_sliceJoin {a m b : ℕ} (ham : a ≤ m) (hmb : m + 1 ≤ b) (hbk : b ≤ k)
    {f₁ : (orientedPath (m - a) (sliceDirs dirs a m (by omega))).Copy D}
    {f₂ : (orientedPath (b - (m + 1)) (sliceDirs dirs (m + 1) b hbk)).Copy D}
    {hb : D.orientedPathDirAdj (dirs ⟨m, by omega⟩) (f₁ (Fin.last (m - a))) (f₂ 0)}
    {hd : Disjoint (Set.range f₁) (Set.range f₂)} :
    Set.range (sliceJoin ham hmb hbk f₁ f₂ hb hd) = Set.range f₁ ∪ Set.range f₂ := by
  simp [sliceJoin, range_orientedPathJoin]

private def sliceSnoc {a m : ℕ} (ham : a ≤ m) (hmk : m + 1 ≤ k)
    (f : (orientedPath (m - a) (sliceDirs dirs a m (by omega))).Copy D)
    (w : V) (hw : w ∉ Set.range f)
    (hadj : D.orientedPathDirAdj (dirs ⟨m, by omega⟩) (f (Fin.last (m - a))) w) :
    (orientedPath ((m + 1) - a) (sliceDirs dirs a (m + 1) hmk)).Copy D :=
  orientedPathJoin (by omega) f (orientedPathSingleton D w)
    (by simpa [sliceDirs_apply, show a + (m - a) = m by omega] using hadj)
    (fun i j h ↦ hw ⟨i, h.trans (orientedPathSingleton_apply D w j)⟩)
    (fun i ↦ by simp [sliceDirs_apply]) (fun i ↦ i.elim0)

private lemma sliceSnoc_last {a m : ℕ} (ham : a ≤ m) (hmk : m + 1 ≤ k)
    {f : (orientedPath (m - a) (sliceDirs dirs a m (by omega))).Copy D}
    {w : V} {hw : w ∉ Set.range f}
    {hadj : D.orientedPathDirAdj (dirs ⟨m, by omega⟩) (f (Fin.last (m - a))) w} :
    sliceSnoc ham hmk f w hw hadj (Fin.last ((m + 1) - a)) = w := by simp [sliceSnoc]

private lemma range_sliceSnoc {a m : ℕ} (ham : a ≤ m) (hmk : m + 1 ≤ k)
    {f : (orientedPath (m - a) (sliceDirs dirs a m (by omega))).Copy D}
    {w : V} {hw : w ∉ Set.range f}
    {hadj : D.orientedPathDirAdj (dirs ⟨m, by omega⟩) (f (Fin.last (m - a))) w} :
    Set.range (sliceSnoc ham hmk f w hw hadj) = insert w (Set.range f) := by
  simp [sliceSnoc, range_orientedPathJoin, range_orientedPathSingleton, Set.union_singleton]

private def sliceCons {a b : ℕ} (hab : a + 1 ≤ b) (hbk : b ≤ k)
    (w : V) (f : (orientedPath (b - (a + 1)) (sliceDirs dirs (a + 1) b hbk)).Copy D)
    (hw : w ∉ Set.range f)
    (hadj : D.orientedPathDirAdj (dirs ⟨a, by omega⟩) w (f 0)) :
    (orientedPath (b - a) (sliceDirs dirs a b hbk)).Copy D :=
  orientedPathJoin (by omega) (orientedPathSingleton D w) f
    (by simpa [sliceDirs_apply] using hadj)
    (fun i j h ↦ hw ⟨j, h.symm.trans (orientedPathSingleton_apply D w i)⟩) (fun i ↦ i.elim0)
    (fun i ↦ by simp only [sliceDirs_apply]; congr 1; ext; dsimp; omega)

private lemma sliceCons_last {a b : ℕ} (hab : a + 1 ≤ b) (hbk : b ≤ k)
    {w : V} {f : (orientedPath (b - (a + 1)) (sliceDirs dirs (a + 1) b hbk)).Copy D}
    {hw : w ∉ Set.range f} {hadj : D.orientedPathDirAdj (dirs ⟨a, by omega⟩) w (f 0)} :
    sliceCons hab hbk w f hw hadj (Fin.last (b - a)) = f (Fin.last (b - (a + 1))) := by
  simp [sliceCons]

private lemma range_sliceCons {a b : ℕ} (hab : a + 1 ≤ b) (hbk : b ≤ k)
    {w : V} {f : (orientedPath (b - (a + 1)) (sliceDirs dirs (a + 1) b hbk)).Copy D}
    {hw : w ∉ Set.range f} {hadj : D.orientedPathDirAdj (dirs ⟨a, by omega⟩) w (f 0)} :
    Set.range (sliceCons hab hbk w f hw hadj) = insert w (Set.range f) := by
  simp [sliceCons, range_orientedPathJoin, range_orientedPathSingleton]

private lemma containsCopy_of_sliceZero
    (f : (orientedPath (k - 0) (sliceDirs dirs 0 k le_rfl)).Copy D) :
    (orientedPath k dirs).ContainsCopy D :=
  ⟨orientedPathCast (Nat.sub_zero k) (fun i ↦ by simp [sliceDirs_apply]) f⟩

end SliceOps

private lemma range_comp_induce_subset {V : Type*} {D : Digraph V} {S : Set V}
    {m : ℕ} {d : Fin m → Bool} (f : (orientedPath m d).Copy (D.induce S)) :
    Set.range ((Copy.induce D S).comp f) ⊆ S := by rintro _ ⟨t, rfl⟩; exact (f t).2

end Helpers

/-! ### Section 2: Degree Bound and Shared Case-1 Structural Helpers -/

section SharedHelpers

/-- In a finite tournament with `D.reverse.maxOutDegree ≤ D.maxOutDegree`, any vertex `v`
achieving `D.inDegree v = D.minInDegree` satisfies `D.inDegree v ≤ D.outDegree v`. -/
theorem inDegree_le_outDegree_of_minInDegree {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (hmax : D.reverse.maxOutDegree ≤ D.maxOutDegree)
    {v : V} (hv : D.inDegree v = D.minInDegree) :
    D.inDegree v ≤ D.outDegree v := by
  have : Nonempty V := ⟨v⟩
  have hsum := hD.outDegree_add_inDegree v
  have hmin_max := hD.minInDegree_add_maxOutDegree
  have hrev_le : D.inDegree v ≤ D.reverse.maxOutDegree := by
    simpa [outDegree_reverse] using D.reverse.outDegree_le_maxOutDegree v
  omega

/-- **Case 1 deduction**: under `RosenfeldIH n`, if `T₁ = D.induce (D.inNeighborSet v)` (`|T₁| = i`)
contains no copy of `x₁...x_i`, then `T₁` is a Grünbaum exception (`T₃`, `T₅`, or `T₇`) and
`x₁...x_i` is anti-directed. -/
theorem caseOne_prefix_antiDirected_and_grunbaum {V : Type u} [Fintype V] {D : Digraph V}
    {n : ℕ} (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) (hcard : Fintype.card V = n)
    {k : ℕ} (hk : k + 1 = n) (dirs : Fin k → Bool) {v : V} {i : ℕ}
    (hv : D.inDegree v = i) (hi1 : 1 ≤ i) (hi_le : i - 1 ≤ k)
    [Fintype ↑(D.inNeighborSet v)]
    (hcase1 : ¬ (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) hi_le)).ContainsCopy
      (D.induce (D.inNeighborSet v))) :
    (D.induce (D.inNeighborSet v)).IsGrunbaumException ∧
      (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) hi_le)).IsAntiDirected := by
  have hcard1 : Fintype.card ↑(D.inNeighborSet v) = i := by rw [card_inNeighborSet_eq, hv]
  have hi_lt_n : i < n := by have := hD.outDegree_add_inDegree v; omega
  by_contra hnot
  exact hcase1 (((rosenfeldIH_iff n).mp ih) (D.induce (D.inNeighborSet v)) (by omega)
    (hD.induce _) (i - 1) (sliceDirs dirs 0 (i - 1) hi_le) (by omega) hnot)

/-- If `D.induce S` is a Grünbaum exception (`|S| = i`), `a ∉ S`, `i + 1 < n`, and the
`(i - 1)`-edge prefix of `d : Fin i → Bool` is anti-directed, then `D.induce (insert a S)`
contains a spanning copy `f` of `orientedPath i d` whose last vertex is not `a`. -/
theorem exists_copy_insert_vertex_of_grunbaum_prefix {V : Type u} {D : Digraph V}
    {n : ℕ} (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) {S : Set V} [Fintype S]
    (hex : (D.induce S).IsGrunbaumException) {i : ℕ} (hi : Fintype.card S = i)
    (hlt : i + 1 < n) {a : V} (ha : a ∉ S) {d : Fin i → Bool}
    (had : (orientedPath (i - 1) (sliceDirs d 0 (i - 1) (by omega))).IsAntiDirected) :
    ∃ f : (orientedPath i d).Copy (D.induce (insert a S)), (f (Fin.last i)).1 ≠ a := by
  classical
  have : Fintype ↑(insert a S) := Set.fintypeInsert a S
  have hi3 : 3 ≤ i := by rcases hex.card_eq with h | h | h <;> omega
  have hcard_ins : Fintype.card ↑(insert a S) = i + 1 := by rw [card_insert_of_notMem ha, hi]
  have heven : Fintype.card ↑(insert a S) % 2 = 0 := by
    rcases hex.card_eq with h | h | h <;> omega
  obtain ⟨f⟩ := ((rosenfeldIH_iff n).mp ih) (D.induce (insert a S)) (by omega) (hD.induce _) i d
    (by omega) (fun h ↦ not_isGrunbaumException_of_card_even heven h.1)
  refine ⟨f, fun hlast ↦ ?_⟩
  have hmem : ∀ t : Fin ((i - 1) + 1), (f ⟨t.val, by omega⟩).1 ∈ S := fun t ↦ by
    rcases (f ⟨t.val, by omega⟩).2 with hEq | hS
    · have ht_ne : (⟨t.val, by omega⟩ : Fin (i + 1)) ≠ Fin.last i := fun h ↦ by
        have hv := congrArg Fin.val h; simp at hv; omega
      exact (ht_ne (f.injective (Subtype.ext (hEq.trans hlast.symm)))).elim
    · exact hS
  let g : (orientedPath (i - 1) (sliceDirs d 0 (i - 1) (by omega))).Copy (D.induce S) :=
    ofOrientedPathDirAdj (fun t ↦ ⟨(f ⟨t.val, by omega⟩).1, hmem t⟩)
      (fun t₁ t₂ h ↦ Fin.ext (by
        have hval : (f ⟨t₁.val, by omega⟩).1 = (f ⟨t₂.val, by omega⟩).1 := by
          simpa using congrArg Subtype.val h
        have hv := congrArg Fin.val (f.injective (Subtype.ext hval)); simpa using hv))
      (fun j ↦ by
        have hstep := orientedPath_step f ⟨j.val, by omega⟩
        have hc : (⟨j.val, by omega⟩ : Fin i).castSucc = ⟨j.castSucc.val, by omega⟩ := rfl
        have hs : (⟨j.val, by omega⟩ : Fin i).succ = ⟨j.succ.val, by omega⟩ := Fin.ext (by dsimp)
        rw [hc, hs] at hstep
        simpa [sliceDirs_apply, orientedPathDirAdj_def, induce_adj] using hstep)
  exact hex.not_containsCopy_orientedPath_of_isAntiDirected had (by omega) ⟨g⟩

/-- Symmetric version of `exists_copy_insert_vertex_of_grunbaum_prefix`: if the `(i - 1)`-edge
suffix of `d : Fin i → Bool` is anti-directed, then `D.induce (insert a S)` contains a spanning
copy `f` of `orientedPath i d` whose origin is not `a`. -/
theorem exists_copy_insert_vertex_of_grunbaum_suffix {V : Type u} {D : Digraph V}
    {n : ℕ} (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) {S : Set V} [Fintype S]
    (hex : (D.induce S).IsGrunbaumException) {i : ℕ} (hi : Fintype.card S = i)
    (hlt : i + 1 < n) {a : V} (ha : a ∉ S) {d : Fin i → Bool}
    (had : (orientedPath (i - 1) (sliceDirs d 1 i le_rfl)).IsAntiDirected) :
    ∃ f : (orientedPath i d).Copy (D.induce (insert a S)), (f 0).1 ≠ a := by
  have hi3 : 3 ≤ i := by rcases hex.card_eq with h | h | h <;> omega
  have had_rev :
      (orientedPath (i - 1) (sliceDirs (reverseDirs d) 0 (i - 1) (by omega))).IsAntiDirected := by
    rw [isAntiDirected_orientedPath_iff] at had ⊢
    intro j hj; have h := had (i - 3 - j) (by omega)
    simp only [sliceDirs_apply, reverseDirs_apply, Nat.zero_add] at h ⊢
    have h1 : (⟨j, by omega⟩ : Fin i).rev = ⟨1 + (i - 3 - j + 1), by omega⟩ :=
      Fin.ext (by simp [Fin.val_rev]; omega)
    have h2 : (⟨j + 1, by omega⟩ : Fin i).rev = ⟨1 + (i - 3 - j), by omega⟩ :=
      Fin.ext (by simp [Fin.val_rev]; omega)
    rw [h1, h2]; intro heq; exact h (bool_not_injective heq).symm
  obtain ⟨g, hg⟩ := exists_copy_insert_vertex_of_grunbaum_prefix ih hD hex hi hlt ha had_rev
  let f : (orientedPath i d).Copy (D.induce (insert a S)) :=
    orientedPathCast rfl (fun j ↦ by simp) (orientedPathReverse g)
  exact ⟨f, by simpa [f, orientedPathCast_zero, orientedPathReverse_zero] using hg⟩

/-- If `3 ≤ |S| ≤ n`, then by Lemma 1 there exists `a ∈ S` such that `D.induce (S \ {a})` is not a
Grünbaum exception and therefore contains any spanning oriented path of `m = |S| - 2` edges. -/
theorem exists_copy_suffix_t2_erase_of_ge_three {V : Type u} {D : Digraph V}
    {n : ℕ} (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) {S : Set V} [Fintype S]
    (h3 : 3 ≤ Fintype.card S) (hle : Fintype.card S ≤ n) {m : ℕ}
    (hm : m + 2 = Fintype.card S) (d : Fin m → Bool) :
    ∃ a ∈ S, (orientedPath m d).ContainsCopy (D.induce (S \ {a})) := by
  classical
  have hlem := lemma_one (D.induce S) (hD.induce S)
  let bad : Set S := {x : S | ∃ _ : Fintype ↑({x}ᶜ : Set S),
    ((D.induce S).induce ({x}ᶜ : Set S)).IsGrunbaumException}
  change bad.ncard ≤ 2 at hlem
  have hlt : bad.ncard < (Set.univ : Set S).ncard := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]; omega
  obtain ⟨x, -, hx_not⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hlt (Set.toFinite _)
  have : Fintype ↑(S \ {x.1}) := Set.fintypeDiff S {x.1}
  let φ : ((D.induce S).induce ({x}ᶜ : Set S)).Iso (D.induce (S \ {x.1})) :=
    { toEquiv :=
        { toFun := fun y ↦ ⟨y.1.1, ⟨y.1.2, fun h ↦ y.2 (Subtype.ext h)⟩⟩
          invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, fun h ↦ y.2.2 (congrArg Subtype.val h)⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      map_rel_iff' := fun {_ _} ↦ by simp [induce_adj] }
  have hcard_sdiff : Fintype.card ↑(S \ {x.1}) = Fintype.card S - 1 := card_sdiff_singleton_eq x.2
  exact ⟨x.1, x.2, ((rosenfeldIH_iff n).mp ih) (D.induce (S \ {x.1})) (by omega) (hD.induce _) m d
    (by omega) (fun h ↦ hx_not ⟨inferInstance, φ.isGrunbaumException_iff.mpr h.1⟩)⟩

/-- Given a Grünbaum exception `D.induce S` (`|S| = i`), an outside vertex `w ∉ S` that is either a
sink or a source relative to `S`, an anti-directed prefix `x₁...x_i` with `(x_i, x_{i-1}) ∈ E(P)`
and `(x_i, x_{i+1}) ∈ E(P)`, and any `x ∈ S`, `D.induce (insert w S)` contains a spanning copy of
`x₁...x_{i+1}` ending at `x`. -/
theorem exists_copy_prefix_end_at_of_grunbaum {V : Type u} {D : Digraph V}
    {n : ℕ} (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) {S : Set V} [Fintype S]
    (hex : (D.induce S).IsGrunbaumException) {i : ℕ} (hi : Fintype.card S = i)
    (hle : i + 1 ≤ n) {w : V} (hw_not : w ∉ S)
    (hw : (∀ u ∈ S, D.Adj u w) ∨ (∀ u ∈ S, D.Adj w u))
    {d : Fin i → Bool}
    (had : (orientedPath (i - 1) (sliceDirs d 0 (i - 1) (by omega))).IsAntiDirected)
    (hback : d ⟨i - 2, by have := hex.card_eq; omega⟩ = false)
    (hfwd : d ⟨i - 1, by have := hex.card_eq; omega⟩ = true)
    {x : V} (hx : x ∈ S) :
    ∃ f : (orientedPath i d).Copy (D.induce (insert w S)), (f (Fin.last i)).1 = x := by
  classical
  have : Fintype ↑(insert w S) := Set.fintypeInsert w S
  have hi3 : 3 ≤ i := by rcases hex.card_eq with h | h | h <;> omega
  have hcard_ins : Fintype.card ↑(insert w S) = i + 1 := by rw [card_insert_of_notMem hw_not, hi]
  let d' := reverseDirs d
  have hd'0 : d' ⟨0, by omega⟩ = false := by
    simp only [d', reverseDirs_apply]
    rw [show (⟨0, by omega⟩ : Fin i).rev = ⟨i - 1, by omega⟩ from
      Fin.ext (by simp [Fin.val_rev]), hfwd]; rfl
  have hd'1 : d' ⟨1, by omega⟩ = true := by
    simp only [d', reverseDirs_apply]
    rw [show (⟨1, by omega⟩ : Fin i).rev = ⟨i - 2, by omega⟩ from
      Fin.ext (by simp [Fin.val_rev]), hback]; rfl
  have hndir : ¬ IsDirectedDirs i d' := by
    rw [isDirectedDirs_iff]; rintro (ht | hf)
    exacts [Bool.false_ne_true (hd'0.symm.trans (ht ⟨0, by omega⟩)),
      Bool.false_ne_true ((hf ⟨1, by omega⟩).symm.trans hd'1)]
  have hex_c :
      ((D.induce (insert w S)).induce ({⟨w, Set.mem_insert w S⟩}ᶜ)).IsGrunbaumException :=
    (isoInduceComplInsert D hw_not).isGrunbaumException_iff.mpr hex
  have hx_ne : (⟨x, Set.mem_insert_of_mem w hx⟩ : ↑(insert w S)) ≠ ⟨w, Set.mem_insert w S⟩ :=
    fun h ↦ hw_not ((show x = w from congrArg Subtype.val h) ▸ hx)
  have hg_ex : ∃ g : (orientedPath i d').Copy (D.induce (insert w S)),
      g 0 = ⟨x, Set.mem_insert_of_mem w hx⟩ := by
    rcases hw with hsink | hsrc
    · refine simple_lemma_dual_part_two ih (hD.induce _) (by omega) (by omega)
        (outDegree_insert_eq_zero hD hsink) (by omega) hndir hex_c ?_ hx_ne
      rintro ⟨hi3', hdir, -⟩; subst hi3'
      rw [isAntiDirected_orientedPath_iff] at had
      have h01 := had 0 (by omega); simp only [sliceDirs_apply, Nat.zero_add] at h01
      have hd0 : d 0 = true := by cases h : d 0; exacts [(h01 (h.trans hback.symm)).elim, rfl]
      have h2 := congrFun hdir 2
      simp only [d', reverseDirs_apply, pMinusOneTwo_two] at h2
      rw [show (2 : Fin 3).rev = 0 from rfl, hd0] at h2; exact Bool.false_ne_true h2
    · refine simple_lemma_part_two ih (hD.induce _) (by omega) (by omega)
        (inDegree_insert_eq_zero hD hsrc) (by omega) hndir hex_c ?_ hx_ne
      rintro ⟨hi3', hdir, -⟩; subst hi3'
      have h0 := congrFun hdir 0; rw [pPlusOneTwo_zero] at h0
      exact Bool.false_ne_true (hd'0.symm.trans h0)
  obtain ⟨g, hg0⟩ := hg_ex
  let f : (orientedPath i d).Copy (D.induce (insert w S)) :=
    orientedPathCast rfl (fun j ↦ by simp [d']) (orientedPathReverse g)
  exact ⟨f, by rw [show f (Fin.last i) = g 0 from by simp [f], hg0]⟩

/-- Tail-extension helper: if `v ∉ R₀` dominates every vertex of `R₀`, `x ∈ R₀`, `1 ≤ |R₀|`,
`|R₀| + 1 ≤ n`, and `d : Fin m → Bool` (`m = |R₀|`) starts with `d 0 = true`, then
`D.induce (insert v R₀)` contains a spanning copy `f` of `orientedPath m d` starting at `v` or `x`.
-/
theorem exists_copy_tail_starting_at_v_or_vt {V : Type u} {D : Digraph V}
    {n : ℕ} (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) {R₀ : Set V} [Fintype R₀]
    {v x : V} (hv_not : v ∉ R₀) (hv_src : ∀ u ∈ R₀, D.Adj v u) (hx : x ∈ R₀)
    {m : ℕ} (hm : m = Fintype.card R₀) (hm1 : 1 ≤ m) (hle : m + 1 ≤ n)
    {d : Fin m → Bool} (h0 : d ⟨0, hm1⟩ = true) :
    ∃ f : (orientedPath m d).Copy (D.induce (insert v R₀)), (f 0).1 = v ∨ (f 0).1 = x := by
  classical
  have : Fintype ↑(insert v R₀) := Set.fintypeInsert v R₀
  have hcard_ins : Fintype.card ↑(insert v R₀) = m + 1 := by rw [card_insert_of_notMem hv_not, ← hm]
  by_cases hbad : (D.induce R₀).IsGrunbaumException ∧
      (orientedPath (m - 1) (sliceDirs d 1 m le_rfl)).IsAntiDirected
  · obtain ⟨hex, had⟩ := hbad
    have hm3 : 3 ≤ m := by rcases hex.card_eq with h | h | h <;> omega
    rw [isAntiDirected_orientedPath_iff] at had
    have h12 : d ⟨1, by omega⟩ ≠ d ⟨2, by omega⟩ := by
      simpa [sliceDirs_apply] using had 0 (by omega)
    have hndir : ¬ IsDirectedDirs m d := by
      rw [isDirectedDirs_iff]; rintro (h | h)
      all_goals exact h12 ((h ⟨1, by omega⟩).trans (h ⟨2, by omega⟩).symm)
    have hex_c :
        ((D.induce (insert v R₀)).induce ({⟨v, Set.mem_insert v R₀⟩}ᶜ)).IsGrunbaumException :=
      (isoInduceComplInsert D hv_not).isGrunbaumException_iff.mpr hex
    have hx_ne : (⟨x, Set.mem_insert_of_mem v hx⟩ : ↑(insert v R₀)) ≠ ⟨v, Set.mem_insert v R₀⟩ :=
      fun h ↦ hv_not ((show x = v from congrArg Subtype.val h) ▸ hx)
    obtain ⟨f, hf0⟩ := simple_lemma_part_two ih (hD.induce _) (by omega) (by omega)
      (inDegree_insert_eq_zero hD hv_src) (by omega) hndir hex_c
      (by rintro ⟨hm3', hdir, -⟩; subst hm3'
          have h1 := congrFun hdir 1; rw [pPlusOneTwo_one] at h1
          have h2 := congrFun hdir 2; rw [pPlusOneTwo_two] at h2
          exact h12 (h1.trans h2.symm)) hx_ne
    exact ⟨f, .inr (congrArg Subtype.val hf0)⟩
  · obtain ⟨g⟩ := ((rosenfeldIH_iff n).mp ih) (D.induce R₀) (by omega) (hD.induce R₀) (m - 1)
      (sliceDirs d 1 m le_rfl) (by omega) hbad
    let g' := (Copy.ofEmbedding (embInsert D R₀ v)).comp g
    let v_el : ↑(insert v R₀) := ⟨v, Set.mem_insert v R₀⟩
    have hv_not_rg : v_el ∉ Set.range g' := fun ⟨t, ht⟩ ↦
      hv_not ((show (g t).1 = v from (comp_embInsert_val g t).symm.trans (congrArg Subtype.val ht))
        ▸ (g t).2)
    let f₀ := orientedPathJoin (k₁ := 0) (k₂ := m - 1) (dirs := d) (by omega)
      (orientedPathSingleton (D.induce (insert v R₀)) v_el) g'
      (by rw [orientedPathSingleton_apply, h0, orientedPathDirAdj_true, induce_adj,
            comp_embInsert_val]; exact hv_src (g 0).1 (g 0).2)
      (fun i j h ↦ hv_not_rg ⟨j, h.symm.trans (orientedPathSingleton_apply _ _ i)⟩)
      (fun j ↦ j.elim0) (fun j ↦ by simp [sliceDirs_apply, Nat.add_comm])
    exact ⟨f₀, .inl (by simp [f₀, v_el])⟩

end SharedHelpers

/-! ### Section 3: Theorem 4, Case 1 with $b_1 \ge 3$ -/

section CaseOneB1GeThree

/-- **Theorem 4, Case 1 ($b_1 \ge 3$)**: under `RosenfeldIH n`, if `T₁ ⊉ x₁...x_i` and
`3 ≤ firstBlockLen dirs (i - 1)`, then `D` contains a spanning copy of `orientedPath k dirs`. -/
theorem case_one_b1_ge_three {V : Type u} [Fintype V] {D : Digraph V}
    {n : ℕ} (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) (hcard : Fintype.card V = n)
    {k : ℕ} (hk : k + 1 = n) (dirs : Fin k → Bool)
    (hmax : D.reverse.maxOutDegree ≤ D.maxOutDegree)
    {i : ℕ} (hmin : D.minInDegree = i) (hi1 : 1 ≤ i) {v : V} (hv : D.inDegree v = i)
    (hi_le : i - 1 ≤ k)
    (hcase1 : ¬ (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) hi_le)).ContainsCopy
      (D.induce (D.inNeighborSet v)))
    (hb1 : 3 ≤ firstBlockLen dirs (i - 1)) :
    (orientedPath k dirs).ContainsCopy D := by
  classical
  obtain ⟨hex1, had1⟩ :=
    caseOne_prefix_antiDirected_and_grunbaum ih hD hcard hk dirs hv hi1 hi_le hcase1
  have hcard1 : Fintype.card ↑(D.inNeighborSet v) = i := by rw [card_inNeighborSet_eq, hv]
  have hcard2 : Fintype.card ↑(D.outNeighborSet v) = k - i := by
    rw [card_outNeighborSet_eq]; have := hD.outDegree_add_inDegree v; omega
  have hi3 : 3 ≤ i := by rcases hex1.card_eq with h | h | h <;> omega
  have hi_le_out : i ≤ k - i := by
    have hle := inDegree_le_outDegree_of_minInDegree hD hmax (hv.trans hmin.symm)
    have := hD.outDegree_add_inDegree v; omega
  have hdi : dirs ⟨i, by omega⟩ = true :=
    firstBlockLen_true_of_mem dirs (i := i - 1) (by omega) (by omega) (by omega)
  have hdi1 : dirs ⟨i + 1, by omega⟩ = true :=
    firstBlockLen_true_of_mem dirs (i := i - 1) (by omega) (by omega) (by omega)
  obtain ⟨a, ha2, ⟨g⟩⟩ := exists_copy_suffix_t2_erase_of_ge_three ih hD (S := D.outNeighborSet v)
    (by omega) (by omega) (by omega) (sliceDirs dirs (i + 2) k le_rfl)
  obtain ⟨f, hflast⟩ := exists_copy_insert_vertex_of_grunbaum_prefix ih hD hex1 hcard1
    (by omega) (fun ha1 ↦ not_mem_in_and_out hD ha1 ha2 rfl)
    (isAntiDirected_slice_prefix (by omega) had1)
  let f₀ : (orientedPath (i - 0) (sliceDirs dirs 0 i (by omega))).Copy D :=
    (Copy.induce D (insert a (D.inNeighborSet v))).comp f
  let g₀ : (orientedPath (k - (i + 2)) (sliceDirs dirs (i + 2) k le_rfl)).Copy D :=
    (Copy.induce D (D.outNeighborSet v \ {a})).comp g
  have hf_last_mem1 : f₀ (Fin.last (i - 0)) ∈ D.inNeighborSet v := by
    rcases (f (Fin.last i)).2 with hEq | h1; exacts [(hflast hEq).elim, h1]
  have hv_not_f : v ∉ Set.range f₀ := fun hv_in ↦ by
    rcases range_comp_induce_subset f hv_in with hEq | h1
    exacts [not_mem_out_of_eq hD ha2 hEq.symm, not_mem_in_of_eq hD h1 rfl]
  let fv := sliceSnoc (by omega : 0 ≤ i) (by omega : i + 1 ≤ k) f₀ v hv_not_f
    (by rw [hdi, orientedPathDirAdj_true]; exact hf_last_mem1)
  have hdisj : Disjoint (Set.range fv) (Set.range g₀) := by
    rw [range_sliceSnoc]; refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    have hx2' := range_comp_induce_subset g hx2
    rcases hx1 with hxv | hxf
    · exact not_mem_out_of_eq hD hx2'.1 hxv
    · rcases range_comp_induce_subset f hxf with hxa | h1
      exacts [hx2'.2 hxa, not_mem_in_and_out hD h1 hx2'.1 rfl]
  exact containsCopy_of_sliceZero (sliceJoin (by omega : 0 ≤ i + 1) (by omega : i + 2 ≤ k) le_rfl
    fv g₀ (by rw [hdi1, orientedPathDirAdj_true, sliceSnoc_last]; exact (g 0).2.1) hdisj)

end CaseOneB1GeThree

/-! ### Section 4: Theorem 4, Case 1 with $b_1 = 1$ and $(x_i, x_{i-1}) \in E(P)$ -/

section CaseOneB1EqOne

private lemma antipath_parity_dirs {k i : ℕ} {dirs : Fin k → Bool}
    (hi3 : 3 ≤ i) (hi_le : i - 1 ≤ k) (hodd : i % 2 = 1)
    (had : (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) hi_le)).IsAntiDirected)
    (hback : dirs ⟨i - 2, by omega⟩ = false) :
    ∀ (j : ℕ) (hj : j < i - 1), dirs ⟨j, by omega⟩ = decide (j % 2 = 0) := by
  rw [isAntiDirected_orientedPath_iff] at had
  have hstep : ∀ (d : ℕ) (hd : d ≤ i - 2),
      dirs ⟨i - 2 - d, by omega⟩ = decide ((i - 2 - d) % 2 = 0) := by
    intro d; induction d with
    | zero => intro _; rw [show (i - 2 - 0) % 2 = 1 by omega]; simpa using hback
    | succ d ih =>
      intro hd; have hprev := ih (by omega); have hne := had (i - 2 - (d + 1)) (by omega)
      simp only [sliceDirs_apply, Nat.zero_add] at hne
      rw [show (⟨i - 2 - (d + 1) + 1, by omega⟩ : Fin k) = ⟨i - 2 - d, by omega⟩ from
        Fin.ext (by dsimp; omega), hprev] at hne
      by_cases hp : (i - 2 - (d + 1)) % 2 = 0
      · have hp' : (i - 2 - d) % 2 ≠ 0 := by omega
        simp only [hp, hp', decide_false, decide_true] at hne ⊢
        exact Bool.eq_true_of_not_eq_false hne
      · have hp' : (i - 2 - d) % 2 = 0 := by omega
        simp only [hp, hp', decide_false, decide_true] at hne ⊢
        exact Bool.eq_false_of_not_eq_true hne
  intro j hj; simpa [show i - 2 - (i - 2 - j) = j by omega] using hstep (i - 2 - j) (by omega)

private lemma exists_copy_t2_insert_y_of_not_dom {V : Type*} {D : Digraph V}
    {v : V} {k i b₂ : ℕ} {dirs : Fin k → Bool}
    (hi_le : i + 1 ≤ k) (hb2_pos : 1 ≤ b₂) (hb2_le : i + b₂ ≤ k)
    (hfalse : ∀ (j : ℕ), i ≤ j → j < i + b₂ → ∀ (hj : j < k), dirs ⟨j, hj⟩ = false)
    (hnext_true : ∀ h : i + b₂ < k, dirs ⟨i + b₂, h⟩ = true)
    (vpath : (orientedPath (k - (i + 1)) (sliceDirs dirs (i + 1) k le_rfl)).Copy
      (D.induce (D.outNeighborSet v)))
    {y : V} (hy_not : y ∉ D.outNeighborSet v)
    (hno_w : ¬ ∃ w : (orientedPath (k - i) (sliceDirs dirs i k le_rfl)).Copy
      (D.induce (insert y (D.outNeighborSet v))), (w 0).1 = (vpath 0).1)
    (hy0 : D.Adj y (vpath 0).1) (hD : D.IsTournament) :
    (∀ (r : ℕ) (hr : r < b₂), D.Adj y (vpath ⟨r, by omega⟩).1) ∧
    (i + b₂ < k) ∧
    (∀ h : i + b₂ < k, D.Adj (vpath ⟨b₂, by omega⟩).1 y) := by
  let vp' := (Copy.ofEmbedding (embInsert D (D.outNeighborSet v) y)).comp vpath
  let y_el : ↑(insert y (D.outNeighborSet v)) := ⟨y, Set.mem_insert y _⟩
  have hy_not_rg : y_el ∉ Set.range vp' := fun ⟨t, ht⟩ ↦
    hy_not ((show (vpath t).1 = y from
      (comp_embInsert_val vpath t).symm.trans (congrArg Subtype.val ht)) ▸ (vpath t).2)
  have hki_eq : k - i = (k - (i + 1)) + 1 := by omega
  let d_ext : Fin ((k - (i + 1)) + 1) → Bool :=
    fun t ↦ sliceDirs dirs i k le_rfl (t.cast hki_eq.symm)
  have h_insert : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjb : j ≤ b₂),
      D.Adj y (vpath ⟨j - 1, by omega⟩).1 →
      (∀ hjlt : j < k - (i + 1) + 1,
        D.orientedPathDirAdj (dirs ⟨i + j, by omega⟩) y (vpath ⟨j, hjlt⟩).1) → False := by
    intro j hj1 hjb hprev hnxt
    have hleft : ∀ (m : ℕ) (hm : m + 1 < j),
        sliceDirs dirs (i + 1) k le_rfl ⟨m, by omega⟩ = d_ext ⟨m, by omega⟩ := fun m hm ↦ by
      simp only [d_ext, sliceDirs_apply, Fin.cast_mk]
      rw [hfalse (i + 1 + m) (by omega) (by omega) (by omega),
        hfalse (i + m) (by omega) (by omega) (by omega)]
    have hright : ∀ (m : ℕ), j ≤ m → ∀ (hm2 : m < k - (i + 1)),
        sliceDirs dirs (i + 1) k le_rfl ⟨m, hm2⟩ = d_ext ⟨m + 1, by omega⟩ := fun m _ hm2 ↦ by
      simp only [d_ext, sliceDirs_apply, Fin.cast_mk]; congr 1; ext; dsimp; omega
    have hprev' : 0 < j → (D.induce (insert y (D.outNeighborSet v))).orientedPathDirAdj
        (d_ext ⟨j - 1, by omega⟩) (vp' ⟨j - 1, by omega⟩) y_el := fun _ ↦ by
      simp only [d_ext, sliceDirs_apply, Fin.cast_mk]
      rw [hfalse (i + (j - 1)) (by omega) (by omega) (by omega),
        orientedPathDirAdj_false, induce_adj, comp_embInsert_val]; exact hprev
    have hnext' : ∀ hjlt : j < k - (i + 1) + 1,
        (D.induce (insert y (D.outNeighborSet v))).orientedPathDirAdj
          (d_ext ⟨j, hjlt⟩) y_el (vp' ⟨j, hjlt⟩) := fun hjlt ↦ by
      simp only [d_ext, sliceDirs_apply, Fin.cast_mk]
      have hstep := hnxt hjlt
      cases hd : dirs ⟨i + j, by omega⟩
      · rw [hd, orientedPathDirAdj_false] at hstep
        rw [orientedPathDirAdj_false, induce_adj, comp_embInsert_val]; exact hstep
      · rw [hd, orientedPathDirAdj_true] at hstep
        rw [orientedPathDirAdj_true, induce_adj, comp_embInsert_val]; exact hstep
    let w₀ := orientedPathInsertAt (dirs := d_ext) vp' y_el hy_not_rg j (by omega)
      hleft hright hprev' hnext'
    let w := orientedPathCast hki_eq.symm (fun _ ↦ rfl) w₀
    refine hno_w ⟨w, ?_⟩
    have h0 := orientedPathInsertAt_zero_of_pos (dirs := d_ext) vp' y_el hy_not_rg j (by omega)
      hleft hright hprev' hnext' (by omega)
    rw [show w 0 = w₀ 0 from orientedPathCast_zero _ _ _, h0]; exact comp_embInsert_val vpath 0
  have hall : ∀ (r : ℕ) (hr : r < b₂), D.Adj y (vpath ⟨r, by omega⟩).1 := by
    intro r; induction r with
    | zero => intro _; exact hy0
    | succ r ih_r =>
      intro hr; by_contra hnot_adj
      have hne : y ≠ (vpath ⟨r + 1, by omega⟩).1 := fun h ↦ hy_not (h ▸ (vpath _).2)
      exact h_insert (r + 1) (by omega) (by omega) (ih_r (by omega)) fun _ ↦ by
        rw [hfalse (i + (r + 1)) (by omega) (by omega) (by omega), orientedPathDirAdj_false]
        exact (hD.adj_or_adj hne).resolve_left hnot_adj
  have hlt_k : i + b₂ < k := by
    by_contra hge
    exact h_insert b₂ hb2_pos le_rfl (hall (b₂ - 1) (by omega)) fun hjlt ↦ by omega
  refine ⟨hall, hlt_k, fun h ↦ ?_⟩
  by_contra hnot_adj
  have hne : (vpath ⟨b₂, by omega⟩).1 ≠ y := fun hEq ↦ hy_not (hEq ▸ (vpath _).2)
  exact h_insert b₂ hb2_pos le_rfl (hall (b₂ - 1) (by omega)) fun _ ↦ by
    rw [hnext_true h, orientedPathDirAdj_true]; exact (hD.adj_or_adj hne).resolve_left hnot_adj

private lemma case_one_b1_eq_one_t_ge_three {V : Type u} [Fintype V] {D : Digraph V}
    {n k i b₂ : ℕ} {dirs : Fin k → Bool} {v : V}
    (ih : RosenfeldIH.{u} n) (hD : D.IsTournament)
    (hk : k + 1 = n) (hv : D.inDegree v = i) (hi3 : 3 ≤ i) (hb2_ge : 2 ≤ b₂) (hb2_lt : i + b₂ < k)
    [Fintype ↑(D.inNeighborSet v)]
    (hex1 : (D.induce (D.inNeighborSet v)).IsGrunbaumException)
    (had1 : (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) (by omega))).IsAntiDirected)
    (hback : dirs ⟨i - 2, by omega⟩ = false) (hxi : dirs ⟨i - 1, by omega⟩ = true)
    (hfalse : ∀ (j : ℕ), i ≤ j → j < i + b₂ → ∀ (hj : j < k), dirs ⟨j, hj⟩ = false)
    (hnext_true : dirs ⟨i + b₂, hb2_lt⟩ = true)
    (vpath : (orientedPath (k - (i + 1)) (sliceDirs dirs (i + 1) k le_rfl)).Copy
      (D.induce (D.outNeighborSet v)))
    (hdom : ∀ x ∈ D.inNeighborSet v, ∀ (r : ℕ) (hr : r < b₂), D.Adj x (vpath ⟨r, by omega⟩).1)
    (hvt1 : ∀ x ∈ D.inNeighborSet v, D.Adj (vpath ⟨b₂, by omega⟩).1 x) :
    (orientedPath k dirs).ContainsCopy D := by
  classical
  have hcard1 : Fintype.card ↑(D.inNeighborSet v) = i := by rw [card_inNeighborSet_eq, hv]
  obtain ⟨⟨y, hy1⟩⟩ : Nonempty ↑(D.inNeighborSet v) := Fintype.card_pos_iff.mp (by omega)
  let v0 : V := (vpath 0).1
  obtain ⟨f_pre, hf_last⟩ := exists_copy_prefix_end_at_of_grunbaum ih hD hex1 hcard1
    (by omega) (fun h1 ↦ not_mem_in_and_out hD h1 (vpath 0).2 rfl)
    (.inl fun u hu ↦ hdom u hu 0 (by omega)) (isAntiDirected_slice_prefix (by omega) had1)
    (by simpa [sliceDirs_apply] using hback) (by simpa [sliceDirs_apply] using hxi) hy1
  let f₁_sub := orientedPathSubslice f_pre 0 (i - 1) (by omega) (by omega)
  let f₁ : (orientedPath ((i - 1) - 0) (sliceDirs dirs 0 (i - 1) (by omega))).Copy D :=
    orientedPathCast (by omega) (fun j ↦ by simp [sliceDirs_apply])
      ((Copy.induce D (insert v0 (D.inNeighborSet v))).comp f₁_sub)
  have hf₁_range : Set.range f₁ ⊆ (D.inNeighborSet v \ {y}) ∪ {v0} := by
    rintro x ⟨t, rfl⟩
    have ht_lt : t.val < i := by have := t.isLt; omega
    rw [show f₁ t = (f_pre ⟨t.val, by omega⟩).1 from by simp [f₁, f₁_sub, orientedPathCast_apply]]
    have hne_y : (f_pre ⟨t.val, by omega⟩).1 ≠ y := fun hEq ↦ by
      have hv' := congrArg Fin.val (f_pre.injective (Subtype.ext (hEq.trans hf_last.symm)))
      simp at hv'; omega
    rcases (f_pre ⟨t.val, by omega⟩).2 with h0 | h1; exacts [.inr h0, .inl ⟨h1, hne_y⟩]
  have hvi_adj_y : D.Adj (f₁ (Fin.last ((i - 1) - 0))) y := by
    have hstep := orientedPath_step f_pre ⟨i - 1, by omega⟩
    simp only [sliceDirs_apply, Nat.zero_add, hxi, orientedPathDirAdj_true, induce_adj] at hstep
    rw [show f₁ (Fin.last ((i - 1) - 0)) = (f_pre ⟨i - 1, by omega⟩).1 from by simp [f₁, f₁_sub]]
    rwa [show (⟨i - 1, by omega⟩ : Fin i).succ = Fin.last i from Fin.ext (by simp; omega),
      hf_last] at hstep
  have hvi_mem1 : f₁ (Fin.last ((i - 1) - 0)) ∈ D.inNeighborSet v := by
    rcases hf₁_range ⟨Fin.last ((i - 1) - 0), rfl⟩ with h1 | h0
    exacts [h1.1, (hD.isOriented.not_adj_symm (hdom y hy1 0 (by omega)) (h0 ▸ hvi_adj_y)).elim]
  let qFun : Fin (b₂ - 1 + 1) → V := fun s ↦
    if hs : s.val + 2 < b₂ then (vpath ⟨s.val + 1, by omega⟩).1
    else if s.val + 2 = b₂ then y else (vpath ⟨b₂, by omega⟩).1
  have hq_inj : Function.Injective qFun := fun s₁ s₂ hEq ↦ by
    have hs1 : s₁.val < b₂ := by have := s₁.isLt; omega
    have hs2 : s₂.val < b₂ := by have := s₂.isLt; omega
    simp only [qFun] at hEq
    split_ifs at hEq
    all_goals first
      | exact Fin.ext (by omega)
      | exact (not_mem_in_and_out hD hy1 (vpath _).2 hEq).elim
      | exact (not_mem_in_and_out hD hy1 (vpath _).2 hEq.symm).elim
      | (have hv' := congrArg Fin.val (vpath.injective (Subtype.ext hEq)); simp at hv'
         exact Fin.ext (by omega))
  let qCopy₀ : (orientedPath (b₂ - 1) (sliceDirs dirs i (i + b₂ - 1) (by omega) ∘
      Fin.cast (by omega))).Copy D :=
    ofOrientedPathDirAdj qFun hq_inj fun s ↦ by
      have hs : s.val + 1 < b₂ := by have := s.isLt; omega
      simp only [Function.comp_apply, sliceDirs_apply, Fin.val_cast]
      rw [hfalse (i + s.val) (by omega) (by omega) (by omega), orientedPathDirAdj_false]
      by_cases h1 : s.val + 3 < b₂
      · rw [show qFun s.castSucc = (vpath ⟨s.val + 1, by omega⟩).1 from by
              simp only [qFun, Fin.val_castSucc]; split_ifs <;> first | omega | rfl,
            show qFun s.succ = (vpath ⟨s.val + 2, by omega⟩).1 from by
              simp only [qFun, Fin.val_succ]; split_ifs <;> first | omega | rfl]
        have hstep := orientedPath_step vpath ⟨s.val + 1, by omega⟩
        simp only [sliceDirs_apply] at hstep
        rwa [hfalse (i + 1 + (s.val + 1)) (by omega) (by omega) (by omega),
          orientedPathDirAdj_false, induce_adj] at hstep
      · by_cases h2 : s.val + 3 = b₂
        · rw [show qFun s.castSucc = (vpath ⟨s.val + 1, by omega⟩).1 from by
                simp only [qFun, Fin.val_castSucc]; split_ifs <;> first | omega | rfl,
              show qFun s.succ = y from by
                simp only [qFun, Fin.val_succ]; split_ifs <;> first | omega | rfl]
          exact hdom y hy1 (s.val + 1) (by omega)
        · rw [show qFun s.castSucc = y from by
                simp only [qFun, Fin.val_castSucc]; split_ifs <;> first | omega | rfl,
              show qFun s.succ = (vpath ⟨b₂, by omega⟩).1 from by
                simp only [qFun, Fin.val_succ]; split_ifs <;> first | omega | rfl]
          exact hvt1 y hy1
  let qCopy : (orientedPath ((i + b₂ - 1) - (i - 1 + 1))
      (sliceDirs dirs (i - 1 + 1) (i + b₂ - 1) (by omega))).Copy D :=
    orientedPathCast (by omega) (fun j ↦ by
      simp only [Function.comp_apply, sliceDirs_apply, Fin.val_cast]; congr 1; ext; dsimp; omega)
      qCopy₀
  have hq0_adj : D.Adj (f₁ (Fin.last ((i - 1) - 0))) (qCopy 0) := by
    rw [show qCopy 0 = qFun 0 from by simp [qCopy, qCopy₀]]
    simp only [qFun, Fin.val_zero, Nat.zero_add]
    split_ifs <;> first | exact hdom _ hvi_mem1 1 (by omega) | exact hvi_adj_y | omega
  have hqlast_eq : qCopy (Fin.last ((i + b₂ - 1) - (i - 1 + 1))) = (vpath ⟨b₂, by omega⟩).1 := by
    rw [show qCopy (Fin.last _) = qFun (Fin.last (b₂ - 1)) from by simp [qCopy, qCopy₀]]
    simp only [qFun, Fin.val_last]; split_ifs <;> first | omega | rfl
  have hq_range : Set.range qCopy ⊆
      {y} ∪ ((fun r : Fin (k - (i + 1) + 1) ↦ (vpath r).1) ''
        {r : Fin (k - (i + 1) + 1) | (1 ≤ r.val ∧ r.val + 1 < b₂) ∨ r.val = b₂}) := by
    rw [show Set.range qCopy = Set.range qCopy₀ from range_orientedPathCast _ _ _]
    rintro x ⟨s, rfl⟩
    rw [show qCopy₀ s = qFun s from ofOrientedPathDirAdj_apply _ _ _ s]; simp only [qFun]
    split_ifs with h1 h2
    · exact .inr ⟨⟨s.val + 1, by omega⟩, .inl ⟨Nat.succ_pos _, h1⟩, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨⟨b₂, by omega⟩, .inr rfl, rfl⟩
  let idxR : Finset (Fin (k - (i + 1) + 1)) :=
    Finset.univ.filter fun r ↦ r.val = b₂ - 1 ∨ b₂ + 1 ≤ r.val
  let R₀ : Set V := (fun r : Fin (k - (i + 1) + 1) ↦ (vpath r).1) '' (idxR : Set _)
  have hcard_idxR : #idxR = k - (i + b₂) := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (k - (i + 1) + 1))))
      (p := fun r ↦ r.val = b₂ - 1 ∨ b₂ + 1 ≤ r.val)
    let g_c : Fin b₂ → Fin (k - (i + 1) + 1) := fun j ↦
      if j.val + 1 < b₂ then ⟨j.val, by omega⟩ else ⟨b₂, by omega⟩
    have hcard_comp : #(Finset.univ.filter fun r : Fin (k - (i + 1) + 1) ↦
        ¬ (r.val = b₂ - 1 ∨ b₂ + 1 ≤ r.val)) = b₂ := by
      refine (Finset.card_bij (s := (Finset.univ : Finset (Fin b₂))) (fun j _ ↦ g_c j)
        (fun j _ ↦ by
          have hj := j.isLt
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, g_c]
          split_ifs <;> simp <;> omega)
        (fun j₁ _ j₂ _ h ↦ by
          have hj1 := j₁.isLt; have hj2 := j₂.isLt; dsimp only [g_c] at h; split_ifs at h
          all_goals (have hv' := congrArg Fin.val h; simp at hv'; exact Fin.ext (by omega)))
        (fun r hr ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          have ⟨hr1, hr2⟩ := not_or.mp hr
          by_cases hlt : r.val + 1 < b₂
          · exact ⟨⟨r.val, by omega⟩, Finset.mem_univ _, by simp [g_c, hlt]⟩
          · refine ⟨⟨b₂ - 1, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
            have hnot : ¬ (b₂ - 1) + 1 < b₂ := by omega
            simp only [g_c, hnot, ↓reduceIte]; omega)).symm.trans (by simp)
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    change #idxR + _ = k - (i + 1) + 1 at hsum; omega
  have hcard_R₀ : Fintype.card R₀ = k - (i + b₂) := by
    have hinj : Function.Injective (fun r : Fin (k - (i + 1) + 1) ↦ (vpath r).1) :=
      fun _ _ h ↦ vpath.injective (Subtype.ext h)
    rw [card_coe_eq_ncard, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, hcard_idxR]
  have hR₀_sub : R₀ ⊆ D.outNeighborSet v := by rintro _ ⟨r, -, rfl⟩; exact (vpath r).2
  obtain ⟨w_tail, hw0⟩ := exists_copy_tail_starting_at_v_or_vt ih hD
    (fun hv_in ↦ not_mem_out_of_eq hD (hR₀_sub hv_in) rfl) (fun u hu ↦ hR₀_sub hu)
    ⟨⟨b₂ - 1, by omega⟩, by simp [idxR], rfl⟩ hcard_R₀.symm (by omega) (by omega)
    (d := sliceDirs dirs (i + b₂) k le_rfl) (by simpa [sliceDirs_apply] using hnext_true)
  let w₀ : (orientedPath (k - (i + b₂ - 1 + 1))
      (sliceDirs dirs (i + b₂ - 1 + 1) k le_rfl)).Copy D :=
    orientedPathCast (by omega)
      (fun j ↦ by simp only [sliceDirs_apply]; congr 1; ext; dsimp; omega)
      ((Copy.induce D (insert v R₀)).comp w_tail)
  have hw₀_sub : Set.range w₀ ⊆ insert v R₀ := by
    rw [range_orientedPathCast]; exact range_comp_induce_subset w_tail
  have hdisj_f1_q : Disjoint (Set.range f₁) (Set.range qCopy) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
      rcases hq_range hx2 with hxy | ⟨r, hr, hxr⟩
      · rcases hf₁_range hx1 with ⟨_, hne⟩ | h0
        exacts [hne hxy, not_mem_in_and_out hD hy1 (vpath 0).2 (hxy.symm.trans h0)]
      · rcases hf₁_range hx1 with ⟨h1', _⟩ | h0
        · exact not_mem_in_and_out hD h1' (vpath r).2 hxr.symm
        · have hrv : r.val = 0 := congrArg Fin.val (vpath.injective (Subtype.ext (hxr.trans h0)))
          rcases hr with ⟨h1, _⟩ | h2 <;> omega
  have hdisj_f1_w : Disjoint (Set.range f₁) (Set.range w₀) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
      rcases hw₀_sub hx2 with hxv | ⟨r, hr, hxr⟩
      · rcases hf₁_range hx1 with ⟨h1', _⟩ | h0
        exacts [not_mem_in_of_eq hD h1' hxv, not_mem_out_of_eq hD (vpath 0).2 (h0.symm.trans hxv)]
      · rcases hf₁_range hx1 with ⟨h1', _⟩ | h0
        · exact not_mem_in_and_out hD h1' (vpath r).2 hxr.symm
        · simp only [Finset.mem_coe, idxR, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          have hrv : r.val = 0 := congrArg Fin.val (vpath.injective (Subtype.ext (hxr.trans h0)))
          omega
  have hdisj_q_w : Disjoint (Set.range qCopy) (Set.range w₀) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
      rcases hw₀_sub hx2 with hxv | ⟨r₂, hr₂, hxr2⟩
      · rcases hq_range hx1 with hEq | ⟨r₁, _, hEq⟩
        exacts [not_mem_in_of_eq hD hy1 (hEq.symm.trans hxv),
          not_mem_out_of_eq hD (vpath r₁).2 (hEq.trans hxv)]
      · simp only [Finset.mem_coe, idxR, Finset.mem_filter, Finset.mem_univ, true_and] at hr₂
        rcases hq_range hx1 with hEq | ⟨r₁, hr₁, hEq⟩
        · exact not_mem_in_and_out hD hy1 (vpath r₂).2 (hEq.symm.trans hxr2.symm)
        · have hrv : r₁.val = r₂.val :=
            congrArg Fin.val (vpath.injective (Subtype.ext (hEq.trans hxr2.symm)))
          rcases hr₁ with ⟨_, hlt⟩ | heq <;> rcases hr₂ with h2a | h2b <;> omega
  have hbridge_qw : D.Adj (w₀ 0) (qCopy (Fin.last ((i + b₂ - 1) - (i - 1 + 1)))) := by
    rw [hqlast_eq, show w₀ 0 = (w_tail 0).1 from by simp [w₀]]
    rcases hw0 with hv0' | hvt'
    · rw [hv0']; exact (vpath ⟨b₂, by omega⟩).2
    · rw [hvt']
      have hstep := orientedPath_step vpath ⟨b₂ - 1, by omega⟩
      simp only [sliceDirs_apply] at hstep
      rw [show (⟨i + 1 + (b₂ - 1), by omega⟩ : Fin k) = ⟨i + b₂, hb2_lt⟩ from
            Fin.ext (by dsimp; omega), hnext_true, orientedPathDirAdj_true, induce_adj] at hstep
      rwa [show (⟨b₂ - 1, by omega⟩ : Fin (k - (i + 1))).castSucc = ⟨b₂ - 1, by omega⟩ from rfl,
        show (⟨b₂ - 1, by omega⟩ : Fin (k - (i + 1))).succ = ⟨b₂, by omega⟩ from
          Fin.ext (by dsimp; omega)] at hstep
  let fq := sliceJoin (by omega : 0 ≤ i - 1) (by omega : (i - 1) + 1 ≤ i + b₂ - 1) (by omega)
    f₁ qCopy (by rw [hxi, orientedPathDirAdj_true]; exact hq0_adj) hdisj_f1_q
  exact containsCopy_of_sliceZero (sliceJoin (by omega : 0 ≤ i + b₂ - 1)
    (by omega : (i + b₂ - 1) + 1 ≤ k) le_rfl fq w₀
    (by rw [hfalse (i + b₂ - 1) (by omega) (by omega) (by omega), orientedPathDirAdj_false,
      sliceJoin_last]; exact hbridge_qw)
    (by rw [range_sliceJoin, Set.disjoint_union_left]; exact ⟨hdisj_f1_w, hdisj_q_w⟩))

private lemma case_one_b1_eq_one_t_eq_two {V : Type u} [Fintype V] {D : Digraph V}
    {n k i : ℕ} {dirs : Fin k → Bool} {v : V}
    (ih : RosenfeldIH.{u} n) (hD : D.IsTournament)
    (hk : k + 1 = n) (hv : D.inDegree v = i) (hi3 : 3 ≤ i) (hi_le_out : i ≤ k - i)
    [Fintype ↑(D.inNeighborSet v)]
    (hex1 : (D.induce (D.inNeighborSet v)).IsGrunbaumException)
    (had1 : (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) (by omega))).IsAntiDirected)
    (hback : dirs ⟨i - 2, by omega⟩ = false) (hxi : dirs ⟨i - 1, by omega⟩ = true)
    (hdi : dirs ⟨i, by omega⟩ = false) (hdi1 : dirs ⟨i + 1, by omega⟩ = true)
    (vpath : (orientedPath (k - (i + 1)) (sliceDirs dirs (i + 1) k le_rfl)).Copy
      (D.induce (D.outNeighborSet v)))
    (hdom0 : ∀ x ∈ D.inNeighborSet v, D.Adj x (vpath 0).1)
    (hvt1 : ∀ x ∈ D.inNeighborSet v, D.Adj (vpath ⟨1, by omega⟩).1 x) :
    (orientedPath k dirs).ContainsCopy D := by
  classical
  have hcard1 : Fintype.card ↑(D.inNeighborSet v) = i := by rw [card_inNeighborSet_eq, hv]
  have hodd : i % 2 = 1 := by rcases hex1.card_eq with h | h | h <;> omega
  have hpar := antipath_parity_dirs hi3 (by omega) hodd had1 hback
  have hd0 : dirs ⟨0, by omega⟩ = true := by simpa using hpar 0 (by omega)
  have hdi3 : dirs ⟨i - 3, by omega⟩ = true := by
    have h := hpar (i - 3) (by omega); rw [show (i - 3) % 2 = 0 by omega] at h; simpa using h
  let tail2_sub := orientedPathSubslice vpath 2 (k - (i + 1)) (by omega) le_rfl
  let tail2 : (orientedPath (k - (i + 3)) (sliceDirs dirs (i + 3) k le_rfl)).Copy D :=
    orientedPathCast (by omega)
      (fun j ↦ by simp only [sliceDirs_apply]; congr 1; ext; dsimp; omega)
      ((Copy.induce D (D.outNeighborSet v)).comp tail2_sub)
  have htail2_zero : tail2 0 = (vpath ⟨2, by omega⟩).1 := by simp [tail2, tail2_sub]
  have htail2_range : ∀ x ∈ Set.range tail2,
      ∃ r : Fin (k - (i + 1) + 1), 2 ≤ r.val ∧ (vpath r).1 = x := by
    rintro x ⟨t, rfl⟩
    exact ⟨⟨2 + t.val, by omega⟩, by simp, by simp [tail2, tail2_sub, orientedPathCast_apply]⟩
  have htail2_sub2 : Set.range tail2 ⊆ D.outNeighborSet v := fun x hx ↦ by
    obtain ⟨r, _, rfl⟩ := htail2_range x hx; exact (vpath r).2
  have hv_not_t2 : v ∉ Set.range tail2 := fun h ↦ not_mem_out_of_eq hD (htail2_sub2 h) rfl
  have hvp0_not_t2 : (vpath 0).1 ∉ Set.range tail2 := fun h ↦ by
    obtain ⟨r, hr, hEq⟩ := htail2_range _ h
    have hv' : r.val = 0 := congrArg Fin.val (vpath.injective (Subtype.ext hEq)); omega
  have hvp1_not_t2 : (vpath ⟨1, by omega⟩).1 ∉ Set.range tail2 := fun h ↦ by
    obtain ⟨r, hr, hEq⟩ := htail2_range _ h
    have hv' : r.val = 1 := congrArg Fin.val (vpath.injective (Subtype.ext hEq)); omega
  have hvp01_ne : (vpath 0).1 ≠ (vpath ⟨1, by omega⟩).1 := fun h ↦ by
    have hv' := congrArg Fin.val (vpath.injective (Subtype.ext h)); simp at hv'
  have hdisj_t1_t2 : Disjoint (D.inNeighborSet v) (Set.range tail2) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_mem_in_and_out hD h1 (htail2_sub2 h2) rfl
  cases hdi2 : dirs ⟨i + 2, by omega⟩
  · by_cases hex_y : ∃ y ∈ D.inNeighborSet v, D.Adj (vpath ⟨2, by omega⟩).1 y
    · obtain ⟨y, hy1, hvy⟩ := hex_y
      have hcard_ny : Fintype.card ↑(D.inNeighborSet v \ {y}) = i - 1 := by
        rw [card_sdiff_singleton_eq hy1, hcard1]
      obtain ⟨u₁, u₂, hu12⟩ := Fintype.exists_pair_of_one_lt_card
        (α := ↑(D.inNeighborSet v \ {y})) (by omega)
      obtain ⟨a, b, ha1, hb1, hay, hby, hab⟩ : ∃ a b : V, a ∈ D.inNeighborSet v ∧
          b ∈ D.inNeighborSet v ∧ a ≠ y ∧ b ≠ y ∧ D.Adj a b := by
        rcases hD.adj_or_adj (fun h ↦ hu12 (Subtype.ext h)) with h12 | h21
        exacts [⟨u₁.1, u₂.1, u₁.2.1, u₂.2.1, u₁.2.2, u₂.2.2, h12⟩,
          ⟨u₂.1, u₁.1, u₂.2.1, u₁.2.1, u₂.2.2, u₁.2.2, h21⟩]
      have hab_ne : a ≠ b := hD.isLoopless.ne_of_adj hab
      let S' : Set V := insert v (D.inNeighborSet v \ {a, b, y})
      have hv_not_S' : v ∉ D.inNeighborSet v \ {a, b, y} := fun h ↦ not_mem_in_of_eq hD h.1 rfl
      have hcard_S' : Fintype.card S' = i - 2 := by
        have hsub : D.inNeighborSet v \ {a, b, y} = ((D.inNeighborSet v \ {y}) \ {a}) \ {b} := by
          ext u; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        have hc2 : Fintype.card ↑((D.inNeighborSet v \ {y}) \ {a}) = i - 2 := by
          rw [card_sdiff_singleton_eq (S := D.inNeighborSet v \ {y}) ⟨ha1, hay⟩, hcard_ny]; omega
        have hc3 : Fintype.card ↑(((D.inNeighborSet v \ {y}) \ {a}) \ {b}) = i - 3 := by
          rw [card_sdiff_singleton_eq (S := (D.inNeighborSet v \ {y}) \ {a})
            ⟨⟨hb1, hby⟩, hab_ne.symm⟩, hc2]; omega
        rw [card_insert_of_notMem hv_not_S', show Fintype.card ↑(D.inNeighborSet v \ {a, b, y}) =
          i - 3 by simpa [hsub] using hc3]; omega
      obtain ⟨g_pre⟩ := ((rosenfeldIH_iff n).mp ih) (D.induce S') (by omega) (hD.induce S')
        (i - 3) (sliceDirs dirs 0 (i - 3) (by omega)) (by omega)
        (fun h ↦ not_isGrunbaumException_of_outDegree_eq_zero
          (outDegree_insert_eq_zero hD (S := D.inNeighborSet v \ {a, b, y}) fun _ hu ↦ hu.1) h.1)
      let p0 : (orientedPath ((i - 3) - 0) (sliceDirs dirs 0 (i - 3) (by omega))).Copy D :=
        (Copy.induce D S').comp g_pre
      have hp0_sub : Set.range p0 ⊆ S' := range_comp_induce_subset g_pre
      let p1 := sliceSnoc (by omega : 0 ≤ i - 3) (by omega) p0 (vpath 0).1
        (fun h ↦ by rcases hp0_sub h with hEq | h1
                    exacts [not_mem_out_of_eq hD (vpath 0).2 hEq,
                      not_mem_in_and_out hD h1.1 (vpath 0).2 rfl])
        (by rw [hdi3, orientedPathDirAdj_true]
            rcases hp0_sub ⟨Fin.last (i - 3 - 0), rfl⟩ with hEq | h1
            · rw [hEq]; exact (vpath 0).2
            · exact hdom0 _ h1.1)
      let p2 := sliceSnoc (by omega : 0 ≤ i - 3 + 1) (by omega) p1 a
        (by rw [range_sliceSnoc]; rintro (hEq | h)
            · exact not_mem_in_and_out hD ha1 (vpath 0).2 hEq
            · rcases hp0_sub h with hEq | ⟨_, hnot⟩
              exacts [not_mem_in_of_eq hD ha1 hEq, hnot (.inl rfl)])
        (by rw [show (⟨i - 3 + 1, by omega⟩ : Fin k) = ⟨i - 2, by omega⟩ from
              Fin.ext (by dsimp; omega), hback, orientedPathDirAdj_false, sliceSnoc_last]
            exact hdom0 a ha1)
      let p3 := sliceSnoc (by omega : 0 ≤ i - 3 + 1 + 1) (by omega) p2 b
        (by rw [range_sliceSnoc, range_sliceSnoc]; rintro (hEq | hEq | h)
            · exact hab_ne hEq.symm
            · exact not_mem_in_and_out hD hb1 (vpath 0).2 hEq
            · rcases hp0_sub h with hEq | ⟨_, hnot⟩
              exacts [not_mem_in_of_eq hD hb1 hEq, hnot (.inr (.inl rfl))])
        (by rw [show (⟨i - 3 + 1 + 1, by omega⟩ : Fin k) = ⟨i - 1, by omega⟩ from
              Fin.ext (by dsimp; omega), hxi, orientedPathDirAdj_true, sliceSnoc_last]; exact hab)
      let p4 := sliceSnoc (by omega : 0 ≤ i - 3 + 1 + 1 + 1) (by omega) p3 (vpath ⟨1, by omega⟩).1
        (by rw [range_sliceSnoc, range_sliceSnoc, range_sliceSnoc]; rintro (hEq | hEq | hEq | h)
            · exact not_mem_in_and_out hD hb1 (vpath ⟨1, by omega⟩).2 hEq.symm
            · exact not_mem_in_and_out hD ha1 (vpath ⟨1, by omega⟩).2 hEq.symm
            · exact hvp01_ne hEq.symm
            · rcases hp0_sub h with hEq | h1
              exacts [not_mem_out_of_eq hD (vpath ⟨1, by omega⟩).2 hEq,
                not_mem_in_and_out hD h1.1 (vpath ⟨1, by omega⟩).2 rfl])
        (by rw [show (⟨i - 3 + 1 + 1 + 1, by omega⟩ : Fin k) = ⟨i, by omega⟩ from
              Fin.ext (by dsimp; omega), hdi, orientedPathDirAdj_false, sliceSnoc_last]
            exact hvt1 b hb1)
      let p5 := sliceSnoc (by omega : 0 ≤ i - 3 + 1 + 1 + 1 + 1) (by omega) p4 y
        (by rw [range_sliceSnoc, range_sliceSnoc, range_sliceSnoc, range_sliceSnoc]
            rintro (hEq | hEq | hEq | hEq | h)
            · exact not_mem_in_and_out hD hy1 (vpath ⟨1, by omega⟩).2 hEq
            · exact hby hEq.symm
            · exact hay hEq.symm
            · exact not_mem_in_and_out hD hy1 (vpath 0).2 hEq
            · rcases hp0_sub h with hEq | ⟨_, hnot⟩
              exacts [not_mem_in_of_eq hD hy1 hEq, hnot (.inr (.inr rfl))])
        (by rw [show (⟨i - 3 + 1 + 1 + 1 + 1, by omega⟩ : Fin k) = ⟨i + 1, by omega⟩ from
              Fin.ext (by dsimp; omega), hdi1, orientedPathDirAdj_true, sliceSnoc_last]
            exact hvt1 y hy1)
      let p5' : (orientedPath ((i + 2) - 0) (sliceDirs dirs 0 (i + 2) (by omega))).Copy D :=
        orientedPathCast (by omega) (fun j ↦ by simp [sliceDirs_apply]) p5
      have hp5'_last : p5' (Fin.last (i + 2 - 0)) = y := by
        rw [orientedPathCast_last]; exact sliceSnoc_last _ _
      have hdisj : Disjoint (Set.range p5') (Set.range tail2) := by
        rw [range_orientedPathCast, range_sliceSnoc, range_sliceSnoc, range_sliceSnoc,
          range_sliceSnoc, range_sliceSnoc]
        refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
        rcases hx1 with hEq | hEq | hEq | hEq | hEq | h
        · exact Set.disjoint_left.mp hdisj_t1_t2 (hEq ▸ hy1) hx2
        · exact hvp1_not_t2 (hEq ▸ hx2)
        · exact Set.disjoint_left.mp hdisj_t1_t2 (hEq ▸ hb1) hx2
        · exact Set.disjoint_left.mp hdisj_t1_t2 (hEq ▸ ha1) hx2
        · exact hvp0_not_t2 (hEq ▸ hx2)
        · rcases hp0_sub h with hEq | h1
          exacts [hv_not_t2 (hEq ▸ hx2), Set.disjoint_left.mp hdisj_t1_t2 h1.1 hx2]
      exact containsCopy_of_sliceZero (sliceJoin (by omega : 0 ≤ i + 2) (by omega : i + 3 ≤ k)
        le_rfl p5' tail2 (by rw [hdi2, orientedPathDirAdj_false, htail2_zero, hp5'_last]; exact hvy)
        hdisj)
    · push Not at hex_y
      have hdom2 : ∀ y ∈ D.inNeighborSet v, D.Adj y (vpath ⟨2, by omega⟩).1 := fun y hy1 ↦
        (hD.adj_or_adj fun h ↦ not_mem_in_and_out hD hy1 (vpath ⟨2, by omega⟩).2 h)
          |>.resolve_right (hex_y y hy1)
      obtain ⟨⟨z, hz1⟩⟩ : Nonempty ↑(D.inNeighborSet v) := Fintype.card_pos_iff.mp (by omega)
      let S₁ : Set V := insert (vpath ⟨1, by omega⟩).1 (D.inNeighborSet v \ {z})
      have hvp1_not : (vpath ⟨1, by omega⟩).1 ∉ D.inNeighborSet v \ {z} := fun h ↦
        not_mem_in_and_out hD h.1 (vpath ⟨1, by omega⟩).2 rfl
      have hcard_S1 : Fintype.card S₁ = i := by
        rw [card_insert_of_notMem hvp1_not, card_sdiff_singleton_eq hz1, hcard1]; omega
      have hf1_ex : ∃ f : (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) (by omega))).Copy
          (D.induce S₁), (f (Fin.last (i - 1))).1 ≠ (vpath ⟨1, by omega⟩).1 := by
        by_cases hi_eq3 : i = 3
        · have hc2 : Fintype.card ↑(D.inNeighborSet v \ {z}) = 2 := by
            rw [card_sdiff_singleton_eq hz1, hcard1]; omega
          obtain ⟨u₁, u₂, hu12⟩ := Fintype.exists_pair_of_one_lt_card
            (α := ↑(D.inNeighborSet v \ {z})) (by omega)
          obtain ⟨a, b, ha_s, hb_s, hab⟩ : ∃ a b : V, a ∈ D.inNeighborSet v \ {z} ∧
              b ∈ D.inNeighborSet v \ {z} ∧ D.Adj a b := by
            rcases hD.adj_or_adj (fun h ↦ hu12 (Subtype.ext h)) with h12 | h21
            exacts [⟨u₁.1, u₂.1, u₁.2, u₂.2, h12⟩, ⟨u₂.1, u₁.1, u₂.2, u₁.2, h21⟩]
          have hab_ne : a ≠ b := hD.isLoopless.ne_of_adj hab
          have hne_a : (vpath ⟨1, by omega⟩).1 ≠ a := fun h ↦ hvp1_not (h ▸ ha_s)
          have hne_b : (vpath ⟨1, by omega⟩).1 ≠ b := fun h ↦ hvp1_not (h ▸ hb_s)
          let pts : Fin 3 → S₁ :=
            ![⟨(vpath ⟨1, by omega⟩).1, Set.mem_insert _ _⟩,
              ⟨b, Set.mem_insert_of_mem _ hb_s⟩, ⟨a, Set.mem_insert_of_mem _ ha_s⟩]
          have hpts_inj : Function.Injective pts := fun s₁ s₂ h ↦ by
            have hv' := congrArg Subtype.val h
            fin_cases s₁ <;> fin_cases s₂ <;> simp_all [pts, hab_ne.symm, hne_a.symm, hne_b.symm]
          let f3 : (orientedPath 2 (sliceDirs dirs 0 2 (by omega))).Copy (D.induce S₁) :=
            ofOrientedPathDirAdj pts hpts_inj fun j ↦ by
              fin_cases j
              · simp only [sliceDirs_apply, Nat.zero_add, hd0, orientedPathDirAdj_true,
                  induce_adj, pts]; exact hvt1 b hb_s.1
              · have h1 : dirs ⟨1, by omega⟩ = false := by simpa [hi_eq3] using hback
                simp only [sliceDirs_apply, Nat.zero_add, h1, orientedPathDirAdj_false,
                  induce_adj, pts]; exact hab
          let f3' : (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) (by omega))).Copy
              (D.induce S₁) :=
            orientedPathCast (by omega) (fun j ↦ by simp [sliceDirs_apply]) f3
          refine ⟨f3', ?_⟩
          rw [orientedPathCast_last, show f3 (Fin.last 2) = pts 2 from
            ofOrientedPathDirAdj_apply _ _ _ _]; exact hne_a.symm
        · have hi5 : 5 ≤ i := by rcases hex1.card_eq with h | h | h <;> omega
          let d1 : Fin (i - 1) → Bool := sliceDirs dirs 0 (i - 1) (by omega)
          let d1' : Fin (i - 1) → Bool := reverseDirs d1
          have hndir : ¬ IsDirectedDirs (i - 1) d1' := by
            rw [isAntiDirected_orientedPath_iff] at had1
            have hne := had1 0 (by omega)
            have hr0 : (⟨i - 2, by omega⟩ : Fin (i - 1)).rev = ⟨0, by omega⟩ :=
              Fin.ext (by simp [Fin.val_rev]; omega)
            have hr1 : (⟨i - 3, by omega⟩ : Fin (i - 1)).rev = ⟨1, by omega⟩ :=
              Fin.ext (by simp [Fin.val_rev]; omega)
            rw [isDirectedDirs_iff]; rintro (h | h)
            all_goals
              have h1 := h ⟨i - 2, by omega⟩; have h2 := h ⟨i - 3, by omega⟩
              simp only [d1', reverseDirs_apply, hr0, hr1] at h1 h2
              exact hne (bool_not_injective (h1.trans h2.symm))
          obtain ⟨g, hg0⟩ := simple_lemma_part_one ih (hD.induce S₁) (by omega) (by omega)
            (inDegree_insert_eq_zero hD (S := D.inNeighborSet v \ {z}) fun u hu ↦ hvt1 u hu.1)
            (by omega) hndir (by rintro ⟨h3, -⟩; omega)
          let f : (orientedPath (i - 1) d1).Copy (D.induce S₁) :=
            orientedPathCast rfl (fun j ↦ by simp [d1']) (orientedPathReverse g)
          refine ⟨f, fun hEq ↦ hg0 (Subtype.ext ?_)⟩; simpa [f] using hEq
      obtain ⟨f₁_in, hf₁_ne⟩ := hf1_ex
      let f₁ : (orientedPath ((i - 1) - 0) (sliceDirs dirs 0 (i - 1) (by omega))).Copy D :=
        (Copy.induce D S₁).comp f₁_in
      have hf₁_sub : Set.range f₁ ⊆ S₁ := range_comp_induce_subset f₁_in
      have hf₁_last1 : f₁ (Fin.last ((i - 1) - 0)) ∈ D.inNeighborSet v := by
        rcases (f₁_in (Fin.last (i - 1))).2 with hEq | h1; exacts [(hf₁_ne hEq).elim, h1.1]
      let R₂ : Set V := {u : V | ∃ r : Fin (k - (i + 1) + 1), 2 ≤ r.val ∧ (vpath r).1 = u}
      have hR₂_sub2 : R₂ ⊆ D.outNeighborSet v := fun _ ⟨r, _, hEq⟩ ↦ hEq ▸ (vpath r).2
      have hv_not_R₂ : v ∉ R₂ := fun h ↦ not_mem_out_of_eq hD (hR₂_sub2 h) rfl
      have hvp0_not_R₂ : (vpath 0).1 ∉ R₂ := fun ⟨r, hr, hEq⟩ ↦ by
        have hv' : r.val = 0 := congrArg Fin.val (vpath.injective (Subtype.ext hEq)); omega
      have hvp1_not_R₂ : (vpath ⟨1, by omega⟩).1 ∉ R₂ := fun ⟨r, hr, hEq⟩ ↦ by
        have hv' : r.val = 1 := congrArg Fin.val (vpath.injective (Subtype.ext hEq)); omega
      let g_tail2 : (orientedPath (k - (i + 3)) (sliceDirs dirs (i + 3) k le_rfl)).Copy
          (D.induce R₂) :=
        ofOrientedPathDirAdj (fun t ↦ ⟨tail2 t, htail2_range _ ⟨t, rfl⟩⟩)
          (fun _ _ h ↦ tail2.injective (congrArg Subtype.val h))
          (fun j ↦ by simpa [orientedPathDirAdj_def, induce_adj] using orientedPath_step tail2 j)
      let φ_c := (isoInduceComplInsert D hv_not_R₂).symm
      let g_c : (orientedPath ((k - (i + 2)) - 1)
          (sliceDirs (sliceDirs dirs (i + 2) k le_rfl) 1 (k - (i + 2)) le_rfl)).Copy
          ((D.induce (insert v R₂)).induce ({⟨v, Set.mem_insert v R₂⟩}ᶜ)) :=
        orientedPathCast (by omega)
          (fun j ↦ by simp only [sliceDirs_apply]; congr 1; ext; dsimp; omega)
          ((Copy.ofIso φ_c).comp g_tail2)
      obtain ⟨w_in, hw0⟩ := exists_copy_insert_source_at_origin_of_le
        (hD.induce (insert v R₂)) (inDegree_insert_eq_zero hD fun u hu ↦ hR₂_sub2 hu)
        (by omega : 1 ≤ k - (i + 2)) (by simpa [sliceDirs_apply] using hdi2) g_c
      have hw0_val : (w_in 0).1 = (vpath ⟨2, by omega⟩).1 := by
        have h' : (w_in 0).1 = (g_c 0).1.1 := congrArg Subtype.val hw0
        have hgc0 : g_c 0 = φ_c (g_tail2 0) := by
          simp only [g_c, orientedPathCast_zero, Copy.comp_apply, Copy.ofIso_apply]
        have hgt0 : g_tail2 0 = ⟨tail2 0, htail2_range _ ⟨0, rfl⟩⟩ :=
          ofOrientedPathDirAdj_apply _ _ _ 0
        rw [h', hgc0, hgt0]; simpa [φ_c, isoInduceComplInsert] using htail2_zero
      let w₀ : (orientedPath (k - (i + 2)) (sliceDirs dirs (i + 2) k le_rfl)).Copy D :=
        (Copy.induce D (insert v R₂)).comp w_in
      have hw₀_sub : Set.range w₀ ⊆ insert v R₂ := range_comp_induce_subset w_in
      let q1 := sliceSnoc (by omega : 0 ≤ i - 1) (by omega) f₁ (vpath 0).1
        (fun h ↦ by rcases hf₁_sub h with hEq | h1
                    exacts [hvp01_ne hEq, not_mem_in_and_out hD h1.1 (vpath 0).2 rfl])
        (by rw [hxi, orientedPathDirAdj_true]; exact hdom0 _ hf₁_last1)
      let q2 := sliceSnoc (by omega : 0 ≤ i - 1 + 1) (by omega) q1 z
        (by rw [range_sliceSnoc]; rintro (hEq | h)
            · exact not_mem_in_and_out hD hz1 (vpath 0).2 hEq
            · rcases hf₁_sub h with hEq | ⟨_, hnz⟩
              exacts [not_mem_in_and_out hD hz1 (vpath ⟨1, by omega⟩).2 hEq, hnz rfl])
        (by rw [show (⟨i - 1 + 1, by omega⟩ : Fin k) = ⟨i, by omega⟩ from Fin.ext (by dsimp; omega),
              hdi, orientedPathDirAdj_false, sliceSnoc_last]; exact hdom0 z hz1)
      let q2' : (orientedPath ((i + 1) - 0) (sliceDirs dirs 0 (i + 1) (by omega))).Copy D :=
        orientedPathCast (by omega) (fun j ↦ by simp [sliceDirs_apply]) q2
      have hq2'_last : q2' (Fin.last (i + 1 - 0)) = z := by
        rw [orientedPathCast_last]; exact sliceSnoc_last _ _
      have hdisj : Disjoint (Set.range q2') (Set.range w₀) := by
        rw [range_orientedPathCast, range_sliceSnoc, range_sliceSnoc]
        refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
        rcases hx1 with hEq | hEq | hf1
        · rcases hw₀_sub hx2 with hxv | hr2
          exacts [not_mem_in_of_eq hD hz1 (hEq.symm.trans hxv),
            not_mem_in_and_out hD hz1 (hR₂_sub2 hr2) hEq.symm]
        · rcases hw₀_sub hx2 with hxv | hr2
          exacts [not_mem_out_of_eq hD (vpath 0).2 (hEq.symm.trans hxv), hvp0_not_R₂ (hEq ▸ hr2)]
        · rcases hw₀_sub hx2 with hxv | hr2
          · rcases hf₁_sub hf1 with hEq | h1
            exacts [not_mem_out_of_eq hD (vpath ⟨1, by omega⟩).2 (hEq.symm.trans hxv),
              not_mem_in_of_eq hD h1.1 hxv]
          · rcases hf₁_sub hf1 with hEq | h1
            exacts [hvp1_not_R₂ (hEq ▸ hr2), not_mem_in_and_out hD h1.1 (hR₂_sub2 hr2) rfl]
      exact containsCopy_of_sliceZero (sliceJoin (by omega : 0 ≤ i + 1) (by omega : i + 2 ≤ k)
        le_rfl q2' w₀
        (by rw [hdi1, orientedPathDirAdj_true, hq2'_last]
            change D.Adj z (w_in 0).1; rw [hw0_val]; exact hdom2 z hz1) hdisj)
  · obtain ⟨⟨x, hx1⟩⟩ : Nonempty ↑(D.inNeighborSet v) := Fintype.card_pos_iff.mp (by omega)
    have hcard_nx : Fintype.card ↑(D.inNeighborSet v \ {x}) = i - 1 := by
      rw [card_sdiff_singleton_eq hx1, hcard1]
    obtain ⟨g_mid⟩ := ((rosenfeldIH_iff n).mp ih) (D.induce (D.inNeighborSet v \ {x})) (by omega)
      (hD.induce _) (i - 2) (sliceDirs dirs 1 (i - 1) (by omega)) (by omega)
      (fun h ↦ not_isGrunbaumException_of_card_even (by omega) h.1)
    let mCopy : (orientedPath ((i - 1) - 1) (sliceDirs dirs 1 (i - 1) (by omega))).Copy D :=
      (Copy.induce D (D.inNeighborSet v \ {x})).comp g_mid
    have hm_sub : Set.range mCopy ⊆ D.inNeighborSet v \ {x} := range_comp_induce_subset g_mid
    let p1 := sliceCons (by omega : 0 + 1 ≤ i - 1) (by omega) (vpath ⟨1, by omega⟩).1 mCopy
      (fun h ↦ not_mem_in_and_out hD (hm_sub h).1 (vpath ⟨1, by omega⟩).2 rfl)
      (by rw [hd0, orientedPathDirAdj_true]; exact hvt1 _ (hm_sub ⟨0, rfl⟩).1)
    let p2 := sliceSnoc (by omega : 0 ≤ i - 1) (by omega) p1 (vpath 0).1
      (by rw [range_sliceCons]; rintro (hEq | h)
          exacts [hvp01_ne hEq, not_mem_in_and_out hD (hm_sub h).1 (vpath 0).2 rfl])
      (by rw [hxi, orientedPathDirAdj_true, sliceCons_last]
          exact hdom0 _ (hm_sub ⟨Fin.last _, rfl⟩).1)
    let p3 := sliceSnoc (by omega : 0 ≤ i - 1 + 1) (by omega) p2 x
      (by rw [range_sliceSnoc, range_sliceCons]; rintro (hEq | hEq | h)
          exacts [not_mem_in_and_out hD hx1 (vpath 0).2 hEq,
            not_mem_in_and_out hD hx1 (vpath ⟨1, by omega⟩).2 hEq, (hm_sub h).2 rfl])
      (by rw [show (⟨i - 1 + 1, by omega⟩ : Fin k) = ⟨i, by omega⟩ from Fin.ext (by dsimp; omega),
            hdi, orientedPathDirAdj_false, sliceSnoc_last]; exact hdom0 x hx1)
    let p4 := sliceSnoc (by omega : 0 ≤ i - 1 + 1 + 1) (by omega) p3 v
      (by rw [range_sliceSnoc, range_sliceSnoc, range_sliceCons]; rintro (hEq | hEq | hEq | h)
          exacts [not_mem_in_of_eq hD hx1 hEq.symm, not_mem_out_of_eq hD (vpath 0).2 hEq.symm,
            not_mem_out_of_eq hD (vpath ⟨1, by omega⟩).2 hEq.symm,
            not_mem_in_of_eq hD (hm_sub h).1 rfl])
      (by rw [show (⟨i - 1 + 1 + 1, by omega⟩ : Fin k) = ⟨i + 1, by omega⟩ from
            Fin.ext (by dsimp; omega), hdi1, orientedPathDirAdj_true, sliceSnoc_last]; exact hx1)
    let p4' : (orientedPath ((i + 2) - 0) (sliceDirs dirs 0 (i + 2) (by omega))).Copy D :=
      orientedPathCast (by omega) (fun j ↦ by simp [sliceDirs_apply]) p4
    have hp4'_last : p4' (Fin.last (i + 2 - 0)) = v := by
      rw [orientedPathCast_last]; exact sliceSnoc_last _ _
    have hdisj : Disjoint (Set.range p4') (Set.range tail2) := by
      rw [range_orientedPathCast, range_sliceSnoc, range_sliceSnoc, range_sliceSnoc,
        range_sliceCons]
      refine Set.disjoint_left.mpr fun u hu1 hu2 ↦ ?_
      rcases hu1 with hEq | hEq | hEq | hEq | h
      · exact hv_not_t2 (hEq ▸ hu2)
      · exact Set.disjoint_left.mp hdisj_t1_t2 (hEq ▸ hx1) hu2
      · exact hvp0_not_t2 (hEq ▸ hu2)
      · exact hvp1_not_t2 (hEq ▸ hu2)
      · exact Set.disjoint_left.mp hdisj_t1_t2 (hm_sub h).1 hu2
    have hbridge_p4 : D.orientedPathDirAdj (dirs ⟨i + 2, by omega⟩)
        (p4' (Fin.last (i + 2 - 0))) (tail2 0) := by
      rw [hdi2, orientedPathDirAdj_true, hp4'_last, htail2_zero]; exact (vpath ⟨2, by omega⟩).2
    exact containsCopy_of_sliceZero (sliceJoin (by omega : 0 ≤ i + 2) (by omega : i + 3 ≤ k)
      le_rfl p4' tail2 hbridge_p4 hdisj)

private lemma exists_inNeighbor_t2_ne {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) {v u a : V} {i : ℕ}
    (hmin : D.minInDegree = i) (hv : D.inDegree v = i) (hu1 : u ∈ D.inNeighborSet v)
    [Fintype ↑(D.inNeighborSet v)]
    (hex1 : (D.induce (D.inNeighborSet v)).IsGrunbaumException) :
    ∃ b ∈ D.outNeighborSet v, b ≠ a ∧ D.Adj b u := by
  classical
  have : Nonempty V := ⟨v⟩
  have hcard1 : Fintype.card ↑(D.inNeighborSet v) = i := by rw [card_inNeighborSet_eq, hv]
  have hi3 : 3 ≤ i := by rcases hex1.card_eq with h | h | h <;> omega
  have hin_u : i ≤ D.inDegree u := by
    have := hD.minInDegree_add_maxOutDegree; have := hD.outDegree_add_inDegree u
    have := D.outDegree_le_maxOutDegree u; omega
  have hbal1 := hex1.two_mul_inDegree_add_one ⟨u, hu1⟩
  let A : Finset V := Finset.univ.filter fun w ↦ D.Adj w u
  let A₁ : Finset V := A.filter fun w ↦ w ∈ D.inNeighborSet v
  let A₂ : Finset V := A.filter fun w ↦ w ∈ D.outNeighborSet v
  have hA_sub : A ⊆ A₁ ∪ A₂ := fun w hw ↦ by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    have hwv : w ≠ v := fun h ↦ hD.isOriented.not_adj_symm hu1 (h ▸ hw)
    rcases hD.adj_or_adj hwv with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨by simp [A, hw], h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨by simp [A, hw], h2⟩)
  have hcard_A : #A = D.inDegree u := (inDegree_eq_card_filter D u).symm
  have hcard_A1 : #A₁ = (D.induce (D.inNeighborSet v)).inDegree ⟨u, hu1⟩ := by
    rw [inDegree_eq_card_filter]
    refine (Finset.card_bij (fun w _ ↦ w.1) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun w hw ↦ ?_)).symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, induce_adj] at hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, w.2⟩
    · simp only [A₁, A, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact ⟨⟨w, hw.2⟩, by simp [induce_adj, hw.1], rfl⟩
  have hcard_le : #A ≤ #A₁ + #A₂ := (Finset.card_le_card hA_sub).trans (Finset.card_union_le A₁ A₂)
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by
    have := Finset.pred_card_le_card_erase (s := A₂) (a := a); omega : 0 < #(A₂.erase a))
  simp only [Finset.mem_erase, A₂, A, Finset.mem_filter, Finset.mem_univ, true_and] at hb
  exact ⟨b, hb.2.2, hb.1, hb.2.1⟩

private lemma case_one_b1_eq_one_not_hT2 {V : Type u} [Fintype V] {D : Digraph V}
    {n k i : ℕ} {dirs : Fin k → Bool} {v : V}
    (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) (hcard : Fintype.card V = n)
    (hk : k + 1 = n) (hnot : ¬ (D.IsGrunbaumException ∧ (orientedPath k dirs).IsAntiDirected))
    (hmin : D.minInDegree = i) (hv : D.inDegree v = i) (hi3 : 3 ≤ i) (hi_le_out : i ≤ k - i)
    [Fintype ↑(D.inNeighborSet v)]
    (hex1 : (D.induce (D.inNeighborSet v)).IsGrunbaumException)
    (had1 : (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) (by omega))).IsAntiDirected)
    (hback : dirs ⟨i - 2, by omega⟩ = false) (hxi : dirs ⟨i - 1, by omega⟩ = true)
    (hdi : dirs ⟨i, by omega⟩ = false)
    (hnoT2 : ¬ (orientedPath (k - (i + 1)) (sliceDirs dirs (i + 1) k le_rfl)).ContainsCopy
      (D.induce (D.outNeighborSet v))) :
    (orientedPath k dirs).ContainsCopy D := by
  classical
  have hcard1 : Fintype.card ↑(D.inNeighborSet v) = i := by rw [card_inNeighborSet_eq, hv]
  have hcard2 : Fintype.card ↑(D.outNeighborSet v) = k - i := by
    rw [card_outNeighborSet_eq]; have := hD.outDegree_add_inDegree v; omega
  have hbad2 : (D.induce (D.outNeighborSet v)).IsGrunbaumException ∧
      (orientedPath (k - (i + 1)) (sliceDirs dirs (i + 1) k le_rfl)).IsAntiDirected := by
    by_contra h
    exact hnoT2 (((rosenfeldIH_iff n).mp ih) (D.induce (D.outNeighborSet v)) (by omega)
      (hD.induce _) (k - (i + 1)) (sliceDirs dirs (i + 1) k le_rfl) (by omega) h)
  obtain ⟨hex2, had2⟩ := hbad2
  cases hdi1 : dirs ⟨i + 1, by omega⟩
  · have hdi2 : dirs ⟨i + 2, by omega⟩ = true := by
      rw [isAntiDirected_orientedPath_iff] at had2
      have h01 := had2 0 (by omega); simp only [sliceDirs_apply, Nat.add_zero] at h01
      cases h2 : dirs ⟨i + 2, by omega⟩
      exacts [(h01 (hdi1.trans h2.symm)).elim, rfl]
    obtain ⟨⟨a, ha2⟩⟩ : Nonempty ↑(D.outNeighborSet v) := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨f_pre, hf_last⟩ := exists_copy_insert_vertex_of_grunbaum_prefix ih hD hex1 hcard1
      (by omega) (fun h1 ↦ not_mem_in_and_out hD h1 ha2 rfl)
      (isAntiDirected_slice_prefix (by omega) had1)
    let f₀ : (orientedPath (i - 0) (sliceDirs dirs 0 i (by omega))).Copy D :=
      (Copy.induce D (insert a (D.inNeighborSet v))).comp f_pre
    have hf_sub : Set.range f₀ ⊆ insert a (D.inNeighborSet v) := range_comp_induce_subset f_pre
    have hu1 : f₀ (Fin.last (i - 0)) ∈ D.inNeighborSet v := by
      rcases (f_pre (Fin.last i)).2 with hEq | h1; exacts [(hf_last hEq).elim, h1]
    obtain ⟨b, hb2, hba, hbu⟩ := exists_inNeighbor_t2_ne hD hmin hv hu1 hex1 (a := a)
    let R := D.outNeighborSet v \ {a, b}
    have hcard_R : Fintype.card R = k - i - 2 := by
      have hsub : R = (D.outNeighborSet v \ {a}) \ {b} := by
        ext u; simp only [R, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have hc1 : Fintype.card ↑(D.outNeighborSet v \ {a}) = k - i - 1 := by
        rw [card_sdiff_singleton_eq ha2, hcard2]
      have hc2 : Fintype.card ↑((D.outNeighborSet v \ {a}) \ {b}) = k - i - 2 := by
        rw [card_sdiff_singleton_eq (S := D.outNeighborSet v \ {a}) ⟨hb2, hba⟩, hc1]; omega
      simpa [hsub] using hc2
    let p1 := sliceSnoc (by omega : 0 ≤ i) (by omega) f₀ b
      (fun h ↦ by rcases hf_sub h with hEq | h1; exacts [hba hEq, not_mem_in_and_out hD h1 hb2 rfl])
      (by rw [hdi, orientedPathDirAdj_false]; exact hbu)
    by_cases hR : (orientedPath (k - (i + 3)) (sliceDirs dirs (i + 3) k le_rfl)).ContainsCopy
        (D.induce R)
    · obtain ⟨q_in⟩ := hR
      let q₀ : (orientedPath (k - (i + 3)) (sliceDirs dirs (i + 3) k le_rfl)).Copy D :=
        (Copy.induce D R).comp q_in
      have hq_sub : Set.range q₀ ⊆ R := range_comp_induce_subset q_in
      let p2 := sliceSnoc (by omega : 0 ≤ i + 1) (by omega) p1 v
        (by rw [range_sliceSnoc]; rintro (hEq | h)
            · exact not_mem_out_of_eq hD hb2 hEq.symm
            · rcases hf_sub h with hEq | h1
              exacts [not_mem_out_of_eq hD ha2 hEq.symm, not_mem_in_of_eq hD h1 rfl])
        (by rw [hdi1, orientedPathDirAdj_false, sliceSnoc_last]; exact hb2)
      have hdisj : Disjoint (Set.range p2) (Set.range q₀) := by
        rw [range_sliceSnoc, range_sliceSnoc]; refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
        have hx2' := hq_sub hx2
        rcases hx1 with hxv | hxb | h
        · exact not_mem_out_of_eq hD hx2'.1 hxv
        · exact hx2'.2 (.inr hxb)
        · rcases hf_sub h with hxa | h1
          exacts [hx2'.2 (.inl hxa), not_mem_in_and_out hD h1 hx2'.1 rfl]
      exact containsCopy_of_sliceZero (sliceJoin (by omega : 0 ≤ i + 2) (by omega : i + 3 ≤ k)
        le_rfl p2 q₀
        (by rw [hdi2, orientedPathDirAdj_true, sliceSnoc_last]; exact (hq_sub ⟨0, rfl⟩).1) hdisj)
    · have hex_R : (D.induce R).IsGrunbaumException := by
        by_contra hnot_R
        exact hR (((rosenfeldIH_iff n).mp ih) (D.induce R) (by omega) (hD.induce R)
          (k - (i + 3)) (sliceDirs dirs (i + 3) k le_rfl) (by omega) (fun h ↦ hnot_R h.1))
      have hcard_R3 : 3 ≤ Fintype.card R := by rcases hex_R.card_eq with h | h | h <;> omega
      have hbal2 := hex2.two_mul_inDegree_add_one ⟨b, hb2⟩
      rw [inDegree_eq_card_filter] at hbal2
      obtain ⟨⟨c, hc2⟩, hc_mem⟩ := Finset.card_pos.mp (by
        have hpred := Finset.pred_card_le_card_erase
          (s := Finset.univ.filter fun u : ↑(D.outNeighborSet v) ↦
            (D.induce (D.outNeighborSet v)).Adj u ⟨b, hb2⟩) (a := ⟨a, ha2⟩)
        omega : 0 < #((Finset.univ.filter fun u : ↑(D.outNeighborSet v) ↦
          (D.induce (D.outNeighborSet v)).Adj u ⟨b, hb2⟩).erase ⟨a, ha2⟩))
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
        induce_adj] at hc_mem
      have hcb : D.Adj c b := hc_mem.2
      have hcR : c ∈ R := ⟨hc2, fun h ↦ by
        rcases h with hca | hcb'
        exacts [hc_mem.1 (Subtype.ext hca), hD.isLoopless.not_adj_self c (hcb' ▸ hcb)]⟩
      have hv_not_R : v ∉ R := fun h ↦ not_mem_out_of_eq hD h.1 rfl
      have hcard_Rv : Fintype.card ↑(insert v R) = k - i - 1 := by
        rw [card_insert_of_notMem hv_not_R, hcard_R]; omega
      let d3 := sliceDirs dirs (i + 2) k le_rfl
      have had3 : (orientedPath (k - (i + 2)) d3).IsAntiDirected := by
        rw [isAntiDirected_orientedPath_iff] at had2 ⊢
        intro j hj; have h := had2 (j + 1) (by omega); simp only [d3, sliceDirs_apply] at h ⊢
        rwa [show (⟨i + 1 + (j + 1), by omega⟩ : Fin k) = ⟨i + 2 + j, by omega⟩ from
              Fin.ext (by dsimp; omega),
            show (⟨i + 1 + (j + 1 + 1), by omega⟩ : Fin k) = ⟨i + 2 + (j + 1), by omega⟩ from
              Fin.ext (by dsimp; omega)] at h
      have hndir3 : ¬ IsDirectedDirs (k - (i + 2)) d3 := by
        rw [isAntiDirected_orientedPath_iff] at had3
        have h01 := had3 0 (by omega)
        rw [isDirectedDirs_iff]; rintro (h | h)
        all_goals exact h01 ((h ⟨0, by omega⟩).trans (h ⟨1, by omega⟩).symm)
      have hex_Rc :
          ((D.induce (insert v R)).induce ({⟨v, Set.mem_insert v R⟩}ᶜ)).IsGrunbaumException :=
        (isoInduceComplInsert D hv_not_R).isGrunbaumException_iff.mpr hex_R
      have hc_ne_v : (⟨c, Set.mem_insert_of_mem v hcR⟩ : ↑(insert v R)) ≠
          ⟨v, Set.mem_insert v R⟩ := fun h ↦
        hv_not_R ((show c = v from congrArg Subtype.val h) ▸ hcR)
      obtain ⟨q_in, hq0⟩ := simple_lemma_part_two ih (hD.induce _) (by omega) (by omega)
        (inDegree_insert_eq_zero hD (S := R) fun _ hu ↦ hu.1) (by omega) hndir3 hex_Rc
        (by rintro ⟨h3, hdir, -⟩; rw [isAntiDirected_orientedPath_iff] at had3
            have h1 := (cast_dir_apply h3 d3 1).symm.trans (congrFun hdir 1)
            have h2 := (cast_dir_apply h3 d3 2).symm.trans (congrFun hdir 2)
            rw [show (1 : Fin 3).cast h3.symm = ⟨1, by omega⟩ from Fin.ext (by simp),
              pPlusOneTwo_one] at h1
            rw [show (2 : Fin 3).cast h3.symm = ⟨2, by omega⟩ from Fin.ext (by simp),
              pPlusOneTwo_two] at h2
            exact had3 1 (by omega) (h1.trans h2.symm)) hc_ne_v
      let q₀ : (orientedPath (k - (i + 2)) (sliceDirs dirs (i + 2) k le_rfl)).Copy D :=
        (Copy.induce D (insert v R)).comp q_in
      have hq_sub : Set.range q₀ ⊆ insert v R := range_comp_induce_subset q_in
      have hdisj : Disjoint (Set.range p1) (Set.range q₀) := by
        rw [range_sliceSnoc]; refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
        rcases hq_sub hx2 with hxv | hr
        · rcases hx1 with hEq | h
          · exact not_mem_out_of_eq hD hb2 (hEq.symm.trans hxv)
          · rcases hf_sub h with hEq | h1
            exacts [not_mem_out_of_eq hD ha2 (hEq.symm.trans hxv), not_mem_in_of_eq hD h1 hxv]
        · rcases hx1 with hxb | h
          · exact hr.2 (.inr hxb)
          · rcases hf_sub h with hxa | h1
            exacts [hr.2 (.inl hxa), not_mem_in_and_out hD h1 hr.1 rfl]
      exact containsCopy_of_sliceZero (sliceJoin (by omega : 0 ≤ i + 1) (by omega : i + 2 ≤ k)
        le_rfl p1 q₀
        (by rw [hdi1, orientedPathDirAdj_false, sliceSnoc_last]; change D.Adj (q_in 0).1 b
            rw [hq0]; exact hcb) hdisj)
  · have had_all : (orientedPath k dirs).IsAntiDirected := by
      rw [isAntiDirected_orientedPath_iff] at had1 had2 ⊢; intro j hj
      by_cases h1 : j + 1 < i - 1
      · simpa [sliceDirs_apply] using had1 j h1
      · by_cases h2 : j = i - 2
        · subst h2; rw [hback, show (⟨i - 2 + 1, hj⟩ : Fin k) = ⟨i - 1, by omega⟩ from
            Fin.ext (by dsimp; omega), hxi]; exact Bool.false_ne_true
        · by_cases h3 : j = i - 1
          · subst h3; rw [hxi, show (⟨i - 1 + 1, hj⟩ : Fin k) = ⟨i, by omega⟩ from
              Fin.ext (by dsimp; omega), hdi]; exact fun h ↦ Bool.false_ne_true h.symm
          · by_cases h4 : j = i
            · subst h4; rw [hdi, hdi1]; exact Bool.false_ne_true
            · have h5 := had2 (j - (i + 1)) (by omega); simp only [sliceDirs_apply] at h5
              rwa [show (⟨i + 1 + (j - (i + 1)), by omega⟩ : Fin k) = ⟨j, by omega⟩ from
                    Fin.ext (by dsimp; omega),
                  show (⟨i + 1 + (j - (i + 1) + 1), by omega⟩ : Fin k) = ⟨j + 1, hj⟩ from
                    Fin.ext (by dsimp; omega)] at h5
    exact (hD.containsCopy_orientedPath_isAntiDirected_iff had_all (by omega)).mpr
      (fun hgr ↦ hnot ⟨hgr, had_all⟩)

/-- **Theorem 4, Case 1 ($b_1 = 1$, $(x_i, x_{i-1}) \in E(P)$)**: under `RosenfeldIH n`, if
`T₁ ⊉ x₁...x_i`, `firstBlockLen dirs (i - 1) = 1`, and `dirs ⟨i - 2, _⟩ = false`, then `D`
contains a spanning copy of `orientedPath k dirs`. -/
theorem case_one_b1_eq_one_backward {V : Type u} [Fintype V] {D : Digraph V}
    {n : ℕ} (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) (hcard : Fintype.card V = n)
    {k : ℕ} (hk : k + 1 = n) (dirs : Fin k → Bool)
    (hnot : ¬ (D.IsGrunbaumException ∧ (orientedPath k dirs).IsAntiDirected))
    (hmax : D.reverse.maxOutDegree ≤ D.maxOutDegree)
    {i : ℕ} (hmin : D.minInDegree = i) (hi1 : 1 ≤ i) {v : V} (hv : D.inDegree v = i)
    (hi_lt : i - 1 < k) (hxi : dirs ⟨i - 1, hi_lt⟩ = true)
    (hcase1 : ¬ (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) (by omega))).ContainsCopy
      (D.induce (D.inNeighborSet v)))
    (hb1 : firstBlockLen dirs (i - 1) = 1)
    (hback : dirs ⟨i - 2, by omega⟩ = false) :
    (orientedPath k dirs).ContainsCopy D := by
  classical
  obtain ⟨hex1, had1⟩ :=
    caseOne_prefix_antiDirected_and_grunbaum ih hD hcard hk dirs hv hi1 (by omega) hcase1
  have hcard1 : Fintype.card ↑(D.inNeighborSet v) = i := by rw [card_inNeighborSet_eq, hv]
  have hi3 : 3 ≤ i := by rcases hex1.card_eq with h | h | h <;> omega
  have hi_le_out : i ≤ k - i := by
    have hle := inDegree_le_outDegree_of_minInDegree hD hmax (hv.trans hmin.symm)
    have := hD.outDegree_add_inDegree v; omega
  have hdi : dirs ⟨i, by omega⟩ = false := by
    have hspec := (firstBlockLen_spec dirs (i - 1)).2
      (by omega : (i - 1) + firstBlockLen dirs (i - 1) < k)
    rwa [show (⟨(i - 1) + firstBlockLen dirs (i - 1), by omega⟩ : Fin k) = ⟨i, by omega⟩ from
      Fin.ext (by dsimp; omega)] at hspec
  by_cases hT2 : (orientedPath (k - (i + 1)) (sliceDirs dirs (i + 1) k le_rfl)).ContainsCopy
      (D.induce (D.outNeighborSet v))
  · obtain ⟨vpath⟩ := hT2
    by_cases hex_x : ∃ x ∈ D.inNeighborSet v, D.Adj (vpath 0).1 x
    · obtain ⟨x, hx1, hvx⟩ := hex_x
      obtain ⟨f_pre, hflast⟩ := exists_copy_prefix_end_at_of_grunbaum ih hD hex1 hcard1
        (by omega) (fun h ↦ not_mem_in_of_eq hD h rfl) (.inl fun _ hu ↦ hu)
        (isAntiDirected_slice_prefix (by omega) had1)
        (by simpa [sliceDirs_apply] using hback) (by simpa [sliceDirs_apply] using hxi) hx1
      let f₀ : (orientedPath (i - 0) (sliceDirs dirs 0 i (by omega))).Copy D :=
        (Copy.induce D (insert v (D.inNeighborSet v))).comp f_pre
      let g₀ : (orientedPath (k - (i + 1)) (sliceDirs dirs (i + 1) k le_rfl)).Copy D :=
        (Copy.induce D (D.outNeighborSet v)).comp vpath
      exact containsCopy_of_sliceZero (sliceJoin (by omega : 0 ≤ i) (by omega : i + 1 ≤ k) le_rfl
        f₀ g₀ (by rw [hdi, orientedPathDirAdj_false]
                  change D.Adj (vpath 0).1 (f_pre (Fin.last i)).1; rw [hflast]; exact hvx)
        (Set.disjoint_left.mpr fun _ hu1 hu2 ↦ by
          have hu2' := range_comp_induce_subset vpath hu2
          rcases range_comp_induce_subset f_pre hu1 with huv | h1
          exacts [not_mem_out_of_eq hD hu2' huv, not_mem_in_and_out hD h1 hu2' rfl]))
    · push Not at hex_x
      have hdom0 : ∀ x ∈ D.inNeighborSet v, D.Adj x (vpath 0).1 := fun x hx1 ↦
        (hD.adj_or_adj fun h ↦ not_mem_in_and_out hD hx1 (vpath 0).2 h)
          |>.resolve_right (hex_x x hx1)
      by_cases hex_w : ∃ y ∈ D.inNeighborSet v,
          ∃ w : (orientedPath (k - i) (sliceDirs dirs i k le_rfl)).Copy
            (D.induce (insert y (D.outNeighborSet v))), (w 0).1 = (vpath 0).1
      · obtain ⟨y, hy1, w, hw0⟩ := hex_w
        let S_pre := insert v (D.inNeighborSet v \ {y})
        have hv_not_s : v ∉ D.inNeighborSet v \ {y} := fun h ↦ not_mem_in_of_eq hD h.1 rfl
        have hcard_Spre : Fintype.card S_pre = i := by
          rw [card_insert_of_notMem hv_not_s, card_sdiff_singleton_eq hy1, hcard1]; omega
        obtain ⟨u_pre⟩ := ((rosenfeldIH_iff n).mp ih) (D.induce S_pre) (by omega) (hD.induce S_pre)
          (i - 1) (sliceDirs dirs 0 (i - 1) (by omega)) (by omega)
          (fun h ↦ not_isGrunbaumException_of_outDegree_eq_zero
            (outDegree_insert_eq_zero hD (S := D.inNeighborSet v \ {y}) fun _ hu ↦ hu.1) h.1)
        let u₀ : (orientedPath ((i - 1) - 0) (sliceDirs dirs 0 (i - 1) (by omega))).Copy D :=
          (Copy.induce D S_pre).comp u_pre
        let w₀ : (orientedPath (k - (i - 1 + 1)) (sliceDirs dirs (i - 1 + 1) k le_rfl)).Copy D :=
          orientedPathCast (by omega)
            (fun j ↦ by simp only [sliceDirs_apply]; congr 1; ext; dsimp; omega)
            ((Copy.induce D (insert y (D.outNeighborSet v))).comp w)
        exact containsCopy_of_sliceZero (sliceJoin (by omega : 0 ≤ i - 1)
          (by omega : (i - 1) + 1 ≤ k) le_rfl u₀ w₀ (by
            rw [hxi, orientedPathDirAdj_true, show w₀ 0 = (w 0).1 from by simp [w₀], hw0]
            rcases (u_pre (Fin.last (i - 1))).2 with hEq | h1
            · change D.Adj (u_pre (Fin.last (i - 1))).1 (vpath 0).1; rw [hEq]; exact (vpath 0).2
            · exact hdom0 _ h1.1)
          (Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
            have hx2' : x ∈ insert y (D.outNeighborSet v) := by
              rw [range_orientedPathCast] at hx2; exact range_comp_induce_subset w hx2
            rcases range_comp_induce_subset u_pre hx1 with hxv | ⟨h1, hny⟩
            · rcases hx2' with hxy | h2
              exacts [not_mem_in_of_eq hD hy1 (hxy.symm.trans hxv), not_mem_out_of_eq hD h2 hxv]
            · rcases hx2' with hxy | h2
              exacts [hny hxy, not_mem_in_and_out hD h1 h2 rfl]))
      · push Not at hex_w
        let b₂ := firstBlockLen (flipDirs dirs) i
        have hb2_pos : 1 ≤ b₂ := one_le_firstBlockLen (flipDirs dirs) (by omega) (by simp [hdi])
        have hb2_le : i + b₂ ≤ k := add_firstBlockLen_le (flipDirs dirs) i (by omega)
        have hfalse : ∀ (j : ℕ), i ≤ j → j < i + b₂ → ∀ (hj : j < k), dirs ⟨j, hj⟩ = false :=
          fun j hij hjb hj ↦ by
            simpa [flipDirs_apply] using firstBlockLen_true_of_mem (flipDirs dirs) hij hjb hj
        have hnext_true : ∀ h : i + b₂ < k, dirs ⟨i + b₂, h⟩ = true := fun h ↦ by
          simpa [flipDirs_apply] using (firstBlockLen_spec (flipDirs dirs) i).2 h
        obtain ⟨⟨y₀, hy₀1⟩⟩ : Nonempty ↑(D.inNeighborSet v) := Fintype.card_pos_iff.mp (by omega)
        have h_all_y : ∀ y ∈ D.inNeighborSet v,
            (∀ (r : ℕ) (hr : r < b₂), D.Adj y (vpath ⟨r, by omega⟩).1) ∧
            (i + b₂ < k) ∧
            (∀ h : i + b₂ < k, D.Adj (vpath ⟨b₂, by omega⟩).1 y) := fun y hy1 ↦
          exists_copy_t2_insert_y_of_not_dom (by omega) hb2_pos hb2_le hfalse hnext_true vpath
            (fun h2 ↦ not_mem_in_and_out hD hy1 h2 rfl) (fun ⟨w, hw0⟩ ↦ hex_w y hy1 w hw0)
            (hdom0 y hy1) hD
        have hb2_lt : i + b₂ < k := (h_all_y y₀ hy₀1).2.1
        by_cases hb2_ge : 2 ≤ b₂
        · exact case_one_b1_eq_one_t_ge_three ih hD hk hv hi3 hb2_ge hb2_lt hex1 had1 hback
            hxi hfalse (hnext_true hb2_lt) vpath (fun y hy1 ↦ (h_all_y y hy1).1)
            (fun y hy1 ↦ (h_all_y y hy1).2.2 hb2_lt)
        · have hb2_eq : b₂ = 1 := by omega
          exact case_one_b1_eq_one_t_eq_two ih hD hk hv hi3 hi_le_out hex1 had1 hback hxi
            hdi (by simpa [hb2_eq] using hnext_true hb2_lt) vpath hdom0
            (by simpa [hb2_eq] using fun y hy1 ↦ (h_all_y y hy1).2.2 hb2_lt)
  · exact case_one_b1_eq_one_not_hT2 ih hD hcard hk hnot hmin hv hi3 hi_le_out hex1 had1 hback hxi
      hdi hT2

end CaseOneB1EqOne

end Papers.arxiv_2011_14394
