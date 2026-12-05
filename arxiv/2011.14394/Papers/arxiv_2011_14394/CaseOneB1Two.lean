module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Charbel Bou Hanna, "Paths in tournaments, a simple proof of Rosenfeld's Conjecture",
arXiv:2011.14394 (v1), https://arxiv.org/abs/2011.14394v1. Original paper copyright (c) 2020
Charbel Bou Hanna, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2011_14394.CaseOneB1One

/-!
# Main Theorem, Case 1: $b_1 = 2$ ($t = i + 3$ and $t \ge i + 4$ Subcases)

Formalizes the $T_2 \supseteq v_{i+2} \dots v_n$ subcases ($t = i + 3$ and $t \ge i + 4$) of
Case 1 ($T_1 \not\supseteq x_1 \dots x_i$) with $b_1 = 2$ and $(x_i, x_{i-1}) \in E(P)$ in
Theorem 4 of Charbel Bou Hanna (`arXiv:2011.14394v1`).

## Main declarations

- `Papers.arxiv_2011_14394.case_one_b1_eq_two_t_eq_three`
- `Papers.arxiv_2011_14394.case_one_b1_eq_two_t_ge_four`
- Shared Case 1 set-cardinality helpers (`card_insert_of_notMem`, `card_sdiff_singleton_eq`)
  and slice-gluing combinators used by `CaseOneBackward.lean`.
-/

public section

namespace Papers.arxiv_2011_14394

open Digraph Finset Function

universe u

/-! ### Section 1: Set, Degree, and Slice-Gluing Primitives -/

section Helpers

private lemma card_coe_eq_ncard {V : Type*} (S : Set V) [Fintype S] : Fintype.card S = S.ncard :=
  Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq S)

/-- Cardinality of `D.inNeighborSet v` equals `D.inDegree v`. -/
theorem card_inNeighborSet_eq {V : Type*} [Fintype V] (D : Digraph V) (v : V)
    [Fintype ↑(D.inNeighborSet v)] : Fintype.card ↑(D.inNeighborSet v) = D.inDegree v := by
  classical
  rw [inDegree_eq_card_filter]
  exact Fintype.card_of_subtype (Finset.univ.filter fun u : V ↦ D.Adj u v) (by simp)

/-- Cardinality of `D.outNeighborSet v` equals `D.outDegree v`. -/
theorem card_outNeighborSet_eq {V : Type*} [Fintype V] (D : Digraph V) (v : V)
    [Fintype ↑(D.outNeighborSet v)] : Fintype.card ↑(D.outNeighborSet v) = D.outDegree v := by
  classical
  rw [outDegree_eq_card_filter]
  exact Fintype.card_of_subtype (Finset.univ.filter fun u ↦ D.Adj v u) (by simp)

/-- Inserting `a ∉ S` increases `Fintype.card` by `1`. -/
theorem card_insert_of_notMem {V : Type*} {S : Set V} [Fintype S]
    {a : V} (ha : a ∉ S) [Fintype ↑(insert a S)] :
    Fintype.card ↑(insert a S) = Fintype.card S + 1 := by
  rw [card_coe_eq_ncard, card_coe_eq_ncard, Set.ncard_insert_of_notMem ha (Set.toFinite S)]

/-- Removing `a ∈ S` decreases `Fintype.card` by `1`. -/
theorem card_sdiff_singleton_eq {V : Type*} {S : Set V} [Fintype S]
    {a : V} (ha : a ∈ S) [Fintype ↑(S \ {a})] :
    Fintype.card ↑(S \ {a}) = Fintype.card S - 1 := by
  rw [card_coe_eq_ncard, card_coe_eq_ncard, Set.ncard_sdiff_singleton_of_mem ha]

/-- No vertex in `D.outNeighborSet v` equals `v` when `D` is a tournament. -/
theorem not_mem_out_of_eq {V : Type*} {D : Digraph V} (hD : D.IsTournament)
    {v x : V} (hx : x ∈ D.outNeighborSet v) (h : x = v) : False :=
  hD.isLoopless.not_adj_self v (h ▸ hx)

/-- No vertex in `D.inNeighborSet v` equals `v` when `D` is a tournament. -/
theorem not_mem_in_of_eq {V : Type*} {D : Digraph V} (hD : D.IsTournament)
    {v x : V} (hx : x ∈ D.inNeighborSet v) (h : x = v) : False :=
  hD.isLoopless.not_adj_self v (h ▸ hx)

/-- `D.inNeighborSet v` and `D.outNeighborSet v` are disjoint in a tournament. -/
theorem not_mem_in_and_out {V : Type*} {D : Digraph V} (hD : D.IsTournament)
    {v x y : V} (hx : x ∈ D.inNeighborSet v) (hy : y ∈ D.outNeighborSet v) (h : x = y) : False :=
  hD.isOriented.not_adj_symm hy (h ▸ hx)

/-- Canonical digraph isomorphism removing the inserted vertex `w` from `insert w S`. -/
def isoInduceComplInsert {V : Type*} (D : Digraph V) {S : Set V} {w : V} (hw : w ∉ S) :
    ((D.induce (insert w S)).induce ({⟨w, Set.mem_insert w S⟩}ᶜ : Set ↑(insert w S))).Iso
      (D.induce S) where
  toEquiv :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2.elim (fun hx ↦ (x.2 (Subtype.ext hx)).elim) id⟩
      invFun := fun y ↦ ⟨⟨y.1, Set.mem_insert_of_mem w y.2⟩, fun h ↦
        hw ((show y.1 = w from congrArg Subtype.val h) ▸ y.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := fun {_ _} ↦ by simp [induce_adj]

/-- Inserting a vertex `w` dominating every vertex of `S` gives `inDegree w = 0` in `insert w S`. -/
theorem inDegree_insert_eq_zero {V : Type*} {D : Digraph V} (hD : D.IsTournament)
    {S : Set V} {w : V} (hw : ∀ u ∈ S, D.Adj w u) [Fintype ↑(insert w S)] :
    (D.induce (insert w S)).inDegree ⟨w, Set.mem_insert w S⟩ = 0 := by
  rw [inDegree_eq_zero_iff]; intro ⟨u, hu⟩ hadj; rw [induce_adj] at hadj
  rcases hu with huw | huS
  exacts [hD.isLoopless.not_adj_self w (huw ▸ hadj), hD.isOriented.not_adj_symm (hw u huS) hadj]

/-- Inserting a vertex `w` dominated by every vertex of `S` gives `outDegree w = 0`. -/
theorem outDegree_insert_eq_zero {V : Type*} {D : Digraph V} (hD : D.IsTournament)
    {S : Set V} {w : V} (hw : ∀ u ∈ S, D.Adj u w) [Fintype ↑(insert w S)] :
    (D.induce (insert w S)).outDegree ⟨w, Set.mem_insert w S⟩ = 0 := by
  rw [outDegree_eq_zero_iff]; intro ⟨u, hu⟩ hadj; rw [induce_adj] at hadj
  rcases hu with huw | huS
  exacts [hD.isLoopless.not_adj_self w (huw ▸ hadj), hD.isOriented.not_adj_symm (hw u huS) hadj]

/-- An even-order digraph is never a Grünbaum exception. -/
theorem not_isGrunbaumException_of_card_even {V : Type*} [Fintype V] {D : Digraph V}
    (heven : Fintype.card V % 2 = 0) : ¬ D.IsGrunbaumException := fun hex ↦ by
  rcases hex.card_eq with h | h | h <;> omega

/-- Boolean negation is injective. -/
theorem bool_not_injective {a b : Bool} (h : (!a) = (!b)) : a = b := by
  cases a <;> cases b <;> simp_all

/-- Slicing `[0, i]` then `[0, i - 1]` preserves anti-directedness of the `(i - 1)`-prefix. -/
theorem isAntiDirected_slice_prefix {k i : ℕ} {dirs : Fin k → Bool} (hik : i ≤ k)
    (had : (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) (by omega))).IsAntiDirected) :
    (orientedPath (i - 1)
      (sliceDirs (sliceDirs dirs 0 i hik) 0 (i - 1) (by omega))).IsAntiDirected := by
  rw [isAntiDirected_orientedPath_iff] at had ⊢; intro j hj; simpa [sliceDirs_apply] using had j hj

section SliceOps
variable {V : Type*} {D : Digraph V} {k : ℕ} {dirs : Fin k → Bool}

/-- Concatenate two disjoint path copies on `[a, m]` and `[m + 1, b]` across edge `m`. -/
def sliceJoin {a m b : ℕ} (ham : a ≤ m) (hmb : m + 1 ≤ b) (hbk : b ≤ k)
    (f₁ : (orientedPath (m - a) (sliceDirs dirs a m (by omega))).Copy D)
    (f₂ : (orientedPath (b - (m + 1)) (sliceDirs dirs (m + 1) b hbk)).Copy D)
    (hb : D.orientedPathDirAdj (dirs ⟨m, by omega⟩) (f₁ (Fin.last (m - a))) (f₂ 0))
    (hd : Disjoint (Set.range f₁) (Set.range f₂)) :
    (orientedPath (b - a) (sliceDirs dirs a b hbk)).Copy D :=
  orientedPathJoin (by omega) f₁ f₂
    (by simpa [sliceDirs_apply, show a + (m - a) = m by omega] using hb)
    (fun i j h ↦ Set.disjoint_left.mp hd ⟨i, rfl⟩ ⟨j, h.symm⟩)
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
/-- Append a single vertex `w` at the end of a path copy on `[a, m]`. -/
def sliceSnoc {a m : ℕ} (ham : a ≤ m) (hmk : m + 1 ≤ k)
    (f : (orientedPath (m - a) (sliceDirs dirs a m (by omega))).Copy D)
    (w : V) (hw : w ∉ Set.range f)
    (hadj : D.orientedPathDirAdj (dirs ⟨m, by omega⟩) (f (Fin.last (m - a))) w) :
    (orientedPath ((m + 1) - a) (sliceDirs dirs a (m + 1) hmk)).Copy D :=
  orientedPathJoin (by omega) f (orientedPathSingleton D w)
    (by simpa [sliceDirs_apply, show a + (m - a) = m by omega] using hadj)
    (fun i j h ↦ hw ⟨i, h.trans (orientedPathSingleton_apply D w j)⟩)
    (fun i ↦ by simp [sliceDirs_apply]) (fun i ↦ i.elim0)
/-- The last vertex of `sliceSnoc ham hmk f w hw hadj` is `w`. -/
theorem sliceSnoc_last {a m : ℕ} (ham : a ≤ m) (hmk : m + 1 ≤ k)
    {f : (orientedPath (m - a) (sliceDirs dirs a m (by omega))).Copy D}
    {w : V} {hw : w ∉ Set.range f}
    {hadj : D.orientedPathDirAdj (dirs ⟨m, by omega⟩) (f (Fin.last (m - a))) w} :
    sliceSnoc ham hmk f w hw hadj (Fin.last ((m + 1) - a)) = w := by simp [sliceSnoc]
/-- The vertex range of `sliceSnoc ham hmk f w hw hadj` is `insert w (Set.range f)`. -/
theorem range_sliceSnoc {a m : ℕ} (ham : a ≤ m) (hmk : m + 1 ≤ k)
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
private lemma sliceCons_zero {a b : ℕ} (hab : a + 1 ≤ b) (hbk : b ≤ k)
    {w : V} {f : (orientedPath (b - (a + 1)) (sliceDirs dirs (a + 1) b hbk)).Copy D}
    {hw : w ∉ Set.range f} {hadj : D.orientedPathDirAdj (dirs ⟨a, by omega⟩) w (f 0)} :
    sliceCons hab hbk w f hw hadj 0 = w := by simp [sliceCons]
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
/-- Convert a full `[0, k]` slice path copy into `(orientedPath k dirs).ContainsCopy D`. -/
theorem containsCopy_of_sliceZero
    (f : (orientedPath (k - 0) (sliceDirs dirs 0 k le_rfl)).Copy D) :
    (orientedPath k dirs).ContainsCopy D :=
  ⟨orientedPathCast (Nat.sub_zero k) (fun i ↦ by simp [sliceDirs_apply]) f⟩
end SliceOps
/-- Range of `(Copy.induce D S).comp f` is contained in `S`. -/
theorem range_comp_induce_subset {V : Type*} {D : Digraph V} {S : Set V}
    {m : ℕ} {d : Fin m → Bool} (f : (orientedPath m d).Copy (D.induce S)) :
    Set.range ((Copy.induce D S).comp f) ⊆ S := by rintro _ ⟨t, rfl⟩; exact (f t).2
/-- Alternating parity of edge directions in an odd-length anti-directed prefix ending with
`false`. -/
theorem antipath_parity_dirs {k i : ℕ} {dirs : Fin k → Bool}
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
private lemma exists_out_and_erase_not_isGrunbaumException {V : Type*} {D : Digraph V} {S : Set V}
    [Fintype S] (hex : (D.induce S).IsGrunbaumException) {x : V} (hx : x ∈ S) :
    ∃ y ∈ S, D.Adj x y ∧ ∃ _ : Fintype ↑((S \ {x}) \ {y}),
      ¬ (D.induce ((S \ {x}) \ {y})).IsGrunbaumException := by
  classical
  obtain ⟨⟨y, hy⟩, hxy, hnot⟩ := exists_outNeighbor_erase_not_isGrunbaumException hex ⟨x, hx⟩
  rw [induce_adj] at hxy
  refine ⟨y, hy, hxy, inferInstance, fun hgr ↦ hnot ?_⟩
  let φ : (D.induce ((S \ {x}) \ {y})).Iso ((D.induce S).induce ({⟨x, hx⟩, ⟨y, hy⟩}ᶜ : Set S)) :=
    { toFun := fun u ↦ ⟨⟨u.1, u.2.1.1⟩, fun h ↦
        h.elim (fun h1 ↦ u.2.1.2 (congrArg Subtype.val h1))
          (fun h2 ↦ u.2.2 (congrArg Subtype.val h2))⟩
      invFun := fun u ↦ ⟨u.1.1, ⟨⟨u.1.2, fun h ↦ u.2 (.inl (Subtype.ext h))⟩,
        fun h ↦ u.2 (.inr (Subtype.ext h))⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {_ _} ↦ by simp [induce_adj] }
  convert φ.isGrunbaumException_iff.mp hgr
private lemma exists_in_and_erase_not_isGrunbaumException {V : Type*} {D : Digraph V} {S : Set V}
    [Fintype S] (hex : (D.induce S).IsGrunbaumException) {x : V} (hx : x ∈ S) :
    ∃ y ∈ S, D.Adj y x ∧ ∃ _ : Fintype ↑((S \ {y}) \ {x}),
      ¬ (D.induce ((S \ {y}) \ {x})).IsGrunbaumException := by
  classical
  have hex_rev : (D.reverse.induce S).IsGrunbaumException := by
    rw [← reverse_induce]; exact isGrunbaumException_reverse_iff.mpr hex
  obtain ⟨y, hy, hyx, inst1, hnot⟩ := exists_out_and_erase_not_isGrunbaumException hex_rev hx
  refine ⟨y, hy, hyx, inferInstance, fun hgr ↦ ?_⟩
  let φ : (D.induce ((S \ {y}) \ {x})).Iso (D.induce ((S \ {x}) \ {y})) :=
    { toFun := fun u ↦ ⟨u.1, ⟨u.2.1.1, u.2.2⟩, u.2.1.2⟩
      invFun := fun u ↦ ⟨u.1, ⟨u.2.1.1, u.2.2⟩, u.2.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {_ _} ↦ by simp [induce_adj] }
  have hgr' : (D.induce ((S \ {x}) \ {y})).IsGrunbaumException := by
    convert φ.isGrunbaumException_iff.mp hgr
  have hgr'' : (D.reverse.induce ((S \ {x}) \ {y})).IsGrunbaumException := by
    rw [← reverse_induce]; exact isGrunbaumException_reverse_iff.mpr hgr'
  exact hnot hgr''
/-- Insert `v` at the origin of the `s`-suffix of `vpath ⊆ D.outNeighborSet v` when
`dirs ⟨i + s, _⟩ = false`. -/
theorem exists_copy_insert_v_into_vpath_suffix {V : Type*} {D : Digraph V}
    (hD : D.IsTournament) {k i s : ℕ} {dirs : Fin k → Bool} {v : V}
    (hs1 : 1 ≤ s) (hsk : i + 1 + s ≤ k) (hdis : dirs ⟨i + s, by omega⟩ = false)
    (vpath : (orientedPath (k - (i + 1)) (sliceDirs dirs (i + 1) k le_rfl)).Copy
      (D.induce (D.outNeighborSet v))) :
    ∃ w₀ : (orientedPath (k - (i + s)) (sliceDirs dirs (i + s) k le_rfl)).Copy D,
      w₀ 0 = (vpath ⟨s, by omega⟩).1 ∧
      Set.range w₀ ⊆ insert v {u : V | ∃ r : Fin (k - (i + 1) + 1), s ≤ r.val ∧
        (vpath r).1 = u} := by
  classical
  let R : Set V := {u : V | ∃ r : Fin (k - (i + 1) + 1), s ≤ r.val ∧ (vpath r).1 = u}
  have hR_sub2 : R ⊆ D.outNeighborSet v := fun _ ⟨r, _, hEq⟩ ↦ hEq ▸ (vpath r).2
  have hv_not_R : v ∉ R := fun h ↦ not_mem_out_of_eq hD (hR_sub2 h) rfl
  have hR_fin : R.Finite :=
    (Set.finite_range fun r : Fin (k - (i + 1) + 1) ↦ (vpath r).1).subset
      (by rintro _ ⟨r, _, rfl⟩; exact ⟨r, rfl⟩)
  have : Fintype R := hR_fin.fintype
  have : Fintype ↑(insert v R) := Set.fintypeInsert v R
  let tail_sub : (orientedPath (k - (i + s + 1)) (sliceDirs dirs (i + s + 1) k le_rfl)).Copy
      (D.induce (D.outNeighborSet v)) :=
    orientedPathCast (by omega)
      (fun j ↦ by simp only [sliceDirs_apply]; congr 1; ext; dsimp; omega)
      (orientedPathSubslice vpath s (k - (i + 1)) (by omega) le_rfl)
  have htail_val : ∀ t : Fin (k - (i + s + 1) + 1),
      (tail_sub t).1 = (vpath ⟨s + t.val, by omega⟩).1 := fun t ↦ by
    simp only [tail_sub, orientedPathCast_apply, orientedPathSubslice_apply]; rfl
  have htail_subR : ∀ t, (tail_sub t).1 ∈ R := fun t ↦
    ⟨⟨s + t.val, by omega⟩, by simp, (htail_val t).symm⟩
  let g_tail : (orientedPath (k - (i + s + 1)) (sliceDirs dirs (i + s + 1) k le_rfl)).Copy
      (D.induce R) :=
    ofOrientedPathDirAdj (fun t ↦ ⟨(tail_sub t).1, htail_subR t⟩)
      (fun _ _ h ↦ tail_sub.injective (Subtype.ext (congrArg (Subtype.val : R → V) h)))
      (fun j ↦ by
        have hstep := orientedPath_step tail_sub j
        simp only [sliceDirs_apply, orientedPathDirAdj_def, induce_adj] at hstep ⊢; exact hstep)
  let φ_c := (isoInduceComplInsert D hv_not_R).symm
  let g_c : (orientedPath ((k - (i + s)) - 1)
      (sliceDirs (sliceDirs dirs (i + s) k le_rfl) 1 (k - (i + s)) le_rfl)).Copy
      ((D.induce (insert v R)).induce ({⟨v, Set.mem_insert v R⟩}ᶜ)) :=
    orientedPathCast (by omega)
      (fun j ↦ by simp only [sliceDirs_apply]; congr 1; ext; dsimp; omega)
      ((Copy.ofIso φ_c).comp g_tail)
  obtain ⟨w_in, hw0⟩ := exists_copy_insert_source_at_origin_of_le
    (hD.induce (insert v R)) (inDegree_insert_eq_zero hD fun u hu ↦ hR_sub2 hu)
    (by omega : 1 ≤ k - (i + s)) (by simpa [sliceDirs_apply] using hdis) g_c
  refine ⟨(Copy.induce D (insert v R)).comp w_in, ?_, range_comp_induce_subset w_in⟩
  have h' : (w_in 0).1 = (g_c 0).1.1 := congrArg Subtype.val hw0
  have hgc0 : g_c 0 = φ_c (g_tail 0) := by
    simp only [g_c, orientedPathCast_zero, Copy.comp_apply, Copy.ofIso_apply]
  have hgt0 : g_tail 0 = ⟨(tail_sub 0).1, htail_subR 0⟩ := ofOrientedPathDirAdj_apply _ _ _ 0
  change (w_in 0).1 = (vpath ⟨s, by omega⟩).1
  rw [h', hgc0, hgt0]; exact htail_val 0
end Helpers
/-! ### Section 2: Theorem 4, Case 1 with $b_1 = 2$ ($t = i + 3$ and $t \ge i + 4$) -/
section CaseOneB1EqTwo
private lemma case_one_b1_eq_two_t_eq_three_sub {V : Type u} [Fintype V] {D : Digraph V}
    {n k i : ℕ} {dirs : Fin k → Bool} {v w x a b : V}
    (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) (hcard : Fintype.card V = n)
    (hk : k + 1 = n) (hv : D.inDegree v = i) (hi3 : 3 ≤ i) (hi_le_out : i ≤ k - i)
    [Fintype ↑(D.inNeighborSet v)] (hex1 : (D.induce (D.inNeighborSet v)).IsGrunbaumException)
    (had1 : (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) (by omega))).IsAntiDirected)
    (hback : dirs ⟨i - 2, by omega⟩ = false) (hxi : dirs ⟨i - 1, by omega⟩ = true)
    (hdi : dirs ⟨i, by omega⟩ = true) (hdi1 : dirs ⟨i + 1, by omega⟩ = false)
    (hdi2 : dirs ⟨i + 2, by omega⟩ = true)
    (hw2 : w ∈ D.outNeighborSet v) (hw_dom : ∀ u ∈ D.inNeighborSet v, D.Adj w u)
    (hx1 : x ∈ D.inNeighborSet v) (ha2 : a ∈ D.outNeighborSet v)
    (hb2 : b ∈ D.outNeighborSet v) (hbw : b ≠ w) (hxa : D.Adj x a) (hba : D.Adj b a) :
    (orientedPath k dirs).ContainsCopy D := by
  classical
  have hik2 : 2 * i ≤ k := by omega
  have hcard1 : Fintype.card ↑(D.inNeighborSet v) = i := by rw [card_inNeighborSet_eq, hv]
  have hcard2 : Fintype.card ↑(D.outNeighborSet v) = k - i := by
    rw [card_outNeighborSet_eq]; have := hD.outDegree_add_inDegree v; omega
  have haw : a ≠ w := fun h ↦ hD.isOriented.not_adj_symm (hw_dom x hx1) (h ▸ hxa)
  have hba_ne : b ≠ a := hD.isLoopless.ne_of_adj hba
  obtain ⟨f_pre, hflast⟩ := exists_copy_prefix_end_at_of_grunbaum ih hD hex1 hcard1
    (by omega) (fun h1 ↦ not_mem_in_and_out hD h1 hw2 rfl) (.inr hw_dom)
    (isAntiDirected_slice_prefix (by omega) had1)
    (by simpa [sliceDirs_apply] using hback) (by simpa [sliceDirs_apply] using hxi) hx1
  let f₀ : (orientedPath (i - 0) (sliceDirs dirs 0 i (by omega))).Copy D :=
    (Copy.induce D (insert w (D.inNeighborSet v))).comp f_pre
  have hf_sub : Set.range f₀ ⊆ insert w (D.inNeighborSet v) := range_comp_induce_subset f_pre
  let R₀ : Set V := D.outNeighborSet v \ {a, w}
  have hcard_R₀ : Fintype.card R₀ = k - i - 2 := by
    have hsub : R₀ = (D.outNeighborSet v \ {a}) \ {w} := by
      ext u; simp only [R₀, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [card_coe_eq_ncard, hsub, ← card_coe_eq_ncard,
      card_sdiff_singleton_eq (S := D.outNeighborSet v \ {a}) ⟨hw2, haw.symm⟩,
      card_sdiff_singleton_eq ha2, hcard2]; omega
  have hbR₀ : b ∈ R₀ := ⟨hb2, fun h ↦ by rcases h with rfl | rfl <;> contradiction⟩
  obtain ⟨w_tail, hw0⟩ := exists_copy_tail_starting_at_v_or_vt ih hD (R₀ := R₀)
    (fun h ↦ not_mem_out_of_eq hD h.1 rfl) (fun _ hu ↦ hu.1) hbR₀
    hcard_R₀.symm (by omega) (by omega) (d := sliceDirs dirs (i + 2) k le_rfl)
    (by simpa [sliceDirs_apply] using hdi2)
  let w₀ : (orientedPath (k - (i + 2)) (sliceDirs dirs (i + 2) k le_rfl)).Copy D :=
    (Copy.induce D (insert v R₀)).comp w_tail
  have hw₀_sub : Set.range w₀ ⊆ insert v R₀ := range_comp_induce_subset w_tail
  have ha_not_w0 : a ∉ Set.range w₀ := fun h ↦ by
    rcases hw₀_sub h with hav | ⟨_, hnot⟩
    exacts [not_mem_out_of_eq hD ha2 hav, hnot (.inl rfl)]
  have hwa : D.Adj (w₀ 0) a := by
    change D.Adj (w_tail 0).1 a; rcases hw0 with h | h <;> rw [h]; exacts [ha2, hba]
  let q₀ := sliceCons (by omega : i + 1 + 1 ≤ k) le_rfl a w₀ ha_not_w0
    (by rw [hdi1, orientedPathDirAdj_false]; exact hwa)
  have hdisj : Disjoint (Set.range f₀) (Set.range q₀) := by
    rw [range_sliceCons]; refine Set.disjoint_left.mpr fun u hu1 hu2 ↦ ?_
    rcases hu2 with rfl | hw'
    · rcases hf_sub hu1 with rfl | h1
      exacts [haw rfl, not_mem_in_and_out hD h1 ha2 rfl]
    · rcases hw₀_sub hw' with rfl | ⟨hu2', hnot⟩
      · rcases hf_sub hu1 with rfl | h1
        exacts [not_mem_out_of_eq hD hw2 rfl, not_mem_in_of_eq hD h1 rfl]
      · rcases hf_sub hu1 with rfl | h1
        exacts [hnot (.inr rfl), not_mem_in_and_out hD h1 hu2' rfl]
  have hbridge : D.orientedPathDirAdj (dirs ⟨i, by omega⟩) (f₀ (Fin.last (i - 0))) (q₀ 0) := by
    rw [hdi, orientedPathDirAdj_true, sliceCons_zero]
    change D.Adj (f_pre (Fin.last i)).1 a; rw [hflast]; exact hxa
  exact containsCopy_of_sliceZero
    (sliceJoin (by omega : 0 ≤ i) (by omega : i + 1 ≤ k) le_rfl f₀ q₀ hbridge hdisj)
/-- **Theorem 4, Case 1 ($b_1 = 2$, $t = i + 3$)**: handles the branch where `v_{i+2}` and
`v_{i+3}` both dominate `T₁` and `dirs ⟨i + 2, _⟩ = true`. -/
theorem case_one_b1_eq_two_t_eq_three {V : Type u} [Fintype V] {D : Digraph V}
    {n k i : ℕ} {dirs : Fin k → Bool} {v : V}
    (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) (hcard : Fintype.card V = n)
    (hk : k + 1 = n) (hmax : D.reverse.maxOutDegree ≤ D.maxOutDegree)
    (hmin : D.minInDegree = i) (hv : D.inDegree v = i) (hi3 : 3 ≤ i) (hi_le_out : i ≤ k - i)
    [Fintype ↑(D.inNeighborSet v)] (hex1 : (D.induce (D.inNeighborSet v)).IsGrunbaumException)
    (had1 : (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) (by omega))).IsAntiDirected)
    (hback : dirs ⟨i - 2, by omega⟩ = false) (hxi : dirs ⟨i - 1, by omega⟩ = true)
    (hdi : dirs ⟨i, by omega⟩ = true) (hdi1 : dirs ⟨i + 1, by omega⟩ = false)
    (hdi2 : dirs ⟨i + 2, by omega⟩ = true)
    (vpath : (orientedPath (k - (i + 1)) (sliceDirs dirs (i + 1) k le_rfl)).Copy
      (D.induce (D.outNeighborSet v)))
    (hdom0 : ∀ x ∈ D.inNeighborSet v, D.Adj (vpath 0).1 x)
    (hdom1 : ∀ x ∈ D.inNeighborSet v, D.Adj (vpath ⟨1, by omega⟩).1 x) :
    (orientedPath k dirs).ContainsCopy D := by
  classical
  have : Nonempty V := ⟨v⟩
  have hik2 : 2 * i ≤ k := by omega
  have hcard1 : Fintype.card ↑(D.inNeighborSet v) = i := by rw [card_inNeighborSet_eq, hv]
  have hcard2 : Fintype.card ↑(D.outNeighborSet v) = k - i := by
    rw [card_outNeighborSet_eq]; have := hD.outDegree_add_inDegree v; omega
  have hex_out : ∀ x ∈ D.inNeighborSet v, ∃ a ∈ D.outNeighborSet v, D.Adj x a := fun x hx1 ↦ by
    by_contra hno; push Not at hno
    have hadj_x : ∀ a ∈ D.outNeighborSet v, D.Adj a x := fun a ha2 ↦
      (hD.adj_or_adj fun h ↦ not_mem_in_and_out hD hx1 ha2 h).resolve_left (hno a ha2)
    have hbal1 := hex1.two_mul_inDegree_add_one ⟨x, hx1⟩; rw [inDegree_eq_card_filter] at hbal1
    let S₁ : Finset V := (Finset.univ.filter fun u : ↑(D.inNeighborSet v) ↦
      (D.induce (D.inNeighborSet v)).Adj u ⟨x, hx1⟩).map ⟨Subtype.val, Subtype.val_injective⟩
    let S₂ : Finset V := Finset.univ.filter fun u : V ↦ u ∈ D.outNeighborSet v
    have hdisj_S : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun u hu1 hu2 ↦ by
      simp only [S₁, Finset.mem_map, Function.Embedding.coeFn_mk] at hu1
      obtain ⟨⟨u', hu'1⟩, _, rfl⟩ := hu1
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hu2
      exact not_mem_in_and_out hD hu'1 hu2 rfl
    have hsub_in : S₁ ∪ S₂ ⊆ Finset.univ.filter fun u : V ↦ D.Adj u x := fun u hu ↦ by
      simp only [Finset.mem_union, S₁, S₂, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and, Function.Embedding.coeFn_mk, induce_adj] at hu ⊢
      rcases hu with ⟨⟨u', _⟩, hadj, rfl⟩ | hu2; exacts [hadj, hadj_x u hu2]
    have h1 : #S₁ = #(Finset.univ.filter fun u : ↑(D.inNeighborSet v) ↦
        (D.induce (D.inNeighborSet v)).Adj u ⟨x, hx1⟩) := Finset.card_map _
    have h2 : #S₂ = D.outDegree v := by rw [outDegree_eq_card_filter]; rfl
    have hu := (Finset.card_union_of_disjoint hdisj_S).symm.trans_le (Finset.card_le_card hsub_in)
    have h3 : #(Finset.univ.filter fun u : V ↦ D.Adj u x) = D.inDegree x := by
      rw [inDegree_eq_card_filter]
    have hmin_max := hD.minInDegree_add_maxOutDegree; have hdeg_v := hD.outDegree_add_inDegree v
    have hrev : D.inDegree x ≤ D.reverse.maxOutDegree := by
      simpa [outDegree_reverse] using D.reverse.outDegree_le_maxOutDegree x
    omega
  by_cases hex_sub : ∃ x ∈ D.inNeighborSet v, ∃ a ∈ D.outNeighborSet v,
      D.Adj x a ∧ ∃ b ∈ D.outNeighborSet v \ {(vpath 0).1}, D.Adj b a
  · obtain ⟨x, hx1, a, ha2, hxa, b, ⟨hb2, hbw⟩, hba⟩ := hex_sub
    exact case_one_b1_eq_two_t_eq_three_sub (w := (vpath 0).1) (b := b) ih hD hcard hk hv hi3
      hi_le_out hex1 had1 hback hxi hdi hdi1 hdi2 (vpath 0).2 hdom0 hx1 ha2 hb2 hbw hxa hba
  · obtain ⟨⟨x₀, hx₀1⟩⟩ : Nonempty ↑(D.inNeighborSet v) := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨a, ha2, hx₀a⟩ := hex_out x₀ hx₀1
    have hav0 : a ≠ (vpath 0).1 := fun h ↦
      hD.isOriented.not_adj_symm (hdom0 x₀ hx₀1) (h ▸ hx₀a)
    by_cases hv0a : D.Adj (vpath 0).1 a
    · have h01 : (vpath 0).1 ≠ (vpath ⟨1, by omega⟩).1 := fun h ↦ by
        have hv' := congrArg Fin.val (vpath.injective (Subtype.ext h)); dsimp at hv'; omega
      exact case_one_b1_eq_two_t_eq_three_sub (w := (vpath ⟨1, by omega⟩).1) (b := (vpath 0).1)
        ih hD hcard hk hv hi3 hi_le_out hex1 had1 hback hxi hdi hdi1 hdi2
        (vpath ⟨1, by omega⟩).2 hdom1 hx₀1 ha2 (vpath 0).2 h01 hx₀a hv0a
    · have ha_dom2 : ∀ y ∈ D.outNeighborSet v \ {a}, D.Adj a y := fun y ⟨hy2, hya⟩ ↦ by
        by_cases hyv0 : y = (vpath 0).1
        · rw [hyv0]; exact (hD.adj_or_adj hav0.symm).resolve_left hv0a
        · exact (hD.adj_or_adj fun h ↦ hya h.symm).resolve_right fun hya_adj ↦
            hex_sub ⟨x₀, hx₀1, a, ha2, hx₀a, y, ⟨hy2, hyv0⟩, hya_adj⟩
      have h1_dom_a : ∀ x ∈ D.inNeighborSet v, D.Adj x a := fun x hx1 ↦ by
        obtain ⟨a', ha'2, hxa'⟩ := hex_out x hx1
        by_cases ha'a : a' = a
        · rwa [ha'a] at hxa'
        · have ha'v0 : a' ≠ (vpath 0).1 := fun h ↦
            hD.isOriented.not_adj_symm (hdom0 x hx1) (h ▸ hxa')
          exact (hex_sub ⟨x, hx1, a', ha'2, hxa', a, ⟨ha2, hav0⟩,
            ha_dom2 a' ⟨ha'2, ha'a⟩⟩).elim
      have hcard_ta : Fintype.card ↑(D.outNeighborSet v \ {a}) = k - i - 1 := by
        rw [card_sdiff_singleton_eq ha2, hcard2]
      have hq_ex : ∃ y ∈ D.outNeighborSet v \ {a},
          (orientedPath (k - (i + 3)) (sliceDirs dirs (i + 3) k le_rfl)).ContainsCopy
            (D.induce ((D.outNeighborSet v \ {a}) \ {y})) := by
        by_cases h3 : 3 ≤ Fintype.card ↑(D.outNeighborSet v \ {a})
        · exact exists_copy_suffix_t2_erase_of_ge_three ih hD h3 (by omega) (by omega)
            (sliceDirs dirs (i + 3) k le_rfl)
        · obtain ⟨⟨y, hy⟩⟩ : Nonempty ↑(D.outNeighborSet v \ {a}) :=
            Fintype.card_pos_iff.mp (by omega)
          have hcard_tay : Fintype.card ↑((D.outNeighborSet v \ {a}) \ {y}) = 1 := by
            rw [card_sdiff_singleton_eq (S := D.outNeighborSet v \ {a}) hy, hcard_ta]; omega
          refine ⟨y, hy, ((rosenfeldIH_iff n).mp ih)
            (D.induce ((D.outNeighborSet v \ {a}) \ {y})) (by omega) (hD.induce _)
            (k - (i + 3)) (sliceDirs dirs (i + 3) k le_rfl) (by omega) fun h ↦ ?_⟩
          rcases h.1.card_eq with h' | h' | h' <;> omega
      obtain ⟨y, ⟨hy2, hya⟩, ⟨q_in⟩⟩ := hq_ex
      obtain ⟨f_pre, hflast⟩ := exists_copy_prefix_end_at_of_grunbaum ih hD hex1 hcard1
        (by omega) (fun h1 ↦ not_mem_in_and_out hD h1 hy2 rfl)
        (.inr fun u hu1 ↦ (hD.adj_or_adj fun h ↦ not_mem_in_and_out hD hu1 hy2 h).resolve_left
          fun huy ↦ hex_sub ⟨u, hu1, y, hy2, huy, a, ⟨ha2, hav0⟩, ha_dom2 y ⟨hy2, hya⟩⟩)
        (isAntiDirected_slice_prefix (by omega) had1)
        (by simpa [sliceDirs_apply] using hback) (by simpa [sliceDirs_apply] using hxi) hx₀1
      let f₀ : (orientedPath (i - 0) (sliceDirs dirs 0 i (by omega))).Copy D :=
        (Copy.induce D (insert y (D.inNeighborSet v))).comp f_pre
      have hf_sub : Set.range f₀ ⊆ insert y (D.inNeighborSet v) := range_comp_induce_subset f_pre
      have hf_last1 : f₀ (Fin.last (i - 0)) ∈ D.inNeighborSet v := by
        rcases (f_pre (Fin.last i)).2 with hEq | h1
        exacts [(not_mem_in_and_out hD hx₀1 hy2 (hflast.symm.trans hEq)).elim, h1]
      let p1 := sliceSnoc (by omega : 0 ≤ i) (by omega) f₀ a
        (fun h ↦ by rcases hf_sub h with hEq | h1
                    exacts [hya hEq.symm, not_mem_in_and_out hD h1 ha2 rfl])
        (by rw [hdi, orientedPathDirAdj_true]; exact h1_dom_a _ hf_last1)
      let p2 := sliceSnoc (by omega : 0 ≤ i + 1) (by omega) p1 v
        (by rw [range_sliceSnoc]; rintro (hEq | h)
            · exact not_mem_out_of_eq hD ha2 hEq.symm
            · rcases hf_sub h with hEq1 | h1
              exacts [not_mem_out_of_eq hD hy2 hEq1.symm, not_mem_in_of_eq hD h1 rfl])
        (by rw [hdi1, orientedPathDirAdj_false, sliceSnoc_last]; exact ha2)
      let q₀ : (orientedPath (k - (i + 3)) (sliceDirs dirs (i + 3) k le_rfl)).Copy D :=
        (Copy.induce D ((D.outNeighborSet v \ {a}) \ {y})).comp q_in
      have hq_sub : Set.range q₀ ⊆ (D.outNeighborSet v \ {a}) \ {y} :=
        range_comp_induce_subset q_in
      have hdisj : Disjoint (Set.range p2) (Set.range q₀) := by
        rw [range_sliceSnoc, range_sliceSnoc]; refine Set.disjoint_left.mpr fun u hu1 hu2 ↦ ?_
        obtain ⟨⟨hu2_2, hu2_a⟩, hu2_y⟩ := hq_sub hu2
        rcases hu1 with hEq | hEq | h
        exacts [not_mem_out_of_eq hD hu2_2 hEq, hu2_a hEq, by
          rcases hf_sub h with hEq1 | h1
          exacts [hu2_y hEq1, not_mem_in_and_out hD h1 hu2_2 rfl]]
      exact containsCopy_of_sliceZero (sliceJoin (by omega : 0 ≤ i + 2) (by omega : i + 3 ≤ k)
        le_rfl p2 q₀
        (by rw [hdi2, orientedPathDirAdj_true, sliceSnoc_last]; exact (hq_sub ⟨0, rfl⟩).1.1)
        hdisj)
private lemma insert_x_into_vpath_tail {V : Type*} {D : Digraph V} (hD : D.IsTournament)
    {k i j : ℕ} {dirs : Fin k → Bool} {v x : V} (hx1 : x ∈ D.inNeighborSet v)
    (hj1 : 1 ≤ j) (hj_le : j ≤ k - (i + 1))
    (vpath : (orientedPath (k - (i + 1)) (sliceDirs dirs (i + 1) k le_rfl)).Copy
      (D.induce (D.outNeighborSet v)))
    (hleft : ∀ (m : ℕ) (hm : m + 1 < j),
      dirs ⟨i + 2 + m, by omega⟩ = dirs ⟨i + 1 + m, by omega⟩)
    (hprev : D.orientedPathDirAdj (dirs ⟨i + 1 + (j - 1), by omega⟩) (vpath ⟨j, by omega⟩).1 x)
    (hnext : ∀ hlt : j < k - (i + 1),
      D.orientedPathDirAdj (dirs ⟨i + 1 + j, by omega⟩) x (vpath ⟨j + 1, by omega⟩).1) :
    ∃ w₀ : (orientedPath (k - (i + 1)) (sliceDirs dirs (i + 1) k le_rfl)).Copy D,
      w₀ 0 = (vpath ⟨1, by omega⟩).1 ∧
      Set.range w₀ ⊆ insert x (D.outNeighborSet v \ {(vpath 0).1}) := by
  let vpath' := orientedPathSubslice vpath 1 (k - (i + 1)) (by omega) le_rfl
  let vp' : (orientedPath (k - (i + 2)) (sliceDirs dirs (i + 2) k le_rfl)).Copy D :=
    orientedPathCast (by omega)
      (fun m ↦ by simp only [sliceDirs_apply]; congr 1; ext; dsimp; omega)
      ((Copy.induce D (D.outNeighborSet v)).comp vpath')
  have hvp'_apply : ∀ (t : ℕ) (ht : t < k - (i + 2) + 1),
      vp' ⟨t, ht⟩ = (vpath ⟨t + 1, by omega⟩).1 := fun t ht ↦ by
    simp only [vp', vpath', orientedPathCast_apply, Copy.comp_apply, Copy.induce_apply,
      orientedPathSubslice_apply]; congr 2; ext; dsimp; omega
  have hvp'_sub : Set.range vp' ⊆ D.outNeighborSet v \ {(vpath 0).1} := by
    rw [range_orientedPathCast]; rintro _ ⟨t, rfl⟩
    simp only [Copy.comp_apply, Copy.induce_apply, vpath', orientedPathSubslice_apply]
    refine ⟨(vpath _).2, fun h ↦ ?_⟩
    have hv' := congrArg Fin.val (vpath.injective (Subtype.ext h)); dsimp at hv'; omega
  have hx_not : x ∉ Set.range vp' := fun h ↦ not_mem_in_and_out hD hx1 (hvp'_sub h).1 rfl
  have hk_eq : k - (i + 1) = (k - (i + 2)) + 1 := by omega
  let d_ext : Fin ((k - (i + 2)) + 1) → Bool :=
    fun t ↦ sliceDirs dirs (i + 1) k le_rfl (t.cast hk_eq.symm)
  have hprev' : 0 < j →
      D.orientedPathDirAdj (d_ext ⟨j - 1, by omega⟩) (vp' ⟨j - 1, by omega⟩) x := fun _ ↦ by
    simp only [d_ext, sliceDirs_apply, Fin.cast_mk]
    rw [hvp'_apply _ (by omega), show (⟨j - 1 + 1, by omega⟩ : Fin (k - (i + 1) + 1)) =
      ⟨j, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact hprev
  have hnext' : ∀ hlt : j < k - (i + 2) + 1,
      D.orientedPathDirAdj (d_ext ⟨j, hlt⟩) x (vp' ⟨j, hlt⟩) := fun hlt ↦ by
    simp only [d_ext, sliceDirs_apply, Fin.cast_mk]; rw [hvp'_apply _ hlt]; exact hnext (by omega)
  let hleft_ins : ∀ (m : ℕ) (hm : m + 1 < j),
      sliceDirs dirs (i + 2) k le_rfl ⟨m, by omega⟩ = d_ext ⟨m, by omega⟩ :=
    fun m hm ↦ by simpa [d_ext, sliceDirs_apply] using hleft m hm
  let hright_ins : ∀ (m : ℕ) (_ : j ≤ m) (hm2 : m < k - (i + 2)),
      sliceDirs dirs (i + 2) k le_rfl ⟨m, hm2⟩ = d_ext ⟨m + 1, by omega⟩ :=
    fun m _ hm2 ↦ by simp only [d_ext, sliceDirs_apply, Fin.cast_mk]; congr 1; ext; dsimp; omega
  let w_ins := orientedPathInsertAt vp' x hx_not j (by omega) hleft_ins hright_ins hprev' hnext'
  let w₀ := orientedPathCast hk_eq.symm (fun _ ↦ rfl) w_ins
  refine ⟨w₀, ?_, ?_⟩
  · have h0 := orientedPathInsertAt_zero_of_pos vp' x hx_not j (by omega)
      hleft_ins hright_ins hprev' hnext' hj1
    rw [show w₀ 0 = w_ins 0 from orientedPathCast_zero _ _ _, h0]; exact hvp'_apply 0 (by omega)
  · rw [range_orientedPathCast, range_orientedPathInsertAt]; exact Set.insert_subset_insert hvp'_sub
private lemma exists_prefix_vpath01_pair {V : Type u} [Fintype V] {D : Digraph V}
    {n k i : ℕ} {dirs : Fin k → Bool} {v x y : V}
    (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) (hk : k + 1 = n) (hv : D.inDegree v = i)
    (hi3 : 3 ≤ i) (hi_le_out : i ≤ k - i) (hd0 : dirs ⟨0, by omega⟩ = true)
    (hback : dirs ⟨i - 2, by omega⟩ = false) (hxi : dirs ⟨i - 1, by omega⟩ = true)
    (vpath : (orientedPath (k - (i + 1)) (sliceDirs dirs (i + 1) k le_rfl)).Copy
      (D.induce (D.outNeighborSet v)))
    (hdom0 : ∀ u ∈ D.inNeighborSet v, D.Adj (vpath 0).1 u)
    (hdom1 : ∀ u ∈ D.inNeighborSet v, D.Adj (vpath ⟨1, by omega⟩).1 u)
    (hx1 : x ∈ D.inNeighborSet v) (hy1 : y ∈ D.inNeighborSet v) (hxy_ne : x ≠ y)
    [Fintype ↑((D.inNeighborSet v \ {x}) \ {y})]
    (hnot_xy : ¬ (D.induce ((D.inNeighborSet v \ {x}) \ {y})).IsGrunbaumException) :
    ∃ p3 : (orientedPath ((i - 2 + 1 + 1) - 0)
        (sliceDirs dirs 0 (i - 2 + 1 + 1) (by omega))).Copy D,
      p3 (Fin.last ((i - 2 + 1 + 1) - 0)) = x ∧
      Set.range p3 ⊆ {(vpath 0).1, (vpath ⟨1, by omega⟩).1} ∪ (D.inNeighborSet v \ {y}) := by
  classical
  have hik2 : 2 * i ≤ k := by omega
  have hcard1 : Fintype.card ↑(D.inNeighborSet v) = i := by rw [card_inNeighborSet_eq, hv]
  let S₁ := (D.inNeighborSet v \ {x}) \ {y}
  have hcard_S1 : Fintype.card S₁ = i - 2 := by
    rw [card_sdiff_singleton_eq (S := D.inNeighborSet v \ {x}) ⟨hy1, hxy_ne.symm⟩,
      card_sdiff_singleton_eq hx1, hcard1]; omega
  obtain ⟨m_in⟩ := ((rosenfeldIH_iff n).mp ih) (D.induce S₁) (by omega) (hD.induce S₁)
    (i - 3) (sliceDirs dirs 1 (i - 2) (by omega)) (by omega) (fun h ↦ hnot_xy h.1)
  let mCopy : (orientedPath ((i - 2) - 1) (sliceDirs dirs 1 (i - 2) (by omega))).Copy D :=
    (Copy.induce D S₁).comp m_in
  have hm_sub : Set.range mCopy ⊆ S₁ := range_comp_induce_subset m_in
  have hvp01_ne : (vpath 0).1 ≠ (vpath ⟨1, by omega⟩).1 := fun h ↦ by
    have hv' := congrArg Fin.val (vpath.injective (Subtype.ext h)); dsimp at hv'; omega
  let p1 := sliceCons (by omega : 0 + 1 ≤ i - 2) (by omega) (vpath 0).1 mCopy
    (fun h ↦ not_mem_in_and_out hD (hm_sub h).1.1 (vpath 0).2 rfl)
    (by rw [hd0, orientedPathDirAdj_true]; exact hdom0 _ (hm_sub ⟨0, rfl⟩).1.1)
  let p2 := sliceSnoc (by omega : 0 ≤ i - 2) (by omega) p1 (vpath ⟨1, by omega⟩).1
    (by rw [range_sliceCons]; rintro (hEq | h)
        exacts [hvp01_ne hEq.symm, not_mem_in_and_out hD (hm_sub h).1.1 (vpath ⟨1,
          by omega⟩).2 rfl])
    (by rw [hback, orientedPathDirAdj_false, sliceCons_last]
        exact hdom1 _ (hm_sub ⟨Fin.last _, rfl⟩).1.1)
  let p3 := sliceSnoc (by omega : 0 ≤ i - 2 + 1) (by omega) p2 x
    (by rw [range_sliceSnoc, range_sliceCons]; rintro (hEq | hEq | h)
        exacts [not_mem_in_and_out hD hx1 (vpath ⟨1, by omega⟩).2 hEq,
          not_mem_in_and_out hD hx1 (vpath 0).2 hEq, (hm_sub h).1.2 rfl])
    (by rw [show (⟨i - 2 + 1, by omega⟩ : Fin k) = ⟨i - 1, by omega⟩ from
          Fin.ext (by dsimp; omega), hxi, orientedPathDirAdj_true,
            sliceSnoc_last]; exact hdom1 x hx1)
  refine ⟨p3, sliceSnoc_last _ _, ?_⟩
  rw [range_sliceSnoc, range_sliceSnoc, range_sliceCons]
  rintro u (hEq | hEq | hEq | h)
  exacts [.inr ⟨hEq ▸ hx1, hEq ▸ hxy_ne⟩, .inl (.inr hEq), .inl (.inl hEq),
    .inr ⟨(hm_sub h).1.1, (hm_sub h).2⟩]
private lemma case_one_b1_eq_two_t_ge_four_caseA {V : Type u} [Fintype V] {D : Digraph V}
    {n k i : ℕ} {dirs : Fin k → Bool} {v x : V}
    (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) (hk : k + 1 = n) (hv : D.inDegree v = i)
    (hi3 : 3 ≤ i) (hi_le_out : i ≤ k - i) [Fintype ↑(D.inNeighborSet v)]
    (hex1 : (D.induce (D.inNeighborSet v)).IsGrunbaumException) (hd0 : dirs ⟨0, by omega⟩ = true)
    (hback : dirs ⟨i - 2, by omega⟩ = false) (hxi : dirs ⟨i - 1, by omega⟩ = true)
    (hdi : dirs ⟨i, by omega⟩ = true) (hdi1 : dirs ⟨i + 1, by omega⟩ = false)
    (hdi2 : dirs ⟨i + 2, by omega⟩ = false)
    (vpath : (orientedPath (k - (i + 1)) (sliceDirs dirs (i + 1) k le_rfl)).Copy
      (D.induce (D.outNeighborSet v)))
    (hdom0 : ∀ u ∈ D.inNeighborSet v, D.Adj (vpath 0).1 u)
    (hdom1 : ∀ u ∈ D.inNeighborSet v, D.Adj (vpath ⟨1, by omega⟩).1 u)
    (hx1 : x ∈ D.inNeighborSet v) (hv2x : D.Adj (vpath ⟨2, by omega⟩).1 x) :
    (orientedPath k dirs).ContainsCopy D := by
  classical
  have hik2 : 2 * i ≤ k := by omega
  obtain ⟨y, hy1, hyx, inst1, hnot_xy⟩ := exists_in_and_erase_not_isGrunbaumException hex1 hx1
  have hxy_ne : x ≠ y := (hD.isLoopless.ne_of_adj hyx).symm
  have : Fintype ↑((D.inNeighborSet v \ {y}) \ {x}) := Subtype.fintype _
  have hnot_yx : ¬ (D.induce ((D.inNeighborSet v \ {y}) \ {x})).IsGrunbaumException := fun hgr ↦
    hnot_xy (by convert hgr)
  obtain ⟨p3, hp3_last, hp3_sub⟩ := exists_prefix_vpath01_pair ih hD hk hv hi3 hi_le_out hd0
    hback hxi vpath hdom0 hdom1 hy1 hx1 hxy_ne.symm hnot_yx
  let p4 := sliceSnoc (by omega : 0 ≤ i - 2 + 1 + 1) (by omega) p3 x
    (fun h ↦ by rcases hp3_sub h with (hEq | hEq) | ⟨_, hnx⟩
                exacts [not_mem_in_and_out hD hx1 (vpath 0).2 hEq,
                  not_mem_in_and_out hD hx1 (vpath ⟨1, by omega⟩).2 hEq, hnx rfl])
    (by rw [show (⟨i - 2 + 1 + 1, by omega⟩ : Fin k) = ⟨i, by omega⟩ from
          Fin.ext (by dsimp; omega), hdi, orientedPathDirAdj_true, hp3_last]; exact hyx)
  let p4' : (orientedPath ((i + 1) - 0) (sliceDirs dirs 0 (i + 1) (by omega))).Copy D :=
    orientedPathCast (by omega) (fun j ↦ by simp [sliceDirs_apply]) p4
  have hp4'_last : p4' (Fin.last (i + 1 - 0)) = x := by
    rw [orientedPathCast_last]; exact sliceSnoc_last _ _
  obtain ⟨w₀, hw0_eq, hw0_sub⟩ := exists_copy_insert_v_into_vpath_suffix hD
    (by omega : 1 ≤ 2) (by omega) hdi2 vpath
  have hdisj : Disjoint (Set.range p4') (Set.range w₀) := by
    rw [range_orientedPathCast, range_sliceSnoc]; refine Set.disjoint_left.mpr fun u hu1 hu2 ↦ ?_
    rcases hw0_sub hu2 with hEq2 | ⟨r, hr2, rfl⟩
    · rcases hu1 with hEq1 | hp3
      · exact not_mem_in_of_eq hD hx1 (hEq1.symm.trans hEq2)
      · rcases hp3_sub hp3 with (hEq1 | hEq1) | ⟨hu1_1, _⟩
        exacts [not_mem_out_of_eq hD (vpath 0).2 (hEq1.symm.trans hEq2),
          not_mem_out_of_eq hD (vpath ⟨1, by omega⟩).2 (hEq1.symm.trans hEq2),
          not_mem_in_of_eq hD hu1_1 hEq2]
    · rcases hu1 with hEq1 | hp3
      · exact not_mem_in_and_out hD hx1 (vpath r).2 hEq1.symm
      · rcases hp3_sub hp3 with (hEq1 | hEq1) | ⟨hu1_1, _⟩
        · have hv' := congrArg Fin.val (vpath.injective (Subtype.ext hEq1)); dsimp at hv'; omega
        · have hv' := congrArg Fin.val (vpath.injective (Subtype.ext hEq1)); dsimp at hv'; omega
        · exact not_mem_in_and_out hD hu1_1 (vpath r).2 rfl
  exact containsCopy_of_sliceZero (sliceJoin (by omega : 0 ≤ i + 1) (by omega : i + 2 ≤ k)
    le_rfl p4' w₀ (by rw [hdi1, orientedPathDirAdj_false, hp4'_last, hw0_eq]; exact hv2x) hdisj)
private lemma case_one_b1_eq_two_t_ge_four_caseB {V : Type u} [Fintype V] {D : Digraph V}
    {n k i : ℕ} {dirs : Fin k → Bool} {v : V}
    (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) (hk : k + 1 = n) (hv : D.inDegree v = i)
    (hi3 : 3 ≤ i) (hi_le_out : i ≤ k - i) (hodd : i % 2 = 1) (hd0 : dirs ⟨0, by omega⟩ = true)
    (hxi : dirs ⟨i - 1, by omega⟩ = true) (hdi : dirs ⟨i, by omega⟩ = true)
    (vpath : (orientedPath (k - (i + 1)) (sliceDirs dirs (i + 1) k le_rfl)).Copy
      (D.induce (D.outNeighborSet v)))
    (hdom0 : ∀ u ∈ D.inNeighborSet v, D.Adj (vpath 0).1 u)
    (hw_ex : ∃ x ∈ D.inNeighborSet v,
      ∃ w₀ : (orientedPath (k - (i + 1)) (sliceDirs dirs (i + 1) k le_rfl)).Copy D,
        w₀ 0 = (vpath ⟨1, by omega⟩).1 ∧
          Set.range w₀ ⊆ insert x (D.outNeighborSet v \ {(vpath 0).1})) :
    (orientedPath k dirs).ContainsCopy D := by
  classical
  have hik2 : 2 * i ≤ k := by omega
  have hcard1 : Fintype.card ↑(D.inNeighborSet v) = i := by rw [card_inNeighborSet_eq, hv]
  obtain ⟨x, hx1, w₀, hw0_eq, hw0_sub⟩ := hw_ex
  have hcard_nx : Fintype.card ↑(D.inNeighborSet v \ {x}) = i - 1 := by
    rw [card_sdiff_singleton_eq hx1, hcard1]
  obtain ⟨m_in⟩ := ((rosenfeldIH_iff n).mp ih) (D.induce (D.inNeighborSet v \ {x})) (by omega)
    (hD.induce _) (i - 2) (sliceDirs dirs 1 (i - 1) (by omega)) (by omega)
    (fun h ↦ not_isGrunbaumException_of_card_even (by omega) h.1)
  let mCopy : (orientedPath ((i - 1) - 1) (sliceDirs dirs 1 (i - 1) (by omega))).Copy D :=
    (Copy.induce D (D.inNeighborSet v \ {x})).comp m_in
  have hm_sub : Set.range mCopy ⊆ D.inNeighborSet v \ {x} := range_comp_induce_subset m_in
  let p1 := sliceCons (by omega : 0 + 1 ≤ i - 1) (by omega) (vpath 0).1 mCopy
    (fun h ↦ not_mem_in_and_out hD (hm_sub h).1 (vpath 0).2 rfl)
    (by rw [hd0, orientedPathDirAdj_true]; exact hdom0 _ (hm_sub ⟨0, rfl⟩).1)
  let p2 := sliceSnoc (by omega : 0 ≤ i - 1) (by omega) p1 v
    (by rw [range_sliceCons]; rintro (hEq | h)
        exacts [not_mem_out_of_eq hD (vpath 0).2 hEq.symm, not_mem_in_of_eq hD (hm_sub h).1 rfl])
    (by rw [hxi, orientedPathDirAdj_true, sliceCons_last]; exact (hm_sub ⟨Fin.last _, rfl⟩).1)
  let p2' : (orientedPath (i - 0) (sliceDirs dirs 0 i (by omega))).Copy D :=
    orientedPathCast (by omega) (fun j ↦ by simp [sliceDirs_apply]) p2
  have hp2'_last : p2' (Fin.last (i - 0)) = v := by
    rw [orientedPathCast_last]; exact sliceSnoc_last _ _
  have hdisj : Disjoint (Set.range p2') (Set.range w₀) := by
    rw [range_orientedPathCast, range_sliceSnoc, range_sliceCons]
    refine Set.disjoint_left.mpr fun u hu1 hu2 ↦ ?_
    rcases hw0_sub hu2 with hEq2 | ⟨hu2_2, hu2_0⟩
    · rcases hu1 with hEq1 | hEq1 | h
      exacts [not_mem_in_of_eq hD hx1 (hEq2.symm.trans hEq1),
        not_mem_in_and_out hD hx1 (vpath 0).2 (hEq2.symm.trans hEq1), (hm_sub h).2 hEq2]
    · rcases hu1 with hEq1 | hEq1 | h
      exacts [not_mem_out_of_eq hD hu2_2 hEq1, hu2_0 hEq1,
        not_mem_in_and_out hD (hm_sub h).1 hu2_2 rfl]
  exact containsCopy_of_sliceZero (sliceJoin (by omega : 0 ≤ i) (by omega : i + 1 ≤ k) le_rfl
    p2' w₀ (by rw [hdi, orientedPathDirAdj_true, hp2'_last, hw0_eq]; exact (vpath ⟨1, by omega⟩).2)
    hdisj)
private lemma case_one_b1_eq_two_t_ge_four_caseC {V : Type u} [Fintype V] {D : Digraph V}
    {n k i b₂ : ℕ} {dirs : Fin k → Bool} {v : V}
    (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) (hk : k + 1 = n) (hv : D.inDegree v = i)
    (hi3 : 3 ≤ i) (hi_le_out : i ≤ k - i) [Fintype ↑(D.inNeighborSet v)]
    (hex1 : (D.induce (D.inNeighborSet v)).IsGrunbaumException) (hd0 : dirs ⟨0, by omega⟩ = true)
    (hback : dirs ⟨i - 2, by omega⟩ = false) (hxi : dirs ⟨i - 1, by omega⟩ = true)
    (hdi : dirs ⟨i, by omega⟩ = true) (hb2_ge : 2 ≤ b₂) (hlt_k : (i + 1) + b₂ < k)
    (hfalse : ∀ (j : ℕ), i + 1 ≤ j → j < i + 1 + b₂ → ∀ (hj : j < k), dirs ⟨j, hj⟩ = false)
    (hnext_true : dirs ⟨i + 1 + b₂, hlt_k⟩ = true)
    (vpath : (orientedPath (k - (i + 1)) (sliceDirs dirs (i + 1) k le_rfl)).Copy
      (D.induce (D.outNeighborSet v)))
    (hdom0 : ∀ u ∈ D.inNeighborSet v, D.Adj (vpath 0).1 u)
    (hdom1 : ∀ u ∈ D.inNeighborSet v, D.Adj (vpath ⟨1, by omega⟩).1 u)
    (hdom_b2 : ∀ u ∈ D.inNeighborSet v, ∀ (r : ℕ) (hr : r < k - (i + 1) + 1),
      2 ≤ r → r ≤ b₂ → D.Adj u (vpath ⟨r, hr⟩).1)
    (hnext_dom : ∀ u ∈ D.inNeighborSet v, D.Adj (vpath ⟨b₂ + 1, by omega⟩).1 u) :
    (orientedPath k dirs).ContainsCopy D := by
  classical
  have hik2 : 2 * i ≤ k := by omega
  obtain ⟨⟨x, hx1⟩⟩ : Nonempty ↑(D.inNeighborSet v) :=
    Fintype.card_pos_iff.mp (by rw [card_inNeighborSet_eq, hv]; omega)
  obtain ⟨y, hy1, hxy, inst1, hnot_xy⟩ := exists_out_and_erase_not_isGrunbaumException hex1 hx1
  have hxy_ne : x ≠ y := hD.isLoopless.ne_of_adj hxy
  obtain ⟨p3, hp3_last, hp3_sub⟩ := exists_prefix_vpath01_pair ih hD hk hv hi3 hi_le_out hd0
    hback hxi vpath hdom0 hdom1 hx1 hy1 hxy_ne hnot_xy
  have hpre_ex : ∃ p_pre : (orientedPath ((i + b₂ - 1) - 0)
      (sliceDirs dirs 0 (i + b₂ - 1) (by omega))).Copy D,
      p_pre (Fin.last ((i + b₂ - 1) - 0)) = y ∧
      Set.range p_pre ⊆ insert y (Set.range p3 ∪
        {u : V | ∃ r : Fin (k - (i + 1) + 1), 2 ≤ r.val ∧ r.val ≤ b₂ - 1 ∧ (vpath r).1 = u}) := by
    by_cases hb2_eq : b₂ = 2
    · let p4 := sliceSnoc (by omega : 0 ≤ i - 2 + 1 + 1) (by omega) p3 y
        (fun h ↦ by rcases hp3_sub h with (hEq | hEq) | ⟨_, hny⟩
                    exacts [not_mem_in_and_out hD hy1 (vpath 0).2 hEq,
                      not_mem_in_and_out hD hy1 (vpath ⟨1, by omega⟩).2 hEq, hny rfl])
        (by rw [show (⟨i - 2 + 1 + 1, by omega⟩ : Fin k) = ⟨i, by omega⟩ from
              Fin.ext (by dsimp; omega), hdi, orientedPathDirAdj_true, hp3_last]; exact hxy)
      let p4' : (orientedPath ((i + b₂ - 1) - 0) (sliceDirs dirs 0 (i +
        b₂ - 1) (by omega))).Copy D :=
        orientedPathCast (by omega) (fun j ↦ by simp [sliceDirs_apply]) p4
      exact ⟨p4', by rw [orientedPathCast_last]; exact sliceSnoc_last _ _,
        by rw [range_orientedPathCast, range_sliceSnoc]
           exact Set.insert_subset_insert Set.subset_union_left⟩
    · have hb2_ge3 : 3 ≤ b₂ := by omega
      let mid_sub := orientedPathSubslice vpath 2 (b₂ - 1) (by omega) (by omega)
      have hmid_val : ∀ t : Fin ((b₂ - 1) - 2 + 1),
          (mid_sub t).1 = (vpath ⟨2 + t.val, by omega⟩).1 := fun t ↦ by
        simp only [mid_sub, orientedPathSubslice_apply]
      let mid : (orientedPath ((i + b₂ - 2) - (i - 2 + 1 + 1 + 1))
          (sliceDirs dirs (i - 2 + 1 + 1 + 1) (i + b₂ - 2) (by omega))).Copy D :=
        orientedPathCast (by omega) (fun j ↦ by
          simp only [sliceDirs_apply, Fin.val_cast]
          rw [hfalse (i + 1 + (2 + j.val)) (by omega) (by omega) (by omega),
            hfalse (i - 2 + 1 + 1 + 1 + j.val) (by omega) (by omega) (by omega)])
          ((Copy.induce D (D.outNeighborSet v)).comp mid_sub)
      have hmid_sub : Set.range mid ⊆
          {u : V | ∃ r : Fin (k - (i + 1) + 1), 2 ≤ r.val ∧ r.val ≤ b₂ - 1 ∧ (vpath r).1 = u} := by
        rw [range_orientedPathCast]; rintro _ ⟨t, rfl⟩
        exact ⟨⟨2 + t.val, by omega⟩, by simp, by dsimp; omega, (hmid_val t).symm⟩
      have hdisj_pm : Disjoint (Set.range p3) (Set.range mid) := by
        refine Set.disjoint_left.mpr fun u hu1 hu2 ↦ ?_
        obtain ⟨r, hr2, _, rfl⟩ := hmid_sub hu2
        rcases hp3_sub hu1 with (hEq | hEq) | ⟨hu1_1, _⟩
        · have hv' := congrArg Fin.val (vpath.injective (Subtype.ext hEq)); dsimp at hv'; omega
        · have hv' := congrArg Fin.val (vpath.injective (Subtype.ext hEq)); dsimp at hv'; omega
        · exact not_mem_in_and_out hD hu1_1 (vpath r).2 rfl
      let pm := sliceJoin (by omega : 0 ≤ i - 2 + 1 + 1)
        (by omega : (i - 2 + 1 + 1) + 1 ≤ i + b₂ - 2) (by omega) p3 mid
        (by rw [show (⟨i - 2 + 1 + 1, by omega⟩ : Fin k) = ⟨i, by omega⟩ from
              Fin.ext (by dsimp; omega), hdi, orientedPathDirAdj_true, hp3_last]
            change D.Adj x (mid 0)
            rw [show mid 0 = (mid_sub 0).1 from orientedPathCast_zero _ _ _, hmid_val 0]
            exact hdom_b2 x hx1 2 (by omega) le_rfl hb2_ge)
        hdisj_pm
      have hy_not_pm : y ∉ Set.range pm := by
        rw [range_sliceJoin]; rintro (hu1 | hu2)
        · rcases hp3_sub hu1 with (hEq | hEq) | ⟨_, hny⟩
          exacts [not_mem_in_and_out hD hy1 (vpath 0).2 hEq,
            not_mem_in_and_out hD hy1 (vpath ⟨1, by omega⟩).2 hEq, hny rfl]
        · obtain ⟨r, _, _, hEq⟩ := hmid_sub hu2
          exact not_mem_in_and_out hD hy1 (vpath r).2 hEq.symm
      let p4 := sliceSnoc (by omega : 0 ≤ i + b₂ - 2) (by omega) pm y hy_not_pm
        (by rw [hfalse (i + b₂ - 2) (by omega) (by omega) (by omega), orientedPathDirAdj_false,
              sliceJoin_last]
            change D.Adj y (mid (Fin.last _))
            have hmlast : mid (Fin.last _) = (vpath ⟨b₂ - 1, by omega⟩).1 := by
              rw [orientedPathCast_last]
              change (mid_sub (Fin.last ((b₂ - 1) - 2))).1 = (vpath ⟨b₂ - 1, by omega⟩).1
              simp only [mid_sub, orientedPathSubslice_last]
            rw [hmlast]; exact hdom_b2 y hy1 (b₂ - 1) (by omega) (by omega) (by omega))
      let p4' : (orientedPath ((i + b₂ - 1) - 0) (sliceDirs dirs 0 (i +
        b₂ - 1) (by omega))).Copy D :=
        orientedPathCast (by omega) (fun j ↦ by simp [sliceDirs_apply]) p4
      exact ⟨p4', by rw [orientedPathCast_last]; exact sliceSnoc_last _ _,
        by rw [range_orientedPathCast, range_sliceSnoc, range_sliceJoin]
           exact Set.insert_subset_insert (Set.union_subset_union_right _ hmid_sub)⟩
  obtain ⟨p_pre, hp_last, hp_sub⟩ := hpre_ex
  have hnxt_not : (vpath ⟨b₂ + 1, by omega⟩).1 ∉ Set.range p_pre := fun h ↦ by
    rcases hp_sub h with hEq | hp3 | ⟨r, _, hrb, hEq⟩
    · exact not_mem_in_and_out hD hy1 (vpath _).2 hEq.symm
    · rcases hp3_sub hp3 with (hEq | hEq) | ⟨hu1, _⟩
      · have hv' := congrArg Fin.val (vpath.injective (Subtype.ext hEq)); dsimp at hv'; omega
      · have hv' := congrArg Fin.val (vpath.injective (Subtype.ext hEq)); dsimp at hv'; omega
      · exact not_mem_in_and_out hD hu1 (vpath _).2 rfl
    · have hv' := congrArg Fin.val (vpath.injective (Subtype.ext hEq)); dsimp at hv'; omega
  let p_full_raw := sliceSnoc (by omega : 0 ≤ i + b₂ - 1) (by omega) p_pre
    (vpath ⟨b₂ + 1, by omega⟩).1 hnxt_not
    (by rw [hfalse (i + b₂ - 1) (by omega) (by omega) (by omega), orientedPathDirAdj_false, hp_last]
        exact hnext_dom y hy1)
  let p_full : (orientedPath ((i + b₂) - 0) (sliceDirs dirs 0 (i + b₂) (by omega))).Copy D :=
    orientedPathCast (by omega) (fun j ↦ by simp [sliceDirs_apply]) p_full_raw
  let idxR : Finset (Fin (k - (i + 1) + 1)) :=
    Finset.univ.filter fun r ↦ r.val = b₂ ∨ b₂ + 2 ≤ r.val
  let R₀ : Set V := (fun r : Fin (k - (i + 1) + 1) ↦ (vpath r).1) '' (idxR : Set _)
  have hcard_idxR : #idxR = k - (i + b₂ + 1) := by
    let g_r : Fin (k - (i + b₂ + 1)) → Fin (k - (i + 1) + 1) := fun j ↦
      if j.val = 0 then ⟨b₂, by omega⟩ else ⟨b₂ + 1 + j.val, by omega⟩
    have hbij : #(Finset.univ : Finset (Fin (k - (i + b₂ + 1)))) = #idxR :=
      Finset.card_bij (fun j _ ↦ g_r j)
        (fun j _ ↦ by
          have hj := j.isLt
          simp only [idxR, Finset.mem_filter, Finset.mem_univ, true_and, g_r]
          by_cases hj0 : j.val = 0
          · simp [hj0]
          · simp [hj0]; omega)
        (fun j₁ _ j₂ _ h ↦ by
          have hj1 := j₁.isLt; have hj2 := j₂.isLt
          by_cases h1 : j₁.val = 0 <;> by_cases h2 : j₂.val = 0
          · exact Fin.ext (by omega)
          · exfalso; simp only [g_r, h1, h2, ↓reduceIte] at h
            have hv' := congrArg Fin.val h; dsimp at hv'; omega
          · exfalso; simp only [g_r, h1, h2, ↓reduceIte] at h
            have hv' := congrArg Fin.val h; dsimp at hv'; omega
          · simp only [g_r, h1, h2, ↓reduceIte] at h
            have hv' := congrArg Fin.val h; dsimp at hv'; exact Fin.ext (by omega))
        (fun r hr ↦ by
          simp only [idxR, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          rcases hr with hEq | hge
          · exact ⟨⟨0, by omega⟩, Finset.mem_univ _, Fin.ext (by simp [g_r, hEq])⟩
          · refine ⟨⟨r.val - (b₂ + 1), by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
            have hnz : ¬ r.val - (b₂ + 1) = 0 := by omega
            simp only [g_r, hnz, ↓reduceIte]; omega)
    simpa using hbij.symm
  have hcard_R₀ : Fintype.card R₀ = k - (i + b₂ + 1) := by
    rw [card_coe_eq_ncard, Set.ncard_image_of_injective _
      (fun _ _ h ↦ vpath.injective (Subtype.ext h)), Set.ncard_coe_finset, hcard_idxR]
  have hR₀_sub : R₀ ⊆ D.outNeighborSet v := by rintro _ ⟨r, -, rfl⟩; exact (vpath r).2
  obtain ⟨w_tail, hw0⟩ := exists_copy_tail_starting_at_v_or_vt ih hD (R₀ := R₀)
    (fun h ↦ not_mem_out_of_eq hD (hR₀_sub h) rfl) (fun _ hu ↦ hR₀_sub hu)
    ⟨⟨b₂, by omega⟩, by simp [idxR], rfl⟩ hcard_R₀.symm (by omega) (by omega)
    (d := sliceDirs dirs (i + b₂ + 1) k le_rfl)
    (by simp only [sliceDirs_apply]; rw [show (⟨i + b₂ + 1 + 0, by omega⟩ : Fin k) =
          ⟨i + 1 + b₂, hlt_k⟩ from Fin.ext (by simp; omega)]; exact hnext_true)
  let w₀ : (orientedPath (k - (i + b₂ + 1)) (sliceDirs dirs (i + b₂ + 1) k le_rfl)).Copy D :=
    (Copy.induce D (insert v R₀)).comp w_tail
  have hw₀_sub : Set.range w₀ ⊆ insert v R₀ := range_comp_induce_subset w_tail
  have hw0_adj : D.Adj (w₀ 0) (vpath ⟨b₂ + 1, by omega⟩).1 := by
    change D.Adj (w_tail 0).1 (vpath ⟨b₂ + 1, by omega⟩).1
    rcases hw0 with h | h
    · rw [h]; exact (vpath ⟨b₂ + 1, by omega⟩).2
    · rw [h]; have hstep := orientedPath_step vpath ⟨b₂, by omega⟩
      simp only [sliceDirs_apply] at hstep
      rw [show (⟨i + 1 + b₂, by omega⟩ : Fin k) = ⟨i + 1 + b₂, hlt_k⟩ from rfl,
        hnext_true, orientedPathDirAdj_true, induce_adj] at hstep; exact hstep
  have hdisj : Disjoint (Set.range p_full) (Set.range w₀) := by
    rw [range_orientedPathCast, range_sliceSnoc]; refine Set.disjoint_left.mpr fun u hu1 hu2 ↦ ?_
    rcases hw₀_sub hu2 with hEq2 | ⟨r₂, hr2, rfl⟩
    · rcases hu1 with hEq1 | h
      · exact not_mem_out_of_eq hD (vpath _).2 (hEq1.symm.trans hEq2)
      · rcases hp_sub h with hEq1 | hp3 | ⟨r₁, _, _, rfl⟩
        · exact not_mem_in_of_eq hD hy1 (hEq1.symm.trans hEq2)
        · rcases hp3_sub hp3 with (hEq1 | hEq1) | ⟨hu1, _⟩
          exacts [not_mem_out_of_eq hD (vpath 0).2 (hEq1.symm.trans hEq2),
            not_mem_out_of_eq hD (vpath ⟨1, by omega⟩).2 (hEq1.symm.trans hEq2),
            not_mem_in_of_eq hD hu1 hEq2]
        · exact not_mem_out_of_eq hD (vpath r₁).2 hEq2
    · simp only [Finset.mem_coe, idxR, Finset.mem_filter, Finset.mem_univ, true_and] at hr2
      rcases hu1 with hEq | h
      · have hv' := congrArg Fin.val (vpath.injective (Subtype.ext hEq)); dsimp at hv'; omega
      · rcases hp_sub h with hEq | hp3 | ⟨r₁, hr1, hrb1, hEq⟩
        · exact not_mem_in_and_out hD hy1 (vpath r₂).2 hEq.symm
        · rcases hp3_sub hp3 with (hEq' | hEq') | ⟨hu1, _⟩
          · have hv' := congrArg Fin.val (vpath.injective (Subtype.ext hEq')); dsimp at hv'; omega
          · have hv' := congrArg Fin.val (vpath.injective (Subtype.ext hEq')); dsimp at hv'; omega
          · exact not_mem_in_and_out hD hu1 (vpath r₂).2 rfl
        · have hv' := congrArg Fin.val (vpath.injective (Subtype.ext hEq)); omega
  exact containsCopy_of_sliceZero (sliceJoin (by omega : 0 ≤ i + b₂) (by omega : i + b₂ + 1 ≤ k)
    le_rfl p_full w₀
    (by rw [hfalse (i + b₂) (by omega) (by omega) (by omega), orientedPathDirAdj_false,
          orientedPathCast_last, sliceSnoc_last]; exact hw0_adj) hdisj)
/-- **Theorem 4, Case 1 ($b_1 = 2$, $t \ge i + 4$)**: handles the branch where `v_{i+2}` and
`v_{i+3}` both dominate `T₁` and `dirs ⟨i + 2, _⟩ = false` (block length `b₂ ≥ 2`). -/
theorem case_one_b1_eq_two_t_ge_four {V : Type u} [Fintype V] {D : Digraph V}
    {n k i b₂ : ℕ} {dirs : Fin k → Bool} {v : V}
    (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) (hk : k + 1 = n) (hv : D.inDegree v = i)
    (hi3 : 3 ≤ i) (hi_le_out : i ≤ k - i) [Fintype ↑(D.inNeighborSet v)]
    (hex1 : (D.induce (D.inNeighborSet v)).IsGrunbaumException)
    (had1 : (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) (by omega))).IsAntiDirected)
    (hback : dirs ⟨i - 2, by omega⟩ = false) (hxi : dirs ⟨i - 1, by omega⟩ = true)
    (hdi : dirs ⟨i, by omega⟩ = true) (hdi1 : dirs ⟨i + 1, by omega⟩ = false)
    (hb2_ge : 2 ≤ b₂) (hb2_le : i + 1 + b₂ ≤ k)
    (hfalse : ∀ (j : ℕ), i + 1 ≤ j → j < i + 1 + b₂ → ∀ (hj : j < k), dirs ⟨j, hj⟩ = false)
    (hnext_true : ∀ h : i + 1 + b₂ < k, dirs ⟨i + 1 + b₂, h⟩ = true)
    (vpath : (orientedPath (k - (i + 1)) (sliceDirs dirs (i + 1) k le_rfl)).Copy
      (D.induce (D.outNeighborSet v)))
    (hdom0 : ∀ u ∈ D.inNeighborSet v, D.Adj (vpath 0).1 u)
    (hdom1 : ∀ u ∈ D.inNeighborSet v, D.Adj (vpath ⟨1, by omega⟩).1 u) :
    (orientedPath k dirs).ContainsCopy D := by
  classical
  have hik2 : 2 * i ≤ k := by omega
  have hb2_sub : b₂ ≤ k - (i + 1) := by omega
  have hcard1 : Fintype.card ↑(D.inNeighborSet v) = i := by rw [card_inNeighborSet_eq, hv]
  have hodd : i % 2 = 1 := by rcases hex1.card_eq with h | h | h <;> omega
  have hd0 : dirs ⟨0, by omega⟩ = true := by
    simpa using antipath_parity_dirs hi3 (by omega) hodd had1 hback 0 (by omega)
  have hdi2 : dirs ⟨i + 2, by omega⟩ = false := hfalse (i + 2) (by omega) (by omega) (by omega)
  have h_ins_caseB : ∀ (x : V) (_ : x ∈ D.inNeighborSet v) (j : ℕ) (_ : 1 ≤ j) (_ : j ≤ b₂)
      (_ : j ≤ k - (i + 1)), D.Adj x (vpath ⟨j, by omega⟩).1 →
      (∀ hlt : j < k - (i + 1),
        D.orientedPathDirAdj (dirs ⟨i + 1 + j, by omega⟩) x (vpath ⟨j + 1, by omega⟩).1) →
      (orientedPath k dirs).ContainsCopy D := fun x hx1 j hj1 hjb hjk hprev hnext ↦ by
    obtain ⟨w₀, hw0_eq, hw0_sub⟩ := insert_x_into_vpath_tail hD hx1 hj1 hjk vpath
      (fun m hm ↦ by rw [hfalse (i + 2 + m) (by omega) (by omega) (by omega),
        hfalse (i + 1 + m) (by omega) (by omega) (by omega)])
      (by rw [hfalse (i + 1 + (j - 1)) (by omega) (by omega) (by omega),
            orientedPathDirAdj_false]; exact hprev)
      hnext
    exact case_one_b1_eq_two_t_ge_four_caseB ih hD hk hv hi3 hi_le_out hodd hd0 hxi hdi vpath
      hdom0 ⟨x, hx1, w₀, hw0_eq, hw0_sub⟩
  by_cases hex2 : ∃ x ∈ D.inNeighborSet v, D.Adj (vpath ⟨2, by omega⟩).1 x
  · obtain ⟨x, hx1, hv2x⟩ := hex2
    exact case_one_b1_eq_two_t_ge_four_caseA ih hD hk hv hi3 hi_le_out hex1 hd0 hback hxi
      hdi hdi1 hdi2 vpath hdom0 hdom1 hx1 hv2x
  · push Not at hex2
    have hdom2 : ∀ u ∈ D.inNeighborSet v, D.Adj u (vpath ⟨2, by omega⟩).1 := fun u hu1 ↦
      (hD.adj_or_adj fun h ↦ not_mem_in_and_out hD hu1 (vpath ⟨2, by omega⟩).2 h).resolve_right
        (hex2 u hu1)
    by_cases hex_r : ∃ x ∈ D.inNeighborSet v,
        ∃ r : ℕ, 3 ≤ r ∧ ∃ hrb : r ≤ b₂, D.Adj (vpath ⟨r, by omega⟩).1 x
    · obtain ⟨x, hx1, hex_r'⟩ := hex_r
      let P : ℕ → Prop := fun r ↦ 3 ≤ r ∧ ∃ hrb : r ≤ b₂, D.Adj (vpath ⟨r, by omega⟩).1 x
      have hP_ex : ∃ r, P r := let ⟨r, hr3, hrb, hadj⟩ := hex_r'; ⟨r, hr3, hrb, hadj⟩
      let r₀ := Nat.find hP_ex
      obtain ⟨hr0_3, hr0_b2, hr0_adj⟩ := Nat.find_spec hP_ex
      have hr0_prev : D.Adj x (vpath ⟨r₀ - 1, by omega⟩).1 := by
        by_cases h3 : r₀ = 3
        · rw [show (⟨r₀ - 1, by omega⟩ : Fin (k - (i + 1) + 1)) = ⟨2, by omega⟩ from
            Fin.ext (by dsimp; omega)]; exact hdom2 x hx1
        · have hnot : ¬ P (r₀ - 1) := Nat.find_min hP_ex (by omega)
          exact (hD.adj_or_adj fun h ↦ not_mem_in_and_out hD hx1 (vpath _).2 h).resolve_right
            fun hadj ↦ hnot ⟨by omega, by omega, hadj⟩
      exact h_ins_caseB x hx1 (r₀ - 1) (by omega) (by omega) (by omega) hr0_prev
        (fun _ ↦ by
          rw [hfalse (i + 1 + (r₀ - 1)) (by omega) (by omega) (by omega), orientedPathDirAdj_false,
            show (⟨r₀ - 1 + 1, by omega⟩ : Fin (k - (i + 1) + 1)) = ⟨r₀, by omega⟩ from
              Fin.ext (by dsimp; omega)]
          exact hr0_adj)
    · push Not at hex_r
      have hdom_b2 : ∀ u ∈ D.inNeighborSet v, ∀ (r : ℕ) (hr : r < k - (i + 1) + 1),
          2 ≤ r → r ≤ b₂ → D.Adj u (vpath ⟨r, hr⟩).1 := fun u hu1 r hr hr2 hrb ↦ by
        by_cases hr2' : r = 2
        · subst hr2'; exact hdom2 u hu1
        · exact (hD.adj_or_adj fun h ↦ not_mem_in_and_out hD hu1 (vpath _).2 h).resolve_right
            (hex_r u hu1 r (by omega) hrb)
      by_cases h_eq_k : (i + 1) + b₂ = k
      · obtain ⟨⟨x, hx1⟩⟩ : Nonempty ↑(D.inNeighborSet v) :=
          Fintype.card_pos_iff.mp (by rw [card_inNeighborSet_eq, hv]; omega)
        exact h_ins_caseB x hx1 (k - (i + 1)) (by omega) (by omega) le_rfl
          (hdom_b2 x hx1 _ _ (by omega) (by omega)) (fun hlt ↦ by omega)
      · have hlt_k : (i + 1) + b₂ < k := by omega
        by_cases hxb : ∃ x ∈ D.inNeighborSet v, D.Adj x (vpath ⟨b₂ + 1, by omega⟩).1
        · obtain ⟨x, hx1, hxb_adj⟩ := hxb
          exact h_ins_caseB x hx1 b₂ (by omega) le_rfl (by omega)
            (hdom_b2 x hx1 _ _ (by omega) (by omega))
            (fun _ ↦ by rw [hnext_true hlt_k, orientedPathDirAdj_true]; exact hxb_adj)
        · push Not at hxb
          have hnext_dom : ∀ u ∈ D.inNeighborSet v, D.Adj (vpath ⟨b₂ + 1, by omega⟩).1 u :=
            fun u hu1 ↦ (hD.adj_or_adj fun h ↦ not_mem_in_and_out hD hu1 (vpath _).2 h).resolve_left
              (hxb u hu1)
          exact case_one_b1_eq_two_t_ge_four_caseC ih hD hk hv hi3 hi_le_out hex1 hd0 hback hxi
            hdi hb2_ge hlt_k hfalse (hnext_true hlt_k) vpath hdom0 hdom1 hdom_b2 hnext_dom
end CaseOneB1EqTwo
end Papers.arxiv_2011_14394
