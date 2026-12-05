module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Bellin, "Degrees in random uniform
   minimal factorizations", arXiv:2012.06358, https://arxiv.org/abs/2012.06358, DOI:
   https://doi.org/10.1016/j.disc.2021.112715. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Papers.arxiv_2012_06358.Defs

import PaperLib.Combinatorics.SimpleGraph.TreeSplitting

/-!
# Reusable Tree-Cutting Bijection on Labeled Cayley Trees (`CayleyTreeOn`)

This module formalizes under standard Lean axioms the reusable tree-cutting decomposition on
`CayleyTreeOn S` separating a root label `r` from a target label `b`:

1. **Cut partitions and binomial fiber counts**: `CutPartition S r b` and
   `card_cutPartition_left_card_eq` showing `|{P : CutPartition S r b | P.left.card = a}| =
   (S.card - 2).choose (a - 1)`.
2. **Bridge-gluing equivalence**: `glueCutTree` and `cutTreeEquiv` inverse to rooted
   parent-sector cutting.
3. **Exact degree, greedy-path, and `degPrimeTwo` tracking**: vertex-degree preservation/increment
   lemmas (`treeDeg_glueCutTree_*`), `finsetOrderIsoVertexSet` order-normalization lemmas, and
   specializations at `b = n` and `b = 2` (`glueCutTree_max_*_stats`,
   `glueCutTree_two_*_stats`).

## Main declarations

- `Papers.arxiv_2012_06358.CutPartition`,
  `Papers.arxiv_2012_06358.card_cutPartition_left_card_eq`
- `Papers.arxiv_2012_06358.glueCutTree`, `Papers.arxiv_2012_06358.cutTreeEquiv`
- `Papers.arxiv_2012_06358.treeDeg_glueCutTree_left_of_ne`,
  `Papers.arxiv_2012_06358.treeDeg_glueCutTree_attach`,
  `Papers.arxiv_2012_06358.treeDeg_glueCutTree_target`,
  `Papers.arxiv_2012_06358.treeDeg_glueCutTree_right_of_ne`
- `Papers.arxiv_2012_06358.finsetOrderIsoVertexSet`,
  `Papers.arxiv_2012_06358.finsetOrderIsoVertexSet_min`,
  `Papers.arxiv_2012_06358.degPrimeTwo_mapCayleyTreeOn_finsetOrderIsoVertexSet`
- `Papers.arxiv_2012_06358.glueCutTree_max_card_one_stats`,
  `Papers.arxiv_2012_06358.glueCutTree_max_attach_one_stats`,
  `Papers.arxiv_2012_06358.glueCutTree_max_attach_last_stats`,
  `Papers.arxiv_2012_06358.glueCutTree_max_attach_other_stats`,
  `Papers.arxiv_2012_06358.glueCutTree_two_attach_ne_one_stats`,
  `Papers.arxiv_2012_06358.glueCutTree_two_attach_one_stats`

## Source correspondence

Source file: `main.tex`

- Section 3 (`tree cutting` / `computation of fn`): `CutPartition`, `glueCutTree`, `cutTreeEquiv`,
  and cut-tracking lemmas used in both Section 3 ($F_n$) and Section 4 ($G_n$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_06358

/-- Ordered two-block partition `(left, right)` of a finite label set `S ⊆ ℕ` separating a root
label `r ∈ left` from a target label `b ∈ right`. -/
@[ext] structure CutPartition (S : Finset ℕ) (r b : ℕ) where
  /-- The root-containing block of the partition. -/
  left : Finset ℕ
  /-- The target-containing block of the partition. -/
  right : Finset ℕ
  /-- The union of `left` and `right` is `S`. -/
  union_eq : left ∪ right = S
  /-- The blocks `left` and `right` are disjoint. -/
  disjoint : Disjoint left right
  /-- The root label `r` lies in `left`. -/
  root_mem : r ∈ left
  /-- The target label `b` lies in `right`. -/
  target_mem : b ∈ right

/-- Decidable equality on `CutPartition S r b`. -/
instance instDecidableEqCutPartition (S : Finset ℕ) (r b : ℕ) :
    DecidableEq (CutPartition S r b) :=
  fun P₁ P₂ ↦ decidable_of_iff (P₁.left = P₂.left ∧ P₁.right = P₂.right)
    (by rw [CutPartition.ext_iff])

/-- The block `P.left` is contained in `S`. -/
theorem CutPartition.left_subset {S : Finset ℕ} {r b : ℕ} (P : CutPartition S r b) : P.left ⊆ S :=
  Finset.subset_union_left.trans P.union_eq.subset

/-- The block `P.right` is contained in `S`. -/
theorem CutPartition.right_subset {S : Finset ℕ} {r b : ℕ} (P : CutPartition S r b) : P.right ⊆ S :=
  Finset.subset_union_right.trans P.union_eq.subset

/-- `P.right` is uniquely determined as `S \ P.left`. -/
theorem CutPartition.right_eq_sdiff {S : Finset ℕ} {r b : ℕ} (P : CutPartition S r b) :
    P.right = S \ P.left := by
  ext x; rw [Finset.mem_sdiff]
  exact ⟨fun hx ↦ ⟨P.right_subset hx, Finset.disjoint_right.mp P.disjoint hx⟩,
    fun ⟨hxS, hnot⟩ ↦ (Finset.mem_union.mp (P.union_eq.symm ▸ hxS)).resolve_left hnot⟩

/-- `P.left` is uniquely determined as `S \ P.right`. -/
theorem CutPartition.left_eq_sdiff {S : Finset ℕ} {r b : ℕ} (P : CutPartition S r b) :
    P.left = S \ P.right := by
  ext x; rw [Finset.mem_sdiff]
  exact ⟨fun hx ↦ ⟨P.left_subset hx, Finset.disjoint_left.mp P.disjoint hx⟩,
    fun ⟨hxS, hnot⟩ ↦ (Finset.mem_union.mp (P.union_eq.symm ▸ hxS)).resolve_right hnot⟩

/-- Two `CutPartition`s coincide if and only if their `left` blocks coincide. -/
theorem CutPartition.ext_left {S : Finset ℕ} {r b : ℕ} {P₁ P₂ : CutPartition S r b}
    (h : P₁.left = P₂.left) : P₁ = P₂ :=
  CutPartition.ext h (by rw [P₁.right_eq_sdiff, P₂.right_eq_sdiff, h])

/-- The root label `r` belongs to `S`. -/
theorem CutPartition.root_mem_set {S : Finset ℕ} {r b : ℕ} (P : CutPartition S r b) : r ∈ S :=
  P.left_subset P.root_mem

/-- The target label `b` belongs to `S`. -/
theorem CutPartition.target_mem_set {S : Finset ℕ} {r b : ℕ} (P : CutPartition S r b) : b ∈ S :=
  P.right_subset P.target_mem

/-- The target label `b` never belongs to `P.left`. -/
theorem CutPartition.target_notMem_left {S : Finset ℕ} {r b : ℕ} (P : CutPartition S r b) :
    b ∉ P.left := Finset.disjoint_right.mp P.disjoint P.target_mem

/-- The root label `r` never belongs to `P.right`. -/
theorem CutPartition.root_notMem_right {S : Finset ℕ} {r b : ℕ} (P : CutPartition S r b) :
    r ∉ P.right := Finset.disjoint_left.mp P.disjoint P.root_mem

/-- The left block of `P : CutPartition S r b` is nonempty. -/
theorem CutPartition.left_nonempty {S : Finset ℕ} {r b : ℕ} (P : CutPartition S r b) :
    P.left.Nonempty := ⟨r, P.root_mem⟩

/-- The right block of `P : CutPartition S r b` is nonempty. -/
theorem CutPartition.right_nonempty {S : Finset ℕ} {r b : ℕ} (P : CutPartition S r b) :
    P.right.Nonempty := ⟨b, P.target_mem⟩

/-- The block cardinalities of `P : CutPartition S r b` sum to `S.card`. -/
theorem CutPartition.card_left_add_card_right {S : Finset ℕ} {r b : ℕ} (P : CutPartition S r b) :
    P.left.card + P.right.card = S.card := by
  rw [← Finset.card_union_of_disjoint P.disjoint, P.union_eq]

/-- Bounds `1 ≤ P.left.card ∧ P.left.card ≤ S.card - 1` for any `P : CutPartition S r b`. -/
theorem CutPartition.card_left_bounds {S : Finset ℕ} {r b : ℕ} (P : CutPartition S r b) :
    1 ≤ P.left.card ∧ P.left.card ≤ S.card - 1 := by
  have := P.left_nonempty.card_pos; have := P.right_nonempty.card_pos
  have := P.card_left_add_card_right; omega

/-- Finite enumeration instance on `CutPartition S r b`. -/
noncomputable instance instFintypeCutPartition (S : Finset ℕ) (r b : ℕ) :
    Fintype (CutPartition S r b) :=
  @Fintype.ofFinite (CutPartition S r b) <|
    Finite.of_injective (fun P : CutPartition S r b ↦
      (⟨P.left, Finset.mem_powerset.mpr P.left_subset⟩ : S.powerset))
      fun _ _ h ↦ CutPartition.ext_left (congrArg Subtype.val h)

private def cutPartitionEquivPowerset {S : Finset ℕ} {r b : ℕ}
    (hr : r ∈ S) (hb : b ∈ S) (hrb : r ≠ b) :
    CutPartition S r b ≃ ((S.erase r).erase b).powerset where
  toFun P := ⟨P.left.erase r, Finset.mem_powerset.mpr fun x hx ↦ by
    obtain ⟨hxr, hxL⟩ := Finset.mem_erase.mp hx
    exact Finset.mem_erase.mpr ⟨fun h ↦ P.target_notMem_left (h ▸ hxL),
      Finset.mem_erase.mpr ⟨hxr, P.left_subset hxL⟩⟩⟩
  invFun A :=
    { left := insert r A.1, right := S \ insert r A.1
      union_eq := Finset.union_sdiff_of_subset fun x hx ↦ (Finset.mem_insert.mp hx).elim
        (fun h ↦ h ▸ hr)
        (fun hxA ↦ Finset.erase_subset _ _
          (Finset.erase_subset _ _ (Finset.mem_powerset.mp A.2 hxA)))
      disjoint := disjoint_sdiff_self_right
      root_mem := Finset.mem_insert_self r A.1
      target_mem := Finset.mem_sdiff.mpr ⟨hb, fun hmem ↦ (Finset.mem_insert.mp hmem).elim
        (fun hbr ↦ hrb hbr.symm)
        (fun hbA ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp A.2 hbA)).1 rfl)⟩ }
  left_inv P := CutPartition.ext_left (Finset.insert_erase P.root_mem)
  right_inv A := Subtype.ext <| Finset.erase_insert fun hrA ↦
    (Finset.mem_erase.mp (Finset.erase_subset _ _ (Finset.mem_powerset.mp A.2 hrA))).1 rfl

/-- For `r, b ∈ S` with `r ≠ b` and `1 ≤ a`, the number of cut partitions `P : CutPartition S r b`
satisfying `P.left.card = a` is `(S.card - 2).choose (a - 1)`. -/
theorem card_cutPartition_left_card_eq {S : Finset ℕ} {r b : ℕ}
    (hr : r ∈ S) (hb : b ∈ S) (hrb : r ≠ b) {a : ℕ} (ha : 1 ≤ a) :
    Fintype.card {P : CutPartition S r b // P.left.card = a} =
      (S.card - 2).choose (a - 1) := by
  let R₀ := (S.erase r).erase b
  have hcard_R₀ : R₀.card = S.card - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hrb.symm, hb⟩),
      Finset.card_erase_of_mem hr]; omega
  have hequiv : {P : CutPartition S r b // P.left.card = a} ≃ R₀.powersetCard (a - 1) :=
    { toFun := fun ⟨P, hP⟩ ↦ ⟨(cutPartitionEquivPowerset hr hb hrb P).1,
        Finset.mem_powersetCard.mpr
          ⟨Finset.mem_powerset.mp (cutPartitionEquivPowerset hr hb hrb P).2,
          by change (P.left.erase r).card = a - 1; rw [Finset.card_erase_of_mem P.root_mem, hP]⟩⟩
      invFun := fun ⟨A, hA⟩ ↦
        ⟨(cutPartitionEquivPowerset hr hb hrb).symm
            ⟨A, Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hA).1⟩, by
          change (insert r A).card = a
          rw [Finset.card_insert_of_notMem fun hrA ↦ (Finset.mem_erase.mp (Finset.erase_subset _ _
            ((Finset.mem_powersetCard.mp hA).1 hrA))).1 rfl, (Finset.mem_powersetCard.mp hA).2]
          omega⟩
      left_inv := fun ⟨P, _⟩ ↦ Subtype.ext ((cutPartitionEquivPowerset hr hb hrb).left_inv P)
      right_inv := fun ⟨_, hA⟩ ↦ Subtype.ext <| Finset.erase_insert fun hrA ↦
        (Finset.mem_erase.mp (Finset.erase_subset _ _
          ((Finset.mem_powersetCard.mp hA).1 hrA))).1 rfl }
  rw [Fintype.card_congr hequiv, Fintype.card_coe, Finset.card_powersetCard, hcard_R₀]

/-- Partition-sum decomposition of a sum over `CutPartition S r b` by `P.left.card`. -/
theorem sum_cutPartition_by_card {S : Finset ℕ} {r b : ℕ} {R : Type*} [AddCommMonoid R]
    (g : CutPartition S r b → R) :
    (∑ P : CutPartition S r b, g P) =
      ∑ a ∈ Finset.Icc 1 (S.card - 1),
        ∑ P : {P : CutPartition S r b // P.left.card = a}, g P.1 := by
  classical
  have huniv : (Finset.Icc 1 (S.card - 1)).biUnion
      (fun a ↦ Finset.univ.filter fun P : CutPartition S r b ↦ P.left.card = a) = Finset.univ := by
    ext P
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact ⟨P.left.card, P.card_left_bounds, rfl⟩
  have hbij : (∑ a ∈ Finset.Icc 1 (S.card - 1),
      ∑ P : {P : CutPartition S r b // P.left.card = a}, g P.1) =
      ∑ a ∈ Finset.Icc 1 (S.card - 1),
        ∑ P ∈ Finset.univ.filter (fun P : CutPartition S r b ↦ P.left.card = a), g P :=
    Finset.sum_congr rfl fun a _ ↦ (Finset.sum_subtype _ (fun _ ↦ by simp) g).symm
  rw [hbij, ← Finset.sum_biUnion, huniv]
  intro a₁ _ a₂ _ hne
  exact Finset.disjoint_left.mpr fun P h1 h2 ↦
    hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

private def glueCutGraph {S : Finset ℕ} {r b : ℕ} (P : CutPartition S r b)
    (t₁ : CayleyTreeOn P.left) (t₂ : CayleyTreeOn P.right) (u : P.left) : SimpleGraph S where
  Adj x y :=
    (∃ (hx : x.1 ∈ P.left) (hy : y.1 ∈ P.left), t₁.1.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩) ∨
    (∃ (hx : x.1 ∈ P.right) (hy : y.1 ∈ P.right), t₂.1.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩) ∨
    (x.1 = u.1 ∧ y.1 = b) ∨ (x.1 = b ∧ y.1 = u.1)
  symm := ⟨by
    rintro x y (⟨hx, hy, h⟩ | ⟨hx, hy, h⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩)
    exacts [Or.inl ⟨hy, hx, h.symm⟩, Or.inr (Or.inl ⟨hy, hx, h.symm⟩),
      Or.inr (Or.inr (Or.inr ⟨hy, hx⟩)), Or.inr (Or.inr (Or.inl ⟨hy, hx⟩))]⟩
  loopless := ⟨by
    rintro x (⟨hx, _, h⟩ | ⟨hx, _, h⟩ | ⟨hx, hxb⟩ | ⟨hxb, hx⟩)
    exacts [t₁.1.loopless.irrefl ⟨x.1, hx⟩ h, t₂.1.loopless.irrefl ⟨x.1, hx⟩ h,
      P.target_notMem_left (by convert u.2; exact hxb.symm.trans hx),
      P.target_notMem_left (by convert u.2; exact hxb.symm.trans hx)]⟩

private lemma glueCutGraph_adj_left_left {S : Finset ℕ} {r b : ℕ} (P : CutPartition S r b)
    (t₁ : CayleyTreeOn P.left) (t₂ : CayleyTreeOn P.right) (u : P.left)
    {x y : S} (hx : x.1 ∈ P.left) (hy : y.1 ∈ P.left) :
    (glueCutGraph P t₁ t₂ u).Adj x y ↔ t₁.1.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
  refine ⟨?_, fun h ↦ Or.inl ⟨hx, hy, h⟩⟩
  rintro (⟨_, _, h⟩ | ⟨hxR, _, _⟩ | ⟨_, hyb⟩ | ⟨hxb, _⟩)
  exacts [h, (Finset.disjoint_left.mp P.disjoint hx hxR).elim,
    (P.target_notMem_left (hyb ▸ hy)).elim, (P.target_notMem_left (hxb ▸ hx)).elim]

private lemma glueCutGraph_adj_right_right {S : Finset ℕ} {r b : ℕ} (P : CutPartition S r b)
    (t₁ : CayleyTreeOn P.left) (t₂ : CayleyTreeOn P.right) (u : P.left)
    {x y : S} (hx : x.1 ∈ P.right) (hy : y.1 ∈ P.right) :
    (glueCutGraph P t₁ t₂ u).Adj x y ↔ t₂.1.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
  refine ⟨?_, fun h ↦ Or.inr (Or.inl ⟨hx, hy, h⟩)⟩
  rintro (⟨hxL, _, _⟩ | ⟨_, _, h⟩ | ⟨hxu, _⟩ | ⟨_, hyu⟩)
  exacts [(Finset.disjoint_right.mp P.disjoint hx hxL).elim, h,
    (Finset.disjoint_right.mp P.disjoint hx (hxu ▸ u.2)).elim,
    (Finset.disjoint_right.mp P.disjoint hy (hyu ▸ u.2)).elim]

private lemma glueCutGraph_adj_left_right {S : Finset ℕ} {r b : ℕ} (P : CutPartition S r b)
    (t₁ : CayleyTreeOn P.left) (t₂ : CayleyTreeOn P.right) (u : P.left)
    {x y : S} (hx : x.1 ∈ P.left) (hy : y.1 ∈ P.right) :
    (glueCutGraph P t₁ t₂ u).Adj x y ↔ x.1 = u.1 ∧ y.1 = b := by
  refine ⟨?_, fun h ↦ Or.inr (Or.inr (Or.inl h))⟩
  rintro (⟨_, hyL, _⟩ | ⟨hxR, _, _⟩ | h | ⟨hxb, _⟩)
  exacts [(Finset.disjoint_right.mp P.disjoint hy hyL).elim,
    (Finset.disjoint_left.mp P.disjoint hx hxR).elim, h, (P.target_notMem_left (hxb ▸ hx)).elim]

private lemma glueCutGraph_adj_right_left {S : Finset ℕ} {r b : ℕ} (P : CutPartition S r b)
    (t₁ : CayleyTreeOn P.left) (t₂ : CayleyTreeOn P.right) (u : P.left)
    {x y : S} (hx : x.1 ∈ P.right) (hy : y.1 ∈ P.left) :
    (glueCutGraph P t₁ t₂ u).Adj x y ↔ x.1 = b ∧ y.1 = u.1 := by
  rw [SimpleGraph.adj_comm, glueCutGraph_adj_left_right P t₁ t₂ u hy hx, and_comm]

private lemma mem_left_or_right {S : Finset ℕ} {r b : ℕ} (P : CutPartition S r b) (x : S) :
    x.1 ∈ P.left ∨ x.1 ∈ P.right := Finset.mem_union.mp (P.union_eq.symm ▸ x.2)

private lemma isBridge_glueCutGraph_block {S A : Finset ℕ} {G : SimpleGraph S} {T : SimpleGraph A}
    (hT : T.IsTree) (hadjA : ∀ {c d : S} (hc : c.1 ∈ A) (hd : d.1 ∈ A),
      G.Adj c d → T.Adj ⟨c.1, hc⟩ ⟨d.1, hd⟩)
    (w₀ : A) (hcross : ∀ {c d : S} (hc : c.1 ∈ A), d.1 ∉ A → G.Adj c d → (⟨c.1, hc⟩ : A) = w₀)
    {x y : S} (hx : x.1 ∈ A) (hy : y.1 ∈ A) (hxy : T.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩) :
    G.IsBridge s(x, y) := by
  rw [SimpleGraph.isBridge_iff]; rintro ⟨p⟩
  let π : S → A := fun z ↦ if hz : z.1 ∈ A then ⟨z.1, hz⟩ else w₀
  have hπ_pos : ∀ (z : S) (hz : z.1 ∈ A), π z = ⟨z.1, hz⟩ := fun z _ ↦ by
    dsimp only [π]; split_ifs; rfl
  have hπ_neg : ∀ (z : S), z.1 ∉ A → π z = w₀ := fun z hz ↦
    dite_eq_right_iff.mpr fun h ↦ (hz h).elim
  have hproj : ∀ {c d : S} (q : (G.deleteEdges {s(x, y)}).Walk c d),
      (T.deleteEdges {s(⟨x.1, hx⟩, ⟨y.1, hy⟩)}).Reachable (π c) (π d) := by
    intro c d q; induction q with
    | nil => exact .rfl
    | @cons c d _ hcd _ ih =>
      refine SimpleGraph.Reachable.trans ?_ ih; rw [SimpleGraph.deleteEdges_adj] at hcd
      by_cases hcA : c.1 ∈ A <;> by_cases hdA : d.1 ∈ A
      · rw [hπ_pos c hcA, hπ_pos d hdA]
        refine SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.mpr
          ⟨hadjA hcA hdA hcd.1, fun heq ↦ hcd.2 ?_⟩)
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq ⊢
        exact heq.imp
          (fun ⟨h1, h2⟩ ↦ ⟨Subtype.ext (congrArg (Subtype.val : A → ℕ) h1),
            Subtype.ext (congrArg (Subtype.val : A → ℕ) h2)⟩)
          (fun ⟨h1, h2⟩ ↦ ⟨Subtype.ext (congrArg (Subtype.val : A → ℕ) h1),
            Subtype.ext (congrArg (Subtype.val : A → ℕ) h2)⟩)
      · rw [(hπ_pos c hcA).trans (hcross hcA hdA hcd.1), hπ_neg d hdA]
      · rw [hπ_neg c hcA, (hπ_pos d hdA).trans (hcross hdA hcA hcd.1.symm)]
      · rw [hπ_neg c hcA, hπ_neg d hdA]
  have hr := hproj p; rw [hπ_pos x hx, hπ_pos y hy] at hr
  exact SimpleGraph.isBridge_iff.mp (hT.isBridge_of_adj hxy) hr

private lemma isTree_glueCutGraph {S : Finset ℕ} {r b : ℕ} (P : CutPartition S r b)
    (t₁ : CayleyTreeOn P.left) (t₂ : CayleyTreeOn P.right) (u : P.left) :
    (glueCutGraph P t₁ t₂ u).IsTree := by
  let G := glueCutGraph P t₁ t₂ u
  let uS : S := ⟨u.1, P.left_subset u.2⟩; let bS : S := ⟨b, P.target_mem_set⟩
  let _ : Nonempty S := ⟨uS⟩
  have hub : G.Adj uS bS := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  let hom₁ : t₁.1 →g G := ⟨fun x ↦ ⟨x.1, P.left_subset x.2⟩, fun h ↦ Or.inl ⟨_, _, h⟩⟩
  let hom₂ : t₂.1 →g G := ⟨fun y ↦ ⟨y.1, P.right_subset y.2⟩, fun h ↦ Or.inr (Or.inl ⟨_, _, h⟩)⟩
  have hreach : ∀ z : S, G.Reachable uS z := fun z ↦
    (mem_left_or_right P z).elim (fun hzL ↦ (t₁.2.connected u ⟨z.1, hzL⟩).map hom₁)
      (fun hzR ↦ hub.reachable.trans ((t₂.2.connected ⟨b, P.target_mem⟩ ⟨z.1, hzR⟩).map hom₂))
  have hconn : G.Connected := SimpleGraph.Connected.mk fun x y ↦ (hreach x).symm.trans (hreach y)
  have hbr_cross : G.IsBridge s(uS, bS) := by
    rw [SimpleGraph.isBridge_iff]; rintro ⟨p⟩
    have hpres : ∀ {c d : S} (q : (G.deleteEdges {s(uS, bS)}).Walk c d),
        c.1 ∈ P.left ↔ d.1 ∈ P.left := by
      intro c d q; induction q with
      | nil => exact Iff.rfl
      | @cons c d _ hcd _ ih =>
        refine Iff.trans ?_ ih; rw [SimpleGraph.deleteEdges_adj] at hcd
        rcases mem_left_or_right P c with hcL | hcR <;> rcases mem_left_or_right P d with hdL | hdR
        · exact iff_of_true hcL hdL
        · obtain ⟨hcu, hdb⟩ := (glueCutGraph_adj_left_right P t₁ t₂ u hcL hdR).mp hcd.1
          exact (hcd.2 (Set.mem_singleton_iff.mpr
            (by simp [Subtype.ext_iff, uS, bS, hcu, hdb]))).elim
        · obtain ⟨hcb, hdu⟩ := (glueCutGraph_adj_right_left P t₁ t₂ u hcR hdL).mp hcd.1
          exact (hcd.2 (Set.mem_singleton_iff.mpr
            (by simp [Subtype.ext_iff, uS, bS, hcb, hdu]))).elim
        · exact iff_of_false (Finset.disjoint_right.mp P.disjoint hcR)
            (Finset.disjoint_right.mp P.disjoint hdR)
    exact P.target_notMem_left ((hpres p).mp u.2)
  refine ⟨hconn, SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr fun x y hxy ↦ ?_⟩
  rcases hxy with ⟨hx, hy, h⟩ | ⟨hx, hy, h⟩ | ⟨hxu, hyb⟩ | ⟨hxb, hyu⟩
  · exact isBridge_glueCutGraph_block t₁.2
      (fun hc hd hcd ↦ (glueCutGraph_adj_left_left P t₁ t₂ u hc hd).mp hcd) u
      (fun {c d} hc hd hcd ↦ Subtype.ext <|
        ((glueCutGraph_adj_left_right P t₁ t₂ u hc
          ((mem_left_or_right P d).resolve_left hd)).mp hcd).1) hx hy h
  · exact isBridge_glueCutGraph_block t₂.2
      (fun hc hd hcd ↦ (glueCutGraph_adj_right_right P t₁ t₂ u hc hd).mp hcd) ⟨b, P.target_mem⟩
      (fun {c d} hc hd hcd ↦ Subtype.ext <|
        ((glueCutGraph_adj_right_left P t₁ t₂ u hc
          ((mem_left_or_right P d).resolve_right hd)).mp hcd).1) hx hy h
  · rw [(Subtype.ext hxu : x = uS), (Subtype.ext hyb : y = bS)]; exact hbr_cross
  · rw [(Subtype.ext hxb : x = bS), (Subtype.ext hyu : y = uS), Sym2.eq_swap]; exact hbr_cross

/-- Gluing map sending a `CutPartition S r b`, trees `t₁ : CayleyTreeOn P.left` and
`t₂ : CayleyTreeOn P.right`, and an attachment vertex `u : P.left` to the glued Cayley tree on `S`
obtained by adjoining the bridge edge `{u, b}`. -/
def glueCutTree {S : Finset ℕ} {r b : ℕ} (P : CutPartition S r b)
    (t₁ : CayleyTreeOn P.left) (t₂ : CayleyTreeOn P.right) (u : P.left) : CayleyTreeOn S :=
  ⟨glueCutGraph P t₁ t₂ u, isTree_glueCutGraph P t₁ t₂ u⟩

@[simp, grind =]
theorem glueCutTree_adj_left_left {S : Finset ℕ} {r b : ℕ} (P : CutPartition S r b)
    (t₁ : CayleyTreeOn P.left) (t₂ : CayleyTreeOn P.right) (u : P.left)
    {x y : S} (hx : x.1 ∈ P.left) (hy : y.1 ∈ P.left) :
    (glueCutTree P t₁ t₂ u).1.Adj x y ↔ t₁.1.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ :=
  glueCutGraph_adj_left_left P t₁ t₂ u hx hy

@[simp, grind =]
theorem glueCutTree_adj_right_right {S : Finset ℕ} {r b : ℕ} (P : CutPartition S r b)
    (t₁ : CayleyTreeOn P.left) (t₂ : CayleyTreeOn P.right) (u : P.left)
    {x y : S} (hx : x.1 ∈ P.right) (hy : y.1 ∈ P.right) :
    (glueCutTree P t₁ t₂ u).1.Adj x y ↔ t₂.1.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ :=
  glueCutGraph_adj_right_right P t₁ t₂ u hx hy

@[simp, grind =]
theorem glueCutTree_adj_left_right {S : Finset ℕ} {r b : ℕ} (P : CutPartition S r b)
    (t₁ : CayleyTreeOn P.left) (t₂ : CayleyTreeOn P.right) (u : P.left)
    {x y : S} (hx : x.1 ∈ P.left) (hy : y.1 ∈ P.right) :
    (glueCutTree P t₁ t₂ u).1.Adj x y ↔ x.1 = u.1 ∧ y.1 = b :=
  glueCutGraph_adj_left_right P t₁ t₂ u hx hy

@[simp, grind =]
theorem glueCutTree_adj_right_left {S : Finset ℕ} {r b : ℕ} (P : CutPartition S r b)
    (t₁ : CayleyTreeOn P.left) (t₂ : CayleyTreeOn P.right) (u : P.left)
    {x y : S} (hx : x.1 ∈ P.right) (hy : y.1 ∈ P.left) :
    (glueCutTree P t₁ t₂ u).1.Adj x y ↔ x.1 = b ∧ y.1 = u.1 :=
  glueCutGraph_adj_right_left P t₁ t₂ u hx hy

private lemma sector_eq_bridgeReachSet_parent {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {o b : V} (hb : b ≠ o) :
    hG.sector o b = G.bridgeReachSet b (hG.treeParent o b) := by
  let u := hG.treeParent o b
  have hchild : hG.IsChild o u b := hG.isChild_treeParent hb
  have hadj : G.Adj u b := hchild.adj
  have hbr : G.IsBridge s(u, b) := hG.isBridge_of_adj hadj
  have hd_ob : G.dist o b = G.dist o u + 1 := hchild.vertexLength_eq
  rw [hG.bridgeReachSet_eq_sector hadj]; ext v
  rw [SimpleGraph.IsTree.mem_sector_iff, SimpleGraph.IsTree.mem_sector_iff,
    hG.isAncestor_iff_dist_add_dist_eq, hG.isAncestor_iff_dist_add_dist_eq,
    SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
  refine ⟨fun hdist ↦ ?_, fun hdist_uv ↦ ?_⟩
  · have := hG.connected.dist_triangle (u := o) (v := u) (w := v)
    have ht2 : G.dist u v ≤ 1 + G.dist b v := by
      simpa [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] using
        (hG.connected.dist_triangle (u := u) (v := b) (w := v))
    omega
  · have hr_not : o ∉ G.bridgeReachSet b u := by
      rw [hG.bridgeReachSet_eq_sector hadj, SimpleGraph.IsTree.mem_sector_iff,
        hG.isAncestor_iff_dist_add_dist_eq, SimpleGraph.dist_eq_one_iff_adj.mpr hadj,
        G.dist_comm (u := u) (v := o), G.dist_comm (u := b) (v := o)]; omega
    have hr_in : o ∈ G.bridgeReachSet u b :=
      (hG.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr o).not.mp hr_not |>
        not_not.mp
    have hv_in : v ∈ G.bridgeReachSet b u := by
      rw [hG.bridgeReachSet_eq_sector hadj, SimpleGraph.IsTree.mem_sector_iff,
        hG.isAncestor_iff_dist_add_dist_eq, SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
      exact hdist_uv
    have := hbr.dist_eq_add_one_add_of_adj hadj hr_in hv_in; omega

private noncomputable def cutPartitionOfTree {S : Finset ℕ} {r b : ℕ}
    (hr : r ∈ S) (hb : b ∈ S) (hrb : r ≠ b) (t : CayleyTreeOn S) : CutPartition S r b := by
  classical
  let right := S.filter fun k ↦ ∃ hk : k ∈ S, (⟨k, hk⟩ : S) ∈ t.2.sector ⟨r, hr⟩ ⟨b, hb⟩
  exact
    { left := S \ right, right := right
      union_eq := Finset.sdiff_union_of_subset (Finset.filter_subset _ S)
      disjoint := disjoint_sdiff_self_left
      root_mem := Finset.mem_sdiff.mpr ⟨hr, fun hmem ↦ by
        obtain ⟨_, ⟨_, hsec⟩⟩ := Finset.mem_filter.mp hmem
        exact hrb (congrArg Subtype.val (t.2.isAncestor_root_iff.mp hsec)).symm⟩
      target_mem := Finset.mem_filter.mpr ⟨hb, hb, t.2.self_mem_sector ⟨r, hr⟩ ⟨b, hb⟩⟩ }

private lemma mem_cutPartitionOfTree_right_iff {S : Finset ℕ} {r b : ℕ}
    (hr : r ∈ S) (hb : b ∈ S) (hrb : r ≠ b) (t : CayleyTreeOn S) (v : S) :
    v.1 ∈ (cutPartitionOfTree hr hb hrb t).right ↔ v ∈ t.2.sector ⟨r, hr⟩ ⟨b, hb⟩ := by
  classical
  unfold cutPartitionOfTree; dsimp only; rw [Finset.mem_filter]
  exact ⟨fun ⟨_, ⟨_, hv⟩⟩ ↦ hv, fun hv ↦ ⟨v.2, ⟨v.2, hv⟩⟩⟩

private lemma mem_cutPartitionOfTree_left_iff {S : Finset ℕ} {r b : ℕ}
    (hr : r ∈ S) (hb : b ∈ S) (hrb : r ≠ b) (t : CayleyTreeOn S) (v : S) :
    v.1 ∈ (cutPartitionOfTree hr hb hrb t).left ↔ v ∉ t.2.sector ⟨r, hr⟩ ⟨b, hb⟩ := by
  rw [(cutPartitionOfTree hr hb hrb t).left_eq_sdiff, Finset.mem_sdiff,
    mem_cutPartitionOfTree_right_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨v.2, h⟩⟩

private noncomputable def unglueCutTree {S : Finset ℕ} {r b : ℕ}
    (hr : r ∈ S) (hb : b ∈ S) (hrb : r ≠ b) (t : CayleyTreeOn S) :
    Σ P : CutPartition S r b, CayleyTreeOn P.left × CayleyTreeOn P.right × P.left := by
  let r₀ : S := ⟨r, hr⟩; let b₀ : S := ⟨b, hb⟩
  have hbne : b₀ ≠ r₀ := fun h ↦ hrb (congrArg Subtype.val h).symm
  let u₀ : S := t.2.treeParent r₀ b₀; let P := cutPartitionOfTree hr hb hrb t
  let G₁ : SimpleGraph P.left := t.1.comap fun x : P.left ↦ ⟨x.1, P.left_subset x.2⟩
  let G₂ : SimpleGraph P.right := t.1.comap fun y : P.right ↦ ⟨y.1, P.right_subset y.2⟩
  have hsec : t.2.sector r₀ b₀ = t.1.bridgeReachSet b₀ u₀ :=
    sector_eq_bridgeReachSet_parent t.2 hbne
  have hbr : t.1.IsBridge s(u₀, b₀) := t.2.isBridge_of_adj (t.2.adj_treeParent hbne)
  have hG₁ : G₁.IsTree := by
    let iso₁ : G₁ ≃g t.1.induce (t.1.bridgeReachSet u₀ b₀) :=
      { toEquiv :=
          { toFun := fun x ↦ ⟨⟨x.1, P.left_subset x.2⟩,
              (t.2.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr _).not.mp
                (by rw [← hsec]; exact (mem_cutPartitionOfTree_left_iff hr hb hrb t _).mp x.2) |>
                not_not.mp⟩
            invFun := fun z ↦ ⟨z.1.1, (mem_cutPartitionOfTree_left_iff hr hb hrb t z.1).mpr <| by
              rw [hsec]; exact Set.disjoint_left.mp hbr.disjoint_bridgeReachSet z.2⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
        map_rel_iff' := Iff.rfl }
    exact iso₁.isTree_iff.mpr (t.2.isTree_induce_bridgeReachSet u₀ b₀)
  have hG₂ : G₂.IsTree := by
    let iso₂ : G₂ ≃g t.1.induce (t.1.bridgeReachSet b₀ u₀) :=
      { toEquiv :=
          { toFun := fun y ↦ ⟨⟨y.1, P.right_subset y.2⟩, by
              rw [← hsec]; exact (mem_cutPartitionOfTree_right_iff hr hb hrb t _).mp y.2⟩
            invFun := fun z ↦ ⟨z.1.1, (mem_cutPartitionOfTree_right_iff hr hb hrb t z.1).mpr <| by
              rw [hsec]; exact z.2⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
        map_rel_iff' := Iff.rfl }
    exact iso₂.isTree_iff.mpr (t.2.isTree_induce_bridgeReachSet b₀ u₀)
  exact ⟨P, ⟨G₁, hG₁⟩, ⟨G₂, hG₂⟩, ⟨u₀.1, (mem_cutPartitionOfTree_left_iff hr hb hrb t u₀).mpr
    (t.2.notMem_sector_of_isChild (t.2.isChild_treeParent hbne))⟩⟩

private lemma unglueCutTree_glueCutTree {S : Finset ℕ} {r b : ℕ}
    (hr : r ∈ S) (hb : b ∈ S) (hrb : r ≠ b)
    (q : Σ P : CutPartition S r b, CayleyTreeOn P.left × CayleyTreeOn P.right × P.left) :
    unglueCutTree hr hb hrb (glueCutTree q.1 q.2.1 q.2.2.1 q.2.2.2) = q := by
  rcases q with ⟨P, t₁, t₂, u⟩
  let t := glueCutTree P t₁ t₂ u
  let r₀ : S := ⟨r, hr⟩; let b₀ : S := ⟨b, hb⟩; let uS : S := ⟨u.1, P.left_subset u.2⟩
  have hbne : b₀ ≠ r₀ := fun h ↦ hrb (congrArg Subtype.val h).symm
  have hadj_ub : t.1.Adj uS b₀ := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hbr : t.1.IsBridge s(uS, b₀) := t.2.isBridge_of_adj hadj_ub
  have hreach_right : ∀ v : S, v ∈ t.1.bridgeReachSet b₀ uS ↔ v.1 ∈ P.right := fun v ↦ by
    refine ⟨?_, fun hvR ↦ ?_⟩
    · rintro ⟨p⟩
      have hpres : ∀ {c d : S} (q : (t.1.deleteEdges {s(b₀, uS)}).Walk c d),
          c.1 ∈ P.right → d.1 ∈ P.right := by
        intro c d q; induction q with
        | nil => exact id
        | @cons c d _ hcd _ ih =>
          intro hcR; apply ih; rw [SimpleGraph.deleteEdges_adj] at hcd
          by_contra hdnot
          obtain ⟨hcb, hdu⟩ := (glueCutTree_adj_right_left P t₁ t₂ u hcR
            ((mem_left_or_right P d).resolve_right hdnot)).mp hcd.1
          exact hcd.2 (Set.mem_singleton_iff.mpr (by simp [Subtype.ext_iff, b₀, uS, hcb, hdu]))
      exact hpres p P.target_mem
    · obtain ⟨p⟩ := t₂.2.connected ⟨b, P.target_mem⟩ ⟨v.1, hvR⟩
      have hwalk : ∀ {x y : P.right} (q : t₂.1.Walk x y),
          (t.1.deleteEdges {s(b₀, uS)}).Reachable
            ⟨x.1, P.right_subset x.2⟩ ⟨y.1, P.right_subset y.2⟩ := by
        intro x y q; induction q with
        | nil => exact .rfl
        | @cons x y _ hxy _ ih =>
          refine SimpleGraph.Reachable.trans ?_ ih
          refine SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.mpr
            ⟨Or.inr (Or.inl ⟨x.2, y.2, hxy⟩), fun heq ↦ ?_⟩)
          rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq) with ⟨_, hyu⟩ | ⟨hxu, _⟩
          · exact Finset.disjoint_right.mp P.disjoint y.2 (congrArg Subtype.val hyu ▸ u.2)
          · exact Finset.disjoint_right.mp P.disjoint x.2 (congrArg Subtype.val hxu ▸ u.2)
      exact hwalk p
  have hr_left : r₀ ∈ t.1.bridgeReachSet uS b₀ :=
    (t.2.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr r₀).not.mp
      ((hreach_right r₀).not.mpr P.root_notMem_right) |> not_not.mp
  have hpar : t.2.treeParent r₀ b₀ = uS := (t.2.treeParent_eq_iff hbne).mpr <| by
    rw [t.2.isChild_iff_adj_and_dist_eq]; refine ⟨hadj_ub, ?_⟩
    simpa [SimpleGraph.dist_self] using
      hbr.dist_eq_add_one_add_of_adj hadj_ub hr_left (t.1.self_mem_bridgeReachSet b₀ uS)
  have hP_eq : cutPartitionOfTree hr hb hrb t = P := CutPartition.ext_left <| by
    rw [(cutPartitionOfTree hr hb hrb t).left_eq_sdiff, P.left_eq_sdiff]; congr 1; ext k
    by_cases hk : k ∈ S
    · have hmem := mem_cutPartitionOfTree_right_iff hr hb hrb t ⟨k, hk⟩; dsimp only at hmem
      rw [hmem, sector_eq_bridgeReachSet_parent t.2 hbne, hpar, hreach_right]
    · exact ⟨fun hkR ↦ (hk ((cutPartitionOfTree hr hb hrb t).right_subset hkR)).elim,
        fun hkR ↦ (hk (P.right_subset hkR)).elim⟩
  have hgen : ∀ (P' : CutPartition S r b) (hP : P' = P)
      (g₁ : CayleyTreeOn P'.left) (g₂ : CayleyTreeOn P'.right) (v : P'.left),
      (∀ (x y : P'.left), g₁.1.Adj x y ↔ t₁.1.Adj ⟨x.1, hP ▸ x.2⟩ ⟨y.1, hP ▸ y.2⟩) →
      (∀ (x y : P'.right), g₂.1.Adj x y ↔ t₂.1.Adj ⟨x.1, hP ▸ x.2⟩ ⟨y.1, hP ▸ y.2⟩) →
      v.1 = u.1 →
      (⟨P', g₁, g₂, v⟩ :
        Σ Q : CutPartition S r b, CayleyTreeOn Q.left × CayleyTreeOn Q.right × Q.left) =
        ⟨P, t₁, t₂, u⟩ := by
    rintro P' rfl g₁ g₂ v hg₁ hg₂ hv; congr 1; congr 1
    · ext x y; exact hg₁ x y
    · congr 1; · ext x y; exact hg₂ x y
      · exact Subtype.ext hv
  exact hgen (unglueCutTree hr hb hrb t).1 hP_eq (unglueCutTree hr hb hrb t).2.1
    (unglueCutTree hr hb hrb t).2.2.1 (unglueCutTree hr hb hrb t).2.2.2
    (fun x y ↦ glueCutTree_adj_left_left P t₁ t₂ u (hP_eq ▸ x.2) (hP_eq ▸ y.2))
    (fun x y ↦ glueCutTree_adj_right_right P t₁ t₂ u (hP_eq ▸ x.2) (hP_eq ▸ y.2))
    (congrArg Subtype.val hpar)

private lemma glueCutTree_unglueCutTree {S : Finset ℕ} {r b : ℕ}
    (hr : r ∈ S) (hb : b ∈ S) (hrb : r ≠ b) (t : CayleyTreeOn S) :
    glueCutTree (unglueCutTree hr hb hrb t).1 (unglueCutTree hr hb hrb t).2.1
      (unglueCutTree hr hb hrb t).2.2.1 (unglueCutTree hr hb hrb t).2.2.2 = t := by
  let r₀ : S := ⟨r, hr⟩; let b₀ : S := ⟨b, hb⟩
  have hbne : b₀ ≠ r₀ := fun h ↦ hrb (congrArg Subtype.val h).symm
  let u₀ : S := t.2.treeParent r₀ b₀; let P := cutPartitionOfTree hr hb hrb t
  have hsec : t.2.sector r₀ b₀ = t.1.bridgeReachSet b₀ u₀ :=
    sector_eq_bridgeReachSet_parent t.2 hbne
  have hadj_ub : t.1.Adj u₀ b₀ := t.2.adj_treeParent hbne
  have hbr : t.1.IsBridge s(u₀, b₀) := t.2.isBridge_of_adj hadj_ub
  have hcross_eq : ∀ {x y : S}, x.1 ∈ P.left → y.1 ∈ P.right → t.1.Adj x y →
      x.1 = u₀.1 ∧ y.1 = b := fun {x y} hxL hyR hxy ↦ by
    have hx_in : x ∈ t.1.bridgeReachSet u₀ b₀ :=
      (t.2.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr x).not.mp
        (by rw [← hsec]; exact (mem_cutPartitionOfTree_left_iff hr hb hrb t x).mp hxL) |>
        not_not.mp
    have hy_not : y ∉ t.1.bridgeReachSet u₀ b₀ :=
      Set.disjoint_right.mp hbr.disjoint_bridgeReachSet
        (by rw [← hsec]; exact (mem_cutPartitionOfTree_right_iff hr hb hrb t y).mp hyR)
    have hsym : s(x, y) = s(u₀, b₀) := by
      by_contra hne; exact hy_not ((hxy.mem_bridgeReachSet_iff hne).mp hx_in)
    rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨rfl, rfl⟩, (hbr.notMem_bridgeReachSet hx_in).elim]
  let q := unglueCutTree hr hb hrb t
  apply CayleyTreeOn.ext; ext x y
  rcases mem_left_or_right P x with hxL | hxR <;> rcases mem_left_or_right P y with hyL | hyR
  · exact glueCutTree_adj_left_left q.1 q.2.1 q.2.2.1 q.2.2.2 hxL hyL
  · rw [glueCutTree_adj_left_right q.1 q.2.1 q.2.2.1 q.2.2.2 hxL hyR]
    exact ⟨fun ⟨hxu, hyb⟩ ↦ by
      rw [(Subtype.ext hxu : x = u₀), (Subtype.ext hyb : y = b₀)]; exact hadj_ub,
      hcross_eq hxL hyR⟩
  · rw [glueCutTree_adj_right_left q.1 q.2.1 q.2.2.1 q.2.2.2 hxR hyL]
    exact ⟨fun ⟨hxb, hyu⟩ ↦ by
      rw [(Subtype.ext hxb : x = b₀), (Subtype.ext hyu : y = u₀)]; exact hadj_ub.symm,
      fun hxy ↦ (hcross_eq hyL hxR hxy.symm).symm⟩
  · exact glueCutTree_adj_right_right q.1 q.2.1 q.2.2.1 q.2.2.2 hxR hyR

/-- Bundled tree-cutting equivalence between `(Σ P : CutPartition S r b, CayleyTreeOn P.left ×
CayleyTreeOn P.right × P.left)` and `CayleyTreeOn S` for `r, b ∈ S` with `r ≠ b`, given in the
forward direction by `glueCutTree` and in the inverse direction by cutting the edge between `b` and
its parent in the tree rooted at `r`. -/
noncomputable def cutTreeEquiv {S : Finset ℕ} {r b : ℕ}
    (hr : r ∈ S) (hb : b ∈ S) (hrb : r ≠ b) :
    (Σ P : CutPartition S r b, CayleyTreeOn P.left × CayleyTreeOn P.right × P.left) ≃
      CayleyTreeOn S where
  toFun q := glueCutTree q.1 q.2.1 q.2.2.1 q.2.2.2
  invFun := unglueCutTree hr hb hrb
  left_inv := unglueCutTree_glueCutTree hr hb hrb
  right_inv := glueCutTree_unglueCutTree hr hb hrb

@[simp, grind =]
theorem cutTreeEquiv_apply {S : Finset ℕ} {r b : ℕ} (hr : r ∈ S) (hb : b ∈ S) (hrb : r ≠ b)
    (q : Σ P : CutPartition S r b, CayleyTreeOn P.left × CayleyTreeOn P.right × P.left) :
    cutTreeEquiv hr hb hrb q = glueCutTree q.1 q.2.1 q.2.2.1 q.2.2.2 := by rfl

/-- At every left-block vertex `v ∈ P.left` distinct from `u.1`, `glueCutTree` preserves `treeDeg`.
-/
theorem treeDeg_glueCutTree_left_of_ne {S : Finset ℕ} {r b : ℕ} (P : CutPartition S r b)
    (t₁ : CayleyTreeOn P.left) (t₂ : CayleyTreeOn P.right) (u : P.left)
    {v : ℕ} (hv : v ∈ P.left) (hvu : v ≠ u.1) :
    treeDeg (glueCutTree P t₁ t₂ u) v = treeDeg t₁ v := by
  let vS : S := ⟨v, P.left_subset hv⟩; let ι : P.left → S := fun z ↦ ⟨z.1, P.left_subset z.2⟩
  have hinj : Function.Injective ι := fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : S → ℕ) h)
  rw [treeDeg_of_mem _ vS.2, treeDeg_of_mem _ hv]
  have hN : (glueCutTree P t₁ t₂ u).1.neighborSet vS = ι '' t₁.1.neighborSet ⟨v, hv⟩ := by
    ext w; rw [SimpleGraph.mem_neighborSet, Set.mem_image]
    refine ⟨fun hadj ↦ (mem_left_or_right P w).elim
      (fun hwL ↦ ⟨⟨w.1, hwL⟩,
        (glueCutTree_adj_left_left P t₁ t₂ u hv hwL).mp hadj, Subtype.ext rfl⟩)
      (fun hwR ↦ (hvu ((glueCutTree_adj_left_right P t₁ t₂ u hv hwR).mp hadj).1).elim),
      fun ⟨z, hz, hw⟩ ↦ hw ▸ (glueCutTree_adj_left_left P t₁ t₂ u hv z.2).mpr hz⟩
  rw [hN, Set.ncard_image_of_injective _ hinj]

/-- At the attachment vertex `u : P.left`, `glueCutTree` increments `treeDeg` by `1`. -/
theorem treeDeg_glueCutTree_attach {S : Finset ℕ} {r b : ℕ} (P : CutPartition S r b)
    (t₁ : CayleyTreeOn P.left) (t₂ : CayleyTreeOn P.right) (u : P.left) :
    treeDeg (glueCutTree P t₁ t₂ u) u.1 = treeDeg t₁ u.1 + 1 := by
  let uS : S := ⟨u.1, P.left_subset u.2⟩; let bS : S := ⟨b, P.target_mem_set⟩
  let ι : P.left → S := fun z ↦ ⟨z.1, P.left_subset z.2⟩
  have hinj : Function.Injective ι := fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : S → ℕ) h)
  rw [treeDeg_of_mem _ uS.2, treeDeg_coe]
  have hN : (glueCutTree P t₁ t₂ u).1.neighborSet uS = insert bS (ι '' t₁.1.neighborSet u) := by
    ext w; rw [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_image]
    refine ⟨fun hadj ↦ (mem_left_or_right P w).elim
      (fun hwL ↦ Or.inr ⟨⟨w.1, hwL⟩, (glueCutTree_adj_left_left P t₁ t₂ u u.2 hwL).mp hadj,
        Subtype.ext rfl⟩)
      (fun hwR ↦ Or.inl (Subtype.ext ((glueCutTree_adj_left_right P t₁ t₂ u u.2 hwR).mp hadj).2)),
      ?_⟩
    rintro (rfl | ⟨z, hz, rfl⟩)
    exacts [(glueCutTree_adj_left_right P t₁ t₂ u u.2 P.target_mem).mpr ⟨rfl, rfl⟩,
      (glueCutTree_adj_left_left P t₁ t₂ u u.2 z.2).mpr hz]
  have hnotMem : bS ∉ ι '' t₁.1.neighborSet u := fun ⟨z, _, hzb⟩ ↦
    P.target_notMem_left (by convert z.2; exact (congrArg (Subtype.val : S → ℕ) hzb).symm)
  rw [hN, Set.ncard_insert_of_notMem hnotMem, Set.ncard_image_of_injective _ hinj]

/-- At the target vertex `b ∈ P.right`, `glueCutTree` increments `treeDeg` by `1`. -/
theorem treeDeg_glueCutTree_target {S : Finset ℕ} {r b : ℕ} (P : CutPartition S r b)
    (t₁ : CayleyTreeOn P.left) (t₂ : CayleyTreeOn P.right) (u : P.left) :
    treeDeg (glueCutTree P t₁ t₂ u) b = treeDeg t₂ b + 1 := by
  let uS : S := ⟨u.1, P.left_subset u.2⟩; let bS : S := ⟨b, P.target_mem_set⟩
  let ι : P.right → S := fun z ↦ ⟨z.1, P.right_subset z.2⟩
  have hinj : Function.Injective ι := fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : S → ℕ) h)
  rw [treeDeg_of_mem _ bS.2, treeDeg_of_mem _ P.target_mem]
  have hN : (glueCutTree P t₁ t₂ u).1.neighborSet bS =
      insert uS (ι '' t₂.1.neighborSet ⟨b, P.target_mem⟩) := by
    ext w; rw [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_image]
    refine ⟨fun hadj ↦ (mem_left_or_right P w).elim
      (fun hwL ↦ Or.inl (Subtype.ext
        ((glueCutTree_adj_right_left P t₁ t₂ u P.target_mem hwL).mp hadj).2))
      (fun hwR ↦ Or.inr ⟨⟨w.1, hwR⟩,
        (glueCutTree_adj_right_right P t₁ t₂ u P.target_mem hwR).mp hadj, Subtype.ext rfl⟩), ?_⟩
    rintro (rfl | ⟨z, hz, rfl⟩)
    exacts [(glueCutTree_adj_right_left P t₁ t₂ u P.target_mem u.2).mpr ⟨rfl, rfl⟩,
      (glueCutTree_adj_right_right P t₁ t₂ u P.target_mem z.2).mpr hz]
  have hnotMem : uS ∉ ι '' t₂.1.neighborSet ⟨b, P.target_mem⟩ := fun ⟨z, _, hzu⟩ ↦
    Finset.disjoint_right.mp P.disjoint z.2 ((congrArg (Subtype.val : S → ℕ) hzu) ▸ u.2)
  rw [hN, Set.ncard_insert_of_notMem hnotMem, Set.ncard_image_of_injective _ hinj]

/-- At every right-block vertex `v ∈ P.right` distinct from `b`, `glueCutTree` preserves `treeDeg`.
-/
theorem treeDeg_glueCutTree_right_of_ne {S : Finset ℕ} {r b : ℕ} (P : CutPartition S r b)
    (t₁ : CayleyTreeOn P.left) (t₂ : CayleyTreeOn P.right) (u : P.left)
    {v : ℕ} (hv : v ∈ P.right) (hvb : v ≠ b) :
    treeDeg (glueCutTree P t₁ t₂ u) v = treeDeg t₂ v := by
  let vS : S := ⟨v, P.right_subset hv⟩; let ι : P.right → S := fun z ↦ ⟨z.1, P.right_subset z.2⟩
  have hinj : Function.Injective ι := fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : S → ℕ) h)
  rw [treeDeg_of_mem _ vS.2, treeDeg_of_mem _ hv]
  have hN : (glueCutTree P t₁ t₂ u).1.neighborSet vS = ι '' t₂.1.neighborSet ⟨v, hv⟩ := by
    ext w; rw [SimpleGraph.mem_neighborSet, Set.mem_image]
    refine ⟨fun hadj ↦ (mem_left_or_right P w).elim
      (fun hwL ↦ (hvb ((glueCutTree_adj_right_left P t₁ t₂ u hv hwL).mp hadj).1).elim)
      (fun hwR ↦ ⟨⟨w.1, hwR⟩, (glueCutTree_adj_right_right P t₁ t₂ u hv hwR).mp hadj,
        Subtype.ext rfl⟩),
      fun ⟨z, hz, hw⟩ ↦ hw ▸ (glueCutTree_adj_right_right P t₁ t₂ u hv z.2).mpr hz⟩
  rw [hN, Set.ncard_image_of_injective _ hinj]

private lemma card_filter_lt_of_lt {A : Finset ℕ} {x y : A} (hxy : x < y) :
    (Finset.univ.filter fun z : A ↦ y < z).card <
      (Finset.univ.filter fun z : A ↦ x < z).card :=
  Finset.card_lt_card (Finset.ssubset_iff_of_subset
    (fun _ hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_trans hxy (Finset.mem_filter.mp hz).2⟩) |>.mpr
    ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩,
      fun h ↦ lt_irrefl _ (Finset.mem_filter.mp h).2⟩)

private lemma greedyPathList_of_upward_closed {A S : Finset ℕ} (hAS : A ⊆ S)
    {tA : CayleyTreeOn A} {tS : CayleyTreeOn S}
    (hadj : ∀ x y : A, tS.1.Adj ⟨x.1, hAS x.2⟩ ⟨y.1, hAS y.2⟩ ↔ tA.1.Adj x y)
    (hclosed : ∀ (x : A) (w : S), tS.1.Adj ⟨x.1, hAS x.2⟩ w →
      (⟨x.1, hAS x.2⟩ : S) < w → w.1 ∈ A)
    (x : A) :
    greedyPathList tS ⟨x.1, hAS x.2⟩ =
      (greedyPathList tA x).map (fun z : A ↦ (⟨z.1, hAS z.2⟩ : S)) := by
  by_cases hne : (largerNeighbors tA x).Nonempty
  · let w₀ := (largerNeighbors tA x).min' hne
    have hw₀ := mem_largerNeighbors.mp (Finset.min'_mem (largerNeighbors tA x) hne)
    have hstep : greedyPathList tS ⟨x.1, hAS x.2⟩ =
        ⟨w₀.1, hAS w₀.2⟩ :: greedyPathList tS ⟨w₀.1, hAS w₀.2⟩ := by
      refine greedyPathList_eq_cons tS ((hadj x w₀).mpr hw₀.1)
        (Subtype.mk_lt_mk.mpr (Subtype.mk_lt_mk.mp hw₀.2)) fun w hwadj hwlt ↦ ?_
      have hwA : w.1 ∈ A := hclosed x w hwadj hwlt
      exact Subtype.mk_le_mk.mpr (Subtype.mk_le_mk.mp (Finset.min'_le _ _
        (mem_largerNeighbors.mpr ⟨(hadj x ⟨w.1, hwA⟩).mp hwadj,
          Subtype.mk_lt_mk.mpr (Subtype.mk_lt_mk.mp hwlt)⟩)))
    rw [greedyPathList_of_nonempty hne, List.map_cons, hstep,
      greedyPathList_of_upward_closed hAS hadj hclosed w₀]
  · rw [greedyPathList_of_not_nonempty hne, List.map_nil, greedyPathList_eq_nil_iff]
    intro w hwadj; by_contra! hwlt
    have hwA : w.1 ∈ A := hclosed x w hwadj hwlt
    exact hne ⟨⟨w.1, hwA⟩, mem_largerNeighbors.mpr
      ⟨(hadj x ⟨w.1, hwA⟩).mp hwadj, Subtype.mk_lt_mk.mpr (Subtype.mk_lt_mk.mp hwlt)⟩⟩
termination_by (Finset.univ.filter fun z : A ↦ x < z).card
decreasing_by exact card_filter_lt_of_lt (mem_largerNeighbors.mp (Finset.min'_mem _ hne)).2

private lemma greedyPathList_glueCutTree_max {n : ℕ} (hn : 2 ≤ n)
    (P : CutPartition (vertexSet n) 1 n)
    (t₁ : CayleyTreeOn P.left) (t₂ : CayleyTreeOn P.right) (u : P.left) (x : P.left) :
    greedyPathList (glueCutTree P t₁ t₂ u) ⟨x.1, P.left_subset x.2⟩ =
      if (x :: greedyPathList t₁ x).getLast (List.cons_ne_nil _ _) = u then
        (greedyPathList t₁ x).map (fun z : P.left ↦ (⟨z.1, P.left_subset z.2⟩ : vertexSet n)) ++
          [⟨n, self_mem_vertexSet (by omega)⟩]
      else
        (greedyPathList t₁ x).map (fun z : P.left ↦ (⟨z.1, P.left_subset z.2⟩ : vertexSet n)) := by
  let t := glueCutTree P t₁ t₂ u
  let ι : P.left → vertexSet n := fun z ↦ ⟨z.1, P.left_subset z.2⟩
  let nS : vertexSet n := ⟨n, self_mem_vertexSet (by omega)⟩
  have hn_nil : greedyPathList t nS = [] :=
    greedyPathList_eq_nil_iff.mpr fun w _ ↦ Subtype.mk_le_mk.mpr (mem_vertexSet_iff.mp w.2).2
  have hlt_n : ∀ z : P.left, z.1 < n := fun z ↦
    lt_of_le_of_ne (mem_vertexSet_iff.mp (P.left_subset z.2)).2
      fun hzn ↦ P.target_notMem_left (by convert z.2; exact hzn.symm)
  by_cases hne : (largerNeighbors t₁ x).Nonempty
  · let w₀ := (largerNeighbors t₁ x).min' hne
    have hw₀ := mem_largerNeighbors.mp (Finset.min'_mem (largerNeighbors t₁ x) hne)
    have hcons₁ : greedyPathList t₁ x = w₀ :: greedyPathList t₁ w₀ := greedyPathList_of_nonempty hne
    have hstep : greedyPathList t (ι x) = ι w₀ :: greedyPathList t (ι w₀) := by
      refine greedyPathList_eq_cons t ((glueCutTree_adj_left_left P t₁ t₂ u x.2 w₀.2).mpr hw₀.1)
        (Subtype.mk_lt_mk.mpr (Subtype.mk_lt_mk.mp hw₀.2)) fun w hwadj hwlt ↦ ?_
      rcases mem_left_or_right P w with hwL | hwR
      · exact Subtype.mk_le_mk.mpr (Subtype.mk_le_mk.mp (Finset.min'_le _ _
          (mem_largerNeighbors.mpr ⟨(glueCutTree_adj_left_left P t₁ t₂ u x.2 hwL).mp hwadj,
            Subtype.mk_lt_mk.mpr (Subtype.mk_lt_mk.mp hwlt)⟩)))
      · obtain ⟨_, hwn⟩ := (glueCutTree_adj_left_right P t₁ t₂ u x.2 hwR).mp hwadj
        have := hlt_n w₀; exact Subtype.mk_le_mk.mpr (by omega)
    have hlast : (x :: greedyPathList t₁ x).getLast (List.cons_ne_nil _ _) =
        (w₀ :: greedyPathList t₁ w₀).getLast (List.cons_ne_nil _ _) := by simp [hcons₁]
    rw [hstep, hlast, hcons₁, List.map_cons, greedyPathList_glueCutTree_max hn P t₁ t₂ u w₀]
    split_ifs <;> rfl
  · have hnil₁ : greedyPathList t₁ x = [] := greedyPathList_of_not_nonempty hne
    have hlast : (x :: greedyPathList t₁ x).getLast (List.cons_ne_nil _ _) = x := by simp [hnil₁]
    rw [hlast, hnil₁, List.map_nil, List.nil_append]
    by_cases hxu : x = u
    · subst hxu; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      have hstep : greedyPathList t (ι x) = nS :: greedyPathList t nS := by
        refine greedyPathList_eq_cons t
          ((glueCutTree_adj_left_right P t₁ t₂ x x.2 P.target_mem).mpr ⟨rfl, rfl⟩)
          (Subtype.mk_lt_mk.mpr (hlt_n x)) fun w hwadj hwlt ↦ ?_
        rcases mem_left_or_right P w with hwL | hwR
        · exact (hne ⟨⟨w.1, hwL⟩, mem_largerNeighbors.mpr
            ⟨(glueCutTree_adj_left_left P t₁ t₂ x x.2 hwL).mp hwadj,
              Subtype.mk_lt_mk.mpr (Subtype.mk_lt_mk.mp hwlt)⟩⟩).elim
        · obtain ⟨_, hwn⟩ := (glueCutTree_adj_left_right P t₁ t₂ x x.2 hwR).mp hwadj
          exact Subtype.mk_le_mk.mpr (by omega)
      rw [hstep, hn_nil]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hxu h).elim, greedyPathList_eq_nil_iff]
      intro w hwadj; rcases mem_left_or_right P w with hwL | hwR
      · by_contra! hwlt
        exact hne ⟨⟨w.1, hwL⟩, mem_largerNeighbors.mpr
          ⟨(glueCutTree_adj_left_left P t₁ t₂ u x.2 hwL).mp hwadj,
            Subtype.mk_lt_mk.mpr (Subtype.mk_lt_mk.mp hwlt)⟩⟩
      · exact (hxu (Subtype.ext ((glueCutTree_adj_left_right P t₁ t₂ u x.2 hwR).mp hwadj).1)).elim
termination_by (Finset.univ.filter fun z : P.left ↦ x < z).card
decreasing_by exact card_filter_lt_of_lt (mem_largerNeighbors.mp (Finset.min'_mem _ hne)).2

/-- Canonical order isomorphism `A ≃o vertexSet A.card` for any finite set of natural numbers `A`.
-/
noncomputable def finsetOrderIsoVertexSet (A : Finset ℕ) : A ≃o vertexSet A.card :=
  (A.orderIsoOfFin rfl).symm.trans (finOrderIsoVertexSet A.card)

/-- Under `finsetOrderIsoVertexSet A`, the minimum element of `A` maps to `1`. -/
theorem finsetOrderIsoVertexSet_min {A : Finset ℕ} {v : A} (hmin : ∀ w : A, v ≤ w) :
    (finsetOrderIsoVertexSet A v).1 = 1 := by
  have hA : 1 ≤ A.card := Finset.card_pos.mpr ⟨v.1, v.2⟩
  let φ := A.orderIsoOfFin rfl
  have h0 : φ.symm v = ⟨0, by omega⟩ := le_antisymm
    (Fin.le_iff_val_le_val.mpr <| by
      by_contra! hpos
      exact not_lt_of_ge (hmin _) (by simpa [φ] using φ.lt_iff_lt.mpr (hpos : ⟨0, _⟩ < φ.symm v)))
    (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
  change (finOrderIsoVertexSet A.card (φ.symm v)).1 = 1
  rw [h0, coe_finOrderIsoVertexSet_apply]

/-- On any `A : Finset ℕ` with `2 ≤ A.card` and minimum element `v`, transporting `t : CayleyTreeOn
A` along `finsetOrderIsoVertexSet A` identifies `degPrimeTwo` with the degree of the terminal
vertex `(greedyPathList t v).getLast _` in `t`. -/
theorem degPrimeTwo_mapCayleyTreeOn_finsetOrderIsoVertexSet {A : Finset ℕ} (hA : 2 ≤ A.card)
    (t : CayleyTreeOn A) {v : A} (hmin : ∀ w : A, v ≤ w) :
    degPrimeTwo (mapCayleyTreeOn (finsetOrderIsoVertexSet A).toEquiv t) =
      treeDeg t
        ((greedyPathList t v).getLast (greedyPathList_ne_nil_of_forall_le hA t hmin)).1 := by
  let φ := finsetOrderIsoVertexSet A; let t' : CayleyTree A.card := mapCayleyTreeOn φ.toEquiv t
  have hv1 : φ v = ⟨1, one_mem_vertexSet (by omega)⟩ :=
    Subtype.ext (finsetOrderIsoVertexSet_min hmin)
  have hne := greedyPathList_ne_nil_of_forall_le hA t hmin
  have hmap : greedyPathList t' ⟨1, one_mem_vertexSet (by omega)⟩ = (greedyPathList t v).map φ := by
    rw [← hv1]; exact greedyPathList_mapCayleyTreeOn φ t v
  have hlast : lastGreedyVertex hA t' = φ ((greedyPathList t v).getLast hne) := by
    rw [lastGreedyVertex_def]
    exact (List.getLast_congr _ _ hmap).trans (List.getLast_map (List.map_eq_nil_iff.not.mpr hne))
  rw [degPrimeTwo_of_two_le hA t', hlast]
  exact treeDeg_mapCayleyTreeOn φ.toEquiv t ((greedyPathList t v).getLast hne)

/-- Max-label cut tracking when `P.left.card = 1` (`P.left = {1}`): in
`t := glueCutTree P t₁ t₂ u`, vertex `1` has degree `1`, `|L_1(t)| = 1`, and
`degPrimeTwo t = treeDeg t₂ n + 1`. -/
theorem glueCutTree_max_card_one_stats {n : ℕ} (hn : 2 ≤ n)
    (P : CutPartition (vertexSet n) 1 n) (hcard : P.left.card = 1)
    (t₁ : CayleyTreeOn P.left) (t₂ : CayleyTreeOn P.right) (u : P.left) :
    treeDeg (glueCutTree P t₁ t₂ u) 1 = 1 ∧
      (greedyPath (glueCutTree P t₁ t₂ u) 1).card = 1 ∧
      degPrimeTwo (glueCutTree P t₁ t₂ u) = treeDeg t₂ n + 1 := by
  let t := glueCutTree P t₁ t₂ u
  have hleft : P.left = {1} := by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
    have ha1 : 1 = a := Finset.mem_singleton.mp (ha ▸ P.root_mem)
    rw [ha, ha1]
  have hu1_val : u.1 = 1 := Finset.mem_singleton.mp (hleft ▸ u.2)
  have hu1 : u = ⟨1, P.root_mem⟩ := Subtype.ext hu1_val
  have hdeg₁ : treeDeg t₁ 1 = 0 := by
    rw [treeDeg_of_mem t₁ P.root_mem]
    have hempty : t₁.1.neighborSet ⟨1, P.root_mem⟩ = ∅ := by
      ext w; simp only [SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
      exact fun hadj ↦ hadj.ne (Subtype.ext (Finset.mem_singleton.mp (hleft ▸ w.2)).symm)
    rw [hempty, Set.ncard_empty]
  have hnil₁ : greedyPathList t₁ ⟨1, P.root_mem⟩ = [] :=
    greedyPathList_eq_nil_iff.mpr fun w _ ↦ by
      have hw1 : w.1 = 1 := Finset.mem_singleton.mp (hleft ▸ w.2)
      exact Subtype.mk_le_mk.mpr (by omega)
  have hlist : greedyPathList t ⟨1, one_mem_vertexSet (by omega)⟩ =
      [⟨n, self_mem_vertexSet (by omega)⟩] := by
    have hg := greedyPathList_glueCutTree_max hn P t₁ t₂ u ⟨1, P.root_mem⟩
    have hcond : (⟨1, P.root_mem⟩ :: greedyPathList t₁ ⟨1, P.root_mem⟩).getLast
        (List.cons_ne_nil _ _) = u := by simp [hnil₁, hu1]
    rwa [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim, hnil₁, List.map_nil, List.nil_append] at hg
  refine ⟨?_, ?_, ?_⟩
  · have hatt := treeDeg_glueCutTree_attach P t₁ t₂ u; rwa [hu1_val, hdeg₁] at hatt
  · have hc := card_greedyPath_coe t ⟨1, one_mem_vertexSet (by omega)⟩
    dsimp only at hc; rw [hc, hlist, List.length_singleton]
  · rw [degPrimeTwo_of_two_le hn t]
    have hlast : lastGreedyVertex hn t = ⟨n, self_mem_vertexSet (by omega)⟩ := by
      rw [lastGreedyVertex_def]; simp [hlist]
    rw [hlast]; exact treeDeg_glueCutTree_target P t₁ t₂ u

/-- For any `P : CutPartition (vertexSet n) 1 b` with `2 ≤ P.left.card`, the greedy path from `1`
in `t₁ : CayleyTreeOn P.left` is nonempty. -/
theorem greedyPathList_left_one_ne_nil {n b : ℕ} (P : CutPartition (vertexSet n) 1 b)
    (hcard : 2 ≤ P.left.card) (t₁ : CayleyTreeOn P.left) :
    greedyPathList t₁ ⟨1, P.root_mem⟩ ≠ [] :=
  greedyPathList_ne_nil_of_forall_le hcard t₁ fun w ↦
    Subtype.mk_le_mk.mpr (mem_vertexSet_iff.mp (P.left_subset w.2)).1

/-- Max-label cut tracking when `2 ≤ P.left.card` and `u = ⟨1, P.root_mem⟩`: gluing increments
`treeDeg · 1`, preserves `|L_1|`, and keeps `degPrimeTwo` equal to the terminal greedy degree in
`t₁`. -/
theorem glueCutTree_max_attach_one_stats {n : ℕ} (hn : 2 ≤ n)
    (P : CutPartition (vertexSet n) 1 n) (hcard : 2 ≤ P.left.card)
    (t₁ : CayleyTreeOn P.left) (t₂ : CayleyTreeOn P.right) :
    let vStar := (greedyPathList t₁ ⟨1, P.root_mem⟩).getLast
      (greedyPathList_left_one_ne_nil P hcard t₁)
    let t := glueCutTree P t₁ t₂ ⟨1, P.root_mem⟩
    treeDeg t 1 = treeDeg t₁ 1 + 1 ∧
      (greedyPath t 1).card = (greedyPath t₁ 1).card ∧
      degPrimeTwo t = treeDeg t₁ vStar.1 := by
  intro vStar t
  have hne := greedyPathList_left_one_ne_nil P hcard t₁
  have hvStar_gt : (⟨1, P.root_mem⟩ : P.left) < vStar :=
    lt_of_mem_greedyPathList (List.getLast_mem hne)
  let ι : P.left → vertexSet n := fun z ↦ ⟨z.1, P.left_subset z.2⟩
  have hlist : greedyPathList t ⟨1, one_mem_vertexSet (by omega)⟩ =
      (greedyPathList t₁ ⟨1, P.root_mem⟩).map ι := by
    have hg := greedyPathList_glueCutTree_max hn P t₁ t₂ ⟨1, P.root_mem⟩ ⟨1, P.root_mem⟩
    rwa [List.getLast_cons hne, ite_eq_right_iff.mpr fun h ↦ (ne_of_gt hvStar_gt h).elim] at hg
  refine ⟨treeDeg_glueCutTree_attach P t₁ t₂ ⟨1, P.root_mem⟩, ?_, ?_⟩
  · have hc₁ := card_greedyPath_coe t ⟨1, one_mem_vertexSet (by omega)⟩
    have hc₂ := card_greedyPath_coe t₁ ⟨1, P.root_mem⟩
    dsimp only at hc₁ hc₂; rw [hc₁, hlist, List.length_map, ← hc₂]
  · rw [degPrimeTwo_of_two_le hn t]
    have hlast : lastGreedyVertex hn t = ι vStar := by
      rw [lastGreedyVertex_def]
      exact (List.getLast_congr _ _ hlist).trans
        (List.getLast_map (List.map_eq_nil_iff.not.mpr hne))
    rw [hlast]
    exact treeDeg_glueCutTree_left_of_ne P t₁ t₂ ⟨1, P.root_mem⟩ vStar.2
      (Subtype.coe_ne_coe.mpr (ne_of_gt hvStar_gt))

/-- Max-label cut tracking when `2 ≤ P.left.card` and `u` is the terminal vertex `vStar` of
`L_1(t₁)`: gluing preserves `treeDeg · 1`, increments `|L_1|` by `1`, and sets
`degPrimeTwo t = treeDeg t₂ n + 1`. -/
theorem glueCutTree_max_attach_last_stats {n : ℕ} (hn : 2 ≤ n)
    (P : CutPartition (vertexSet n) 1 n) (hcard : 2 ≤ P.left.card)
    (t₁ : CayleyTreeOn P.left) (t₂ : CayleyTreeOn P.right) :
    let vStar := (greedyPathList t₁ ⟨1, P.root_mem⟩).getLast
      (greedyPathList_left_one_ne_nil P hcard t₁)
    let t := glueCutTree P t₁ t₂ vStar
    treeDeg t 1 = treeDeg t₁ 1 ∧
      (greedyPath t 1).card = (greedyPath t₁ 1).card + 1 ∧
      degPrimeTwo t = treeDeg t₂ n + 1 := by
  intro vStar t
  have hne := greedyPathList_left_one_ne_nil P hcard t₁
  have hvStar_gt : (⟨1, P.root_mem⟩ : P.left) < vStar :=
    lt_of_mem_greedyPathList (List.getLast_mem hne)
  let ι : P.left → vertexSet n := fun z ↦ ⟨z.1, P.left_subset z.2⟩
  let nS : vertexSet n := ⟨n, self_mem_vertexSet (by omega)⟩
  have hlist : greedyPathList t ⟨1, one_mem_vertexSet (by omega)⟩ =
      (greedyPathList t₁ ⟨1, P.root_mem⟩).map ι ++ [nS] := by
    have hg := greedyPathList_glueCutTree_max hn P t₁ t₂ vStar ⟨1, P.root_mem⟩
    rwa [List.getLast_cons hne, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim] at hg
  refine ⟨treeDeg_glueCutTree_left_of_ne P t₁ t₂ vStar P.root_mem
    (Subtype.coe_ne_coe.mpr (ne_of_lt hvStar_gt)), ?_, ?_⟩
  · have hc₁ := card_greedyPath_coe t ⟨1, one_mem_vertexSet (by omega)⟩
    have hc₂ := card_greedyPath_coe t₁ ⟨1, P.root_mem⟩
    dsimp only at hc₁ hc₂
    rw [hc₁, hlist, List.length_append, List.length_map, List.length_singleton, ← hc₂]
  · rw [degPrimeTwo_of_two_le hn t]
    have hlast : lastGreedyVertex hn t = nS := by
      rw [lastGreedyVertex_def]
      exact (List.getLast_congr _ _ hlist).trans (List.getLast_append_singleton _)
    rw [hlast]; exact treeDeg_glueCutTree_target P t₁ t₂ vStar

/-- Max-label cut tracking when `2 ≤ P.left.card` and `u` is neither `1` nor the terminal vertex
`vStar` of `L_1(t₁)`: gluing preserves `treeDeg · 1`, `|L_1|`, and `degPrimeTwo`. -/
theorem glueCutTree_max_attach_other_stats {n : ℕ} (hn : 2 ≤ n)
    (P : CutPartition (vertexSet n) 1 n) (hcard : 2 ≤ P.left.card)
    (t₁ : CayleyTreeOn P.left) (t₂ : CayleyTreeOn P.right) (u : P.left)
    (hu1 : u ≠ ⟨1, P.root_mem⟩)
    (huStar : u ≠ (greedyPathList t₁ ⟨1, P.root_mem⟩).getLast
      (greedyPathList_left_one_ne_nil P hcard t₁)) :
    let vStar := (greedyPathList t₁ ⟨1, P.root_mem⟩).getLast
      (greedyPathList_left_one_ne_nil P hcard t₁)
    let t := glueCutTree P t₁ t₂ u
    treeDeg t 1 = treeDeg t₁ 1 ∧
      (greedyPath t 1).card = (greedyPath t₁ 1).card ∧
      degPrimeTwo t = treeDeg t₁ vStar.1 := by
  intro vStar t
  have hne := greedyPathList_left_one_ne_nil P hcard t₁
  let ι : P.left → vertexSet n := fun z ↦ ⟨z.1, P.left_subset z.2⟩
  have hlist : greedyPathList t ⟨1, one_mem_vertexSet (by omega)⟩ =
      (greedyPathList t₁ ⟨1, P.root_mem⟩).map ι := by
    have hg := greedyPathList_glueCutTree_max hn P t₁ t₂ u ⟨1, P.root_mem⟩
    rwa [List.getLast_cons hne, ite_eq_right_iff.mpr fun h ↦ (huStar h.symm).elim] at hg
  refine ⟨treeDeg_glueCutTree_left_of_ne P t₁ t₂ u P.root_mem (Subtype.coe_ne_coe.mpr hu1.symm),
    ?_, ?_⟩
  · have hc₁ := card_greedyPath_coe t ⟨1, one_mem_vertexSet (by omega)⟩
    have hc₂ := card_greedyPath_coe t₁ ⟨1, P.root_mem⟩
    dsimp only at hc₁ hc₂; rw [hc₁, hlist, List.length_map, ← hc₂]
  · rw [degPrimeTwo_of_two_le hn t]
    have hlast : lastGreedyVertex hn t = ι vStar := by
      rw [lastGreedyVertex_def]
      exact (List.getLast_congr _ _ hlist).trans
        (List.getLast_map (List.map_eq_nil_iff.not.mpr hne))
    rw [hlast]
    exact treeDeg_glueCutTree_left_of_ne P t₁ t₂ u vStar.2 (Subtype.coe_ne_coe.mpr huStar.symm)

/-- Vertex-`2` cut tracking when `u.1 ≠ 1`: gluing preserves `treeDeg · 1`, increments
`treeDeg · 2` by `1`, and preserves `|L_1|`. -/
theorem glueCutTree_two_attach_ne_one_stats {n : ℕ}
    (P : CutPartition (vertexSet n) 1 2)
    (t₁ : CayleyTreeOn P.left) (t₂ : CayleyTreeOn P.right) (u : P.left) (hu : u.1 ≠ 1) :
    let t := glueCutTree P t₁ t₂ u
    treeDeg t 1 = treeDeg t₁ 1 ∧
      treeDeg t 2 = treeDeg t₂ 2 + 1 ∧
      (greedyPath t 1).card = (greedyPath t₁ 1).card := by
  intro t
  refine ⟨treeDeg_glueCutTree_left_of_ne P t₁ t₂ u P.root_mem hu.symm,
    treeDeg_glueCutTree_target P t₁ t₂ u, ?_⟩
  have hlist : greedyPathList t ⟨1, P.left_subset P.root_mem⟩ =
      (greedyPathList t₁ ⟨1, P.root_mem⟩).map (fun z : P.left ↦ ⟨z.1, P.left_subset z.2⟩) := by
    refine greedyPathList_of_upward_closed P.left_subset
      (fun x y ↦ glueCutTree_adj_left_left P t₁ t₂ u x.2 y.2) (fun x w hwadj hwlt ↦ ?_)
      ⟨1, P.root_mem⟩
    rcases mem_left_or_right P w with hwL | hwR
    · exact hwL
    · obtain ⟨hxu, hw2⟩ := (glueCutTree_adj_left_right P t₁ t₂ u x.2 hwR).mp hwadj
      have hu_ge : 1 ≤ u.1 := (mem_vertexSet_iff.mp (P.left_subset u.2)).1
      have hu_ne2 : u.1 ≠ 2 := fun h ↦ P.target_notMem_left (by convert u.2; exact h.symm)
      have hlt_val : x.1 < w.1 := Subtype.mk_lt_mk.mp hwlt
      have hxu' : x.1 = u.1 := hxu; omega
  have hc₁ := card_greedyPath_coe t ⟨1, P.left_subset P.root_mem⟩
  have hc₂ := card_greedyPath_coe t₁ ⟨1, P.root_mem⟩
  dsimp only at hc₁ hc₂; rw [hc₁, hlist, List.length_map, ← hc₂]

/-- Vertex-`2` cut tracking when `u.1 = 1`: gluing increments both `treeDeg · 1` and `treeDeg · 2`
by `1`, and sets `(greedyPath t 1).card = (greedyPath t₂ 2).card + 1`. -/
theorem glueCutTree_two_attach_one_stats {n : ℕ}
    (P : CutPartition (vertexSet n) 1 2)
    (t₁ : CayleyTreeOn P.left) (t₂ : CayleyTreeOn P.right) (u : P.left) (hu : u.1 = 1) :
    let t := glueCutTree P t₁ t₂ u
    treeDeg t 1 = treeDeg t₁ 1 + 1 ∧
      treeDeg t 2 = treeDeg t₂ 2 + 1 ∧
      (greedyPath t 1).card = (greedyPath t₂ 2).card + 1 := by
  intro t
  refine ⟨by simpa [hu] using treeDeg_glueCutTree_attach P t₁ t₂ u,
    treeDeg_glueCutTree_target P t₁ t₂ u, ?_⟩
  let v1 : vertexSet n := ⟨1, P.left_subset P.root_mem⟩
  let v2 : vertexSet n := ⟨2, P.right_subset P.target_mem⟩
  have hstep1 : (greedyPath t 1).card = (greedyPath t 2).card + 1 :=
    card_greedyPath_eq_succ t (v := v1) (w₀ := v2)
      ((glueCutTree_adj_left_right P t₁ t₂ u P.root_mem P.target_mem).mpr ⟨hu.symm, rfl⟩)
      (Subtype.mk_lt_mk.mpr (by omega))
      fun w _ hwlt ↦ Subtype.mk_le_mk.mpr (by have := Subtype.mk_lt_mk.mp hwlt; omega)
  have hlist2 : greedyPathList t v2 =
      (greedyPathList t₂ ⟨2, P.target_mem⟩).map (fun z : P.right ↦ ⟨z.1, P.right_subset z.2⟩) := by
    refine greedyPathList_of_upward_closed P.right_subset
      (fun x y ↦ glueCutTree_adj_right_right P t₁ t₂ u x.2 y.2) (fun x w hwadj hwlt ↦ ?_)
      ⟨2, P.target_mem⟩
    rcases mem_left_or_right P w with hwL | hwR
    · obtain ⟨_, hwu⟩ := (glueCutTree_adj_right_left P t₁ t₂ u x.2 hwL).mp hwadj
      have := (mem_vertexSet_iff.mp (P.right_subset x.2)).1
      have hlt_val : x.1 < w.1 := Subtype.mk_lt_mk.mp hwlt
      rw [hwu, hu] at hlt_val; omega
    · exact hwR
  have hc₂ := card_greedyPath_coe t v2; have hc₂' := card_greedyPath_coe t₂ ⟨2, P.target_mem⟩
  dsimp only [v2] at hc₂ hc₂'; rw [hstep1, hc₂, hlist2, List.length_map, ← hc₂']

end Papers.arxiv_2012_06358
