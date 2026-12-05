module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Barth, Dorothea Wagner, "Zipping
   Segment Trees", arXiv:2004.03206, https://arxiv.org/abs/2004.03206, DOI:
   https://doi.org/10.4230/LIPIcs.SEA.2020.25. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2004_03206.Defs

import Mathlib.Data.Finset.Erase
import Mathlib.Tactic.Linarith

/-!
# Range Annotation and Global Item Deletion

This module formalizes interval edge annotation along the path between two border nodes
(`main.tex:666-672`, `825-828`, `1071-1076`) and global item deletion via the union-copy
`deleteItem` primitive (`main.tex:423`, `704-706`, `828`) for Lukas Barth and Dorothea Wagner,
*Zipping Segment Trees* (`arXiv:2004.03206`, SEA 2020).

## Main definitions

* `ZipSegTree.annotateRightOf`, `ZipSegTree.annotateLeftOf`, `ZipSegTree.annotateRangeAlg`:
  annotating the canonical edges spanning `(a, b)` between two border keys `a < b`.
* `ZipSegTree.annotateRangeCalls`: exact count of `unionSets` edge updates.
* `ZipSegTree.deleteItem`: global deletion of an interval identifier across all edge sets.

## Main results

* `ZipSegTree.queryFold_annotateRangeAlg`: annotating `(a, b)` with `w` adds `w` to
  `queryFold e op c t` iff the cut `c` lies strictly between `a` and `b`.
* `ZipSegTree.pathDisjoint_annotateRangeAlg`: annotating a fresh interval preserves
  `PathDisjoint` (exact-once weak segment tree property).
* `ZipSegTree.annotateRangeCalls_le_depths`: at most `nodeDepth a t + nodeDepth b t + 2`
  calls to `unionSets` (`main.tex:825-828`).
* `ZipSegTree.querySet_deleteItem`, `ZipSegTree.pathDisjoint_deleteItem`: `deleteItem`
  removes `i` from every stabbing query while preserving `PathDisjoint`.
-/

public section

namespace Papers.arxiv_2004_03206

namespace ZipSegTree

section RangeAnnotate

variable {K A : Type*} [LinearOrder K]

/-- Annotate all outgoing right edges leading strictly to the right of `a` along the search
path to `a` (`main.tex:666-672`, `825-828`). -/
@[expose] def annotateRightOf (op : A → A → A) (a : K) (w : A) :
    ZipSegTree K A → ZipSegTree K A
  | .nil => .nil
  | .node k rk lv l rv r =>
      if a < k then .node k rk lv (annotateRightOf op a w l) (op w rv) r
      else if k < a then .node k rk lv l rv (annotateRightOf op a w r)
      else .node k rk lv l (op w rv) r

/-- Annotate all outgoing left edges leading strictly to the left of `b` along the search
path to `b` (`main.tex:666-672`, `825-828`). -/
@[expose] def annotateLeftOf (op : A → A → A) (b : K) (w : A) :
    ZipSegTree K A → ZipSegTree K A
  | .nil => .nil
  | .node k rk lv l rv r =>
      if k < b then .node k rk (op w lv) l rv (annotateLeftOf op b w r)
      else if b < k then .node k rk lv (annotateLeftOf op b w l) rv r
      else .node k rk (op w lv) l rv r

/-- Annotate the canonical set of edges spanning `(a, b)` between existing border keys `a < b`
(`main.tex:666-672`, `825-828`, `1071-1076`). -/
@[expose] def annotateRangeAlg (op : A → A → A) (a b : K) (w : A) :
    ZipSegTree K A → ZipSegTree K A
  | .nil => .nil
  | .node k rk lv l rv r =>
      if b < k then .node k rk lv (annotateRangeAlg op a b w l) rv r
      else if k < a then .node k rk lv l rv (annotateRangeAlg op a b w r)
      else if a = k then .node k rk lv l rv (annotateLeftOf op b w r)
      else if b = k then .node k rk lv (annotateRightOf op a w l) rv r
      else .node k rk lv (annotateRightOf op a w l) rv (annotateLeftOf op b w r)

/-- Number of `unionSets` (edge-update) calls made by `annotateRightOf`. -/
@[expose] def annotateRightOfCalls (a : K) : ZipSegTree K A → ℕ
  | .nil => 0
  | .node k _ _ l _ r =>
      if a < k then 1 + annotateRightOfCalls a l
      else if k < a then annotateRightOfCalls a r
      else 1

/-- Number of `unionSets` (edge-update) calls made by `annotateLeftOf`. -/
@[expose] def annotateLeftOfCalls (b : K) : ZipSegTree K A → ℕ
  | .nil => 0
  | .node k _ _ l _ r =>
      if k < b then 1 + annotateLeftOfCalls b r
      else if b < k then annotateLeftOfCalls b l
      else 1

/-- Number of `unionSets` (edge-update) calls made by `annotateRangeAlg` (`main.tex:825-828`). -/
@[expose] def annotateRangeCalls (a b : K) : ZipSegTree K A → ℕ
  | .nil => 0
  | .node k _ _ l _ r =>
      if b < k then annotateRangeCalls a b l
      else if k < a then annotateRangeCalls a b r
      else if a = k then annotateLeftOfCalls b r
      else if b = k then annotateRightOfCalls a l
      else annotateRightOfCalls a l + annotateLeftOfCalls b r

/-- `annotateRightOfCalls` is bounded by `nodeDepth a t + 1`. -/
theorem annotateRightOfCalls_le_depth (a : K) (t : ZipSegTree K A) :
    annotateRightOfCalls a t ≤ nodeDepth a t + 1 := by
  induction t with
  | nil => simp [annotateRightOfCalls]
  | node k _ _ l _ r ihl ihr =>
    simp only [annotateRightOfCalls, nodeDepth_node]
    split_ifs <;> omega

/-- `annotateLeftOfCalls` is bounded by `nodeDepth b t + 1`. -/
theorem annotateLeftOfCalls_le_depth (b : K) (t : ZipSegTree K A) :
    annotateLeftOfCalls b t ≤ nodeDepth b t + 1 := by
  induction t with
  | nil => simp [annotateLeftOfCalls]
  | node k _ _ l _ r ihl ihr =>
    simp only [annotateLeftOfCalls, nodeDepth_node]
    by_cases hkb : k < b
    · have hnot : ¬ b < k := not_lt_of_gt hkb
      simp only [hkb, hnot, ↓reduceIte]
      omega
    · by_cases hbk : b < k
      · simp only [hkb, hbk, ↓reduceIte]
        omega
      · simp only [hkb, hbk, ↓reduceIte]
        omega

/-- **Segment Annotation Complexity Bound (`main.tex:825-828`)**: annotating the path between
border nodes `a` and `b` (`a < b`) performs at most `nodeDepth a t + nodeDepth b t + 2` calls
to `unionSets`. -/
theorem annotateRangeCalls_le_depths {a b : K} (hab : a < b) (t : ZipSegTree K A) :
    annotateRangeCalls a b t ≤ nodeDepth a t + nodeDepth b t + 2 := by
  induction t with
  | nil => simp [annotateRangeCalls]
  | node k _ _ l _ r ihl ihr =>
    simp only [annotateRangeCalls, nodeDepth_node]
    by_cases hbk : b < k
    · have hak : a < k := lt_trans hab hbk
      simp only [hbk, hak, ↓reduceIte]
      omega
    · by_cases hka : k < a
      · have hkb : k < b := lt_trans hka hab
        have hnotak : ¬ a < k := not_lt_of_gt hka
        simp only [hbk, hka, hnotak, hkb, ↓reduceIte]
        omega
      · by_cases hak_eq : a = k
        · subst hak_eq
          have hnot : ¬ a < a := lt_irrefl a
          simp only [hbk, hnot, ↓reduceIte, hab]
          have := annotateLeftOfCalls_le_depth b r
          omega
        · by_cases hbk_eq : b = k
          · subst hbk_eq
            have hnot : ¬ b < b := lt_irrefl b
            simp only [hnot, hka, hak_eq, ↓reduceIte, hab]
            have := annotateRightOfCalls_le_depth a l
            omega
          · have hak : a < k := lt_of_le_of_ne (le_of_not_gt hka) hak_eq
            have hkb : k < b := lt_of_le_of_ne (le_of_not_gt hbk) (Ne.symm hbk_eq)
            simp only [hbk, hka, hak_eq, hbk_eq, hak, hkb, ↓reduceIte]
            have ha := annotateRightOfCalls_le_depth a l
            have hb := annotateLeftOfCalls_le_depth b r
            omega

@[simp] theorem toRankedTree_annotateRightOf (op : A → A → A) (a : K) (w : A)
    (t : ZipSegTree K A) :
    (annotateRightOf op a w t).toRankedTree = t.toRankedTree := by
  induction t with
  | nil => rfl
  | node k rk lv l rv r ihl ihr =>
    simp only [annotateRightOf]
    split_ifs <;> simp [ihl, ihr]

@[simp] theorem toRankedTree_annotateLeftOf (op : A → A → A) (b : K) (w : A)
    (t : ZipSegTree K A) :
    (annotateLeftOf op b w t).toRankedTree = t.toRankedTree := by
  induction t with
  | nil => rfl
  | node k rk lv l rv r ihl ihr =>
    simp only [annotateLeftOf]
    split_ifs <;> simp [ihl, ihr]

@[simp] theorem toRankedTree_annotateRangeAlg (op : A → A → A) (a b : K) (w : A)
    (t : ZipSegTree K A) :
    (annotateRangeAlg op a b w t).toRankedTree = t.toRankedTree := by
  induction t with
  | nil => rfl
  | node k rk lv l rv r ihl ihr =>
    simp only [annotateRangeAlg]
    split_ifs <;> simp [ihl, ihr]

@[simp] theorem toKeyTree_annotateRangeAlg (op : A → A → A) (a b : K) (w : A)
    (t : ZipSegTree K A) :
    (annotateRangeAlg op a b w t).toKeyTree = t.toKeyTree := by
  rw [← toRankedTree_map_fst, toRankedTree_annotateRangeAlg, toRankedTree_map_fst]

@[simp] theorem keys_annotateRangeAlg (op : A → A → A) (a b : K) (w : A)
    (t : ZipSegTree K A) :
    (annotateRangeAlg op a b w t).keys = t.keys :=
  keys_eq_of_toKeyTree_eq (toKeyTree_annotateRangeAlg op a b w t)

/-- `annotateRangeAlg` preserves `BSTOrdered`. -/
theorem bstOrdered_annotateRangeAlg (op : A → A → A) (a b : K) (w : A) {t : ZipSegTree K A}
    (ho : BSTOrdered t) :
    BSTOrdered (annotateRangeAlg op a b w t) :=
  bstOrdered_of_toKeyTree_eq (toKeyTree_annotateRangeAlg op a b w t).symm ho

private theorem allRanks_annotateRightOf (op : A → A → A) (a : K) (w : A) {P : ℕ → Prop}
    {t : ZipSegTree K A} (hp : AllRanks P t) :
    AllRanks P (annotateRightOf op a w t) := by
  induction t with
  | nil => trivial
  | node k rk lv l rv r ihl ihr =>
    simp only [annotateRightOf]
    split_ifs
    · exact ⟨hp.1, ihl hp.2.1, hp.2.2⟩
    · exact ⟨hp.1, hp.2.1, ihr hp.2.2⟩
    · exact hp

private theorem allRanks_annotateLeftOf (op : A → A → A) (b : K) (w : A) {P : ℕ → Prop}
    {t : ZipSegTree K A} (hp : AllRanks P t) :
    AllRanks P (annotateLeftOf op b w t) := by
  induction t with
  | nil => trivial
  | node k rk lv l rv r ihl ihr =>
    simp only [annotateLeftOf]
    split_ifs
    · exact ⟨hp.1, hp.2.1, ihr hp.2.2⟩
    · exact ⟨hp.1, ihl hp.2.1, hp.2.2⟩
    · exact hp

private theorem allRanks_annotateRangeAlg (op : A → A → A) (a b : K) (w : A) {P : ℕ → Prop}
    {t : ZipSegTree K A} (hp : AllRanks P t) :
    AllRanks P (annotateRangeAlg op a b w t) := by
  induction t with
  | nil => trivial
  | node k rk lv l rv r ihl ihr =>
    simp only [annotateRangeAlg]
    split_ifs
    · exact ⟨hp.1, ihl hp.2.1, hp.2.2⟩
    · exact ⟨hp.1, hp.2.1, ihr hp.2.2⟩
    · exact ⟨hp.1, hp.2.1, allRanks_annotateLeftOf op b w hp.2.2⟩
    · exact ⟨hp.1, allRanks_annotateRightOf op a w hp.2.1, hp.2.2⟩
    · exact ⟨hp.1, allRanks_annotateRightOf op a w hp.2.1,
        allRanks_annotateLeftOf op b w hp.2.2⟩

/-- `annotateRightOf` preserves `ZipRankValid`. -/
theorem zipRankValid_annotateRightOf (op : A → A → A) (a : K) (w : A) {t : ZipSegTree K A}
    (hz : ZipRankValid t) :
    ZipRankValid (annotateRightOf op a w t) := by
  induction t with
  | nil => trivial
  | node k rk lv l rv r ihl ihr =>
    rcases hz with ⟨hzl, hzr, harl, harr⟩
    simp only [annotateRightOf]
    split_ifs
    · exact ⟨ihl hzl, hzr, allRanks_annotateRightOf op a w harl, harr⟩
    · exact ⟨hzl, ihr hzr, harl, allRanks_annotateRightOf op a w harr⟩
    · exact ⟨hzl, hzr, harl, harr⟩

/-- `annotateLeftOf` preserves `ZipRankValid`. -/
theorem zipRankValid_annotateLeftOf (op : A → A → A) (b : K) (w : A) {t : ZipSegTree K A}
    (hz : ZipRankValid t) :
    ZipRankValid (annotateLeftOf op b w t) := by
  induction t with
  | nil => trivial
  | node k rk lv l rv r ihl ihr =>
    rcases hz with ⟨hzl, hzr, harl, harr⟩
    simp only [annotateLeftOf]
    split_ifs
    · exact ⟨hzl, ihr hzr, harl, allRanks_annotateLeftOf op b w harr⟩
    · exact ⟨ihl hzl, hzr, allRanks_annotateLeftOf op b w harl, harr⟩
    · exact ⟨hzl, hzr, harl, harr⟩

/-- `annotateRangeAlg` preserves `ZipRankValid`. -/
theorem zipRankValid_annotateRangeAlg (op : A → A → A) (a b : K) (w : A) {t : ZipSegTree K A}
    (hz : ZipRankValid t) :
    ZipRankValid (annotateRangeAlg op a b w t) := by
  induction t with
  | nil => trivial
  | node k rk lv l rv r ihl ihr =>
    rcases hz with ⟨hzl, hzr, harl, harr⟩
    simp only [annotateRangeAlg]
    split_ifs
    · exact ⟨ihl hzl, hzr, allRanks_annotateRangeAlg op a b w harl, harr⟩
    · exact ⟨hzl, ihr hzr, harl, allRanks_annotateRangeAlg op a b w harr⟩
    · exact ⟨hzl, zipRankValid_annotateLeftOf op b w hzr, harl,
        allRanks_annotateLeftOf op b w harr⟩
    · exact ⟨zipRankValid_annotateRightOf op a w hzl, hzr,
        allRanks_annotateRightOf op a w harl, harr⟩
    · exact ⟨zipRankValid_annotateRightOf op a w hzl, zipRankValid_annotateLeftOf op b w hzr,
        allRanks_annotateRightOf op a w harl, allRanks_annotateLeftOf op b w harr⟩

private theorem queryFold_annotateRightOf (e : A) (op : A → A → A)
    (hassoc : ∀ x y z, op (op x y) z = op x (op y z))
    (hcomm : ∀ x y, op x y = op y x)
    (a : K) (w : A) {t : ZipSegTree K A} (ho : BSTOrdered t) (ha : a ∈ t.keys)
    {c : K → Bool} (hc : IsCut c) :
    queryFold e op c (annotateRightOf op a w t) =
      if c a = false then op w (queryFold e op c t) else queryFold e op c t := by
  induction t with
  | nil => simp at ha
  | node k rk lv l rv r ihl ihr =>
    rw [bstOrdered_node_iff] at ho
    rw [mem_keys_node] at ha
    simp only [annotateRightOf]
    by_cases hak : a < k
    · have hal : a ∈ l.keys := by
        rcases ha with rfl | hal | har
        · exact (lt_irrefl a hak).elim
        · exact hal
        · exact (lt_asymm hak (ho.2.2.2 a har)).elim
      simp only [hak, ↓reduceIte, queryFold_node]
      by_cases hck : c k = true
      · simp only [hck, ↓reduceIte, ihl ho.1 hal]
        by_cases hca : c a = false
        · simp only [hca, ↓reduceIte]
          rw [← hassoc, hcomm lv w, hassoc]
        · simp [hca]
      · have hckf : c k = false := Bool.eq_false_iff.mpr hck
        have hca : c a = false := hc.false_of_le (le_of_lt hak) hckf
        simp only [hckf, Bool.false_eq_true, ↓reduceIte, hca, hassoc]
    · by_cases hka : k < a
      · have har : a ∈ r.keys := by
          rcases ha with rfl | hal | har
          · exact (lt_irrefl a hka).elim
          · exact (lt_asymm hka (ho.2.2.1 a hal)).elim
          · exact har
        simp only [hak, hka, ↓reduceIte, queryFold_node]
        by_cases hck : c k = true
        · have hcat : c a = true := hc (le_of_lt hka) hck
          simp [hck, hcat]
        · have hckf : c k = false := Bool.eq_false_iff.mpr hck
          simp only [hckf, Bool.false_eq_true, ↓reduceIte, ihr ho.2.1 har]
          by_cases hca : c a = false
          · simp only [hca, ↓reduceIte]
            rw [← hassoc, hcomm rv w, hassoc]
          · simp [hca]
      · have haeqk : a = k := le_antisymm (le_of_not_gt hka) (le_of_not_gt hak)
        subst k
        simp only [lt_irrefl, ↓reduceIte, queryFold_node]
        cases hca : c a
        · simp [hassoc]
        · simp

private theorem queryFold_annotateLeftOf (e : A) (op : A → A → A)
    (hassoc : ∀ x y z, op (op x y) z = op x (op y z))
    (hcomm : ∀ x y, op x y = op y x)
    (b : K) (w : A) {t : ZipSegTree K A} (ho : BSTOrdered t) (hb : b ∈ t.keys)
    {c : K → Bool} (hc : IsCut c) :
    queryFold e op c (annotateLeftOf op b w t) =
      if c b = true then op w (queryFold e op c t) else queryFold e op c t := by
  induction t with
  | nil => simp at hb
  | node k rk lv l rv r ihl ihr =>
    rw [bstOrdered_node_iff] at ho
    rw [mem_keys_node] at hb
    simp only [annotateLeftOf]
    by_cases hkb : k < b
    · have hbr : b ∈ r.keys := by
        rcases hb with rfl | hbl | hbr
        · exact (lt_irrefl b hkb).elim
        · exact (lt_asymm hkb (ho.2.2.1 b hbl)).elim
        · exact hbr
      simp only [hkb, ↓reduceIte, queryFold_node]
      by_cases hck : c k = true
      · have hcb : c b = true := hc (le_of_lt hkb) hck
        simp only [hck, ↓reduceIte, hcb, hassoc]
      · have hckf : c k = false := Bool.eq_false_iff.mpr hck
        simp only [hckf, Bool.false_eq_true, ↓reduceIte, ihr ho.2.1 hbr]
        by_cases hcb : c b = true
        · simp only [hcb, ↓reduceIte]
          rw [← hassoc, hcomm rv w, hassoc]
        · simp [hcb]
    · by_cases hbk : b < k
      · have hbl : b ∈ l.keys := by
          rcases hb with rfl | hbl | hbr
          · exact (lt_irrefl b hbk).elim
          · exact hbl
          · exact (lt_asymm hbk (ho.2.2.2 b hbr)).elim
        simp only [hkb, hbk, ↓reduceIte, queryFold_node]
        by_cases hck : c k = true
        · simp only [hck, ↓reduceIte, ihl ho.1 hbl]
          by_cases hcb : c b = true
          · simp only [hcb, ↓reduceIte]
            rw [← hassoc, hcomm lv w, hassoc]
          · simp [hcb]
        · have hckf : c k = false := Bool.eq_false_iff.mpr hck
          have hcb : c b = false := hc.false_of_le (le_of_lt hbk) hckf
          simp [hckf, hcb]
      · have hbeqk : b = k := le_antisymm (le_of_not_gt hkb) (le_of_not_gt hbk)
        subst k
        simp only [lt_irrefl, ↓reduceIte, queryFold_node]
        cases hcb : c b
        · simp
        · simp [hassoc]

/-- **Range Annotation Correctness Theorem (`main.tex:666-672`, `1071-1076`)**:
for any commutative associative operation `op`, ordered tree `t`, and existing border keys
`a < b` in `t`, `annotateRangeAlg op a b w t` adds `w` to `queryFold e op c t` if and only
if the cut `c` lies strictly between `a` and `b` (`c a = false ∧ c b = true`). -/
theorem queryFold_annotateRangeAlg (e : A) (op : A → A → A)
    (hassoc : ∀ x y z, op (op x y) z = op x (op y z))
    (hcomm : ∀ x y, op x y = op y x)
    {a b : K} (hab : a < b) (w : A) {t : ZipSegTree K A}
    (ho : BSTOrdered t) (ha : a ∈ t.keys) (hb : b ∈ t.keys)
    {c : K → Bool} (hc : IsCut c) :
    queryFold e op c (annotateRangeAlg op a b w t) =
      if c a = false ∧ c b = true then op w (queryFold e op c t) else queryFold e op c t := by
  induction t with
  | nil => simp at ha
  | node k rk lv l rv r ihl ihr =>
    rw [bstOrdered_node_iff] at ho
    rw [mem_keys_node] at ha hb
    simp only [annotateRangeAlg]
    by_cases hbk : b < k
    · have hak : a < k := lt_trans hab hbk
      have hal : a ∈ l.keys := by
        rcases ha with rfl | hal | har
        · exact (lt_irrefl a hak).elim
        · exact hal
        · exact (lt_asymm hak (ho.2.2.2 a har)).elim
      have hbl : b ∈ l.keys := by
        rcases hb with rfl | hbl | hbr
        · exact (lt_irrefl b hbk).elim
        · exact hbl
        · exact (lt_asymm hbk (ho.2.2.2 b hbr)).elim
      simp only [hbk, ↓reduceIte, queryFold_node]
      by_cases hck : c k = true
      · simp only [hck, ↓reduceIte, ihl ho.1 hal hbl]
        by_cases hcab : c a = false ∧ c b = true
        · simp only [hcab, and_self, ↓reduceIte]
          rw [← hassoc, hcomm lv w, hassoc]
        · simp [hcab]
      · have hckf : c k = false := Bool.eq_false_iff.mpr hck
        have hcb : c b = false := hc.false_of_le (le_of_lt hbk) hckf
        simp [hckf, hcb]
    · by_cases hka : k < a
      · have hkb : k < b := lt_trans hka hab
        have har : a ∈ r.keys := by
          rcases ha with rfl | hal | har
          · exact (lt_irrefl a hka).elim
          · exact (lt_asymm hka (ho.2.2.1 a hal)).elim
          · exact har
        have hbr : b ∈ r.keys := by
          rcases hb with rfl | hbl | hbr
          · exact (lt_irrefl b hkb).elim
          · exact (lt_asymm hkb (ho.2.2.1 b hbl)).elim
          · exact hbr
        simp only [hbk, hka, ↓reduceIte, queryFold_node]
        by_cases hck : c k = true
        · have hca : c a = true := hc (le_of_lt hka) hck
          simp [hck, hca]
        · have hckf : c k = false := Bool.eq_false_iff.mpr hck
          simp only [hckf, Bool.false_eq_true, ↓reduceIte, ihr ho.2.1 har hbr]
          by_cases hcab : c a = false ∧ c b = true
          · simp only [hcab, and_self, ↓reduceIte]
            rw [← hassoc, hcomm rv w, hassoc]
          · simp [hcab]
      · by_cases hak_eq : a = k
        · subst k
          have hbr : b ∈ r.keys := by
            rcases hb with rfl | hbl | hbr
            · exact (lt_irrefl _ hab).elim
            · exact (lt_asymm hab (ho.2.2.1 b hbl)).elim
            · exact hbr
          simp only [hbk, hka, ↓reduceIte, queryFold_node]
          cases hca : c a
          · simp only [Bool.false_eq_true, ↓reduceIte,
              queryFold_annotateLeftOf e op hassoc hcomm b w ho.2.1 hbr hc]
            cases hcb : c b
            · simp
            · simp only [↓reduceIte, and_self]
              rw [← hassoc, hcomm rv w, hassoc]
          · simp
        · by_cases hbk_eq : b = k
          · subst k
            have hal : a ∈ l.keys := by
              rcases ha with rfl | hal | har
              · exact (lt_irrefl _ hab).elim
              · exact hal
              · exact (lt_asymm hab (ho.2.2.2 a har)).elim
            simp only [hbk, hka, hak_eq, ↓reduceIte, queryFold_node]
            cases hcb : c b
            · simp
            · simp only [↓reduceIte,
                queryFold_annotateRightOf e op hassoc hcomm a w ho.1 hal hc]
              cases hca : c a
              · simp only [↓reduceIte, and_self]
                rw [← hassoc, hcomm lv w, hassoc]
              · simp
          · have hak : a < k := lt_of_le_of_ne (le_of_not_gt hka) hak_eq
            have hkb : k < b := lt_of_le_of_ne (le_of_not_gt hbk) (Ne.symm hbk_eq)
            have hal : a ∈ l.keys := by
              rcases ha with rfl | hal | har
              · exact (lt_irrefl a hak).elim
              · exact hal
              · exact (lt_asymm hak (ho.2.2.2 a har)).elim
            have hbr : b ∈ r.keys := by
              rcases hb with rfl | hbl | hbr
              · exact (lt_irrefl b hkb).elim
              · exact (lt_asymm hkb (ho.2.2.1 b hbl)).elim
              · exact hbr
            simp only [hbk, hka, hak_eq, hbk_eq, ↓reduceIte, queryFold_node]
            by_cases hck : c k = true
            · have hcb : c b = true := hc (le_of_lt hkb) hck
              simp only [hck, ↓reduceIte,
                queryFold_annotateRightOf e op hassoc hcomm a w ho.1 hal hc, hcb, and_true]
              cases hca : c a
              · simp only [↓reduceIte]
                rw [← hassoc, hcomm lv w, hassoc]
              · simp
            · have hckf : c k = false := Bool.eq_false_iff.mpr hck
              have hca : c a = false := hc.false_of_le (le_of_lt hak) hckf
              simp only [hckf, Bool.false_eq_true, ↓reduceIte,
                queryFold_annotateLeftOf e op hassoc hcomm b w ho.2.1 hbr hc, hca, true_and]
              cases hcb : c b
              · simp
              · simp only [↓reduceIte]
                rw [← hassoc, hcomm rv w, hassoc]

omit [LinearOrder K] in
private theorem not_mem_subtreeAnns_node {I : Type*} [DecidableEq I] {i : I} {k : K} {rk : ℕ}
    {lv rv : Finset I} {l r : ZipSegTree K (Finset I)}
    (hi : i ∉ subtreeAnns (node k rk lv l rv r)) :
    i ∉ subtreeAnns l ∧ i ∉ subtreeAnns r ∧ i ∉ lv ∧ i ∉ rv :=
  ⟨fun h => hi (by simp [h]), fun h => hi (by simp [h]),
   fun h => hi (by simp [h]), fun h => hi (by simp [h])⟩

private theorem pathDisjoint_annotateRightOf {I : Type*} [DecidableEq I] (a : K) (i : I)
    {t : ZipSegTree K (Finset I)} (hd : PathDisjoint t) (hi : i ∉ subtreeAnns t) :
    PathDisjoint (annotateRightOf (· ∪ ·) a {i} t) ∧
    subtreeAnns (annotateRightOf (· ∪ ·) a {i} t) ⊆ insert i (subtreeAnns t) := by
  induction t with
  | nil => simp [annotateRightOf]
  | node k rk lv l rv r ihl ihr =>
    rcases hd with ⟨hdl, hdr, hdlv, hdrv⟩
    rcases not_mem_subtreeAnns_node hi with ⟨hil, hir, hilv, hirv⟩
    simp only [annotateRightOf]
    by_cases hak : a < k
    · have ih := ihl hdl hil
      simp only [hak, ↓reduceIte, pathDisjoint_node, subtreeAnns_node]
      have hdlv' : Disjoint lv (subtreeAnns (annotateRightOf (· ∪ ·) a {i} l)) :=
        Disjoint.mono_right ih.2 (Finset.disjoint_insert_right.mpr ⟨hilv, hdlv⟩)
      have hdrv' : Disjoint ({i} ∪ rv) (subtreeAnns r) :=
        Finset.disjoint_union_left.mpr ⟨Finset.disjoint_singleton_left.mpr hir, hdrv⟩
      refine ⟨⟨ih.1, hdr, hdlv', hdrv'⟩, ?_⟩
      intro x hx
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hx ⊢
      rcases hx with ((hx | (rfl | hx)) | hx) | hx
      · tauto
      · exact Or.inl rfl
      · tauto
      · have := ih.2 hx; simp only [Finset.mem_insert] at this; tauto
      · tauto
    · by_cases hka : k < a
      · have ih := ihr hdr hir
        simp only [hak, hka, ↓reduceIte, pathDisjoint_node, subtreeAnns_node]
        have hdrv' : Disjoint rv (subtreeAnns (annotateRightOf (· ∪ ·) a {i} r)) :=
          Disjoint.mono_right ih.2 (Finset.disjoint_insert_right.mpr ⟨hirv, hdrv⟩)
        refine ⟨⟨hdl, ih.1, hdlv, hdrv'⟩, ?_⟩
        intro x hx
        simp only [Finset.mem_union, Finset.mem_insert] at hx ⊢
        rcases hx with ((hx | hx) | hx) | hx
        · tauto
        · tauto
        · tauto
        · have := ih.2 hx; simp only [Finset.mem_insert] at this; tauto
      · simp only [hak, hka, ↓reduceIte, pathDisjoint_node, subtreeAnns_node]
        have hdrv' : Disjoint ({i} ∪ rv) (subtreeAnns r) :=
          Finset.disjoint_union_left.mpr ⟨Finset.disjoint_singleton_left.mpr hir, hdrv⟩
        refine ⟨⟨hdl, hdr, hdlv, hdrv'⟩, ?_⟩
        intro x hx
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hx ⊢
        tauto

private theorem pathDisjoint_annotateLeftOf {I : Type*} [DecidableEq I] (b : K) (i : I)
    {t : ZipSegTree K (Finset I)} (hd : PathDisjoint t) (hi : i ∉ subtreeAnns t) :
    PathDisjoint (annotateLeftOf (· ∪ ·) b {i} t) ∧
    subtreeAnns (annotateLeftOf (· ∪ ·) b {i} t) ⊆ insert i (subtreeAnns t) := by
  induction t with
  | nil => simp [annotateLeftOf]
  | node k rk lv l rv r ihl ihr =>
    rcases hd with ⟨hdl, hdr, hdlv, hdrv⟩
    rcases not_mem_subtreeAnns_node hi with ⟨hil, hir, hilv, hirv⟩
    simp only [annotateLeftOf]
    by_cases hkb : k < b
    · have ih := ihr hdr hir
      simp only [hkb, ↓reduceIte, pathDisjoint_node, subtreeAnns_node]
      have hdlv' : Disjoint ({i} ∪ lv) (subtreeAnns l) :=
        Finset.disjoint_union_left.mpr ⟨Finset.disjoint_singleton_left.mpr hil, hdlv⟩
      have hdrv' : Disjoint rv (subtreeAnns (annotateLeftOf (· ∪ ·) b {i} r)) :=
        Disjoint.mono_right ih.2 (Finset.disjoint_insert_right.mpr ⟨hirv, hdrv⟩)
      refine ⟨⟨hdl, ih.1, hdlv', hdrv'⟩, ?_⟩
      intro x hx
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hx ⊢
      rcases hx with (((rfl | hx) | hx) | hx) | hx
      · exact Or.inl rfl
      · tauto
      · tauto
      · tauto
      · have := ih.2 hx; simp only [Finset.mem_insert] at this; tauto
    · by_cases hbk : b < k
      · have ih := ihl hdl hil
        simp only [hkb, hbk, ↓reduceIte, pathDisjoint_node, subtreeAnns_node]
        have hdlv' : Disjoint lv (subtreeAnns (annotateLeftOf (· ∪ ·) b {i} l)) :=
          Disjoint.mono_right ih.2 (Finset.disjoint_insert_right.mpr ⟨hilv, hdlv⟩)
        refine ⟨⟨ih.1, hdr, hdlv', hdrv⟩, ?_⟩
        intro x hx
        simp only [Finset.mem_union, Finset.mem_insert] at hx ⊢
        rcases hx with ((hx | hx) | hx) | hx
        · tauto
        · tauto
        · have := ih.2 hx; simp only [Finset.mem_insert] at this; tauto
        · tauto
      · simp only [hkb, hbk, ↓reduceIte, pathDisjoint_node, subtreeAnns_node]
        have hdlv' : Disjoint ({i} ∪ lv) (subtreeAnns l) :=
          Finset.disjoint_union_left.mpr ⟨Finset.disjoint_singleton_left.mpr hil, hdlv⟩
        refine ⟨⟨hdl, hdr, hdlv', hdrv⟩, ?_⟩
        intro x hx
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hx ⊢
        tauto

/-- Annotating a fresh interval identifier `i ∉ subtreeAnns t` over `(a, b)` preserves
`PathDisjoint` (and hence the exact-once weak segment tree property). -/
theorem pathDisjoint_annotateRangeAlg {I : Type*} [DecidableEq I] (a b : K) (i : I)
    {t : ZipSegTree K (Finset I)} (hd : PathDisjoint t) (hi : i ∉ subtreeAnns t) :
    PathDisjoint (annotateRangeAlg (· ∪ ·) a b {i} t) ∧
    subtreeAnns (annotateRangeAlg (· ∪ ·) a b {i} t) ⊆ insert i (subtreeAnns t) := by
  induction t with
  | nil => simp [annotateRangeAlg]
  | node k rk lv l rv r ihl ihr =>
    rcases hd with ⟨hdl, hdr, hdlv, hdrv⟩
    rcases not_mem_subtreeAnns_node hi with ⟨hil, hir, hilv, hirv⟩
    simp only [annotateRangeAlg]
    by_cases hbk : b < k
    · have ih := ihl hdl hil
      simp only [hbk, ↓reduceIte, pathDisjoint_node, subtreeAnns_node]
      have hdlv' : Disjoint lv (subtreeAnns (annotateRangeAlg (· ∪ ·) a b {i} l)) :=
        Disjoint.mono_right ih.2 (Finset.disjoint_insert_right.mpr ⟨hilv, hdlv⟩)
      refine ⟨⟨ih.1, hdr, hdlv', hdrv⟩, ?_⟩
      intro x hx
      simp only [Finset.mem_union, Finset.mem_insert] at hx ⊢
      rcases hx with ((hx | hx) | hx) | hx
      · tauto
      · tauto
      · have := ih.2 hx; simp only [Finset.mem_insert] at this; tauto
      · tauto
    · by_cases hka : k < a
      · have ih := ihr hdr hir
        simp only [hbk, hka, ↓reduceIte, pathDisjoint_node, subtreeAnns_node]
        have hdrv' : Disjoint rv (subtreeAnns (annotateRangeAlg (· ∪ ·) a b {i} r)) :=
          Disjoint.mono_right ih.2 (Finset.disjoint_insert_right.mpr ⟨hirv, hdrv⟩)
        refine ⟨⟨hdl, ih.1, hdlv, hdrv'⟩, ?_⟩
        intro x hx
        simp only [Finset.mem_union, Finset.mem_insert] at hx ⊢
        rcases hx with ((hx | hx) | hx) | hx
        · tauto
        · tauto
        · tauto
        · have := ih.2 hx; simp only [Finset.mem_insert] at this; tauto
      · by_cases hak_eq : a = k
        · subst k
          have ih := pathDisjoint_annotateLeftOf b i hdr hir
          simp only [hbk, lt_irrefl, ↓reduceIte, pathDisjoint_node, subtreeAnns_node]
          have hdrv' : Disjoint rv (subtreeAnns (annotateLeftOf (· ∪ ·) b {i} r)) :=
            Disjoint.mono_right ih.2 (Finset.disjoint_insert_right.mpr ⟨hirv, hdrv⟩)
          refine ⟨⟨hdl, ih.1, hdlv, hdrv'⟩, ?_⟩
          intro x hx
          simp only [Finset.mem_union] at hx
          rcases hx with ((hx | hx) | hx) | hx
          · simp [hx]
          · simp [hx]
          · simp [hx]
          · rcases Finset.mem_insert.mp (ih.2 hx) with rfl | h'
            · simp
            · simp [h']
        · by_cases hbk_eq : b = k
          · subst k
            have ih := pathDisjoint_annotateRightOf a i hdl hil
            simp only [lt_irrefl, hka, hak_eq, ↓reduceIte, pathDisjoint_node, subtreeAnns_node]
            have hdlv' : Disjoint lv (subtreeAnns (annotateRightOf (· ∪ ·) a {i} l)) :=
              Disjoint.mono_right ih.2 (Finset.disjoint_insert_right.mpr ⟨hilv, hdlv⟩)
            refine ⟨⟨ih.1, hdr, hdlv', hdrv⟩, ?_⟩
            intro x hx
            simp only [Finset.mem_union] at hx
            rcases hx with ((hx | hx) | hx) | hx
            · simp [hx]
            · simp [hx]
            · rcases Finset.mem_insert.mp (ih.2 hx) with rfl | h'
              · simp
              · simp [h']
            · simp [hx]
          · have ihl' := pathDisjoint_annotateRightOf a i hdl hil
            have ihr' := pathDisjoint_annotateLeftOf b i hdr hir
            simp only [hbk, hka, hak_eq, hbk_eq, ↓reduceIte, pathDisjoint_node, subtreeAnns_node]
            have hdlv' : Disjoint lv (subtreeAnns (annotateRightOf (· ∪ ·) a {i} l)) :=
              Disjoint.mono_right ihl'.2 (Finset.disjoint_insert_right.mpr ⟨hilv, hdlv⟩)
            have hdrv' : Disjoint rv (subtreeAnns (annotateLeftOf (· ∪ ·) b {i} r)) :=
              Disjoint.mono_right ihr'.2 (Finset.disjoint_insert_right.mpr ⟨hirv, hdrv⟩)
            refine ⟨⟨ihl'.1, ihr'.1, hdlv', hdrv'⟩, ?_⟩
            intro x hx
            simp only [Finset.mem_union] at hx
            rcases hx with ((hx | hx) | hx) | hx
            · simp [hx]
            · simp [hx]
            · rcases Finset.mem_insert.mp (ihl'.2 hx) with rfl | h'
              · simp
              · simp [h']
            · rcases Finset.mem_insert.mp (ihr'.2 hx) with rfl | h'
              · simp
              · simp [h']

end RangeAnnotate

section DeleteItem

variable {K I : Type*} [DecidableEq I]

/-- Union-copy `deleteItem(i)` semantics (`main.tex:423`, `704-706`, `828`): removes interval
identifier `i` from every edge annotation in `t` in one abstract `deleteItem` call. -/
@[expose] def deleteItem (i : I) (t : ZipSegTree K (Finset I)) : ZipSegTree K (Finset I) :=
  t.mapAnn (fun s => s.erase i)

/-- `deleteItem i` erases `i` from `subtreeAnns t`. -/
theorem subtreeAnns_deleteItem (i : I) (t : ZipSegTree K (Finset I)) :
    subtreeAnns (deleteItem i t) = (subtreeAnns t).erase i := by
  induction t with
  | nil => simp [deleteItem]
  | node k rk lv l rv r ihl ihr =>
    simp only [deleteItem] at ihl ihr ⊢
    simp [ihl, ihr, Finset.erase_union_distrib]

/-- `deleteItem i` erases `i` from `querySet c t` for every cut `c`. -/
theorem querySet_deleteItem (i : I) (c : K → Bool) (t : ZipSegTree K (Finset I)) :
    querySet c (deleteItem i t) = (querySet c t).erase i := by
  induction t with
  | nil => simp [deleteItem]
  | node k rk lv l rv r ihl ihr =>
    simp only [deleteItem] at ihl ihr ⊢
    by_cases h : c k <;>
      simp [h, ihl, ihr, Finset.erase_union_distrib]

/-- `deleteItem i` preserves `PathDisjoint`. -/
theorem pathDisjoint_deleteItem (i : I) {t : ZipSegTree K (Finset I)} (hd : PathDisjoint t) :
    PathDisjoint (deleteItem i t) := by
  induction t with
  | nil => trivial
  | node k rk lv l rv r ihl ihr =>
    rcases hd with ⟨hdl, hdr, hdlv, hdrv⟩
    simp only [deleteItem, mapAnn_node, pathDisjoint_node]
    have h1 : Disjoint (lv.erase i) (subtreeAnns (deleteItem i l)) := by
      rw [subtreeAnns_deleteItem]
      exact Disjoint.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _) hdlv
    have h2 : Disjoint (rv.erase i) (subtreeAnns (deleteItem i r)) := by
      rw [subtreeAnns_deleteItem]
      exact Disjoint.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _) hdrv
    exact ⟨ihl hdl, ihr hdr, h1, h2⟩

end DeleteItem

end ZipSegTree

end Papers.arxiv_2004_03206
