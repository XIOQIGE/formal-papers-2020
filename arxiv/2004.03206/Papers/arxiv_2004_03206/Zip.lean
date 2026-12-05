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

import Mathlib.Tactic.Linarith

/-!
# Zipping and Node Deletion (Algorithm 2)

This module formalizes Section 3.2 and Algorithm 2 (`main.tex:700-829`) of Lukas Barth and
Dorothea Wagner, *Zipping Segment Trees* (`arXiv:2004.03206`, SEA 2020).

## Main definitions

* `ZipSegTree.zipAlg`: repaired Algorithm 2 zipping left and right spines with rank selection
  `rank(l) > rank(r)` (`main.tex:719`) while preserving parent-edge annotations and propagating
  the merged bottom external-leaf annotation.
* `ZipSegTree.DeleteReady`, `ZipSegTree.deleteNodeAlg`: node deletion invoking `zipAlg`.
* `ZipSegTree.zipPathLen`, `ZipSegTree.zipUnionCopyCalls`: zipped path length and union-copy
  operation count (`main.tex:817-823`).

## Main results

* `ZipSegTree.bstOrdered_deleteNodeAlg`, `ZipSegTree.zipRankValid_deleteNodeAlg`: structural
  invariant preservation for deletion.
* `ZipSegTree.queryFold_deleteNodeAlg`: preservation of every Dedekind-cut query under any
  associative monoid edge algebra.
* `ZipSegTree.pathDisjoint_deleteNodeAlg`: preservation of `PathDisjoint` (exact-once weak
  segment tree property) on set-valued annotations.
* `ZipSegTree.deleteReady_add_of_querySum_eq`, `ZipSegTree.deleteReady_set_of_querySet_eq`:
  global query agreement across `k` implies local `DeleteReady` at `k`.
* `ZipSegTree.alg2_literal_parent_edge_loss`, `ZipSegTree.alg2_literal_bottom_leaf_loss`,
  `ZipSegTree.alg2_smaller_rank_violates_maxHeap`: compiling counterexamples for the
  pseudocode/prose boundary discrepancies noted in `README.md`.
-/

public section

namespace Papers.arxiv_2004_03206

namespace ZipSegTree

section ZipBasic

variable {K A : Type*}

/-- Repaired Algorithm 2 (`main.tex:708-756`): zips a left subtree `l` (with accumulated
annotation `accL`) and a right subtree `r` (with accumulated annotation `accR`), selecting
`l` when `r = nil ∨ rank(l) > rank(r)` (matching Algorithm 2 line 719 verbatim) and returning
`(zippedTree, incomingAnn)` so that both the parent edge and the merged bottom external leaf
preserve every Dedekind-cut query. -/
@[expose] def zipAlg (e : A) (op : A → A → A) (accL : A) (l : ZipSegTree K A)
    (accR : A) (r : ZipSegTree K A) : ZipSegTree K A × A :=
  match l, r with
  | .nil, .nil => (.nil, accL)
  | .node kl rkl lvl ll rvl lr, .nil =>
      let res := zipAlg e op (op accL rvl) lr accR .nil
      (.node kl rkl (op accL lvl) ll res.2 res.1, e)
  | .nil, .node kr rkr lvr rl rvr rr =>
      let res := zipAlg e op accL .nil (op accR lvr) rl
      (.node kr rkr res.2 res.1 (op accR rvr) rr, e)
  | .node kl rkl lvl ll rvl lr, .node kr rkr lvr rl rvr rr =>
      if rkr < rkl then
        let res := zipAlg e op (op accL rvl) lr accR (.node kr rkr lvr rl rvr rr)
        (.node kl rkl (op accL lvl) ll res.2 res.1, e)
      else
        let res := zipAlg e op accL (.node kl rkl lvl ll rvl lr) (op accR lvr) rl
        (.node kr rkr res.2 res.1 (op accR rvr) rr, e)
termination_by l.size + r.size

/-- Number of loop iterations (nodes visited on both spines) during Algorithm 2
(`main.tex:718`, `817-823`). -/
@[expose] def zipPathLen (l r : ZipSegTree K A) : ℕ :=
  l.rightmostPath.length + r.leftmostPath.length

/-- Count of union-copy operations (`copySet`, `createSet`, `deleteSet`, `unionSets`)
performed by Algorithm 2 when zipping `l` and `r` (`main.tex:820-823`). -/
@[expose] def zipUnionCopyCalls (l r : ZipSegTree K A) : ℕ :=
  2 + 4 * zipPathLen l r

/-- Algorithm 2 performs at most `4 * zipPathLen l r + 2` union-copy operations. -/
theorem zipUnionCopyCalls_le (l r : ZipSegTree K A) :
    zipUnionCopyCalls l r ≤ 4 * zipPathLen l r + 2 := by
  simp only [zipUnionCopyCalls]
  omega

/-- Whenever at least one of `l` or `r` is nonempty, `zipAlg` returns `e` as incoming
edge annotation (leaving the parent edge annotation unchanged). -/
theorem zipAlg_snd_eq_of_nonempty (e : A) (op : A → A → A) (accL : A) {l : ZipSegTree K A}
    (accR : A) {r : ZipSegTree K A} (hne : l ≠ nil ∨ r ≠ nil) :
    (zipAlg e op accL l accR r).2 = e := by
  cases l <;> cases r
  · simp at hne
  · simp [zipAlg]
  · simp [zipAlg]
  · simp only [zipAlg]; split_ifs <;> rfl

end ZipBasic

section ZipOrdered

variable {K A : Type*} [LinearOrder K]

/-- `zipAlg` preserves the exact union of `(key, rank)` entries of `l` and `r`. -/
theorem entries_zipAlg (e : A) (op : A → A → A) (accL : A) (l : ZipSegTree K A)
    (accR : A) (r : ZipSegTree K A) :
    (zipAlg e op accL l accR r).1.entries = l.entries ∪ r.entries := by
  match l, r with
  | .nil, .nil => simp [zipAlg]
  | .node kl rkl lvl ll rvl lr, .nil =>
    rw [zipAlg]
    have ih := entries_zipAlg e op (op accL rvl) lr accR .nil
    simp only [entries_node, ih, entries_nil, Finset.union_empty]
  | .nil, .node kr rkr lvr rl rvr rr =>
    rw [zipAlg]
    have ih := entries_zipAlg e op accL .nil (op accR lvr) rl
    simp only [entries_node, ih, entries_nil, Finset.empty_union]
  | .node kl rkl lvl ll rvl lr, .node kr rkr lvr rl rvr rr =>
    rw [zipAlg]
    by_cases h : rkr < rkl
    · simp only [h, ↓reduceIte, entries_node]
      have ih := entries_zipAlg e op (op accL rvl) lr accR (.node kr rkr lvr rl rvr rr)
      rw [ih]
      ext p; simp; tauto
    · simp only [h, ↓reduceIte, entries_node]
      have ih := entries_zipAlg e op accL (.node kl rkl lvl ll rvl lr) (op accR lvr) rl
      rw [ih]
      ext p; simp
termination_by l.size + r.size

/-- `zipAlg` preserves the exact union of keys of `l` and `r`. -/
theorem keys_zipAlg (e : A) (op : A → A → A) (accL : A) (l : ZipSegTree K A)
    (accR : A) (r : ZipSegTree K A) :
    (zipAlg e op accL l accR r).1.keys = l.keys ∪ r.keys := by
  rw [keys_eq_image_fst, entries_zipAlg, Finset.image_union, ← keys_eq_image_fst,
    ← keys_eq_image_fst]

/-- `zipAlg` preserves `AllRanks P`. -/
theorem allRanks_zipAlg (e : A) (op : A → A → A) (accL : A) {l : ZipSegTree K A}
    (accR : A) {r : ZipSegTree K A} {P : ℕ → Prop}
    (hl : AllRanks P l) (hr : AllRanks P r) :
    AllRanks P (zipAlg e op accL l accR r).1 := by
  rw [allRanks_iff_entries, entries_zipAlg]
  intro p hp
  rcases Finset.mem_union.mp hp with hp | hp
  · exact allRanks_iff_entries.mp hl p hp
  · exact allRanks_iff_entries.mp hr p hp

/-- `zipAlg` preserves `BSTOrdered` when every key of `l` is strictly less than every key of `r`
(`main.tex:776-784`). -/
theorem bstOrdered_zipAlg (e : A) (op : A → A → A) (accL : A) (l : ZipSegTree K A)
    (accR : A) (r : ZipSegTree K A)
    (hol : BSTOrdered l) (hor : BSTOrdered r)
    (hsep : ∀ x ∈ l.keys, ∀ y ∈ r.keys, x < y) :
    BSTOrdered (zipAlg e op accL l accR r).1 := by
  match l, r with
  | .nil, .nil => simp [zipAlg]
  | .node kl rkl lvl ll rvl lr, .nil =>
    rw [zipAlg]
    rw [bstOrdered_node_iff] at hol ⊢
    have ih := bstOrdered_zipAlg e op (op accL rvl) lr accR .nil hol.2.1 hor (by simp)
    refine ⟨hol.1, ih, hol.2.2.1, fun x hx => ?_⟩
    rw [keys_zipAlg] at hx
    simp only [keys_nil, Finset.union_empty] at hx
    exact hol.2.2.2 x hx
  | .nil, .node kr rkr lvr rl rvr rr =>
    rw [zipAlg]
    rw [bstOrdered_node_iff] at hor ⊢
    have ih := bstOrdered_zipAlg e op accL .nil (op accR lvr) rl hol hor.1 (by simp)
    refine ⟨ih, hor.2.1, fun x hx => ?_, hor.2.2.2⟩
    rw [keys_zipAlg] at hx
    simp only [keys_nil, Finset.empty_union] at hx
    exact hor.2.2.1 x hx
  | .node kl rkl lvl ll rvl lr, .node kr rkr lvr rl rvr rr =>
    rw [zipAlg]
    have hol_node := hol
    have hor_node := hor
    rw [bstOrdered_node_iff] at hol hor
    by_cases h : rkr < rkl
    · simp only [h, ↓reduceIte, bstOrdered_node_iff]
      have ih := bstOrdered_zipAlg e op (op accL rvl) lr accR (.node kr rkr lvr rl rvr rr)
        hol.2.1 hor_node (fun x hx y hy => hsep x (mem_keys_node.mpr (Or.inr (Or.inr hx))) y hy)
      refine ⟨hol.1, ih, hol.2.2.1, fun x hx => ?_⟩
      rw [keys_zipAlg] at hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hol.2.2.2 x hx
      · exact hsep kl (mem_keys_node.mpr (Or.inl rfl)) x hx
    · simp only [h, ↓reduceIte, bstOrdered_node_iff]
      have ih := bstOrdered_zipAlg e op accL (.node kl rkl lvl ll rvl lr) (op accR lvr) rl
        hol_node hor.1 (fun x hx y hy => hsep x hx y (mem_keys_node.mpr (Or.inr (Or.inl hy))))
      refine ⟨ih, hor.2.1, fun x hx => ?_, hor.2.2.2⟩
      rw [keys_zipAlg] at hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hsep x hx kr (mem_keys_node.mpr (Or.inl rfl))
      · exact hor.2.2.1 x hx
termination_by l.size + r.size

/-- `zipAlg` preserves `ZipRankValid`. -/
theorem zipRankValid_zipAlg (e : A) (op : A → A → A) (accL : A) (l : ZipSegTree K A)
    (accR : A) (r : ZipSegTree K A)
    (hzl : ZipRankValid l) (hzr : ZipRankValid r) :
    ZipRankValid (zipAlg e op accL l accR r).1 := by
  match l, r with
  | .nil, .nil => simp [zipAlg]
  | .node kl rkl lvl ll rvl lr, .nil =>
    rw [zipAlg]
    rcases hzl with ⟨hzll, hzlr, harll, harlr⟩
    have ih := zipRankValid_zipAlg e op (op accL rvl) lr accR .nil hzlr hzr
    exact ⟨hzll, ih, harll, allRanks_zipAlg e op (op accL rvl) accR harlr trivial⟩
  | .nil, .node kr rkr lvr rl rvr rr =>
    rw [zipAlg]
    rcases hzr with ⟨hzrl, hzrr, harrl, harrr⟩
    have ih := zipRankValid_zipAlg e op accL .nil (op accR lvr) rl hzl hzrl
    exact ⟨ih, hzrr, allRanks_zipAlg e op accL (op accR lvr) trivial harrl, harrr⟩
  | .node kl rkl lvl ll rvl lr, .node kr rkr lvr rl rvr rr =>
    rw [zipAlg]
    have hzl_node := hzl
    have hzr_node := hzr
    rcases hzl with ⟨hzll, hzlr, harll, harlr⟩
    rcases hzr with ⟨hzrl, hzrr, harrl, harrr⟩
    by_cases h : rkr < rkl
    · simp only [h, ↓reduceIte, zipRankValid_node]
      have ih := zipRankValid_zipAlg e op (op accL rvl) lr accR (.node kr rkr lvr rl rvr rr)
        hzlr hzr_node
      have harr_lt : AllRanks (· < rkl) (.node kr rkr lvr rl rvr rr) :=
        ⟨h, harrl.mono (fun _ hx => lt_of_le_of_lt hx h),
          harrr.mono (fun _ hx => lt_trans hx h)⟩
      exact ⟨hzll, ih, harll, allRanks_zipAlg e op (op accL rvl) accR harlr harr_lt⟩
    · simp only [h, ↓reduceIte, zipRankValid_node]
      have hle : rkl ≤ rkr := Nat.le_of_not_lt h
      have ih := zipRankValid_zipAlg e op accL (.node kl rkl lvl ll rvl lr) (op accR lvr) rl
        hzl_node hzrl
      have harl_le : AllRanks (· ≤ rkr) (.node kl rkl lvl ll rvl lr) :=
        ⟨hle, harll.mono (fun _ hx => le_trans hx hle),
          harlr.mono (fun _ hx => le_trans (le_of_lt hx) hle)⟩
      exact ⟨ih, hzrr, allRanks_zipAlg e op accL (op accR lvr) harl_le harrl, harrr⟩
termination_by l.size + r.size

/-- **Algorithm 2 Query-Preservation Theorem (`main.tex:786-809`)**: for any associative
monoid operation `(e, op)`, if `l` lies left of `k₀`, `r` lies right of `k₀`, and the merged
boundary leaf annotations agree (`op accL (rightmostAnn e op l) = op accR (leftmostAnn e op r)`),
then zipping preserves `queryFold e op c` for every Dedekind cut `c`. -/
theorem queryFold_zipAlg (e : A) (op : A → A → A)
    (hassoc : ∀ x y z, op (op x y) z = op x (op y z))
    (hlid : ∀ x, op e x = x)
    (k₀ : K) (accL : A) (l : ZipSegTree K A) (accR : A) (r : ZipSegTree K A)
    (hkl : ∀ x ∈ l.keys, x < k₀) (hkr : ∀ y ∈ r.keys, k₀ < y)
    (hmatch : op accL (rightmostAnn e op l) = op accR (leftmostAnn e op r))
    {c : K → Bool} (hc : IsCut c) :
    let res := zipAlg e op accL l accR r
    (c k₀ = true → op res.2 (queryFold e op c res.1) = op accL (queryFold e op c l)) ∧
    (c k₀ = false → op res.2 (queryFold e op c res.1) = op accR (queryFold e op c r)) := by
  match l, r with
  | .nil, .nil =>
    rw [zipAlg]
    simp only [queryFold_nil]
    simp only [rightmostAnn_nil, leftmostAnn_nil] at hmatch
    exact ⟨fun _ => trivial, fun _ => hmatch⟩
  | .node kl rkl lvl ll rvl lr, .nil =>
    rw [zipAlg]
    have hkl_lt : kl < k₀ := hkl kl (mem_keys_node.mpr (Or.inl rfl))
    have hmatch' : op (op accL rvl) (rightmostAnn e op lr) =
        op accR (leftmostAnn e op (.nil : ZipSegTree K A)) := by
      rw [hassoc]; exact hmatch
    have ih := queryFold_zipAlg e op hassoc hlid k₀ (op accL rvl) lr accR .nil
      (fun x hx => hkl x (mem_keys_node.mpr (Or.inr (Or.inr hx))))
      (fun y hy => by simp at hy) hmatch' hc
    simp only [hlid]
    constructor
    · intro hck
      by_cases hckl : c kl = true
      · simp only [queryFold_node, hckl, ↓reduceIte, hassoc]
      · have hcklf : c kl = false := Bool.eq_false_iff.mpr hckl
        simp only [queryFold_node, hcklf, Bool.false_eq_true, ↓reduceIte, ih.1 hck, hassoc]
    · intro hck
      have hcklf : c kl = false := hc.false_of_le (le_of_lt hkl_lt) hck
      simp only [queryFold_node, hcklf, Bool.false_eq_true, ↓reduceIte, ih.2 hck]
  | .nil, .node kr rkr lvr rl rvr rr =>
    rw [zipAlg]
    have hkr_gt : k₀ < kr := hkr kr (mem_keys_node.mpr (Or.inl rfl))
    have hmatch' : op accL (rightmostAnn e op (.nil : ZipSegTree K A)) =
        op (op accR lvr) (leftmostAnn e op rl) := by
      rw [hassoc]; exact hmatch
    have ih := queryFold_zipAlg e op hassoc hlid k₀ accL .nil (op accR lvr) rl
      (fun x hx => by simp at hx)
      (fun y hy => hkr y (mem_keys_node.mpr (Or.inr (Or.inl hy)))) hmatch' hc
    simp only [hlid]
    constructor
    · intro hck
      have hckrt : c kr = true := hc (le_of_lt hkr_gt) hck
      simp only [queryFold_node, hckrt, ↓reduceIte, ih.1 hck]
    · intro hck
      by_cases hckr : c kr = true
      · simp only [queryFold_node, hckr, ↓reduceIte, ih.2 hck, hassoc]
      · have hckrf : c kr = false := Bool.eq_false_iff.mpr hckr
        simp only [queryFold_node, hckrf, Bool.false_eq_true, ↓reduceIte, hassoc]
  | .node kl rkl lvl ll rvl lr, .node kr rkr lvr rl rvr rr =>
    rw [zipAlg]
    have hkl_lt : kl < k₀ := hkl kl (mem_keys_node.mpr (Or.inl rfl))
    have hkr_gt : k₀ < kr := hkr kr (mem_keys_node.mpr (Or.inl rfl))
    by_cases h : rkr < rkl
    · have hmatch' : op (op accL rvl) (rightmostAnn e op lr) =
          op accR (leftmostAnn e op (.node kr rkr lvr rl rvr rr)) := by
        rw [hassoc]; exact hmatch
      have ih := queryFold_zipAlg e op hassoc hlid k₀ (op accL rvl) lr accR
        (.node kr rkr lvr rl rvr rr)
        (fun x hx => hkl x (mem_keys_node.mpr (Or.inr (Or.inr hx)))) hkr hmatch' hc
      simp only [h, ↓reduceIte, hlid]
      constructor
      · intro hck
        by_cases hckl : c kl = true
        · simp only [queryFold_node, hckl, ↓reduceIte, hassoc]
        · have hcklf : c kl = false := Bool.eq_false_iff.mpr hckl
          simp only [queryFold_node, hcklf, Bool.false_eq_true, ↓reduceIte, ih.1 hck, hassoc]
      · intro hck
        have hcklf : c kl = false := hc.false_of_le (le_of_lt hkl_lt) hck
        rw [queryFold_node]
        simp only [hcklf, Bool.false_eq_true, ↓reduceIte, ih.2 hck]
    · have hmatch' : op accL (rightmostAnn e op (.node kl rkl lvl ll rvl lr)) =
          op (op accR lvr) (leftmostAnn e op rl) := by
        rw [hassoc]; exact hmatch
      have ih := queryFold_zipAlg e op hassoc hlid k₀ accL (.node kl rkl lvl ll rvl lr)
        (op accR lvr) rl hkl
        (fun y hy => hkr y (mem_keys_node.mpr (Or.inr (Or.inl hy)))) hmatch' hc
      simp only [h, ↓reduceIte, hlid]
      constructor
      · intro hck
        have hckrt : c kr = true := hc (le_of_lt hkr_gt) hck
        rw [queryFold_node]
        simp only [hckrt, ↓reduceIte, ih.1 hck]
      · intro hck
        by_cases hckr : c kr = true
        · simp only [queryFold_node, hckr, ↓reduceIte, ih.2 hck, hassoc]
        · have hckrf : c kr = false := Bool.eq_false_iff.mpr hckr
          simp only [queryFold_node, hckrf, Bool.false_eq_true, ↓reduceIte, hassoc]
termination_by l.size + r.size

omit [LinearOrder K] in
/-- Path-disjointness preservation for Algorithm 2 on set-valued annotations (`Finset I`). -/
theorem pathDisjoint_zipAlg {I : Type*} [DecidableEq I]
    (accL : Finset I) (l : ZipSegTree K (Finset I))
    (accR : Finset I) (r : ZipSegTree K (Finset I))
    (hdl : PathDisjoint l) (hdr : PathDisjoint r)
    (hal : Disjoint accL (subtreeAnns l)) (har : Disjoint accR (subtreeAnns r)) :
    let res := zipAlg ∅ (· ∪ ·) accL l accR r
    PathDisjoint res.1 ∧ Disjoint res.2 (subtreeAnns res.1) ∧
    res.2 ∪ subtreeAnns res.1 ⊆ accL ∪ accR ∪ subtreeAnns l ∪ subtreeAnns r := by
  match l, r with
  | .nil, .nil =>
    simp only [zipAlg, pathDisjoint_nil, subtreeAnns_nil, Finset.disjoint_empty_right,
      Finset.union_empty, true_and]
    intro x hx; simp [hx]
  | .node kl rkl lvl ll rvl lr, .nil =>
    rw [zipAlg]
    rcases hdl with ⟨hdll, hdlr, hdlvl, hdrv⟩
    have hal_ll : Disjoint accL (subtreeAnns ll) :=
      Disjoint.mono_right (fun x hx => by simp [hx]) hal
    have hal_lr : Disjoint accL (subtreeAnns lr) :=
      Disjoint.mono_right (fun x hx => by simp [hx]) hal
    have ih := pathDisjoint_zipAlg (accL ∪ rvl) lr accR .nil hdlr hdr
      (Finset.disjoint_union_left.mpr ⟨hal_lr, hdrv⟩) har
    rcases ih with ⟨hpz, hdz, hsubz⟩
    simp only [pathDisjoint_node, Finset.disjoint_empty_left, true_and, Finset.empty_union,
      subtreeAnns_node]
    refine ⟨⟨hdll, hpz, Finset.disjoint_union_left.mpr ⟨hal_ll, hdlvl⟩, hdz⟩, ?_⟩
    intro x hx
    simp only [Finset.mem_union] at hx ⊢
    rcases hx with ((hx | hx) | hx) | hx
    · tauto
    · have := hsubz (Finset.mem_union_left _ hx); simp only [Finset.mem_union] at this; tauto
    · tauto
    · have := hsubz (Finset.mem_union_right _ hx); simp only [Finset.mem_union] at this; tauto
  | .nil, .node kr rkr lvr rl rvr rr =>
    rw [zipAlg]
    rcases hdr with ⟨hdrl, hdrr, hdlvr, hdrrv⟩
    have har_rl : Disjoint accR (subtreeAnns rl) :=
      Disjoint.mono_right (fun x hx => by simp [hx]) har
    have har_rr : Disjoint accR (subtreeAnns rr) :=
      Disjoint.mono_right (fun x hx => by simp [hx]) har
    have ih := pathDisjoint_zipAlg accL .nil (accR ∪ lvr) rl hdl hdrl hal
      (Finset.disjoint_union_left.mpr ⟨har_rl, hdlvr⟩)
    rcases ih with ⟨hpz, hdz, hsubz⟩
    simp only [pathDisjoint_node, Finset.disjoint_empty_left, true_and, Finset.empty_union,
      subtreeAnns_node]
    refine ⟨⟨hpz, hdrr, hdz, Finset.disjoint_union_left.mpr ⟨har_rr, hdrrv⟩⟩, ?_⟩
    intro x hx
    simp only [Finset.mem_union] at hx ⊢
    rcases hx with ((hx | hx) | hx) | hx
    · have := hsubz (Finset.mem_union_left _ hx); simp only [Finset.mem_union] at this; tauto
    · tauto
    · have := hsubz (Finset.mem_union_right _ hx); simp only [Finset.mem_union] at this; tauto
    · tauto
  | .node kl rkl lvl ll rvl lr, .node kr rkr lvr rl rvr rr =>
    rw [zipAlg]
    have hdl_node := hdl
    have hdr_node := hdr
    rcases hdl with ⟨hdll, hdlr, hdlvl, hdrv⟩
    rcases hdr with ⟨hdrl, hdrr, hdlvr, hdrrv⟩
    have hal_ll : Disjoint accL (subtreeAnns ll) :=
      Disjoint.mono_right (fun x hx => by simp [hx]) hal
    have hal_lr : Disjoint accL (subtreeAnns lr) :=
      Disjoint.mono_right (fun x hx => by simp [hx]) hal
    have har_rl : Disjoint accR (subtreeAnns rl) :=
      Disjoint.mono_right (fun x hx => by simp [hx]) har
    have har_rr : Disjoint accR (subtreeAnns rr) :=
      Disjoint.mono_right (fun x hx => by simp [hx]) har
    by_cases h : rkr < rkl
    · have ih := pathDisjoint_zipAlg (accL ∪ rvl) lr accR (.node kr rkr lvr rl rvr rr) hdlr
        hdr_node (Finset.disjoint_union_left.mpr ⟨hal_lr, hdrv⟩) har
      rcases ih with ⟨hpz, hdz, hsubz⟩
      simp only [h, ↓reduceIte, pathDisjoint_node, Finset.disjoint_empty_left, true_and,
        Finset.empty_union, subtreeAnns_node]
      refine ⟨⟨hdll, hpz, Finset.disjoint_union_left.mpr ⟨hal_ll, hdlvl⟩, hdz⟩, ?_⟩
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with ((hx | hx) | hx) | hx
      · tauto
      · have := hsubz (Finset.mem_union_left _ hx)
        simp only [Finset.mem_union, subtreeAnns_node] at this; tauto
      · tauto
      · have := hsubz (Finset.mem_union_right _ hx)
        simp only [Finset.mem_union, subtreeAnns_node] at this; tauto
    · have ih := pathDisjoint_zipAlg accL (.node kl rkl lvl ll rvl lr) (accR ∪ lvr) rl
        hdl_node hdrl hal (Finset.disjoint_union_left.mpr ⟨har_rl, hdlvr⟩)
      rcases ih with ⟨hpz, hdz, hsubz⟩
      simp only [h, ↓reduceIte, pathDisjoint_node, Finset.disjoint_empty_left, true_and,
        Finset.empty_union, subtreeAnns_node]
      refine ⟨⟨hpz, hdrr, hdz, Finset.disjoint_union_left.mpr ⟨har_rr, hdrrv⟩⟩, ?_⟩
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with ((hx | hx) | hx) | hx
      · have := hsubz (Finset.mem_union_left _ hx)
        simp only [Finset.mem_union, subtreeAnns_node] at this; tauto
      · tauto
      · have := hsubz (Finset.mem_union_right _ hx)
        simp only [Finset.mem_union, subtreeAnns_node] at this; tauto
      · tauto
termination_by l.size + r.size

/-- Local boundary-agreement condition required to delete node `k` without changing any
query value: at node `k`, the adjacent external-leaf annotations from `L(k)` and `R(k)` agree. -/
@[expose] def DeleteReady (e : A) (op : A → A → A) (k : K) : ZipSegTree K A → Prop
  | .nil => True
  | .node v _ lv l rv r =>
      if k < v then DeleteReady e op k l
      else if v < k then DeleteReady e op k r
      else op lv (rightmostAnn e op l) = op rv (leftmostAnn e op r)

/-- Delete key `k` from `t` by descending to `k` and calling `zipAlg`, returning
`(newTree, pushedUpAnn)` where `pushedUpAnn` is absorbed into the parent's outgoing edge. -/
@[expose] def deleteNodeAlg (e : A) (op : A → A → A) (k : K) :
    ZipSegTree K A → ZipSegTree K A × A
  | .nil => (.nil, e)
  | .node v rk lv l rv r =>
      if k < v then
        let res := deleteNodeAlg e op k l
        (.node v rk (op lv res.2) res.1 rv r, e)
      else if v < k then
        let res := deleteNodeAlg e op k r
        (.node v rk lv l (op rv res.2) res.1, e)
      else
        zipAlg e op lv l rv r

/-- Under `BSTOrdered` and `AddCommGroup`, equality of queries immediately left and right of `k`
implies `DeleteReady 0 (· + ·) k t`. -/
theorem deleteReady_add_of_querySum_eq {M : Type*} [AddCommGroup M] {t : ZipSegTree K M}
    (ho : BSTOrdered t) (k : K)
    (heq : querySum (cutLeft k) t = querySum (cutRight k) t) :
    DeleteReady 0 (· + ·) k t := by
  induction t with
  | nil => trivial
  | node v rk lv l rv r ihl ihr =>
    rw [bstOrdered_node_iff] at ho
    simp only [DeleteReady]
    by_cases hkv : k < v
    · have hcl : cutLeft k v = true := cutLeft_eq_true (le_of_lt hkv)
      have hcr : cutRight k v = true := cutRight_eq_true hkv
      simp only [querySum_node, hcl, hcr, ↓reduceIte] at heq
      have heq' : querySum (cutLeft k) l = querySum (cutRight k) l := add_left_cancel heq
      simp only [hkv, ↓reduceIte]
      exact ihl ho.1 heq'
    · by_cases hvk : v < k
      · have hcl : cutLeft k v = false := cutLeft_eq_false (not_le.mpr hvk)
        have hcr : cutRight k v = false := cutRight_eq_false (not_lt.mpr (le_of_lt hvk))
        simp only [querySum_node, hcl, hcr, Bool.false_eq_true, ↓reduceIte] at heq
        have heq' : querySum (cutLeft k) r = querySum (cutRight k) r := add_left_cancel heq
        simp only [hkv, hvk, ↓reduceIte]
        exact ihr ho.2.1 heq'
      · have hkeqv : k = v := le_antisymm (le_of_not_gt hvk) (le_of_not_gt hkv)
        subst hkeqv
        simp only [lt_irrefl, ↓reduceIte]
        have hcl : cutLeft k k = true := cutLeft_eq_true le_rfl
        have hcr : cutRight k k = false := cutRight_eq_false (lt_irrefl k)
        simp only [querySum_node, hcl, hcr, ↓reduceIte, Bool.false_eq_true] at heq
        have hql : querySum (cutLeft k) l = rightmostAnn (0 : M) (· + ·) l :=
          queryFold_eq_rightmostAnn (0 : M) (· + ·)
            (fun x hx => cutLeft_eq_false (not_le.mpr (ho.2.2.1 x hx)))
        have hqr : querySum (cutRight k) r = leftmostAnn (0 : M) (· + ·) r :=
          queryFold_eq_leftmostAnn (0 : M) (· + ·)
            (fun x hx => cutRight_eq_true (ho.2.2.2 x hx))
        rw [hql, hqr] at heq
        exact heq

/-- Under `BSTOrdered` and `PathDisjoint`, equality of `querySet` immediately left and right
of `k` implies `DeleteReady ∅ (· ∪ ·) k t`. -/
theorem deleteReady_set_of_querySet_eq {I : Type*} [DecidableEq I]
    {t : ZipSegTree K (Finset I)} (ho : BSTOrdered t) (hd : PathDisjoint t) (k : K)
    (heq : querySet (cutLeft k) t = querySet (cutRight k) t) :
    DeleteReady ∅ (· ∪ ·) k t := by
  induction t with
  | nil => trivial
  | node v rk lv l rv r ihl ihr =>
    rw [bstOrdered_node_iff] at ho
    rcases hd with ⟨hdl, hdr, hdlv, hdrv⟩
    simp only [DeleteReady]
    by_cases hkv : k < v
    · have hcl : cutLeft k v = true := cutLeft_eq_true (le_of_lt hkv)
      have hcr : cutRight k v = true := cutRight_eq_true hkv
      simp only [querySet_node, hcl, hcr, ↓reduceIte] at heq
      have hdisj1 : Disjoint lv (querySet (cutLeft k) l) :=
        Disjoint.mono_right (querySet_subset_subtreeAnns _ l) hdlv
      have hdisj2 : Disjoint lv (querySet (cutRight k) l) :=
        Disjoint.mono_right (querySet_subset_subtreeAnns _ l) hdlv
      have heq' : querySet (cutLeft k) l = querySet (cutRight k) l := by
        ext x
        have hx := congrArg (fun s => x ∈ s) heq
        simp only [Finset.mem_union] at hx
        by_cases hxlv : x ∈ lv
        · exact ⟨fun h => (Finset.disjoint_left.mp hdisj1 hxlv h).elim,
            fun h => (Finset.disjoint_left.mp hdisj2 hxlv h).elim⟩
        · simpa [hxlv] using hx
      simp only [hkv, ↓reduceIte]
      exact ihl ho.1 hdl heq'
    · by_cases hvk : v < k
      · have hcl : cutLeft k v = false := cutLeft_eq_false (not_le.mpr hvk)
        have hcr : cutRight k v = false := cutRight_eq_false (not_lt.mpr (le_of_lt hvk))
        simp only [querySet_node, hcl, hcr, Bool.false_eq_true, ↓reduceIte] at heq
        have hdisj1 : Disjoint rv (querySet (cutLeft k) r) :=
          Disjoint.mono_right (querySet_subset_subtreeAnns _ r) hdrv
        have hdisj2 : Disjoint rv (querySet (cutRight k) r) :=
          Disjoint.mono_right (querySet_subset_subtreeAnns _ r) hdrv
        have heq' : querySet (cutLeft k) r = querySet (cutRight k) r := by
          ext x
          have hx := congrArg (fun s => x ∈ s) heq
          simp only [Finset.mem_union] at hx
          by_cases hxrv : x ∈ rv
          · exact ⟨fun h => (Finset.disjoint_left.mp hdisj1 hxrv h).elim,
              fun h => (Finset.disjoint_left.mp hdisj2 hxrv h).elim⟩
          · simpa [hxrv] using hx
        simp only [hkv, hvk, ↓reduceIte]
        exact ihr ho.2.1 hdr heq'
      · have hkeqv : k = v := le_antisymm (le_of_not_gt hvk) (le_of_not_gt hkv)
        subst hkeqv
        simp only [lt_irrefl, ↓reduceIte]
        have hcl : cutLeft k k = true := cutLeft_eq_true le_rfl
        have hcr : cutRight k k = false := cutRight_eq_false (lt_irrefl k)
        simp only [querySet_node, hcl, hcr, ↓reduceIte, Bool.false_eq_true] at heq
        have hql : querySet (cutLeft k) l =
            rightmostAnn (∅ : Finset I) (· ∪ ·) l :=
          queryFold_eq_rightmostAnn (∅ : Finset I) (· ∪ ·)
            (fun x hx => cutLeft_eq_false (not_le.mpr (ho.2.2.1 x hx)))
        have hqr : querySet (cutRight k) r =
            leftmostAnn (∅ : Finset I) (· ∪ ·) r :=
          queryFold_eq_leftmostAnn (∅ : Finset I) (· ∪ ·)
            (fun x hx => cutRight_eq_true (ho.2.2.2 x hx))
        rw [hql, hqr] at heq
        exact heq

/-- `deleteNodeAlg` removes exactly key `k` from `t.entries`. -/
theorem entries_deleteNodeAlg (e : A) (op : A → A → A) (k : K) {t : ZipSegTree K A}
    (ho : BSTOrdered t) :
    (deleteNodeAlg e op k t).1.entries = t.entries.filter (fun p => p.1 ≠ k) := by
  induction t with
  | nil => simp [deleteNodeAlg]
  | node v rk lv l rv r ihl ihr =>
    rw [bstOrdered_node_iff] at ho
    simp only [deleteNodeAlg]
    by_cases hkv : k < v
    · simp only [hkv, ↓reduceIte, entries_node, ihl ho.1]
      ext ⟨x, rx⟩
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨hx, hne⟩ | hx)
        · exact ⟨Or.inl ⟨rfl, rfl⟩, ne_of_gt hkv⟩
        · exact ⟨Or.inr (Or.inl hx), hne⟩
        · have hlt : k < x := lt_trans hkv (ho.2.2.2 x (mem_keys_iff_exists_entry.mpr ⟨rx, hx⟩))
          exact ⟨Or.inr (Or.inr hx), ne_of_gt hlt⟩
      · rintro ⟨(⟨rfl, rfl⟩ | hx | hx), hne⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨hx, hne⟩)
        · exact Or.inr (Or.inr hx)
    · by_cases hvk : v < k
      · simp only [hkv, hvk, ↓reduceIte, entries_node, ihr ho.2.1]
        ext ⟨x, rx⟩
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Prod.mk.injEq]
        constructor
        · rintro (⟨rfl, rfl⟩ | hx | ⟨hx, hne⟩)
          · exact ⟨Or.inl ⟨rfl, rfl⟩, ne_of_lt hvk⟩
          · have hlt : x < k := lt_trans (ho.2.2.1 x (mem_keys_iff_exists_entry.mpr ⟨rx, hx⟩)) hvk
            exact ⟨Or.inr (Or.inl hx), ne_of_lt hlt⟩
          · exact ⟨Or.inr (Or.inr hx), hne⟩
        · rintro ⟨(⟨rfl, rfl⟩ | hx | hx), hne⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl hx)
          · exact Or.inr (Or.inr ⟨hx, hne⟩)
      · have hkeqv : k = v := le_antisymm (le_of_not_gt hvk) (le_of_not_gt hkv)
        subst hkeqv
        simp only [lt_irrefl, ↓reduceIte, entries_zipAlg]
        ext ⟨x, rx⟩
        simp only [Finset.mem_union, Finset.mem_filter, entries_node, Finset.mem_insert,
          Prod.mk.injEq]
        constructor
        · rintro (hx | hx)
          · exact ⟨Or.inr (Or.inl hx),
              ne_of_lt (ho.2.2.1 x (mem_keys_iff_exists_entry.mpr ⟨rx, hx⟩))⟩
          · exact ⟨Or.inr (Or.inr hx),
              ne_of_gt (ho.2.2.2 x (mem_keys_iff_exists_entry.mpr ⟨rx, hx⟩))⟩
        · rintro ⟨(⟨rfl, rfl⟩ | hx | hx), hne⟩
          · exact (hne rfl).elim
          · exact Or.inl hx
          · exact Or.inr hx

/-- `deleteNodeAlg` removes `k` from `t.keys`. -/
theorem keys_deleteNodeAlg (e : A) (op : A → A → A) (k : K) {t : ZipSegTree K A}
    (ho : BSTOrdered t) :
    (deleteNodeAlg e op k t).1.keys = t.keys.erase k := by
  rw [keys_eq_image_fst, entries_deleteNodeAlg e op k ho]
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_erase, mem_keys_iff_exists_entry]
  constructor
  · rintro ⟨⟨y, ry⟩, ⟨hmem, hne⟩, rfl⟩
    exact ⟨hne, ry, hmem⟩
  · rintro ⟨hne, ry, hmem⟩
    exact ⟨(x, ry), ⟨hmem, hne⟩, rfl⟩

/-- `deleteNodeAlg` preserves `BSTOrdered`. -/
theorem bstOrdered_deleteNodeAlg (e : A) (op : A → A → A) (k : K) {t : ZipSegTree K A}
    (ho : BSTOrdered t) :
    BSTOrdered (deleteNodeAlg e op k t).1 := by
  induction t with
  | nil => simp [deleteNodeAlg]
  | node v rk lv l rv r ihl ihr =>
    rw [bstOrdered_node_iff] at ho
    simp only [deleteNodeAlg]
    by_cases hkv : k < v
    · simp only [hkv, ↓reduceIte, bstOrdered_node_iff]
      refine ⟨ihl ho.1, ho.2.1, fun x hx => ?_, ho.2.2.2⟩
      rw [keys_deleteNodeAlg e op k ho.1] at hx
      exact ho.2.2.1 x (Finset.mem_of_mem_erase hx)
    · by_cases hvk : v < k
      · simp only [hkv, hvk, ↓reduceIte, bstOrdered_node_iff]
        refine ⟨ho.1, ihr ho.2.1, ho.2.2.1, fun x hx => ?_⟩
        rw [keys_deleteNodeAlg e op k ho.2.1] at hx
        exact ho.2.2.2 x (Finset.mem_of_mem_erase hx)
      · simp only [hkv, hvk, ↓reduceIte]
        exact bstOrdered_zipAlg e op lv l rv r ho.1 ho.2.1
          (fun x hx y hy => lt_trans (ho.2.2.1 x hx) (ho.2.2.2 y hy))

/-- `deleteNodeAlg` preserves `ZipRankValid`. -/
theorem zipRankValid_deleteNodeAlg (e : A) (op : A → A → A) (k : K) {t : ZipSegTree K A}
    (ho : BSTOrdered t) (hz : ZipRankValid t) :
    ZipRankValid (deleteNodeAlg e op k t).1 := by
  induction t with
  | nil => simp [deleteNodeAlg]
  | node v rk lv l rv r ihl ihr =>
    rw [bstOrdered_node_iff] at ho
    rcases hz with ⟨hzl, hzr, harl, harr⟩
    simp only [deleteNodeAlg]
    by_cases hkv : k < v
    · simp only [hkv, ↓reduceIte, zipRankValid_node]
      refine ⟨ihl ho.1 hzl, hzr, ?_, harr⟩
      rw [allRanks_iff_entries, entries_deleteNodeAlg e op k ho.1]
      intro p hp
      exact allRanks_iff_entries.mp harl p (Finset.mem_filter.mp hp).1
    · by_cases hvk : v < k
      · simp only [hkv, hvk, ↓reduceIte, zipRankValid_node]
        refine ⟨hzl, ihr ho.2.1 hzr, harl, ?_⟩
        rw [allRanks_iff_entries, entries_deleteNodeAlg e op k ho.2.1]
        intro p hp
        exact allRanks_iff_entries.mp harr p (Finset.mem_filter.mp hp).1
      · simp only [hkv, hvk, ↓reduceIte]
        exact zipRankValid_zipAlg e op lv l rv r hzl hzr

/-- **Node Deletion Query-Preservation Theorem**: deleting `k` via `deleteNodeAlg` preserves
every Dedekind-cut query up to the returned `pushedUpAnn` (which equals `e` whenever `t`'s
leftmost leaf carries `e` or `t` does not become empty). -/
theorem queryFold_deleteNodeAlg (e : A) (op : A → A → A)
    (hassoc : ∀ x y z, op (op x y) z = op x (op y z))
    (hlid : ∀ x, op e x = x)
    (k : K) {t : ZipSegTree K A} (ho : BSTOrdered t) (hready : DeleteReady e op k t)
    {c : K → Bool} (hc : IsCut c) :
    let res := deleteNodeAlg e op k t
    op res.2 (queryFold e op c res.1) = queryFold e op c t := by
  induction t with
  | nil => simp [deleteNodeAlg, hlid]
  | node v rk lv l rv r ihl ihr =>
    rw [bstOrdered_node_iff] at ho
    simp only [DeleteReady] at hready
    simp only [deleteNodeAlg]
    by_cases hkv : k < v
    · simp only [hkv, ↓reduceIte] at hready ⊢
      rw [hlid]
      by_cases hcv : c v = true
      · simp only [queryFold_node, hcv, ↓reduceIte, hassoc, ihl ho.1 hready]
      · have hcvf : c v = false := Bool.eq_false_iff.mpr hcv
        simp only [queryFold_node, hcvf, Bool.false_eq_true, ↓reduceIte]
    · by_cases hvk : v < k
      · simp only [hkv, hvk, ↓reduceIte] at hready ⊢
        rw [hlid]
        by_cases hcv : c v = true
        · simp only [queryFold_node, hcv, ↓reduceIte]
        · have hcvf : c v = false := Bool.eq_false_iff.mpr hcv
          simp only [queryFold_node, hcvf, Bool.false_eq_true, ↓reduceIte, hassoc,
            ihr ho.2.1 hready]
      · have hkeqv : k = v := le_antisymm (le_of_not_gt hvk) (le_of_not_gt hkv)
        subst hkeqv
        simp only [lt_irrefl, ↓reduceIte] at hready ⊢
        have hzq := queryFold_zipAlg e op hassoc hlid k lv l rv r ho.2.2.1 ho.2.2.2 hready hc
        cases hck : c k
        · simpa [queryFold_node, hck] using hzq.2 hck
        · simpa [queryFold_node, hck] using hzq.1 hck

/-- If `leftmostAnn e op t = e` (all active intervals are bounded), the pushed-up annotation
returned by `deleteNodeAlg` is `e`, so `(deleteNodeAlg e op k t).1` preserves every cut query
verbatim. -/
theorem deleteNodeAlg_snd_eq_of_leftmostAnn (e : A) (op : A → A → A)
    (hrid : ∀ x, op x e = x) (k : K)
    {t : ZipSegTree K A} (hleft : leftmostAnn e op t = e) :
    (deleteNodeAlg e op k t).2 = e := by
  cases t with
  | nil => rfl
  | node v rk lv l rv r =>
    simp only [deleteNodeAlg]
    split_ifs
    · rfl
    · rfl
    · cases l <;> cases r
      · simp only [leftmostAnn_node, leftmostAnn_nil, hrid] at hleft
        simpa [zipAlg] using hleft
      · exact zipAlg_snd_eq_of_nonempty e op lv rv (Or.inr (by simp))
      · exact zipAlg_snd_eq_of_nonempty e op lv rv (Or.inl (by simp))
      · exact zipAlg_snd_eq_of_nonempty e op lv rv (Or.inl (by simp))

/-- `deleteNodeAlg` preserves `PathDisjoint` and `subtreeAnns` inclusion for `Finset I`. -/
theorem pathDisjoint_deleteNodeAlg {I : Type*} [DecidableEq I] (k : K)
    {t : ZipSegTree K (Finset I)} (hd : PathDisjoint t) :
    let res := deleteNodeAlg ∅ (· ∪ ·) k t
    PathDisjoint res.1 ∧ Disjoint res.2 (subtreeAnns res.1) ∧
    res.2 ∪ subtreeAnns res.1 ⊆ subtreeAnns t := by
  induction t with
  | nil => simp [deleteNodeAlg]
  | node v rk lv l rv r ihl ihr =>
    rcases hd with ⟨hdl, hdr, hdlv, hdrv⟩
    simp only [deleteNodeAlg]
    by_cases hkv : k < v
    · have ih := ihl hdl
      rcases ih with ⟨hp, hda, hsub⟩
      simp only [hkv, ↓reduceIte, pathDisjoint_node, Finset.disjoint_empty_left, true_and,
        Finset.empty_union, subtreeAnns_node]
      have hdlv' : Disjoint lv (subtreeAnns (deleteNodeAlg ∅ (· ∪ ·) k l).1) :=
        Disjoint.mono_right (fun x hx => hsub (Finset.mem_union_right _ hx)) hdlv
      refine ⟨⟨hp, hdr, Finset.disjoint_union_left.mpr ⟨hdlv', hda⟩, hdrv⟩, ?_⟩
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with ((hx | hx) | hx) | hx
      · rcases hx with hx | hx
        · exact Or.inl (Or.inl (Or.inl hx))
        · exact Or.inl (Or.inr (hsub (Finset.mem_union_left _ hx)))
      · exact Or.inl (Or.inl (Or.inr hx))
      · exact Or.inl (Or.inr (hsub (Finset.mem_union_right _ hx)))
      · exact Or.inr hx
    · by_cases hvk : v < k
      · have ih := ihr hdr
        rcases ih with ⟨hp, hda, hsub⟩
        simp only [hkv, hvk, ↓reduceIte, pathDisjoint_node, Finset.disjoint_empty_left, true_and,
          Finset.empty_union, subtreeAnns_node]
        have hdrv' : Disjoint rv (subtreeAnns (deleteNodeAlg ∅ (· ∪ ·) k r).1) :=
          Disjoint.mono_right (fun x hx => hsub (Finset.mem_union_right _ hx)) hdrv
        refine ⟨⟨hdl, hp, hdlv, Finset.disjoint_union_left.mpr ⟨hdrv', hda⟩⟩, ?_⟩
        intro x hx
        simp only [Finset.mem_union] at hx ⊢
        rcases hx with ((hx | hx) | hx) | hx
        · exact Or.inl (Or.inl (Or.inl hx))
        · rcases hx with hx | hx
          · exact Or.inl (Or.inl (Or.inr hx))
          · exact Or.inr (hsub (Finset.mem_union_left _ hx))
        · exact Or.inl (Or.inr hx)
        · exact Or.inr (hsub (Finset.mem_union_right _ hx))
      · simp only [hkv, hvk, ↓reduceIte]
        exact pathDisjoint_zipAlg lv l rv r hdl hdr hdlv hdrv

end ZipOrdered

/-! ## Formalization Note Counterexamples for Algorithm 2 -/

/-- **Formalization Note Counterexample 2 (`main.tex:720-727`, `736-744`, Algorithm 2)**:
Clearing the incoming edge from `P(n)` to `n` on the first iteration without adding `S(P(n)→n)`
to `collected_l`/`collected_r` destroys `{0}` on `P(5)→5` when deleting `n = 5`, whereas
repaired `deleteNodeAlg` preserves `{0}`. -/
theorem alg2_literal_parent_edge_loss :
    let tBefore : ZipSegTree ℤ (Finset ℕ) :=
      .node 1 3 ∅ .nil {0} (.node 5 2 ∅ (.node 3 1 ∅ .nil ∅ .nil) ∅ .nil)
    let tLitAfter : ZipSegTree ℤ (Finset ℕ) :=
      .node 1 3 ∅ .nil ∅ (.node 3 1 ∅ .nil ∅ .nil)
    let tRepAfter := (deleteNodeAlg ∅ (· ∪ ·) (5 : ℤ) tBefore).1
    BSTOrdered tBefore ∧ ZipRankValid tBefore ∧ PathDisjoint tBefore ∧
    querySet (cutRight (2 : ℤ)) tBefore = {0} ∧
    querySet (cutRight (2 : ℤ)) tLitAfter = ∅ ∧
    querySet (cutRight (2 : ℤ)) tRepAfter = {0} := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [bstOrdered_node_iff, keys_node]
  · simp [zipRankValid_node, allRanks_node]
  · simp [pathDisjoint_node, subtreeAnns_node]
  · decide
  · decide
  · have h1 : cutRight (2 : ℤ) 1 = false := cutRight_eq_false (by omega)
    have h2 : cutRight (2 : ℤ) 3 = true := cutRight_eq_true (by omega)
    simp [deleteNodeAlg, zipAlg, h1, h2]

/-- **Formalization Note Counterexample 3 (`main.tex:729-730`, `806-809`, Algorithm 2)**:
Leaving the final bottom leaf edge `R→(2)` empty when zipping out root `3` (which carries `{0}`
on both `L→(3)` and `R→(3)`) drops `{0}` on `(2, 5)`, whereas repaired `deleteNodeAlg` pushes
`{0}` onto `R→(2)` and preserves `{0}`. -/
theorem alg2_literal_bottom_leaf_loss :
    let tBefore : ZipSegTree ℤ (Finset ℕ) :=
      .node 3 3 {0} (.node 2 1 ∅ .nil ∅ .nil) {0} (.node 5 2 ∅ .nil ∅ .nil)
    let tLitAfter : ZipSegTree ℤ (Finset ℕ) :=
      .node 5 2 ∅ (.node 2 1 {0} .nil ∅ .nil) {0} .nil
    let tRepAfter := (deleteNodeAlg ∅ (· ∪ ·) (3 : ℤ) tBefore).1
    BSTOrdered tBefore ∧ ZipRankValid tBefore ∧ PathDisjoint tBefore ∧
    DeleteReady ∅ (· ∪ ·) (3 : ℤ) tBefore ∧
    querySet (cutRight (3 : ℤ)) tBefore = {0} ∧
    querySet (cutRight (3 : ℤ)) tLitAfter = ∅ ∧
    querySet (cutRight (3 : ℤ)) tRepAfter = {0} := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [bstOrdered_node_iff, keys_node]
  · simp [zipRankValid_node, allRanks_node]
  · simp [pathDisjoint_node, subtreeAnns_node]
  · simp [DeleteReady]
  · decide
  · decide
  · have h1 : cutRight (3 : ℤ) 5 = true := cutRight_eq_true (by omega)
    have h2 : cutRight (3 : ℤ) 2 = false := cutRight_eq_false (by omega)
    simp [deleteNodeAlg, zipAlg, h1, h2]

/-- **Formalization Note Counterexample 4 (`main.tex:770` prose vs `main.tex:719` pseudocode)**:
Selecting the node of *smaller* rank during zipping (as written in prose at `main.tex:770`)
places rank `1` above rank `2`, violating `MaxHeapValid` (`main.tex:568`), whereas Algorithm 2
line 719 (`rank(l) > rank(r)`) preserves `ZipRankValid` and `MaxHeapValid`. -/
theorem alg2_smaller_rank_violates_maxHeap :
    let l : ZipSegTree ℤ Unit := .node 2 1 () .nil () .nil
    let r : ZipSegTree ℤ Unit := .node 5 2 () .nil () .nil
    let tSmaller : ZipSegTree ℤ Unit := .node 2 1 () .nil () r
    let tLarger := (zipAlg () (fun _ _ => ()) () l () r).1
    MaxHeapValid l ∧ MaxHeapValid r ∧
    ¬ MaxHeapValid tSmaller ∧
    ZipRankValid tLarger ∧ MaxHeapValid tLarger := by
  dsimp only
  refine ⟨by simp [maxHeapValid_node],
    by simp [maxHeapValid_node], ?_, ?_, ?_⟩
  · simp [maxHeapValid_node, allRanks_node]
  · simp [zipAlg, zipRankValid_node, allRanks_node]
  · simp [zipAlg, maxHeapValid_node, allRanks_node]

end ZipSegTree

end Papers.arxiv_2004_03206
