module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.LinearMinMergeScan
import Mathlib.Tactic.Linarith

/-!
# Edge-Table Invariant and Pure Corridor Decomposition

This module isolates the ascending-edge table invariant (`EdgeInv`, `EdgeExtends`) and the pure
corridor decomposition (`corridorTris`, `bichrom_corridors_summary`) used by `mergeConvexHullsM`.

## Main definitions
* `sortTriple`, `isMonoEdge`, `isMonoTri`: triple normalization and monochromatic predicates.
* `EdgeInv`, `EdgeExtends`: invariants and monotonicity of the ascending-edge table.
* `corridorTris`: pure deterministic corridor trajectory from a bichromatic bridge `(u, v)`.

## Main results
* `EdgeInv.addAscEdge_spec`, `EdgeInv.setAscTri_spec`: table update preservation lemmas.
* `bichrom_corridors_summary`: every bichromatic triangle of `T_true` appears in some corridor,
  total emitted triangles are `≤ T_true.numTris`, and all allocated bichromatic edges are `Nodup`.
-/

namespace Papers.arxiv_2007_08123

public section

/-- Sorted 3-tuple `(a, m, b)` (`a < m < b`) of a cyclic CCW triple `(u, v, w)`. -/
@[expose] def sortTriple (u v w : ℕ) : ℕ × ℕ × ℕ :=
  if u < v ∧ v < w then (u, v, w)
  else if v < w ∧ w < u then (v, w, u)
  else (w, u, v)

/-- Case formula for `sortTriple u v w`. -/
theorem sortTriple_eq (u v w : ℕ) :
    sortTriple u v w =
      if u < v ∧ v < w then (u, v, w) else if v < w ∧ w < u then (v, w, u) else (w, u, v) := rfl

/-- Predicate that both endpoints of `(l, r)` lie on the same side of the partition `inP1`. -/
@[expose] def isMonoEdge (inP1 : ℕ → Prop) (l r : ℕ) : Prop :=
  (inP1 l ∧ inP1 r) ∨ (¬ inP1 l ∧ ¬ inP1 r)

/-- Predicate that all three vertices of `(l, m, r)` lie on the same side of `inP1`. -/
@[expose] def isMonoTri (inP1 : ℕ → Prop) (l m r : ℕ) : Prop :=
  (inP1 l ∧ inP1 m ∧ inP1 r) ∨ (¬ inP1 l ∧ ¬ inP1 m ∧ ¬ inP1 r)

/-- Structural invariant on the ascending-edge table `(edgeL, edgeR, apex, leftE, rightE)` of a
`MergeState` tracking visited bichromatic triangles `Vis` and allocated bichromatic edges
`BichSeen`. -/
structure EdgeInv (n : ℕ) (inP1 : ℕ → Prop) (T_true : ArcTri)
    (Vis : List (ℕ × ℕ × ℕ)) (BichSeen : List (ℕ × ℕ)) (st : MergeState) : Prop where
  /-- `edgeR` matches `edgeL` in size. -/
  szR : st.edgeR.size = st.edgeL.size
  /-- `apex` matches `edgeL` in size. -/
  szA : st.apex.size = st.edgeL.size
  /-- `leftE` matches `edgeL` in size. -/
  szL : st.leftE.size = st.edgeL.size
  /-- `rightE` matches `edgeL` in size. -/
  szRt : st.rightE.size = st.edgeL.size
  /-- Distinct ascending-edge IDs have distinct endpoint pairs. -/
  uniq : ∀ e₁ < st.edgeL.size, ∀ e₂ < st.edgeL.size,
    st.edgeL[e₁]! = st.edgeL[e₂]! → st.edgeR[e₁]! = st.edgeR[e₂]! → e₁ = e₂
  /-- Every ascending edge satisfies `edgeL[e] < edgeR[e] < n`. -/
  bounds : ∀ e < st.edgeL.size, st.edgeL[e]! < st.edgeR[e]! ∧ st.edgeR[e]! < n
  /-- Every ascending edge is either monochromatic or recorded in `BichSeen`. -/
  edge_src : ∀ e < st.edgeL.size,
    isMonoEdge inP1 st.edgeL[e]! st.edgeR[e]! ∨ (st.edgeL[e]!, st.edgeR[e]!) ∈ BichSeen
  /-- Every visited triangle's outer chord `(a, b)` is either monochromatic or in `BichSeen`. -/
  vis_edges : ∀ a m b, (a, m, b) ∈ Vis → isMonoEdge inP1 a b ∨ (a, b) ∈ BichSeen
  /-- Every monochromatic or visited true triangle on `(edgeL[e], edgeR[e])` has valid `apex`,
  `leftE`, and `rightE` entries. -/
  tri_ok : ∀ e < st.edgeL.size, ∀ m, T_true.HasTri st.edgeL[e]! m st.edgeR[e]! →
    (isMonoTri inP1 st.edgeL[e]! m st.edgeR[e]! ∨ (st.edgeL[e]!, m, st.edgeR[e]!) ∈ Vis) →
    st.apex[e]! = some m ∧
    st.leftE[e]! < st.edgeL.size ∧ st.edgeL[st.leftE[e]!]! = st.edgeL[e]! ∧
    st.edgeR[st.leftE[e]!]! = m ∧
    st.rightE[e]! < st.edgeL.size ∧ st.edgeL[st.rightE[e]!]! = m ∧
    st.edgeR[st.rightE[e]!]! = st.edgeR[e]!

/-- Monotonicity of the ascending-edge endpoint tables `(edgeL, edgeR)` across merge steps. -/
@[expose] def EdgeExtends (st st' : MergeState) : Prop :=
  st.edgeL.size ≤ st'.edgeL.size ∧
  ∀ e < st.edgeL.size, st'.edgeL[e]! = st.edgeL[e]! ∧ st'.edgeR[e]! = st.edgeR[e]!

theorem EdgeExtends.refl (st : MergeState) : EdgeExtends st st :=
  ⟨le_rfl, fun _ _ ↦ ⟨rfl, rfl⟩⟩

theorem EdgeExtends.trans {s1 s2 s3 : MergeState}
    (h12 : EdgeExtends s1 s2) (h23 : EdgeExtends s2 s3) : EdgeExtends s1 s3 :=
  ⟨le_trans h12.1 h23.1, fun e he ↦
    ⟨(h23.2 e (lt_of_lt_of_le he h12.1)).1.trans (h12.2 e he).1,
     (h23.2 e (lt_of_lt_of_le he h12.1)).2.trans (h12.2 e he).2⟩⟩

theorem tri_apex_unique {k : ℕ} :
    ∀ {t : ArcTri} {l r a m₁ m₂ b : ℕ}, t.Valid k l r →
      t.HasTri a m₁ b → t.HasTri a m₂ b → m₁ = m₂ := by
  intro t
  induction t with
  | edge _ _ => intro _ _ _ _ _ _ _ h; exact h.elim
  | tri l' m' r' L R ihL ihR =>
    intro l r a m₁ m₂ b hv ht1 ht2
    rcases hv with ⟨rfl, rfl, hlm, hmr, _, hvL, hvR⟩
    rcases ht1 with ⟨rfl, rfl, rfl⟩ | hL1 | hR1 <;>
      rcases ht2 with ⟨h1, h2, h3⟩ | hL2 | hR2
    · exact h2.symm
    · have := ArcTri.hasTri_bounds hvL hL2; omega
    · have := ArcTri.hasTri_bounds hvR hR2; omega
    · have := ArcTri.hasTri_bounds hvL hL1; omega
    · exact ihL hvL hL1 hL2
    · have := ArcTri.hasTri_bounds hvL hL1; have := ArcTri.hasTri_bounds hvR hR2; omega
    · have := ArcTri.hasTri_bounds hvR hR1; omega
    · have := ArcTri.hasTri_bounds hvR hR1; have := ArcTri.hasTri_bounds hvL hL2; omega
    · exact ihR hvR hR1 hR2

theorem EdgeInv.of_same_edges {n : ℕ} {inP1 : ℕ → Prop} {T_true : ArcTri}
    {Vis : List (ℕ × ℕ × ℕ)} {BichSeen : List (ℕ × ℕ)} {st st' : MergeState}
    (he : EdgeInv n inP1 T_true Vis BichSeen st)
    (h1 : st'.edgeL = st.edgeL) (h2 : st'.edgeR = st.edgeR) (h3 : st'.apex = st.apex)
    (h4 : st'.leftE = st.leftE) (h5 : st'.rightE = st.rightE) :
    EdgeInv n inP1 T_true Vis BichSeen st' := by
  refine ⟨by rw [h1, h2]; exact he.szR, by rw [h1, h3]; exact he.szA,
    by rw [h1, h4]; exact he.szL, by rw [h1, h5]; exact he.szRt,
    by simpa [h1, h2] using he.uniq, by simpa [h1, h2] using he.bounds,
    by simpa [h1, h2] using he.edge_src, he.vis_edges,
    by simpa [h1, h2, h3, h4, h5] using he.tri_ok⟩

theorem EdgeInv.addAscEdge_spec {n : ℕ} {inP1 : ℕ → Prop} {T_true : ArcTri}
    {Vis : List (ℕ × ℕ × ℕ)} {BichSeen : List (ℕ × ℕ)} {st : MergeState}
    (he : EdgeInv n inP1 T_true Vis BichSeen st) {l r : ℕ}
    (hlr : l < r) (hrn : r < n) (hbich : ¬ isMonoEdge inP1 l r)
    (hfresh : (l, r) ∉ BichSeen) :
    let res := addAscEdge st l r
    let st' := res.1
    let eNew := res.2
    EdgeInv n inP1 T_true Vis ((l, r) :: BichSeen) st' ∧
    EdgeExtends st st' ∧
    eNew = st.edgeL.size ∧ eNew < st'.edgeL.size ∧
    st'.edgeL[eNew]! = l ∧ st'.edgeR[eNew]! = r ∧
    st'.head = st.head ∧ st'.next = st.next := by
  dsimp only [addAscEdge_eq, EdgeExtends]
  have hsz : (st.edgeL.push l).size = st.edgeL.size + 1 := Array.size_push ..
  have hszR := he.szR
  have hszA := he.szA
  have hszL := he.szL
  have hszRt := he.szRt
  refine ⟨⟨by simp [hszR], by simp [hszA], by simp [hszL], by simp [hszRt],
    ?_, ?_, ?_, ?_, ?_⟩,
    ⟨by omega, fun e hlt ↦ ⟨array_push_lt _ _ hlt, array_push_lt _ _ (by omega)⟩⟩,
    rfl, by omega, array_push_eq _ _, by rw [← hszR]; exact array_push_eq _ _, rfl, rfl⟩
  · intro e₁ h1 e₂ h2 hL hR
    dsimp only at h1 h2 hL hR
    by_cases c1 : e₁ < st.edgeL.size <;> by_cases c2 : e₂ < st.edgeL.size
    · rw [array_push_lt _ _ c1, array_push_lt _ _ c2] at hL
      rw [array_push_lt _ _ (by omega), array_push_lt _ _ (by omega)] at hR
      exact he.uniq e₁ c1 e₂ c2 hL hR
    · have he2 : e₂ = st.edgeL.size := by omega
      subst he2
      rw [array_push_lt _ _ c1, array_push_eq] at hL
      rw [array_push_lt _ _ (by omega), ← hszR, array_push_eq] at hR
      rcases he.edge_src e₁ c1 with hm | hb
      · rw [hL, hR] at hm; exact (hbich hm).elim
      · rw [hL, hR] at hb; exact (hfresh hb).elim
    · have he1 : e₁ = st.edgeL.size := by omega
      subst he1
      rw [array_push_eq, array_push_lt _ _ c2] at hL
      rw [← hszR, array_push_eq, array_push_lt _ _ (by omega)] at hR
      rcases he.edge_src e₂ c2 with hm | hb
      · rw [← hL, ← hR] at hm; exact (hbich hm).elim
      · rw [← hL, ← hR] at hb; exact (hfresh hb).elim
    · omega
  · intro e hlt
    dsimp only at hlt ⊢
    by_cases c : e < st.edgeL.size
    · rw [array_push_lt _ _ c, array_push_lt _ _ (by omega)]; exact he.bounds e c
    · have heq : e = st.edgeL.size := by omega
      subst heq; rw [array_push_eq, ← hszR, array_push_eq]; exact ⟨hlr, hrn⟩
  · intro e hlt
    dsimp only at hlt ⊢
    by_cases c : e < st.edgeL.size
    · rw [array_push_lt _ _ c, array_push_lt _ _ (by omega)]
      rcases he.edge_src e c with hm | hb
      · exact Or.inl hm
      · exact Or.inr (List.mem_cons_of_mem _ hb)
    · have heq : e = st.edgeL.size := by omega
      subst heq; rw [array_push_eq, ← hszR, array_push_eq]; exact Or.inr (List.mem_cons_self ..)
  · intro a m b hv
    rcases he.vis_edges a m b hv with hm | hb
    · exact Or.inl hm
    · exact Or.inr (List.mem_cons_of_mem _ hb)
  · intro e hlt m htri hreq
    dsimp only at hlt htri hreq ⊢
    by_cases c : e < st.edgeL.size
    · rw [array_push_lt st.edgeL l c, array_push_lt st.edgeR r (by omega)] at htri hreq
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := he.tri_ok e c m htri hreq
      refine ⟨by rw [array_push_lt st.apex none (by omega)]; exact h1,
        by rw [array_push_lt st.leftE 0 (by omega)]; omega,
        by rw [array_push_lt st.leftE 0 (by omega), array_push_lt st.edgeL l h2,
            array_push_lt st.edgeL l c]; exact h3,
        by rw [array_push_lt st.leftE 0 (by omega), array_push_lt st.edgeR r (by omega)]; exact h4,
        by rw [array_push_lt st.rightE 0 (by omega)]; omega,
        by rw [array_push_lt st.rightE 0 (by omega), array_push_lt st.edgeL l h5]; exact h6,
        by rw [array_push_lt st.rightE 0 (by omega), array_push_lt st.edgeR r (by omega),
            array_push_lt st.edgeR r (by omega)]; exact h7⟩
    · have heq : e = st.edgeL.size := by omega
      subst heq; rw [array_push_eq, ← hszR, array_push_eq] at hreq
      rcases hreq with hm | hv
      · exfalso; apply hbich
        rcases hm with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩
        · exact Or.inl ⟨h1, h3⟩
        · exact Or.inr ⟨h1, h3⟩
      · exact False.elim ((he.vis_edges l m r hv).elim hbich hfresh)

theorem EdgeInv.setAscTri_spec {n : ℕ} {inP1 : ℕ → Prop} {T_true : ArcTri}
    (hvT : T_true.Valid n 0 (n - 1))
    {Vis : List (ℕ × ℕ × ℕ)} {BichSeen : List (ℕ × ℕ)} {st : MergeState}
    (he : EdgeInv n inP1 T_true Vis BichSeen st)
    {eOut mOut eL eR : ℕ}
    (heOut : eOut < st.edgeL.size) (heL : eL < st.edgeL.size) (heR : eR < st.edgeL.size)
    (htri : T_true.HasTri st.edgeL[eOut]! mOut st.edgeR[eOut]!)
    (hl1 : st.edgeL[eL]! = st.edgeL[eOut]!) (hl2 : st.edgeR[eL]! = mOut)
    (hr1 : st.edgeL[eR]! = mOut) (hr2 : st.edgeR[eR]! = st.edgeR[eOut]!) :
    let st' := setAscTri st eOut mOut eL eR
    EdgeInv n inP1 T_true ((st.edgeL[eOut]!, mOut, st.edgeR[eOut]!) :: Vis) BichSeen st' ∧
    EdgeExtends st st' ∧
    st'.head = st.head ∧ st'.next = st.next ∧
    st'.edgeL = st.edgeL ∧ st'.edgeR = st.edgeR := by
  dsimp only [setAscTri_eq, EdgeExtends]
  have hszA := he.szA
  have hszL := he.szL
  have hszRt := he.szRt
  refine ⟨⟨he.szR, by simp [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hszA],
    by simp [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hszL],
    by simp [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hszRt],
    he.uniq, he.bounds, he.edge_src, ?_, ?_⟩,
    EdgeExtends.refl st, rfl, rfl, rfl, rfl⟩
  · intro a m b hv
    rcases List.mem_cons.mp hv with heq | hv'
    · simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩; exact he.edge_src eOut heOut
    · exact he.vis_edges a m b hv'
  · intro e hlt m ht hreq
    by_cases hee : e = eOut
    · subst hee
      have hm_eq : m = mOut := tri_apex_unique hvT ht htri
      subst hm_eq
      rw [array_set!_eq _ _ _ (by omega), array_set!_eq _ _ _ (by omega),
        array_set!_eq _ _ _ (by omega)]
      exact ⟨rfl, heL, hl1, hl2, heR, hr1, hr2⟩
    · have hne : eOut ≠ e := Ne.symm hee
      rw [array_set!_ne _ _ _ _ hne, array_set!_ne _ _ _ _ hne, array_set!_ne _ _ _ _ hne]
      rcases hreq with hm | hv
      · exact he.tri_ok e hlt m ht (Or.inl hm)
      · rcases List.mem_cons.mp hv with heq_t | hv'
        · simp only [Prod.mk.injEq] at heq_t
          exact (hee (he.uniq e hlt eOut heOut heq_t.1 heq_t.2.2)).elim
        · exact he.tri_ok e hlt m ht (Or.inr hv')

/-- Pure deterministic corridor trajectory starting at bichromatic bridge `(u, v)` of `T_true`. -/
@[expose] noncomputable def corridorTris {H : Array Point2D} (hH : IsLowerLeftConvexChain H.toList)
    {T_true : ArcTri} (hvT : T_true.Valid H.size 0 (H.size - 1)) (hlcT : T_true.LocallyConvex H)
    (inP1 : ℕ → Prop) [DecidablePred inP1] :
    ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ) × List (ℕ × ℕ)
  | 0, _, _ => ([], [])
  | fuel + 1, u, v =>
      @dite _ (u < H.size ∧ v < H.size ∧ u ≠ v ∧ T_true.HasUndirEdge u v ∧
          ccwRank H.size u v < H.size - 1) (Classical.propDecidable _)
        (fun h ↦
          let w := Classical.choose
            (true_left_tri_of_bridge hH hvT hlcT h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
          let tri := sortTriple u v w
          let next := if inP1 w then (w, v) else (u, w)
          let (ts, es) := corridorTris hH hvT hlcT inP1 fuel next.1 next.2
          (tri :: ts, (min next.1 next.2, max next.1 next.2) :: es))
        (fun _ ↦ ([], []))

/-- `corridorTris` with zero fuel returns `([], [])`. -/
theorem corridorTris_zero {H : Array Point2D} (hH : IsLowerLeftConvexChain H.toList)
    {T_true : ArcTri} (hvT : T_true.Valid H.size 0 (H.size - 1)) (hlcT : T_true.LocallyConvex H)
    (inP1 : ℕ → Prop) [DecidablePred inP1] (u v : ℕ) :
    corridorTris hH hvT hlcT inP1 0 u v = ([], []) := rfl

/-- One step of `corridorTris` at `fuel + 1`. -/
theorem corridorTris_succ {H : Array Point2D} (hH : IsLowerLeftConvexChain H.toList)
    {T_true : ArcTri} (hvT : T_true.Valid H.size 0 (H.size - 1)) (hlcT : T_true.LocallyConvex H)
    (inP1 : ℕ → Prop) [DecidablePred inP1] (fuel u v : ℕ) :
    corridorTris hH hvT hlcT inP1 (fuel + 1) u v =
      @dite _ (u < H.size ∧ v < H.size ∧ u ≠ v ∧ T_true.HasUndirEdge u v ∧
          ccwRank H.size u v < H.size - 1) (Classical.propDecidable _)
        (fun h ↦
          let w := Classical.choose
            (true_left_tri_of_bridge hH hvT hlcT h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
          let tri := sortTriple u v w
          let next := if inP1 w then (w, v) else (u, w)
          let (ts, es) := corridorTris hH hvT hlcT inP1 fuel next.1 next.2
          (tri :: ts, (min next.1 next.2, max next.1 next.2) :: es))
        (fun _ ↦ ([], [])) := rfl

theorem ccwRank_step_inc {n u v w : ℕ} (hu : u < n) (hv : v < n) (hw : w < n)
    (huv : u ≠ v) (huw : u ≠ w) (_hvw : v ≠ w) (hlt : ccwRank n u v < ccwRank n u w) :
    ccwRank n u v < ccwRank n w v ∧ ccwRank n u v < ccwRank n u w := by
  refine ⟨?_, hlt⟩
  have hcyc := (ccwRank_lt_iff_cyc3 hu hv hw huv huw).mp hlt
  rw [ccwRank_eq hu hv, ccwRank_eq hw hv]
  split_ifs <;> omega

theorem left_apex_unique {H : Array Point2D} (hH : IsLowerLeftConvexChain H.toList)
    {T_true : ArcTri} (hvT : T_true.Valid H.size 0 (H.size - 1)) (hlcT : T_true.LocallyConvex H)
    {u v w₁ w₂ : ℕ} (hu : u < H.size) (hv : v < H.size) (huv : u ≠ v)
    (hE : T_true.HasUndirEdge u v) (hne : ccwRank H.size u v < H.size - 1)
    (hw1 : w₁ < H.size) (h1u : w₁ ≠ u) (h1v : w₁ ≠ v)
    (hr1 : ccwRank H.size u v < ccwRank H.size u w₁) (ht1 : T_true.HasUnordTri u v w₁)
    (hw2 : w₂ < H.size) (h2u : w₂ ≠ u) (h2v : w₂ ≠ v)
    (hr2 : ccwRank H.size u v < ccwRank H.size u w₂) (ht2 : T_true.HasUnordTri u v w₂) :
    w₁ = w₂ := by
  obtain ⟨w, hwk, hwu, hwv, hrw, _, _, _, hbeat⟩ :=
    true_left_tri_of_bridge hH hvT hlcT hu hv huv hE hne
  have haux : ∀ {z : ℕ}, z < H.size → z ≠ u → z ≠ v →
      ccwRank H.size u v < ccwRank H.size u z → T_true.HasUnordTri u v z → z = w := by
    intro z hzk hzu hzv hrz htz
    by_contra hnez
    have hbw := hbeat z hzk hzu hzv hnez hrz
    have hcyc := (ccwRank_lt_iff_cyc3 hu hv hzk huv hzu.symm).mp hrz
    have hbd_or : T_true.HasTri u v z ∨ T_true.HasTri v z u ∨ T_true.HasTri z u v := by
      rcases htz with h | h | h | h | h | h
      · exact Or.inl h
      · have := ArcTri.hasTri_bounds hvT h; omega
      · have := ArcTri.hasTri_bounds hvT h; omega
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · have := ArcTri.hasTri_bounds hvT h; omega
    have hbwz : bridgeBeat H u v z w := by
      rcases hbd_or with h | h | h
      · exact ArcTri.globalConvex hH hvT hlcT h hwk hwu hwv (Ne.symm hnez)
      · have := ArcTri.globalConvex hH hvT hlcT h hwk hwv (Ne.symm hnez) hwu
        rwa [orient3D_cyc] at this
      · have := ArcTri.globalConvex hH hvT hlcT h hwk (Ne.symm hnez) hwu hwv
        rwa [orient3D_cyc, orient3D_cyc] at this
    exact bridgeBeat_asym hbw hbwz
  exact (haux hw1 h1u h1v hr1 ht1).trans (haux hw2 h2u h2v hr2 ht2).symm

theorem sortTriple_of_cyc3 {u v w : ℕ}
    (hcyc : (u < v ∧ v < w) ∨ (v < w ∧ w < u) ∨ (w < u ∧ u < v)) :
    let t := sortTriple u v w
    t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
    ((t = (u, v, w) ∧ u < v ∧ v < w) ∨
     (t = (v, w, u) ∧ v < w ∧ w < u) ∨
     (t = (w, u, v) ∧ w < u ∧ u < v)) := by
  dsimp only [sortTriple]
  rcases hcyc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · split_ifs
    · exact ⟨h1, h2, Or.inl ⟨rfl, h1, h2⟩⟩
    · omega
    · omega
  · split_ifs
    · omega
    · exact ⟨h1, h2, Or.inr (Or.inl ⟨rfl, h1, h2⟩)⟩
    · omega
  · split_ifs
    · omega
    · omega
    · exact ⟨h1, h2, Or.inr (Or.inr ⟨rfl, h1, h2⟩)⟩

theorem sortTriple_hasTri {k : ℕ} {t : ArcTri} (hv : t.Valid k 0 (k - 1))
    {u v w : ℕ} (hcyc : (u < v ∧ v < w) ∨ (v < w ∧ w < u) ∨ (w < u ∧ u < v))
    (ht : t.HasUnordTri u v w) :
    let s := sortTriple u v w
    t.HasTri s.1 s.2.1 s.2.2 := by
  have hst := sortTriple_of_cyc3 hcyc
  rcases hst.2.2 with ⟨heq, h1, h2⟩ | ⟨heq, h1, h2⟩ | ⟨heq, h1, h2⟩
  · rw [heq]
    rcases ht with h | h | h | h | h | h
    · exact h
    · have := ArcTri.hasTri_bounds hv h; omega
    · have := ArcTri.hasTri_bounds hv h; omega
    · have := ArcTri.hasTri_bounds hv h; omega
    · have := ArcTri.hasTri_bounds hv h; omega
    · have := ArcTri.hasTri_bounds hv h; omega
  · rw [heq]
    rcases ht with h | h | h | h | h | h
    · have := ArcTri.hasTri_bounds hv h; omega
    · have := ArcTri.hasTri_bounds hv h; omega
    · have := ArcTri.hasTri_bounds hv h; omega
    · exact h
    · have := ArcTri.hasTri_bounds hv h; omega
    · have := ArcTri.hasTri_bounds hv h; omega
  · rw [heq]
    rcases ht with h | h | h | h | h | h
    · have := ArcTri.hasTri_bounds hv h; omega
    · have := ArcTri.hasTri_bounds hv h; omega
    · have := ArcTri.hasTri_bounds hv h; omega
    · have := ArcTri.hasTri_bounds hv h; omega
    · exact h
    · have := ArcTri.hasTri_bounds hv h; omega

theorem pair_min_max_iff {inP1 : ℕ → Prop} {a b c d : ℕ}
    (ha : inP1 a) (hb : ¬ inP1 b) (hc : inP1 c) (hd : ¬ inP1 d) :
    (min a b, max a b) = (min c d, max c d) ↔ a = c ∧ b = d := by
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
    · simp only [min_eq_left hab, max_eq_right hab, min_eq_left hcd, max_eq_right hcd] at h1 h2
      exact ⟨h1, h2⟩
    · simp only [min_eq_left hab, max_eq_right hab, min_eq_right hdc, max_eq_left hdc] at h1 h2
      exact (hd (h1 ▸ ha)).elim
    · simp only [min_eq_right hba, max_eq_left hba, min_eq_left hcd, max_eq_right hcd] at h1 h2
      exact (hb (h1.symm ▸ hc)).elim
    · simp only [min_eq_right hba, max_eq_left hba, min_eq_right hdc, max_eq_left hdc] at h1 h2
      exact ⟨h2, h1⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

private theorem hasUnordTri_cyc {t : ArcTri} {a b c : ℕ} (h : t.HasUnordTri a b c) :
    t.HasUnordTri b c a := by
  rcases h with h | h | h | h | h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inl h))

/-- Every bichromatic edge `(u, v)` (`u ∈ P₁, v ∈ P₂`) of `T_true` is reached by a unique corridor
starting at `(g - 1, g)` (`g ∈ P₂`). -/
theorem bichrom_edge_reachable_from_start {H : Array Point2D}
    (hH : IsLowerLeftConvexChain H.toList) {T_true : ArcTri}
    (hvT : T_true.Valid H.size 0 (H.size - 1)) (hlcT : T_true.LocallyConvex H)
    (hn : 4 ≤ H.size) (inP1 : ℕ → Prop) [DecidablePred inP1]
    (h0 : inP1 0) (hiso : ∀ g < H.size, ¬ inP1 g → inP1 (g - 1)) :
    ∀ (rk : ℕ) (u v : ℕ), ccwRank H.size u v = rk →
      u < H.size → v < H.size → inP1 u → ¬ inP1 v → T_true.HasUndirEdge u v →
      ∃ g < H.size, ¬ inP1 g ∧ 0 < g ∧
        (u = g - 1 ∧ v = g ∨
          (min u v, max u v) ∈ (corridorTris hH hvT hlcT inP1 H.size (g - 1) g).2) ∧
        ∀ g' < H.size, ¬ inP1 g' → 0 < g' →
          (u = g' - 1 ∧ v = g' ∨
            (min u v, max u v) ∈ (corridorTris hH hvT hlcT inP1 H.size (g' - 1) g').2) →
          g' = g := by
  have hmem_gt : ∀ (fuel u₀ v₀ a b : ℕ), u₀ < H.size → v₀ < H.size → inP1 u₀ → ¬ inP1 v₀ →
      (a, b) ∈ (corridorTris hH hvT hlcT inP1 fuel u₀ v₀).2 →
      ∃ u v, u < H.size ∧ v < H.size ∧ inP1 u ∧ ¬ inP1 v ∧ T_true.HasUndirEdge u v ∧
        a = min u v ∧ b = max u v ∧ ccwRank H.size u₀ v₀ < ccwRank H.size u v := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _ _ _ _ _ hm; simp [corridorTris] at hm
    | succ f ih =>
      intro u₀ v₀ a b hu0 hv0 hp0 hnp0 hm
      by_cases h : u₀ < H.size ∧ v₀ < H.size ∧ u₀ ≠ v₀ ∧ T_true.HasUndirEdge u₀ v₀ ∧
          ccwRank H.size u₀ v₀ < H.size - 1
      · rw [corridorTris, dite_eq_left h] at hm
        dsimp only at hm
        set w := Classical.choose
          (true_left_tri_of_bridge hH hvT hlcT h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
        have hw := Classical.choose_spec
          (true_left_tri_of_bridge hH hvT hlcT h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
        have hinc := ccwRank_step_inc h.1 h.2.1 hw.1 h.2.2.1 hw.2.1.symm hw.2.2.1.symm hw.2.2.2.1
        rw [List.mem_cons] at hm
        rcases hm with heq | hm'
        · simp only [Prod.mk.injEq] at heq
          by_cases hpw : inP1 w
          · simp only [hpw, ↓reduceIte] at heq
            exact ⟨w, v₀, hw.1, hv0, hpw, hnp0, hw.2.2.2.2.2.2.1.symm, heq.1, heq.2, hinc.1⟩
          · simp only [hpw, ↓reduceIte] at heq
            exact ⟨u₀, w, hu0, hw.1, hp0, hpw, hw.2.2.2.2.2.1, heq.1, heq.2, hinc.2⟩
        · by_cases hpw : inP1 w
          · simp only [hpw, ↓reduceIte] at hm'
            obtain ⟨u, v, h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih w v₀ a b hw.1 hv0 hpw hnp0 hm'
            exact ⟨u, v, h1, h2, h3, h4, h5, h6, h7, lt_trans hinc.1 h8⟩
          · simp only [hpw, ↓reduceIte] at hm'
            obtain ⟨u, v, h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih u₀ w a b hu0 hw.1 hp0 hpw hm'
            exact ⟨u, v, h1, h2, h3, h4, h5, h6, h7, lt_trans hinc.2 h8⟩
      · rw [corridorTris, dite_eq_right h] at hm; simp at hm
  have hstep_pred : ∀ {u v : ℕ}, u < H.size → v < H.size → inP1 u → ¬ inP1 v →
      T_true.HasUndirEdge u v → 1 < ccwRank H.size u v →
      ∃ u₀ v₀, u₀ < H.size ∧ v₀ < H.size ∧ inP1 u₀ ∧ ¬ inP1 v₀ ∧
        T_true.HasUndirEdge u₀ v₀ ∧ ccwRank H.size u₀ v₀ < ccwRank H.size u v ∧
        ∀ (u₁ v₁ : ℕ) (hu1 : u₁ < H.size) (hv1 : v₁ < H.size) (hp1 : inP1 u₁) (hn1 : ¬ inP1 v₁)
          (hE1 : T_true.HasUndirEdge u₁ v₁) (hr1 : ccwRank H.size u₁ v₁ < H.size - 1),
          (let w₁ := Classical.choose
              (true_left_tri_of_bridge hH hvT hlcT hu1 hv1 (fun h ↦ hn1 (h ▸ hp1)) hE1 hr1);
            (if inP1 w₁ then (w₁, v₁) else (u₁, w₁)) = (u, v)) ↔ (u₁ = u₀ ∧ v₁ = v₀) := by
    intro u v hu hv hpu hnv hE hrk
    have huv : u ≠ v := fun h ↦ hnv (h ▸ hpu)
    have hrev_lt : ccwRank H.size v u < H.size - 1 := by
      rw [ccwRank_eq hu hv] at hrk; rw [ccwRank_eq hv hu]; split_ifs at hrk ⊢ <;> omega
    have hE_rev : T_true.HasUndirEdge v u := hE.symm
    obtain ⟨w, hwk, hwv, hwu, hrw, htri_vuw, hEvw, hEuw, _⟩ :=
      true_left_tri_of_bridge hH hvT hlcT hv hu huv.symm hE_rev hrev_lt
    have hcyc_vuw := (ccwRank_lt_iff_cyc3 hv hu hwk huv.symm hwv.symm).mp hrw
    have hmake : ∀ {u₀ v₀ : ℕ}, u₀ < H.size → v₀ < H.size → inP1 u₀ → ¬ inP1 v₀ →
        ((u₀ = w ∧ v₀ = v) ∨ (u₀ = u ∧ v₀ = w)) →
        T_true.HasUndirEdge u₀ v₀ ∧ ccwRank H.size u₀ v₀ < ccwRank H.size u v ∧
        ∀ (u₁ v₁ : ℕ) (hu1 : u₁ < H.size) (hv1 : v₁ < H.size) (hp1 : inP1 u₁) (hn1 : ¬ inP1 v₁)
          (hE1 : T_true.HasUndirEdge u₁ v₁) (hr1 : ccwRank H.size u₁ v₁ < H.size - 1),
          (let w₁ := Classical.choose
              (true_left_tri_of_bridge hH hvT hlcT hu1 hv1 (fun h ↦ hn1 (h ▸ hp1)) hE1 hr1);
            (if inP1 w₁ then (w₁, v₁) else (u₁, w₁)) = (u, v)) ↔ (u₁ = u₀ ∧ v₁ = v₀) := by
      intro u₀ v₀ hu0 hv0 hp0 hn0 hcase
      have hE0 : T_true.HasUndirEdge u₀ v₀ := by
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hEvw.symm
        · exact hEuw
      have hrk0 : ccwRank H.size u₀ v₀ < ccwRank H.size u v := by
        rw [ccwRank_eq hu0 hv0, ccwRank_eq hu hv]
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> split_ifs <;> omega
      refine ⟨hE0, hrk0, fun u₁ v₁ hu1 hv1 hp1 hn1 hE1 hr1 ↦ ?_⟩
      set w₁ := Classical.choose
        (true_left_tri_of_bridge hH hvT hlcT hu1 hv1 (fun h ↦ hn1 (h ▸ hp1)) hE1 hr1)
      have hw1 := Classical.choose_spec
        (true_left_tri_of_bridge hH hvT hlcT hu1 hv1 (fun h ↦ hn1 (h ▸ hp1)) hE1 hr1)
      constructor
      · intro heq
        by_cases hpw1 : inP1 w₁
        · simp only [hpw1, ↓reduceIte, Prod.mk.injEq] at heq
          rcases heq with ⟨hw1_eq, hv1_eq⟩
          subst v₁
          have hne_u1v : u₁ ≠ v := fun h ↦ hn1 (h ▸ hp1)
          have hcyc1 := (ccwRank_lt_iff_cyc3 hu1 hv1 hw1.1 hne_u1v hw1.2.1.symm).mp
            hw1.2.2.2.1
          have hr_u1 : ccwRank H.size v u < ccwRank H.size v u₁ := by
            rw [ccwRank_lt_iff_cyc3 hv hu hu1 huv.symm hne_u1v.symm]
            rw [← hw1_eq]; omega
          have htri1 : T_true.HasUnordTri v u u₁ := by
            rw [← hw1_eq]
            exact hasUnordTri_cyc hw1.2.2.2.2.1
          have hu1_eq : u₁ = w := left_apex_unique hH hvT hlcT hv hu huv.symm hE_rev hrev_lt hu1
            hne_u1v (by rw [← hw1_eq]; exact hw1.2.1.symm) hr_u1 htri1 hwk hwv hwu
            hrw htri_vuw
          rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hu1_eq, rfl⟩
          · exact (hn0 (hu1_eq ▸ hp1)).elim
        · simp only [hpw1, ↓reduceIte, Prod.mk.injEq] at heq
          rcases heq with ⟨hu1_eq, hw1_eq⟩
          subst u₁
          have hne_uv1 : u ≠ v₁ := fun h ↦ hn1 (h ▸ hp1)
          have hcyc1 := (ccwRank_lt_iff_cyc3 hu1 hv1 hw1.1 hne_uv1 hw1.2.1.symm).mp
            hw1.2.2.2.1
          have hr_v1 : ccwRank H.size v u < ccwRank H.size v v₁ := by
            rw [ccwRank_lt_iff_cyc3 hv hu hv1 huv.symm (by rw [← hw1_eq]; exact hw1.2.2.1)]
            rw [← hw1_eq]; omega
          have htri1 : T_true.HasUnordTri v u v₁ := by
            rw [← hw1_eq]
            exact hasUnordTri_cyc (hasUnordTri_cyc hw1.2.2.2.2.1)
          have hv1_eq : v₁ = w := left_apex_unique hH hvT hlcT hv hu huv.symm hE_rev hrev_lt hv1
            (by rw [← hw1_eq]; exact hw1.2.2.1.symm) hne_uv1.symm hr_v1 htri1 hwk
            hwv hwu hrw htri_vuw
          rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (hn1 (hv1_eq.symm ▸ hp0)).elim
          · exact ⟨rfl, hv1_eq⟩
      · rintro ⟨hu1_eq, hv1_eq⟩; subst u₁; subst v₁
        rcases hcase with ⟨hu0_eq, hv0_eq⟩ | ⟨hu0_eq, hv0_eq⟩
        · subst u₀; subst v₀
          have hr_u : ccwRank H.size w v < ccwRank H.size w u := by
            rw [ccwRank_lt_iff_cyc3 hwk hv hu hwv hwu]; omega
          have htri_wvu : T_true.HasUnordTri w v u := hasUnordTri_cyc (hasUnordTri_cyc htri_vuw)
          have hw1_eq : w₁ = u := left_apex_unique hH hvT hlcT hwk hv hwv hE0 hr1 hw1.1
            hw1.2.1 hw1.2.2.1 hw1.2.2.2.1 hw1.2.2.2.2.1 hu hwu.symm huv hr_u htri_wvu
          simp [hw1_eq, hpu]
        · subst u₀; subst v₀
          have hr_v : ccwRank H.size u w < ccwRank H.size u v := by
            rw [ccwRank_lt_iff_cyc3 hu hwk hv hwu.symm huv]; omega
          have htri_uwv : T_true.HasUnordTri u w v := hasUnordTri_cyc htri_vuw
          have hw1_eq : w₁ = v := left_apex_unique hH hvT hlcT hu hwk hwu.symm hE0 hr1 hw1.1
            hw1.2.1 hw1.2.2.1 hw1.2.2.2.1 hw1.2.2.2.2.1 hv huv.symm hwv.symm hr_v htri_uwv
          simp [hw1_eq, hnv]
    by_cases hpw : inP1 w
    · exact ⟨w, v, hwk, hv, hpw, hnv, hmake hwk hv hpw hnv (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨u, w, hu, hwk, hpu, hpw, hmake hu hwk hpu hpw (Or.inr ⟨rfl, rfl⟩)⟩
  have hmem_step : ∀ {u v u₀ v₀ : ℕ}, u < H.size → v < H.size → inP1 u → ¬ inP1 v →
      u₀ < H.size → v₀ < H.size → inP1 u₀ → ¬ inP1 v₀ →
      T_true.HasUndirEdge u₀ v₀ → ccwRank H.size u₀ v₀ < ccwRank H.size u v →
      (∀ (u₁ v₁ : ℕ) (hu1 : u₁ < H.size) (hv1 : v₁ < H.size) (hp1 : inP1 u₁) (hn1 : ¬ inP1 v₁)
        (hE1 : T_true.HasUndirEdge u₁ v₁) (hr1 : ccwRank H.size u₁ v₁ < H.size - 1),
        (let w₁ := Classical.choose
            (true_left_tri_of_bridge hH hvT hlcT hu1 hv1 (fun h ↦ hn1 (h ▸ hp1)) hE1 hr1);
          (if inP1 w₁ then (w₁, v₁) else (u₁, w₁)) = (u, v)) ↔ (u₁ = u₀ ∧ v₁ = v₀)) →
      ∀ (fuel u_s v_s : ℕ), u_s < H.size → v_s < H.size → inP1 u_s → ¬ inP1 v_s →
        H.size - ccwRank H.size u_s v_s ≤ fuel →
        ((min u v, max u v) ∈ (corridorTris hH hvT hlcT inP1 fuel u_s v_s).2 ↔
          (u_s = u₀ ∧ v_s = v₀) ∨
          (min u₀ v₀, max u₀ v₀) ∈ (corridorTris hH hvT hlcT inP1 fuel u_s v_s).2) := by
    intro u v u₀ v₀ hu hv hpu hnv hu0 hv0 hp0 hn0 hE0 hr0 hpred fuel
    induction fuel with
    | zero =>
      intro u_s v_s hus hvs _ _ hf
      have hlt : ccwRank H.size u_s v_s < H.size := by
        simp only [ccwRank_mod_eq]; exact Nat.mod_lt _ (by omega)
      omega
    | succ f ih =>
      intro u_s v_s hus hvs hps hns hf
      have hlt_rk_u0 : ccwRank H.size u₀ v₀ < H.size - 1 := by
        have : ccwRank H.size u v < H.size := by
          simp only [ccwRank_mod_eq]; exact Nat.mod_lt _ (by omega)
        omega
      by_cases hcond : u_s < H.size ∧ v_s < H.size ∧ u_s ≠ v_s ∧ T_true.HasUndirEdge u_s v_s ∧
          ccwRank H.size u_s v_s < H.size - 1
      · rw [corridorTris, dite_eq_left hcond]
        dsimp only
        rw [List.mem_cons, List.mem_cons]
        set w := Classical.choose
          (true_left_tri_of_bridge hH hvT hlcT hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1
            hcond.2.2.2.2)
        have hw := Classical.choose_spec
          (true_left_tri_of_bridge hH hvT hlcT hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1
            hcond.2.2.2.2)
        have hinc := ccwRank_step_inc hcond.1 hcond.2.1 hw.1 hcond.2.2.1 hw.2.1.symm hw.2.2.1.symm
          hw.2.2.2.1
        set nx := if inP1 w then (w, v_s) else (u_s, w)
        have hnx_ok : nx.1 < H.size ∧ nx.2 < H.size ∧ inP1 nx.1 ∧ ¬ inP1 nx.2 ∧
            ccwRank H.size u_s v_s < ccwRank H.size nx.1 nx.2 := by
          by_cases hpw : inP1 w
          · have hnx : nx = (w, v_s) := ite_eq_left hpw
            rw [hnx]; exact ⟨hw.1, hvs, hpw, hns, hinc.1⟩
          · have hnx : nx = (u_s, w) := ite_eq_right hpw
            rw [hnx]; exact ⟨hus, hw.1, hps, hpw, hinc.2⟩
        have hrec := ih nx.1 nx.2 hnx_ok.1 hnx_ok.2.1 hnx_ok.2.2.1 hnx_ok.2.2.2.1 (by omega)
        rw [pair_min_max_iff hpu hnv hnx_ok.2.2.1 hnx_ok.2.2.2.1,
          pair_min_max_iff hp0 hn0 hnx_ok.2.2.1 hnx_ok.2.2.2.1, hrec]
        have heq_nx : (u = nx.1 ∧ v = nx.2) ↔ (u_s = u₀ ∧ v_s = v₀) := by
          have hpr := hpred u_s v_s hus hvs hps hns hcond.2.2.2.1 hcond.2.2.2.2
          dsimp only at hpr
          set w' := Classical.choose
            (true_left_tri_of_bridge hH hvT hlcT hus hvs (fun h ↦ hns (h ▸ hps))
              hcond.2.2.2.1 hcond.2.2.2.2)
          have hw' := Classical.choose_spec
            (true_left_tri_of_bridge hH hvT hlcT hus hvs (fun h ↦ hns (h ▸ hps))
              hcond.2.2.2.1 hcond.2.2.2.2)
          have hww' : w' = w := left_apex_unique hH hvT hlcT hus hvs hcond.2.2.1
            hcond.2.2.2.1 hcond.2.2.2.2 hw'.1 hw'.2.1 hw'.2.2.1 hw'.2.2.2.1 hw'.2.2.2.2.1
            hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1
          rw [hww'] at hpr
          rw [← hpr, Prod.ext_iff]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
        constructor
        · rintro (h1 | h2)
          · exact Or.inl (heq_nx.mp h1)
          · rcases h2 with h2a | h2b
            · exact Or.inr (Or.inl ⟨h2a.1.symm, h2a.2.symm⟩)
            · exact Or.inr (Or.inr h2b)
        · rintro (h1 | h2 | h3)
          · exact Or.inl (heq_nx.mpr h1)
          · exact Or.inr (Or.inl ⟨h2.1.symm, h2.2.symm⟩)
          · exact Or.inr (Or.inr h3)
      · rw [corridorTris, dite_eq_right hcond]
        simp only [List.not_mem_nil, or_false, false_iff]
        rintro ⟨rfl, rfl⟩
        exact hcond ⟨hu0, hv0, fun h ↦ hn0 (h ▸ hp0), hE0, hlt_rk_u0⟩
  intro rk
  induction rk using Nat.strong_induction_on with
  | ind rk ih =>
    intro u v hrk hu hv hpu hnv hE
    have huv : u ≠ v := fun h ↦ hnv (h ▸ hpu)
    have hrk_pos : 0 < ccwRank H.size u v := by
      rw [ccwRank_eq hu hv]; split_ifs <;> omega
    by_cases hr1 : ccwRank H.size u v = 1
    · have hu_eq : u = v - 1 ∧ 0 < v := by
        rw [ccwRank_eq hu hv] at hr1
        split_ifs at hr1 with hle
        · exact ⟨by omega, by omega⟩
        · have hv0 : v = 0 := by omega
          subst hv0; exact (hnv h0).elim
      refine ⟨v, hv, hnv, hu_eq.2, Or.inl ⟨hu_eq.1, rfl⟩, fun g' hg' hng' hg'p hor ↦ ?_⟩
      rcases hor with ⟨_, rfl⟩ | hmem
      · rfl
      · obtain ⟨u', v', _, _, hpu', hnv', _, ha, hb, hgt⟩ :=
          hmem_gt H.size (g' - 1) g' (min u v) (max u v) (by omega) hg' (hiso g' hg' hng') hng'
            hmem
        have heq_uv := (pair_min_max_iff hpu hnv hpu' hnv').mp (Prod.ext ha hb)
        have h1' : ccwRank H.size (g' - 1) g' = 1 := by
          rw [ccwRank_eq (by omega) hg']; split_ifs <;> omega
        rw [← heq_uv.1, ← heq_uv.2] at hgt; omega
    · obtain ⟨u₀, v₀, hu0, hv0, hp0, hn0, hE0, hrk0, hpred⟩ :=
        hstep_pred hu hv hpu hnv hE (by omega)
      obtain ⟨g, hg, hng, hgp, hreach, huniq⟩ :=
        ih (ccwRank H.size u₀ v₀) (by omega) u₀ v₀ rfl hu0 hv0 hp0 hn0 hE0
      refine ⟨g, hg, hng, hgp, Or.inr ?_, fun g' hg' hng' hg'p hor ↦ ?_⟩
      · have hms := hmem_step hu hv hpu hnv hu0 hv0 hp0 hn0 hE0 hrk0 hpred H.size (g - 1) g
          (by omega) hg (hiso g hg hng) hng (by omega)
        exact hms.mpr (hreach.imp (fun ⟨a, b⟩ ↦ ⟨a.symm, b.symm⟩) id)
      · rcases hor with ⟨hu_eq, hv_eq⟩ | hm'
        · have h1' : ccwRank H.size (g' - 1) g' = 1 := by
            rw [ccwRank_eq (by omega) hg']; split_ifs <;> omega
          rw [← hu_eq, ← hv_eq] at h1'; omega
        · have hms := hmem_step hu hv hpu hnv hu0 hv0 hp0 hn0 hE0 hrk0 hpred H.size (g' - 1) g'
            (by omega) hg' (hiso g' hg' hng') hng' (by omega)
          exact huniq g' hg' hng' hg'p ((hms.mp hm').imp (fun ⟨a, b⟩ ↦ ⟨a.symm, b.symm⟩) id)

private theorem hasEdge_boundary_local {k : ℕ} :
    ∀ {t : ArcTri} {l r : ℕ}, t.Valid k l r → ∀ j, l ≤ j → j + 1 ≤ r → t.HasEdge j (j + 1) := by
  intro t
  induction t with
  | edge l' r' =>
    intro l r hv j h1 h2; rcases hv with ⟨rfl, rfl, hlen, _⟩
    exact ⟨by omega, by omega⟩
  | tri l' m' r' L R ihL ihR =>
    intro l r hv j h1 h2; rcases hv with ⟨rfl, rfl, hlm, hmr, _, hvL, hvR⟩
    by_cases hjm : j < m'
    · exact Or.inr (Or.inl (ihL hvL j h1 (by omega)))
    · exact Or.inr (Or.inr (ihR hvR j (by omega) h2))

private def localTriList : ArcTri → List (ℕ × ℕ × ℕ)
  | .edge _ _ => []
  | .tri l m r L R => (l, m, r) :: (localTriList L ++ localTriList R)

private theorem localTriList_len : ∀ t : ArcTri, (localTriList t).length = t.numTris
  | .edge _ _ => rfl
  | .tri _ _ _ L R => by
      simp [localTriList, ArcTri.numTris, localTriList_len L, localTriList_len R]; omega

private theorem mem_localTriList_iff :
    ∀ {t : ArcTri} {a m b : ℕ}, (a, m, b) ∈ localTriList t ↔ t.HasTri a m b
  | .edge _ _, _, _, _ => by simp [localTriList, ArcTri.HasTri]
  | .tri l m' r L R, a, m, b => by
      simp [localTriList, ArcTri.HasTri, mem_localTriList_iff]

/-- Summary of all pure corridor properties across `orig2`:
1. Every bichromatic triangle of `T_true` appears in some corridor's triangle list.
2. Total triangles emitted across all corridors is `Nodup` and `≤ T_true.numTris`.
3. Every allocated bichromatic edge `(g - 1, g) :: es_g` across all corridors is `Nodup`. -/
theorem bichrom_corridors_summary {H : Array Point2D}
    (hH : IsLowerLeftConvexChain H.toList) {T_true : ArcTri}
    (hvT : T_true.Valid H.size 0 (H.size - 1)) (hlcT : T_true.LocallyConvex H)
    (hn : 4 ≤ H.size) (inP1 : ℕ → Prop) [DecidablePred inP1]
    (h0 : inP1 0) (hiso : ∀ g < H.size, ¬ inP1 g → inP1 (g - 1))
    {orig2 : Array ℕ}
    (hbnd2 : ∀ k < orig2.size, orig2[k]! < H.size)
    (hmono2 : ∀ a b, a < b → b < orig2.size → orig2[a]! < orig2[b]!)
    (horig2_iff : ∀ v < H.size, ¬ inP1 v ↔ ∃ k < orig2.size, orig2[k]! = v) :
    let allTris := orig2.toList.flatMap
      (fun g ↦ (corridorTris hH hvT hlcT inP1 H.size (g - 1) g).1)
    let allEdges := orig2.toList.flatMap
      (fun g ↦ (g - 1, g) :: (corridorTris hH hvT hlcT inP1 H.size (g - 1) g).2)
    (∀ a m b, T_true.HasTri a m b → ¬ isMonoTri inP1 a m b → (a, m, b) ∈ allTris) ∧
    allTris.length ≤ T_true.numTris ∧
    allEdges.Nodup := by
  have horig2_nd : orig2.toList.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    have hi' : i < orig2.size := by simpa using hi
    have hj' : j < orig2.size := by simpa using hj
    have heq' : orig2[i]! = orig2[j]! := by
      rw [getElem!_pos orig2 i hi', getElem!_pos orig2 j hj']
      simpa using heq
    apply Fin.ext
    rcases lt_trichotomy i j with h1 | rfl | h1
    · exact absurd heq' (ne_of_lt (hmono2 i j h1 hj'))
    · rfl
    · exact absurd heq'.symm (ne_of_lt (hmono2 j i h1 hi'))
  have horig2_mem : ∀ g ∈ orig2.toList, g < H.size ∧ ¬ inP1 g ∧ 0 < g := by
    intro g hg
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg
    have hk' : k < orig2.size := by simpa using hk
    have hlt : orig2[k] < H.size := by
      have := hbnd2 k hk'; rwa [getElem!_pos orig2 k hk'] at this
    have hng : ¬ inP1 orig2[k] :=
      (horig2_iff orig2[k] hlt).mpr ⟨k, hk', getElem!_pos orig2 k hk'⟩
    have hpos : 0 < orig2[k] := by
      by_contra hz; have : orig2[k] = 0 := by omega
      exact hng (this ▸ h0)
    exact ⟨hlt, hng, hpos⟩
  have hmem_gt : ∀ (fuel u₀ v₀ a b : ℕ), u₀ < H.size → v₀ < H.size → inP1 u₀ → ¬ inP1 v₀ →
      (a, b) ∈ (corridorTris hH hvT hlcT inP1 fuel u₀ v₀).2 →
      ∃ u v, u < H.size ∧ v < H.size ∧ inP1 u ∧ ¬ inP1 v ∧ T_true.HasUndirEdge u v ∧
        a = min u v ∧ b = max u v ∧ ccwRank H.size u₀ v₀ < ccwRank H.size u v := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _ _ _ _ _ hm; simp [corridorTris] at hm
    | succ f ih =>
      intro u₀ v₀ a b hu0 hv0 hp0 hnp0 hm
      by_cases h : u₀ < H.size ∧ v₀ < H.size ∧ u₀ ≠ v₀ ∧ T_true.HasUndirEdge u₀ v₀ ∧
          ccwRank H.size u₀ v₀ < H.size - 1
      · rw [corridorTris, dite_eq_left h] at hm
        dsimp only at hm
        set w := Classical.choose
          (true_left_tri_of_bridge hH hvT hlcT h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
        have hw := Classical.choose_spec
          (true_left_tri_of_bridge hH hvT hlcT h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
        have hinc := ccwRank_step_inc h.1 h.2.1 hw.1 h.2.2.1 hw.2.1.symm hw.2.2.1.symm hw.2.2.2.1
        rw [List.mem_cons] at hm
        rcases hm with heq | hm'
        · simp only [Prod.mk.injEq] at heq
          by_cases hpw : inP1 w
          · simp only [hpw, ↓reduceIte] at heq
            exact ⟨w, v₀, hw.1, hv0, hpw, hnp0, hw.2.2.2.2.2.2.1.symm, heq.1, heq.2, hinc.1⟩
          · simp only [hpw, ↓reduceIte] at heq
            exact ⟨u₀, w, hu0, hw.1, hp0, hpw, hw.2.2.2.2.2.1, heq.1, heq.2, hinc.2⟩
        · by_cases hpw : inP1 w
          · simp only [hpw, ↓reduceIte] at hm'
            obtain ⟨u, v, h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih w v₀ a b hw.1 hv0 hpw hnp0 hm'
            exact ⟨u, v, h1, h2, h3, h4, h5, h6, h7, lt_trans hinc.1 h8⟩
          · simp only [hpw, ↓reduceIte] at hm'
            obtain ⟨u, v, h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih u₀ w a b hu0 hw.1 hp0 hpw hm'
            exact ⟨u, v, h1, h2, h3, h4, h5, h6, h7, lt_trans hinc.2 h8⟩
      · rw [corridorTris, dite_eq_right h] at hm; simp at hm
  -- (A) `corridorEdges g` is `Nodup` for every `g`:
  have hed_nd : ∀ (fuel u₀ v₀ : ℕ), u₀ < H.size → v₀ < H.size → inP1 u₀ → ¬ inP1 v₀ →
      ((min u₀ v₀, max u₀ v₀) :: (corridorTris hH hvT hlcT inP1 fuel u₀ v₀).2).Nodup := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _ _ _; simp [corridorTris]
    | succ f ih =>
      intro u₀ v₀ hu0 hv0 hp0 hnp0
      by_cases h : u₀ < H.size ∧ v₀ < H.size ∧ u₀ ≠ v₀ ∧ T_true.HasUndirEdge u₀ v₀ ∧
          ccwRank H.size u₀ v₀ < H.size - 1
      · rw [corridorTris, dite_eq_left h]
        dsimp only
        set w := Classical.choose
          (true_left_tri_of_bridge hH hvT hlcT h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
        have hw := Classical.choose_spec
          (true_left_tri_of_bridge hH hvT hlcT h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
        have hinc := ccwRank_step_inc h.1 h.2.1 hw.1 h.2.2.1 hw.2.1.symm hw.2.2.1.symm hw.2.2.2.1
        set nx := if inP1 w then (w, v₀) else (u₀, w)
        have hnx_ok : nx.1 < H.size ∧ nx.2 < H.size ∧ inP1 nx.1 ∧ ¬ inP1 nx.2 ∧
            ccwRank H.size u₀ v₀ < ccwRank H.size nx.1 nx.2 := by
          by_cases hpw : inP1 w
          · have hnx : nx = (w, v₀) := ite_eq_left hpw
            rw [hnx]; exact ⟨hw.1, hv0, hpw, hnp0, hinc.1⟩
          · have hnx : nx = (u₀, w) := ite_eq_right hpw
            rw [hnx]; exact ⟨hu0, hw.1, hp0, hpw, hinc.2⟩
        have hrec := ih nx.1 nx.2 hnx_ok.1 hnx_ok.2.1 hnx_ok.2.2.1 hnx_ok.2.2.2.1
        refine List.nodup_cons.mpr ⟨?_, hrec⟩
        intro hm
        rcases List.mem_cons.mp hm with heq | hm'
        · have := (pair_min_max_iff hp0 hnp0 hnx_ok.2.2.1 hnx_ok.2.2.2.1).mp heq
          rw [this.1, this.2] at hnx_ok; omega
        · obtain ⟨u, v, _, _, hpu, hnv, _, ha, hb, hgt⟩ :=
            hmem_gt f nx.1 nx.2 (min u₀ v₀) (max u₀ v₀) hnx_ok.1 hnx_ok.2.1 hnx_ok.2.2.1
              hnx_ok.2.2.2.1 hm'
          have := (pair_min_max_iff hp0 hnp0 hpu hnv).mp (Prod.ext ha hb)
          rw [this.1, this.2] at hnx_ok; omega
      · rw [corridorTris, dite_eq_right h]; simp
  -- (B) `allEdges.Nodup`:
  have hallEdges_nd :
      (orig2.toList.flatMap
        (fun g ↦ (g - 1, g) :: (corridorTris hH hvT hlcT inP1 H.size (g - 1) g).2)).Nodup := by
    have haux : ∀ L : List ℕ, L.Nodup → (∀ g ∈ L, g ∈ orig2.toList) →
        (L.flatMap
          (fun g ↦ (g - 1, g) :: (corridorTris hH hvT hlcT inP1 H.size (g - 1) g).2)).Nodup := by
      intro L
      induction L with
      | nil => intro _ _; simp
      | cons g gs ih =>
        intro hnd hsub
        rw [List.nodup_cons] at hnd
        rw [List.flatMap_cons, List.nodup_append]
        have hg := horig2_mem g (hsub g (List.mem_cons_self ..))
        have hmin : min (g - 1) g = g - 1 ∧ max (g - 1) g = g := ⟨by omega, by omega⟩
        refine ⟨?_, ih hnd.2 (fun x hx ↦ hsub x (List.mem_cons_of_mem _ hx)), ?_⟩
        · simpa [hmin.1, hmin.2] using
            hed_nd H.size (g - 1) g (by omega) hg.1 (hiso g hg.1 hg.2.1) hg.2.1
        intro ⟨a, b⟩ hab y hy hxy
        subst hxy
        obtain ⟨g', hg'gs, hmem'⟩ := List.mem_flatMap.mp hy
        have hg' := horig2_mem g' (hsub g' (List.mem_cons_of_mem _ hg'gs))
        have hne : g ≠ g' := fun h ↦ hnd.1 (h ▸ hg'gs)
        have hmem_pair : ∀ {x : ℕ} (hx : x < H.size ∧ ¬ inP1 x ∧ 0 < x),
            (a, b) ∈ (x - 1, x) :: (corridorTris hH hvT hlcT inP1 H.size (x - 1) x).2 →
            ∃ u v, u < H.size ∧ v < H.size ∧ inP1 u ∧ ¬ inP1 v ∧ T_true.HasUndirEdge u v ∧
              a = min u v ∧ b = max u v ∧
              (u = x - 1 ∧ v = x ∨
                (min u v, max u v) ∈ (corridorTris hH hvT hlcT inP1 H.size (x - 1) x).2) := by
          intro x hx hm
          rcases List.mem_cons.mp hm with heq | hm2
          · simp only [Prod.mk.injEq] at heq; rcases heq with ⟨ha_eq, hb_eq⟩
            exact ⟨x - 1, x, by omega, hx.1, hiso x hx.1 hx.2.1, hx.2.1,
              Or.inl (by
                have := hasEdge_boundary_local hvT (x - 1) (Nat.zero_le _) (by omega)
                rwa [show x - 1 + 1 = x by omega] at this),
              by omega, by omega, Or.inl ⟨rfl, rfl⟩⟩
          · obtain ⟨u, v, h1, h2, h3, h4, h5, h6, h7, _⟩ :=
              hmem_gt H.size (x - 1) x a b (by omega) hx.1 (hiso x hx.1 hx.2.1) hx.2.1 hm2
            exact ⟨u, v, h1, h2, h3, h4, h5, h6, h7, Or.inr (h6 ▸ h7 ▸ hm2)⟩
        obtain ⟨u, v, hu, hv, hpu, hnv, hE, ha1, hb1, hr1⟩ := hmem_pair hg hab
        obtain ⟨u', v', _, _, hpu', hnv', _, ha2, hb2, hr2⟩ := hmem_pair hg' hmem'
        have heq_uv := (pair_min_max_iff hpu hnv hpu' hnv').mp
          (Prod.ext (ha1.symm.trans ha2) (hb1.symm.trans hb2))
        rw [← heq_uv.1, ← heq_uv.2] at hr2
        obtain ⟨g0, _, _, _, _, huniq⟩ :=
          bichrom_edge_reachable_from_start hH hvT hlcT hn inP1 h0 hiso
            (ccwRank H.size u v) u v rfl hu hv hpu hnv hE
        have e1 := huniq g hg.1 hg.2.1 hg.2.2 hr1
        have e2 := huniq g' hg'.1 hg'.2.1 hg'.2.2 hr2
        exact hne (e1.trans e2.symm)
    exact haux orig2.toList horig2_nd (fun _ h ↦ h)
  -- (C) Map each bichromatic triangle to its unique `P₁ → P₂` CCW edge `(min u v, max u v)`:
  let triBridge : ℕ × ℕ × ℕ → ℕ × ℕ := fun t ↦
    if inP1 t.1 ∧ ¬ inP1 t.2.1 then (t.1, t.2.1)
    else if inP1 t.2.1 ∧ ¬ inP1 t.2.2 then (t.2.1, t.2.2)
    else (t.1, t.2.2)
  have htb_sort : ∀ {u v w : ℕ}, inP1 u → ¬ inP1 v →
      ((u < v ∧ v < w) ∨ (v < w ∧ w < u) ∨ (w < u ∧ u < v)) →
      triBridge (sortTriple u v w) = (min u v, max u v) := by
    intro u v w hpu hnv hcyc
    have hst := sortTriple_of_cyc3 hcyc
    rcases hst.2.2 with ⟨heq, h1, h2⟩ | ⟨heq, h1, h2⟩ | ⟨heq, h1, h2⟩
    · rw [heq]; simp only [triBridge, hpu, hnv, not_false_eq_true, and_self, ↓reduceIte]
      exact Prod.ext (min_eq_left (le_of_lt h1)).symm (max_eq_right (le_of_lt h1)).symm
    · rw [heq]; simp only [triBridge, hpu, hnv, false_and, not_true_eq_false, and_false, ↓reduceIte]
      exact Prod.ext (min_eq_right (le_of_lt (lt_trans h1 h2))).symm
        (max_eq_left (le_of_lt (lt_trans h1 h2))).symm
    · rw [heq]; simp only [triBridge, hpu, hnv, not_true_eq_false, and_false, not_false_eq_true,
        and_self, ↓reduceIte]
      exact Prod.ext (min_eq_left (le_of_lt h2)).symm (max_eq_right (le_of_lt h2)).symm
  have hsublist_cor : ∀ (fuel u₀ v₀ : ℕ), u₀ < H.size → v₀ < H.size → inP1 u₀ → ¬ inP1 v₀ →
      ((corridorTris hH hvT hlcT inP1 fuel u₀ v₀).1.map triBridge).Sublist
        ((min u₀ v₀, max u₀ v₀) :: (corridorTris hH hvT hlcT inP1 fuel u₀ v₀).2) ∧
      ∀ t ∈ (corridorTris hH hvT hlcT inP1 fuel u₀ v₀).1, T_true.HasTri t.1 t.2.1 t.2.2 := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _ _ _; simp [corridorTris]
    | succ f ih =>
      intro u₀ v₀ hu0 hv0 hp0 hnp0
      by_cases h : u₀ < H.size ∧ v₀ < H.size ∧ u₀ ≠ v₀ ∧ T_true.HasUndirEdge u₀ v₀ ∧
          ccwRank H.size u₀ v₀ < H.size - 1
      · rw [corridorTris, dite_eq_left h]
        dsimp only
        set w := Classical.choose
          (true_left_tri_of_bridge hH hvT hlcT h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
        have hw := Classical.choose_spec
          (true_left_tri_of_bridge hH hvT hlcT h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
        have hcyc := (ccwRank_lt_iff_cyc3 h.1 h.2.1 hw.1 h.2.2.1 hw.2.1.symm).mp hw.2.2.2.1
        have htri_s := sortTriple_hasTri hvT hcyc hw.2.2.2.2.1
        set nx := if inP1 w then (w, v₀) else (u₀, w)
        have hnx_ok : nx.1 < H.size ∧ nx.2 < H.size ∧ inP1 nx.1 ∧ ¬ inP1 nx.2 := by
          by_cases hpw : inP1 w
          · have hnx : nx = (w, v₀) := ite_eq_left hpw; rw [hnx]; exact ⟨hw.1, hv0, hpw, hnp0⟩
          · have hnx : nx = (u₀, w) := ite_eq_right hpw; rw [hnx]; exact ⟨hu0, hw.1, hp0, hpw⟩
        have hrec := ih nx.1 nx.2 hnx_ok.1 hnx_ok.2.1 hnx_ok.2.2.1 hnx_ok.2.2.2
        refine ⟨?_, fun t ht ↦ ?_⟩
        · rw [List.map_cons, htb_sort hp0 hnp0 hcyc]
          exact List.Sublist.cons_cons _ hrec.1
        · rcases List.mem_cons.mp ht with rfl | ht'
          · exact htri_s
          · exact hrec.2 t ht'
      · rw [corridorTris, dite_eq_right h]; simp
  have hallTris_sublist :
      ((orig2.toList.flatMap
        (fun g ↦ (corridorTris hH hvT hlcT inP1 H.size (g - 1) g).1)).map triBridge).Sublist
      (orig2.toList.flatMap
        (fun g ↦ (g - 1, g) :: (corridorTris hH hvT hlcT inP1 H.size (g - 1) g).2)) := by
    rw [List.map_flatMap]
    have haux : ∀ L : List ℕ, (∀ g ∈ L, g ∈ orig2.toList) →
        (L.flatMap (fun g ↦
          (corridorTris hH hvT hlcT inP1 H.size (g - 1) g).1.map triBridge)).Sublist
        (L.flatMap (fun g ↦ (g - 1, g) :: (corridorTris hH hvT hlcT inP1 H.size (g - 1) g).2)) := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons g gs ih =>
        intro hsub
        have hg := horig2_mem g (hsub g (List.mem_cons_self ..))
        have hmin : min (g - 1) g = g - 1 ∧ max (g - 1) g = g := ⟨by omega, by omega⟩
        rw [List.flatMap_cons, List.flatMap_cons]
        exact List.Sublist.append
          (by simpa [hmin.1, hmin.2] using
            (hsublist_cor H.size (g - 1) g (by omega) hg.1 (hiso g hg.1 hg.2.1) hg.2.1).1)
          (ih (fun x hx ↦ hsub x (List.mem_cons_of_mem _ hx)))
    exact haux orig2.toList (fun _ h ↦ h)
  have hallTris_nd :
      (orig2.toList.flatMap
        (fun g ↦ (corridorTris hH hvT hlcT inP1 H.size (g - 1) g).1)).Nodup :=
    List.Nodup.of_map triBridge (hallTris_sublist.nodup hallEdges_nd)
  have hallTris_len :
      (orig2.toList.flatMap
        (fun g ↦ (corridorTris hH hvT hlcT inP1 H.size (g - 1) g).1)).length ≤ T_true.numTris := by
    rw [← localTriList_len T_true]
    apply List.Nodup.length_le_of_subset hallTris_nd
    intro ⟨a, m, b⟩ hm
    obtain ⟨g, hg_mem, ht_mem⟩ := List.mem_flatMap.mp hm
    have hg := horig2_mem g hg_mem
    have ht := (hsublist_cor H.size (g - 1) g (by omega) hg.1 (hiso g hg.1 hg.2.1) hg.2.1).2
      (a, m, b) ht_mem
    exact mem_localTriList_iff.mpr ht
  -- (D) Every bichromatic triangle `(a, m, b)` of `T_true` appears in `allTris`:
  have htri_from_bridge : ∀ (fuel u₀ v₀ u v w : ℕ), u₀ < H.size → v₀ < H.size →
      inP1 u₀ → ¬ inP1 v₀ → H.size - ccwRank H.size u₀ v₀ ≤ fuel →
      u < H.size → v < H.size → inP1 u → ¬ inP1 v →
      T_true.HasUndirEdge u v → ccwRank H.size u v < H.size - 1 →
      w < H.size → w ≠ u → w ≠ v → ccwRank H.size u v < ccwRank H.size u w →
      T_true.HasUnordTri u v w →
      (u = u₀ ∧ v = v₀ ∨ (min u v, max u v) ∈ (corridorTris hH hvT hlcT inP1 fuel u₀ v₀).2) →
      sortTriple u v w ∈ (corridorTris hH hvT hlcT inP1 fuel u₀ v₀).1 := by
    intro fuel
    induction fuel with
    | zero =>
      intro u₀ v₀ _ _ _ hu0 hv0 _ _ hf
      have : ccwRank H.size u₀ v₀ < H.size := by
        simp only [ccwRank_mod_eq]; exact Nat.mod_lt _ (by omega)
      omega
    | succ f ih =>
      intro u₀ v₀ u v w hu0 hv0 hp0 hnp0 hf hu hv hpu hnv hE hrk hw hwu hwv hrw htri hreach
      by_cases hcond : u₀ < H.size ∧ v₀ < H.size ∧ u₀ ≠ v₀ ∧ T_true.HasUndirEdge u₀ v₀ ∧
          ccwRank H.size u₀ v₀ < H.size - 1
      · rw [corridorTris, dite_eq_left hcond] at hreach ⊢
        dsimp only at hreach ⊢
        rw [List.mem_cons] at hreach ⊢
        set w₀ := Classical.choose
          (true_left_tri_of_bridge hH hvT hlcT hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1
            hcond.2.2.2.2)
        have hw0 := Classical.choose_spec
          (true_left_tri_of_bridge hH hvT hlcT hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1
            hcond.2.2.2.2)
        have hinc := ccwRank_step_inc hcond.1 hcond.2.1 hw0.1 hcond.2.2.1 hw0.2.1.symm
          hw0.2.2.1.symm hw0.2.2.2.1
        set nx := if inP1 w₀ then (w₀, v₀) else (u₀, w₀)
        have hnx_ok : nx.1 < H.size ∧ nx.2 < H.size ∧ inP1 nx.1 ∧ ¬ inP1 nx.2 ∧
            ccwRank H.size u₀ v₀ < ccwRank H.size nx.1 nx.2 := by
          by_cases hpw0 : inP1 w₀
          · have hnx : nx = (w₀, v₀) := ite_eq_left hpw0
            rw [hnx]; exact ⟨hw0.1, hv0, hpw0, hnp0, hinc.1⟩
          · have hnx : nx = (u₀, w₀) := ite_eq_right hpw0
            rw [hnx]; exact ⟨hu0, hw0.1, hp0, hpw0, hinc.2⟩
        rcases hreach with ⟨rfl, rfl⟩ | heq_nx | hm'
        · left
          have hw_eq : w = w₀ := left_apex_unique hH hvT hlcT hu hv hcond.2.2.1 hE hrk
            hw hwu hwv hrw htri hw0.1 hw0.2.1 hw0.2.2.1 hw0.2.2.2.1 hw0.2.2.2.2.1
          rw [hw_eq]
        · right
          have huv_nx := (pair_min_max_iff hpu hnv hnx_ok.2.2.1 hnx_ok.2.2.2.1).mp heq_nx
          exact ih nx.1 nx.2 u v w hnx_ok.1 hnx_ok.2.1 hnx_ok.2.2.1 hnx_ok.2.2.2.1 (by omega)
            hu hv hpu hnv hE hrk hw hwu hwv hrw htri (Or.inl huv_nx)
        · right
          exact ih nx.1 nx.2 u v w hnx_ok.1 hnx_ok.2.1 hnx_ok.2.2.1 hnx_ok.2.2.2.1 (by omega)
            hu hv hpu hnv hE hrk hw hwu hwv hrw htri (Or.inr hm')
      · rw [corridorTris, dite_eq_right hcond] at hreach
        simp only [List.not_mem_nil, or_false] at hreach
        rcases hreach with ⟨rfl, rfl⟩
        exact (hcond ⟨hu, hv, fun h ↦ hnv (h ▸ hpu), hE, hrk⟩).elim
  refine ⟨?_, hallTris_len, hallEdges_nd⟩
  intro a m b htri hnotmono
  have hbd := ArcTri.hasTri_bounds hvT htri
  have hE_am : T_true.HasUndirEdge a m := Or.inl (ArcTri.hasEdge_of_hasTri hvT htri).1
  have hE_mb : T_true.HasUndirEdge m b := Or.inl (ArcTri.hasEdge_of_hasTri hvT htri).2.1
  have hE_ba : T_true.HasUndirEdge b a := Or.inr (ArcTri.hasEdge_of_hasTri hvT htri).2.2
  have htri_cov : ∃ u v w, u < H.size ∧ v < H.size ∧ w < H.size ∧ inP1 u ∧ ¬ inP1 v ∧
      w ≠ u ∧ w ≠ v ∧ T_true.HasUndirEdge u v ∧
      ccwRank H.size u v < ccwRank H.size u w ∧
      T_true.HasUnordTri u v w ∧ sortTriple u v w = (a, m, b) := by
    by_cases ha : inP1 a <;> by_cases hm : inP1 m <;> by_cases hb : inP1 b
    · exact (hnotmono (Or.inl ⟨ha, hm, hb⟩)).elim
    · refine ⟨m, b, a, by omega, by omega, by omega, hm, hb, by omega, by omega, hE_mb, ?_,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl htri)))), ?_⟩
      · rw [ccwRank_lt_iff_cyc3 (by omega) (by omega) (by omega) (by omega) (by omega)]; omega
      · dsimp only [sortTriple]; split_ifs <;> simp only [Prod.mk.injEq] <;> omega
    · refine ⟨a, m, b, by omega, by omega, by omega, ha, hm, by omega, by omega, hE_am, ?_,
        Or.inl htri, ?_⟩
      · rw [ccwRank_lt_iff_cyc3 (by omega) (by omega) (by omega) (by omega) (by omega)]; omega
      · dsimp only [sortTriple]; split_ifs <;> simp only [Prod.mk.injEq] <;> omega
    · refine ⟨a, m, b, by omega, by omega, by omega, ha, hm, by omega, by omega, hE_am, ?_,
        Or.inl htri, ?_⟩
      · rw [ccwRank_lt_iff_cyc3 (by omega) (by omega) (by omega) (by omega) (by omega)]; omega
      · dsimp only [sortTriple]; split_ifs <;> simp only [Prod.mk.injEq] <;> omega
    · refine ⟨b, a, m, by omega, by omega, by omega, hb, ha, by omega, by omega, hE_ba, ?_,
        Or.inr (Or.inr (Or.inr (Or.inl htri))), ?_⟩
      · rw [ccwRank_lt_iff_cyc3 (by omega) (by omega) (by omega) (by omega) (by omega)]; omega
      · dsimp only [sortTriple]; split_ifs <;> simp only [Prod.mk.injEq] <;> omega
    · refine ⟨m, b, a, by omega, by omega, by omega, hm, hb, by omega, by omega, hE_mb, ?_,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl htri)))), ?_⟩
      · rw [ccwRank_lt_iff_cyc3 (by omega) (by omega) (by omega) (by omega) (by omega)]; omega
      · dsimp only [sortTriple]; split_ifs <;> simp only [Prod.mk.injEq] <;> omega
    · refine ⟨b, a, m, by omega, by omega, by omega, hb, ha, by omega, by omega, hE_ba, ?_,
        Or.inr (Or.inr (Or.inr (Or.inl htri))), ?_⟩
      · rw [ccwRank_lt_iff_cyc3 (by omega) (by omega) (by omega) (by omega) (by omega)]; omega
      · dsimp only [sortTriple]; split_ifs <;> simp only [Prod.mk.injEq] <;> omega
    · exact (hnotmono (Or.inr ⟨ha, hm, hb⟩)).elim
  obtain ⟨u, v, w, hu, hv, hw, hpu, hnv, hwu, hwv, hE, hrw, hutri, hst_eq⟩ := htri_cov
  have hrk_lt : ccwRank H.size u v < H.size - 1 := by
    have : ccwRank H.size u w < H.size := by
      simp only [ccwRank_mod_eq]; exact Nat.mod_lt _ (by omega)
    omega
  obtain ⟨g, hg, hng, hgp, hreach, _⟩ :=
    bichrom_edge_reachable_from_start hH hvT hlcT hn inP1 h0 hiso
      (ccwRank H.size u v) u v rfl hu hv hpu hnv hE
  obtain ⟨k, hk, hgk⟩ := (horig2_iff g hg).mp hng
  have hg_list : g ∈ orig2.toList := by
    rw [← hgk, getElem!_pos orig2 k hk]
    exact Array.getElem_mem_toList hk
  refine List.mem_flatMap.mpr ⟨g, hg_list, ?_⟩
  rw [← hst_eq]
  exact htri_from_bridge H.size (g - 1) g u v w (by omega) hg (hiso g hg hng) hng (by omega)
    hu hv hpu hnv hE hrk_lt hw hwu hwv hrw hutri hreach

end

end Papers.arxiv_2007_08123
