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
# Case 2 (Part A): $T_1 \supseteq x_1 \dots x_i$ with $b_1 \ge 2$ and $b_1 = 1, s > b_2$

Formalizes Case 2 of the proof of the main theorem (`Theorem 4`) when $b_1 \ge 2$, together with
the backward-arc sink insertion helper, the condensation initial-segment setup for $b_1 = 1$, and
the subcase $s > b_2$, from Charbel Bou Hanna, "Paths in tournaments, a simple proof of
Rosenfeld's Conjecture" (`arXiv:2011.14394v1`).

## Main declarations

- `Papers.arxiv_2011_14394.insert_sink_at_last_true_of_backward`
- `Papers.arxiv_2011_14394.case_two_b1_ge_two`
- `Papers.arxiv_2011_14394.exists_directedPath_initial_segment_ending_in_out`
- `Papers.arxiv_2011_14394.case_two_s_gt_b2`

## Source correspondence

- `arXiv:2011.14394v1` (`Thesis.tex`, Section 2, Proof of Theorem 4, Case 2):
  - Backward-arc sink insertion (`insert_sink_at_last_true_of_backward`);
  - Subcase $b_1 \ge 2$ (`case_two_b1_ge_two`);
  - Condensation setup for $b_1 = 1$ (`exists_directedPath_initial_segment_ending_in_out`);
  - Subcase $s > b_2$ (`case_two_s_gt_b2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2011_14394

open Digraph Finset Function

universe u

/-! ### Section 0: Local Subset, Degree, and Path-Gluing Helpers -/

section Helpers

private lemma card_coe_eq_ncard {V : Type*} (S : Set V) [Fintype S] :
    Fintype.card S = S.ncard :=
  Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq S)

private lemma inDegree_le_outDegree_of_min {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (hmax : D.maxInDegree ≤ D.maxOutDegree)
    {v : V} (hv : D.inDegree v = D.minInDegree) (x : V) :
    D.inDegree x ≤ D.outDegree v := by
  have : Nonempty V := ⟨v⟩
  have h1 : D.inDegree x ≤ D.maxInDegree := D.inDegree_le_maxInDegree x
  have h2 : D.minInDegree + D.maxOutDegree = Fintype.card V - 1 := hD.minInDegree_add_maxOutDegree
  have h3 : D.outDegree v + D.inDegree v = Fintype.card V - 1 := hD.outDegree_add_inDegree v
  omega

private lemma inNeighborSet_disjoint_outNeighborSet {V : Type*} {D : Digraph V}
    (hD : D.IsTournament) (v : V) : Disjoint (D.inNeighborSet v) (D.outNeighborSet v) :=
  Set.disjoint_left.mpr fun _ hx hy ↦ hD.isOriented.not_adj_symm hx hy

private lemma not_mem_in_of_eq {V : Type*} {D : Digraph V} (hD : D.IsTournament)
    {v x : V} (hx : x ∈ D.inNeighborSet v) (h : x = v) : False :=
  hD.isLoopless.not_adj_self v (h ▸ hx)

private lemma not_mem_out_of_eq {V : Type*} {D : Digraph V} (hD : D.IsTournament)
    {v x : V} (hx : x ∈ D.outNeighborSet v) (h : x = v) : False :=
  hD.isLoopless.not_adj_self v (h ▸ hx)

private def induceInsertComplIso {V : Type*} (D : Digraph V) {w : V} {A : Set V} (hw : w ∉ A) :
    ((D.induce (insert w A)).induce
      ({⟨w, Set.mem_insert w A⟩}ᶜ : Set (insert w A : Set V))).Iso
      (D.induce A) where
  toEquiv :=
    { toFun := fun x ↦ ⟨x.1.1, by
        rcases Set.mem_insert_iff.mp x.1.2 with h | h
        · exact (x.2 (Subtype.ext h)).elim
        · exact h⟩
      invFun := fun y ↦ ⟨⟨y.1, Set.mem_insert_of_mem w y.2⟩, fun h ↦
        hw (by have h' : y.1 = w := congrArg Subtype.val h; exact h' ▸ y.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := fun {_ _} ↦ by simp only [induce_adj]; rfl

private lemma inDegree_insert_eq_zero {V : Type*} {D : Digraph V}
    (hD : D.IsTournament) {w : V} {A : Set V} [Fintype (insert w A : Set V)]
    (hadj : ∀ y ∈ A, D.Adj w y) :
    (D.induce (insert w A)).inDegree ⟨w, Set.mem_insert w A⟩ = 0 := by
  rw [inDegree_eq_zero_iff]
  rintro ⟨x, hx⟩ hxw
  rw [induce_adj] at hxw
  rcases Set.mem_insert_iff.mp hx with hxw_eq | hxA
  · exact hD.isLoopless.not_adj_self w (hxw_eq ▸ hxw)
  · exact hD.isOriented.not_adj_symm (hadj x hxA) hxw

private lemma outDegree_insert_eq_zero {V : Type*} {D : Digraph V}
    (hD : D.IsTournament) {w : V} {A : Set V} [Fintype (insert w A : Set V)]
    (hadj : ∀ y ∈ A, D.Adj y w) :
    (D.induce (insert w A)).outDegree ⟨w, Set.mem_insert w A⟩ = 0 := by
  rw [outDegree_eq_zero_iff]
  rintro ⟨x, hx⟩ hwx
  rw [induce_adj] at hwx
  rcases Set.mem_insert_iff.mp hx with hxw_eq | hxA
  · exact hD.isLoopless.not_adj_self w (hxw_eq ▸ hwx)
  · exact hD.isOriented.not_adj_symm (hadj x hxA) hwx

private lemma not_isDirected_and_not_pOneTwo_of_antiDirected_tail {m : ℕ} (hm : 3 ≤ m)
    {d : Fin m → Bool}
    (had : (orientedPath (m - 1) (sliceDirs d 1 m le_rfl)).IsAntiDirected) :
    ¬ IsDirectedDirs m d ∧
      ¬ (∃ h3 : m = 3, (h3 ▸ d) = pPlusOneTwo) ∧
      ¬ (∃ h3 : m = 3, (h3 ▸ d) = pMinusOneTwo) := by
  rw [isAntiDirected_orientedPath_iff] at had
  have h12 : d ⟨1, by omega⟩ ≠ d ⟨2, by omega⟩ := by
    simpa [sliceDirs_apply] using had 0 (by omega)
  refine ⟨fun hdir ↦ ?_, ?_, ?_⟩
  · rw [isDirectedDirs_iff] at hdir
    rcases hdir with ht | hf
    · exact h12 ((ht ⟨1, by omega⟩).trans (ht ⟨2, by omega⟩).symm)
    · exact h12 ((hf ⟨1, by omega⟩).trans (hf ⟨2, by omega⟩).symm)
  · rintro ⟨h3, hd⟩
    subst h3
    dsimp only at hd
    have h1 : d ⟨1, by omega⟩ = false := by rw [hd]; exact pPlusOneTwo_one
    have h2 : d ⟨2, by omega⟩ = false := by rw [hd]; exact pPlusOneTwo_two
    exact h12 (h1.trans h2.symm)
  · rintro ⟨h3, hd⟩
    subst h3
    dsimp only at hd
    have h1 : d ⟨1, by omega⟩ = true := by rw [hd]; exact pMinusOneTwo_one
    have h2 : d ⟨2, by omega⟩ = true := by rw [hd]; exact pMinusOneTwo_two
    exact h12 (h1.trans h2.symm)

private def orientedPathCons {V : Type*} {D : Digraph V} {k : ℕ} {dirs : Fin k → Bool}
    (hk : 1 ≤ k) (w : V)
    (f : (orientedPath (k - 1) (sliceDirs dirs 1 k le_rfl)).Copy D)
    (hbridge : D.orientedPathDirAdj (dirs ⟨0, hk⟩) w (f 0))
    (hw : w ∉ Set.range f) :
    (orientedPath k dirs).Copy D :=
  orientedPathJoin (by omega : 0 + 1 + (k - 1) = k) (orientedPathSingleton D w) f
    (by simpa [orientedPathSingleton_apply] using hbridge)
    (fun _ j h ↦ hw ⟨j, by simpa [orientedPathSingleton_apply] using h.symm⟩)
    (fun i ↦ i.elim0) (fun i ↦ by simp [Nat.add_comm])

private lemma range_orientedPathCons {V : Type*} {D : Digraph V} {k : ℕ} {dirs : Fin k → Bool}
    (hk : 1 ≤ k) (w : V) (f : (orientedPath (k - 1) (sliceDirs dirs 1 k le_rfl)).Copy D)
    (hbridge : D.orientedPathDirAdj (dirs ⟨0, hk⟩) w (f 0)) (hw : w ∉ Set.range f) :
    Set.range (orientedPathCons hk w f hbridge hw) = insert w (Set.range f) := by
  simp [orientedPathCons, range_orientedPathJoin, range_orientedPathSingleton]

private lemma orientedPathCons_zero {V : Type*} {D : Digraph V} {k : ℕ} {dirs : Fin k → Bool}
    (hk : 1 ≤ k) (w : V) (f : (orientedPath (k - 1) (sliceDirs dirs 1 k le_rfl)).Copy D)
    (hbridge : D.orientedPathDirAdj (dirs ⟨0, hk⟩) w (f 0)) (hw : w ∉ Set.range f) :
    orientedPathCons hk w f hbridge hw 0 = w := by
  simp [orientedPathCons]

private lemma orientedPathConsSlice {V : Type*} {D : Digraph V} {k : ℕ} {dirs : Fin k → Bool}
    {m m' : ℕ} (hm : m < k) (hmm' : m + 1 = m') (w : V)
    (f : (orientedPath (k - m') (sliceDirs dirs m' k (by omega))).Copy D)
    (hbridge : D.orientedPathDirAdj (dirs ⟨m, hm⟩) w (f 0))
    (hw : w ∉ Set.range f) :
    ∃ g : (orientedPath (k - m) (sliceDirs dirs m k (by omega))).Copy D,
      g 0 = w ∧ Set.range g = insert w (Set.range f) := by
  let fCast : (orientedPath ((k - m) - 1)
      (sliceDirs (sliceDirs dirs m k (by omega)) 1 (k - m) le_rfl)).Copy D :=
    orientedPathCast (by omega)
      (fun t ↦ by simp only [sliceDirs_apply]; congr 1; ext; dsimp; omega) f
  have hbridge' : D.orientedPathDirAdj ((sliceDirs dirs m k (by omega)) ⟨0, by omega⟩)
      w (fCast 0) := by
    rw [sliceDirs_apply, show (⟨m + 0, by omega⟩ : Fin k) = ⟨m, hm⟩ from rfl,
      show fCast 0 = f 0 from orientedPathCast_zero _ _ _]
    exact hbridge
  have hw' : w ∉ Set.range fCast := by rwa [range_orientedPathCast]
  refine ⟨orientedPathCons (by omega) w fCast hbridge' hw', orientedPathCons_zero _ _ _ _ _, ?_⟩
  rw [range_orientedPathCons, range_orientedPathCast]

private lemma exists_copy_insert_source_of_grunbaum {V : Type u} [Finite V] {D : Digraph V}
    {n : ℕ} (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) {w : V} {A : Set V} [Fintype A]
    (hw : w ∉ A) (hsrc : ∀ y ∈ A, D.Adj w y) (hle : A.ncard + 1 ≤ n)
    (hex : (D.induce A).IsGrunbaumException) {m : ℕ} (hm : m = A.ncard)
    {d : Fin m → Bool} (had : (orientedPath (m - 1) (sliceDirs d 1 m le_rfl)).IsAntiDirected)
    {x : V} (hx : x ∈ A) :
    ∃ g : (orientedPath m d).Copy D, g 0 = x ∧ Set.range g ⊆ insert w A := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  have hAcard : Fintype.card A = A.ncard := card_coe_eq_ncard A
  have hA3 : 3 ≤ A.ncard := by rcases hex.card_eq with h | h | h <;> omega
  have hins : Fintype.card (insert w A : Set V) = A.ncard + 1 := by
    rw [card_coe_eq_ncard, Set.ncard_insert_of_notMem hw (Set.toFinite A)]
  have h12 := not_isDirected_and_not_pOneTwo_of_antiDirected_tail (by omega : 3 ≤ m) had
  let φ := induceInsertComplIso D hw
  have hex' : ((D.induce (insert w A)).induce
      ({⟨w, Set.mem_insert w A⟩}ᶜ : Set (insert w A : Set V))).IsGrunbaumException :=
    φ.isGrunbaumException_iff.mpr hex
  obtain ⟨g, hg0⟩ := simple_lemma_part_two ih (hD.induce _) (by omega) (by omega)
    (inDegree_insert_eq_zero hD hsrc) (by omega) h12.1 hex'
    (fun ⟨h3, hdir, _⟩ ↦ h12.2.1 ⟨h3, hdir⟩)
    (x := ⟨x, Set.mem_insert_of_mem w hx⟩)
    (fun h ↦ hw (by have h' : x = w := congrArg Subtype.val h; exact h' ▸ hx))
  refine ⟨(Copy.induce D (insert w A)).comp g, by simp [hg0], ?_⟩
  rintro _ ⟨t, rfl⟩; exact (g t).2

private lemma exists_copy_insert_sink_of_grunbaum {V : Type u} [Finite V] {D : Digraph V}
    {n : ℕ} (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) {w : V} {A : Set V} [Fintype A]
    (hw : w ∉ A) (hsnk : ∀ y ∈ A, D.Adj y w) (hle : A.ncard + 1 ≤ n)
    (hex : (D.induce A).IsGrunbaumException) {m : ℕ} (hm : m = A.ncard)
    {d : Fin m → Bool} (had : (orientedPath (m - 1) (sliceDirs d 1 m le_rfl)).IsAntiDirected)
    {x : V} (hx : x ∈ A) :
    ∃ g : (orientedPath m d).Copy D, g 0 = x ∧ Set.range g ⊆ insert w A := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  have hAcard : Fintype.card A = A.ncard := card_coe_eq_ncard A
  have hA3 : 3 ≤ A.ncard := by rcases hex.card_eq with h | h | h <;> omega
  have hins : Fintype.card (insert w A : Set V) = A.ncard + 1 := by
    rw [card_coe_eq_ncard, Set.ncard_insert_of_notMem hw (Set.toFinite A)]
  have h12 := not_isDirected_and_not_pOneTwo_of_antiDirected_tail (by omega : 3 ≤ m) had
  let φ := induceInsertComplIso D hw
  have hex' : ((D.induce (insert w A)).induce
      ({⟨w, Set.mem_insert w A⟩}ᶜ : Set (insert w A : Set V))).IsGrunbaumException :=
    φ.isGrunbaumException_iff.mpr hex
  obtain ⟨g, hg0⟩ := simple_lemma_dual_part_two ih (hD.induce _) (by omega) (by omega)
    (outDegree_insert_eq_zero hD hsnk) (by omega) h12.1 hex'
    (fun ⟨h3, hdir, _⟩ ↦ h12.2.2 ⟨h3, hdir⟩)
    (x := ⟨x, Set.mem_insert_of_mem w hx⟩)
    (fun h ↦ hw (by have h' : x = w := congrArg Subtype.val h; exact h' ▸ hx))
  refine ⟨(Copy.induce D (insert w A)).comp g, by simp [hg0], ?_⟩
  rintro _ ⟨t, rfl⟩; exact (g t).2

end Helpers

/-! ### Section 1: Backward-Arc Sink Insertion into $T_1 - v_i + v$ -/

section SinkInsertion

/-- If `2 ≤ i`, the last edge of `d : Fin (i - 1) → Bool` is backward (`false`), and `f₁` is a
copy of `orientedPath (i - 1) d` in `D.induce (D.inNeighborSet v)`, then `(T₁ - v_i) + v` contains
a copy `g` of `orientedPath (i - 1) d` ending at `v_{i-1} = f₁ ⟨i - 2, _⟩`. -/
theorem insert_sink_at_last_true_of_backward {V : Type*} {D : Digraph V} (hD : D.IsTournament)
    {v : V} {i : ℕ} (hi2 : 2 ≤ i) {d : Fin (i - 1) → Bool} (hlast : d ⟨i - 2, by omega⟩ = false)
    (f₁ : (orientedPath (i - 1) d).Copy (D.induce (D.inNeighborSet v))) :
    ∃ g : (orientedPath (i - 1) d).Copy D,
      g (Fin.last (i - 1)) = (f₁ ⟨i - 2, by omega⟩).1 ∧
      Set.range g ⊆ insert v (D.inNeighborSet v \ {(f₁ (Fin.last (i - 1))).1}) := by
  classical
  let fD : (orientedPath (i - 1) d).Copy D := (Copy.induce D (D.inNeighborSet v)).comp f₁
  let f₀ : (orientedPath (i - 2) (sliceDirs d 0 (i - 2) (by omega))).Copy D :=
    orientedPathSubslice fD 0 (i - 2) (Nat.zero_le _) (by omega)
  have hf₀_eq : ∀ t : Fin ((i - 2) + 1), f₀ t = (f₁ ⟨t.val, by omega⟩).1 := fun t ↦ by
    simp [f₀, fD, orientedPathSubslice_apply]
  have hv_not : v ∉ Set.range f₀ := by
    rintro ⟨t, ht⟩
    have hmem : f₀ t ∈ D.inNeighborSet v := by rw [hf₀_eq t]; exact (f₁ ⟨t.val, by omega⟩).2
    exact not_mem_in_of_eq hD hmem ht
  have hadj_v : ∀ t : Fin ((i - 2) + 1), D.Adj (f₀ t) v := fun t ↦ by
    rw [hf₀_eq t]; exact (f₁ ⟨t.val, by omega⟩).2
  have hrange_f₀ : Set.range f₀ ⊆ D.inNeighborSet v \ {(f₁ (Fin.last (i - 1))).1} := by
    rintro _ ⟨t, rfl⟩
    refine ⟨by rw [hf₀_eq t]; exact (f₁ ⟨t.val, by omega⟩).2, ?_⟩
    intro heq
    rw [Set.mem_singleton_iff, hf₀_eq t] at heq
    have hval := congrArg Fin.val (f₁.injective (Subtype.ext heq))
    simp only [Fin.val_last] at hval; omega
  have hi_eq : (i - 2) + 1 = i - 1 := by omega
  let d' : Fin ((i - 2) + 1) → Bool := fun t ↦ d (t.cast hi_eq)
  by_cases hall : ∀ r : Fin (i - 2), d ⟨r.val, by omega⟩ = false
  · have hfalse : ∀ m (hm : m < i - 1), d ⟨m, hm⟩ = false := fun m hm ↦ by
      by_cases hlt : m < i - 2
      · exact hall ⟨m, hlt⟩
      · have hmeq : m = i - 2 := by omega
        subst hmeq; exact hlast
    let g₀ := orientedPathInsertAt (dirs := d') f₀ v hv_not 0 (Nat.zero_le _)
      (fun _ hi ↦ by omega)
      (fun m _ _ ↦ by
        simp only [sliceDirs_apply, Nat.zero_add, d', Fin.cast_mk]
        rw [hfalse m (by omega), hfalse (m + 1) (by omega)])
      (fun h0 ↦ by omega)
      (fun _ ↦ by
        simp only [d', Fin.cast_mk]
        rw [hfalse 0 (by omega), orientedPathDirAdj_false]; exact hadj_v _)
    let g : (orientedPath (i - 1) d).Copy D := orientedPathCast hi_eq (fun _ ↦ rfl) g₀
    refine ⟨g, ?_, ?_⟩
    · have hlg : g₀ (Fin.last ((i - 2) + 1)) = f₀ (Fin.last (i - 2)) :=
        orientedPathInsertAt_last_of_lt (dirs := d') f₀ v hv_not 0 (Nat.zero_le _) _ _ _ _
          (by omega)
      rw [show g (Fin.last (i - 1)) = g₀ (Fin.last ((i - 2) + 1)) from by
        simp only [g, orientedPathCast_apply]; congr 1; ext; simp [hi_eq]]
      rw [hlg, hf₀_eq]; rfl
    · rw [show Set.range g = Set.range g₀ from range_orientedPathCast _ _ _,
        range_orientedPathInsertAt]
      exact Set.insert_subset_insert hrange_f₀
  · push Not at hall
    let S : Finset (Fin (i - 2)) :=
      Finset.univ.filter (fun r : Fin (i - 2) ↦ d ⟨r.val, by omega⟩ = true)
    have hS : S.Nonempty := let ⟨r, hr⟩ := hall
      ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, Bool.eq_true_of_not_eq_false hr⟩⟩
    let r := S.max' hS
    have hr_true : d ⟨r.val, by omega⟩ = true := (Finset.mem_filter.mp (S.max'_mem hS)).2
    have hr_gt : ∀ m (hm : m < i - 1), r.val < m → d ⟨m, hm⟩ = false := fun m hm hrm ↦ by
      by_cases hlt : m < i - 2
      · have hnotS : (⟨m, hlt⟩ : Fin (i - 2)) ∉ S := fun hmS ↦
          Nat.not_lt.mpr (S.le_max' ⟨m, hlt⟩ hmS) (Fin.lt_def.mpr hrm)
        simpa [S] using hnotS
      · have hmeq : m = i - 2 := by omega
        subst hmeq; exact hlast
    let g₀ := orientedPathInsertAt (dirs := d') f₀ v hv_not (r.val + 1) (by omega)
      (fun m _ ↦ by simp [sliceDirs_apply, d'])
      (fun m hm1 hm2 ↦ by
        simp only [sliceDirs_apply, Nat.zero_add, d', Fin.cast_mk]
        rw [hr_gt m (by omega) (by omega), hr_gt (m + 1) (by omega) (by omega)])
      (fun _ ↦ by
        simp only [d', Fin.cast_mk, Nat.add_sub_cancel]
        rw [hr_true, orientedPathDirAdj_true]; exact hadj_v _)
      (fun _ ↦ by
        simp only [d', Fin.cast_mk]
        rw [hr_gt (r.val + 1) (by omega) (by omega), orientedPathDirAdj_false]; exact hadj_v _)
    let g : (orientedPath (i - 1) d).Copy D := orientedPathCast hi_eq (fun _ ↦ rfl) g₀
    refine ⟨g, ?_, ?_⟩
    · have hlg : g₀ (Fin.last ((i - 2) + 1)) = f₀ (Fin.last (i - 2)) :=
        orientedPathInsertAt_last_of_lt (dirs := d') f₀ v hv_not (r.val + 1) (by omega)
          _ _ _ _ (by omega)
      rw [show g (Fin.last (i - 1)) = g₀ (Fin.last ((i - 2) + 1)) from by
        simp only [g, orientedPathCast_apply]; congr 1; ext; simp [hi_eq]]
      rw [hlg, hf₀_eq]; rfl
    · rw [show Set.range g = Set.range g₀ from range_orientedPathCast _ _ _,
        range_orientedPathInsertAt]
      exact Set.insert_subset_insert hrange_f₀

end SinkInsertion

/-! ### Section 2: Case 2, Subcase $b_1 \ge 2$ (`Thesis.tex` L137) -/

section CaseTwoB1GeTwo

/-- **Case 2, Subcase `b₁ ≥ 2`** (`Thesis.tex` L137): if `T₁` contains a copy `f₁` of `x₁...xᵢ`
and `2 ≤ firstBlockLen dirs (i - 1)`, then `D` contains a spanning copy of `orientedPath k dirs`. -/
theorem case_two_b1_ge_two {V : Type u} [Fintype V] {D : Digraph V} {n : ℕ}
    (ih : RosenfeldIH.{u} n)
    (hD : D.IsTournament) (hcard : Fintype.card V = n) (hn5 : 5 ≤ n)
    {k : ℕ} (hk : k + 1 = n) (dirs : Fin k → Bool)
    (hmax : D.maxInDegree ≤ D.maxOutDegree) {i : ℕ} (hmin : D.minInDegree = i) (hi1 : 1 ≤ i)
    (hi_le : i - 1 ≤ k) {v : V} (hv : D.inDegree v = i)
    (f₁ : (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) hi_le)).Copy
      (D.induce (D.inNeighborSet v)))
    (hb1 : 2 ≤ firstBlockLen dirs (i - 1)) :
    (orientedPath k dirs).ContainsCopy D := by
  classical
  have : Nonempty V := ⟨v⟩
  have hmin_le : i ≤ D.maxOutDegree := hmin ▸ hD.minInDegree_le_maxOutDegree
  have hmin_add : i + D.maxOutDegree = n - 1 := hmin ▸ hcard ▸ hD.minInDegree_add_maxOutDegree
  have hv_out : D.outDegree v = k - i := by
    have := hD.outDegree_add_inDegree v; omega
  let S₁ := D.inNeighborSet v
  let S₂ := D.outNeighborSet v
  have hS1_card : S₁.ncard = i := by rw [← inDegree_eq_ncard, hv]
  have hS2_card : S₂.ncard = k - i := by rw [← outDegree_eq_ncard, hv_out]
  have h2i : 2 * i ≤ k := by omega
  have hd_i1 : dirs ⟨i - 1, by omega⟩ = true :=
    firstBlockLen_true_of_mem dirs (i := i - 1) le_rfl (by omega) (by omega)
  have hd_i : dirs ⟨i, by omega⟩ = true :=
    firstBlockLen_true_of_mem dirs (i := i - 1) (by omega) (by omega) (by omega)
  let d₂ := sliceDirs dirs (i + 1) k le_rfl
  let f₁D : (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) hi_le)).Copy D :=
    (Copy.induce D S₁).comp f₁
  by_cases hT2 : (orientedPath (k - (i + 1)) d₂).ContainsCopy (D.induce S₂)
  · obtain ⟨f₂⟩ := hT2
    let f₂D : (orientedPath (k - (i + 1)) d₂).Copy D := (Copy.induce D S₂).comp f₂
    let f₂c : (orientedPath (k - i - 1)
        (sliceDirs (sliceDirs dirs i k le_rfl) 1 (k - i) le_rfl)).Copy D :=
      orientedPathCast (by omega : k - (i + 1) = k - i - 1)
        (fun t ↦ by simp [d₂, sliceDirs_apply, Nat.add_assoc]) f₂D
    let f₂' := orientedPathCons (dirs := sliceDirs dirs i k le_rfl) (by omega) v f₂c
      (by
        rw [sliceDirs_apply, show (⟨i + 0, by omega⟩ : Fin k) = ⟨i, by omega⟩ from rfl, hd_i,
          orientedPathDirAdj_true, show f₂c 0 = (f₂ 0).1 from by simp [f₂c, f₂D]]
        exact (f₂ 0).2)
      (by
        rintro ⟨t, ht⟩
        have hmem : f₂c t ∈ S₂ := by simp only [f₂c, f₂D, orientedPathCast_apply]; exact (f₂ _).2
        exact not_mem_out_of_eq hD hmem ht)
    refine ⟨orientedPathJoin (by omega : (i - 1) + 1 + (k - i) = k) f₁D f₂' ?_ ?_
      (fun _ ↦ by simp)
      (fun t ↦ by simp [sliceDirs_apply, show i - 1 + 1 + t.val = i + t.val by omega])⟩
    · rw [hd_i1, orientedPathDirAdj_true, orientedPathCons_zero]
      exact (f₁ (Fin.last (i - 1))).2
    · intro t₁ t₂ heq
      have h1 : f₁D t₁ ∈ S₁ := (f₁ t₁).2
      have h2 : f₂' t₂ ∈ insert v S₂ := by
        have hm : f₂' t₂ ∈ Set.range f₂' := ⟨t₂, rfl⟩
        rw [range_orientedPathCons, range_orientedPathCast] at hm
        rcases Set.mem_insert_iff.mp hm with hv1 | ⟨t, ht⟩
        · exact hv1 ▸ Set.mem_insert v S₂
        · exact Set.mem_insert_of_mem v (by rw [← ht]; exact (f₂ t).2)
      rw [heq] at h1
      rcases Set.mem_insert_iff.mp h2 with hv1 | h2S2
      · exact not_mem_in_of_eq hD h1 hv1
      · exact Set.disjoint_left.mp (inNeighborSet_disjoint_outNeighborSet hD v) h1 h2S2
  · have hS2_fcard : Fintype.card S₂ = k - i := by rw [card_coe_eq_ncard, hS2_card]
    have hnot_ex : ¬ ¬ ((D.induce S₂).IsGrunbaumException ∧
        (orientedPath (k - (i + 1)) d₂).IsAntiDirected) := fun hok ↦
      hT2 ((rosenfeldIH_iff n).mp ih (D.induce S₂) (by omega) (hD.induce S₂)
        (k - (i + 1)) d₂ (by omega) hok)
    push Not at hnot_ex
    obtain ⟨hex, had⟩ := hnot_ex
    have hS2_3 : 3 ≤ S₂.ncard := by rcases hex.card_eq with h | h | h <;> omega
    let d₂' := sliceDirs dirs i k le_rfl
    have had' : (orientedPath ((k - i) - 1) (sliceDirs d₂' 1 (k - i) le_rfl)).IsAntiDirected := by
      rw [isAntiDirected_orientedPath_iff] at had ⊢
      intro t ht
      simpa [d₂, d₂', sliceDirs_apply, Nat.add_assoc] using had t (by omega)
    let vi : V := (f₁ (Fin.last (i - 1))).1
    have hvi_S1 : vi ∈ S₁ := (f₁ (Fin.last (i - 1))).2
    by_cases hreach : ∃ x ∈ S₂, D.Adj vi x
    · obtain ⟨x, hxS2, hvix⟩ := hreach
      obtain ⟨g, hg0, hgrange⟩ := exists_copy_insert_source_of_grunbaum (A := S₂) ih hD
        (hD.isLoopless.not_adj_self v) (fun _ hy ↦ hy) (by omega) hex (by omega) had' hxS2
      refine ⟨orientedPathJoin (by omega : (i - 1) + 1 + (k - i) = k) f₁D g ?_ ?_
        (fun _ ↦ by simp)
        (fun t ↦ by simp [d₂', sliceDirs_apply, show i - 1 + 1 + t.val = i + t.val by omega])⟩
      · rw [hd_i1, orientedPathDirAdj_true, hg0]; exact hvix
      · intro t₁ t₂ heq
        have h1 : f₁D t₁ ∈ S₁ := (f₁ t₁).2
        have h2 : g t₂ ∈ insert v S₂ := hgrange ⟨t₂, rfl⟩
        rw [heq] at h1
        rcases Set.mem_insert_iff.mp h2 with hv1 | h2S2
        · exact not_mem_in_of_eq hD h1 hv1
        · exact Set.disjoint_left.mp (inNeighborSet_disjoint_outNeighborSet hD v) h1 h2S2
    · push Not at hreach
      have hvi_not_S2 : vi ∉ S₂ := fun h ↦
        Set.disjoint_left.mp (inNeighborSet_disjoint_outNeighborSet hD v) hvi_S1 h
      have hall_to_vi : ∀ x ∈ S₂, D.Adj x vi := fun x hx ↦
        (hD.adj_or_adj fun h ↦ hvi_not_S2 (by rwa [h])).resolve_left (hreach x hx)
      have hvi_in_le : D.inDegree vi ≤ S₂.ncard := by
        dsimp only [S₂]; rw [← outDegree_eq_ncard]
        exact inDegree_le_outDegree_of_min hD hmax (hv.trans hmin.symm) vi
      have hS2_sub_in : S₂ ⊆ D.inNeighborSet vi := fun x hx ↦ hall_to_vi x hx
      have hvi_in_eq : D.inNeighborSet vi = S₂ :=
        (Set.eq_of_subset_of_ncard_le hS2_sub_in (by rwa [← inDegree_eq_ncard])
          (Set.toFinite _)).symm
      by_cases hi_eq1 : i = 1
      · subst hi_eq1
        have h12 := not_isDirected_and_not_pOneTwo_of_antiDirected_tail (by omega : 3 ≤ k - 1) had'
        have hins_card : Fintype.card (insert vi S₂ : Set V) = S₂.ncard + 1 := by
          rw [card_coe_eq_ncard, Set.ncard_insert_of_notMem hvi_not_S2 (Set.toFinite S₂)]
        obtain ⟨g, hg0⟩ := simple_lemma_dual_part_one ih (hD.induce (insert vi S₂)) (by omega)
          (by omega) (outDegree_insert_eq_zero hD hall_to_vi) (by omega) h12.1
          (fun ⟨h3, hdir, _⟩ ↦ h12.2.2 ⟨h3, hdir⟩)
        let gD : (orientedPath (k - 1) d₂').Copy D := (Copy.induce D (insert vi S₂)).comp g
        have hg0_S2 : gD 0 ∈ S₂ := by
          rcases Set.mem_insert_iff.mp (g 0).2 with h | h
          · exact (hg0 (Subtype.ext h)).elim
          · exact h
        exact ⟨orientedPathCons (by omega : 1 ≤ k) v gD
          (by rw [hd_i1, orientedPathDirAdj_true]; exact hg0_S2)
          (by
            rintro ⟨t, ht⟩
            have hm := (g t).2
            change gD t ∈ insert vi S₂ at hm
            rcases Set.mem_insert_iff.mp hm with h | h
            · exact not_mem_in_of_eq hD hvi_S1 (h.symm.trans ht)
            · exact not_mem_out_of_eq hD h ht)⟩
      · have hi2 : 2 ≤ i := by omega
        let vim1 : V := (f₁ ⟨i - 2, by omega⟩).1
        have hvim1_S1 : vim1 ∈ S₁ := (f₁ ⟨i - 2, by omega⟩).2
        have hne_vi : vim1 ≠ vi := fun h ↦ by
          have hv' := congrArg Fin.val (f₁.injective (Subtype.ext h))
          simp only [Fin.val_last] at hv'; omega
        have hvi_beats_vim1 : D.Adj vi vim1 := by
          refine (hD.adj_or_adj hne_vi.symm).resolve_right fun h ↦ ?_
          have hm : vim1 ∈ S₂ := hvi_in_eq ▸ h
          exact Set.disjoint_left.mp (inNeighborSet_disjoint_outNeighborSet hD v) hvim1_S1 hm
        have hd_i2 : dirs ⟨i - 2, by omega⟩ = false := by
          have hstep := orientedPath_step f₁ ⟨i - 2, by omega⟩
          rw [sliceDirs_apply] at hstep
          cases hd : dirs ⟨i - 2, by omega⟩
          · rfl
          · exfalso
            simp only [Nat.zero_add, hd, orientedPathDirAdj_true, induce_adj] at hstep
            have hc : (⟨i - 2, by omega⟩ : Fin (i - 1)).castSucc = ⟨i - 2, by omega⟩ := rfl
            have hs : (⟨i - 2, by omega⟩ : Fin (i - 1)).succ = Fin.last (i - 1) :=
              Fin.ext (by simp; omega)
            rw [hc, hs] at hstep
            exact hD.isOriented.not_adj_symm hvi_beats_vim1 hstep
        obtain ⟨f₁', hf₁'_last, hf₁'_range⟩ :=
          insert_sink_at_last_true_of_backward hD hi2 (by simpa [sliceDirs_apply] using hd_i2) f₁
        have hex_out : ∃ x ∈ S₂, D.Adj vim1 x := by
          by_contra hno; push Not at hno
          have hsub : insert vi S₂ ⊆ D.inNeighborSet vim1 := by
            intro y hy
            rcases Set.mem_insert_iff.mp hy with rfl | hyS2
            · exact hvi_beats_vim1
            · exact (hD.adj_or_adj fun h ↦
                Set.disjoint_left.mp (inNeighborSet_disjoint_outNeighborSet hD v)
                  hvim1_S1 (by rwa [h])).resolve_left (hno y hyS2)
          have hle_in := Set.ncard_le_ncard hsub (Set.toFinite _)
          rw [Set.ncard_insert_of_notMem hvi_not_S2 (Set.toFinite _), ← inDegree_eq_ncard] at hle_in
          have hmax_in : D.inDegree vim1 ≤ S₂.ncard := by
            dsimp only [S₂]; rw [← outDegree_eq_ncard]
            exact inDegree_le_outDegree_of_min hD hmax (hv.trans hmin.symm) vim1
          omega
        obtain ⟨x, hxS2, hvim1_x⟩ := hex_out
        obtain ⟨g, hg0, hgrange⟩ := exists_copy_insert_sink_of_grunbaum ih hD hvi_not_S2
          hall_to_vi (by omega) hex (by omega) had' hxS2
        refine ⟨orientedPathJoin (by omega : (i - 1) + 1 + (k - i) = k) f₁' g ?_ ?_
          (fun _ ↦ by simp)
          (fun t ↦ by simp [d₂', sliceDirs_apply, show i - 1 + 1 + t.val = i + t.val by omega])⟩
        · rw [hd_i1, orientedPathDirAdj_true, hf₁'_last, hg0]; exact hvim1_x
        · intro t₁ t₂ heq
          have h1 : f₁' t₁ ∈ insert v (S₁ \ {vi}) := hf₁'_range ⟨t₁, rfl⟩
          have h2 : g t₂ ∈ insert vi S₂ := hgrange ⟨t₂, rfl⟩
          rw [heq] at h1
          rcases Set.mem_insert_iff.mp h1 with hv1 | ⟨hS1, hne1⟩ <;>
            rcases Set.mem_insert_iff.mp h2 with hvi2 | hS2
          · exact not_mem_in_of_eq hD hvi_S1 (hvi2.symm.trans hv1)
          · exact not_mem_out_of_eq hD hS2 hv1
          · exact hne1 hvi2
          · exact Set.disjoint_left.mp (inNeighborSet_disjoint_outNeighborSet hD v) hS1 hS2

end CaseTwoB1GeTwo

/-! ### Section 3: Condensation Initial Segment for $b_1 = 1$ (`Thesis.tex` L138) -/

section CondensationSetup

private lemma exists_max_scc {V : Type*} [Finite V] {D : Digraph V} (hD : D.IsTournament)
    {P : D.SCC → Prop} (hne : ∃ C, P C) :
    ∃ C, P C ∧ ∀ C', P C' → C' ≤ C := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  let s : Finset D.SCC := (Finset.univ.image D.toSCC).filter P
  have hs : s.Nonempty := by
    obtain ⟨C, hC⟩ := hne
    obtain ⟨x, hx⟩ := C.carrier_nonempty
    exact ⟨C, Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩, hC⟩⟩
  have hmax : ∀ t : Finset D.SCC, t.Nonempty → ∃ m ∈ t, ∀ x ∈ t, x ≤ m := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro h; exact (Finset.not_nonempty_empty h).elim
    | @insert a u _ ihu =>
      intro _
      by_cases hu : u.Nonempty
      · obtain ⟨m, hm, hmu⟩ := ihu hu
        rcases hD.scc_le_total a m with ham | hma
        · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx ↦ ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hxu
          exacts [ham, hmu x hxu]
        · refine ⟨a, Finset.mem_insert_self a u, fun x hx ↦ ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hxu
          exacts [le_rfl, (hmu x hxu).trans hma]
      · rw [Finset.not_nonempty_iff_eq_empty] at hu; subst hu
        exact ⟨a, Finset.mem_singleton_self a, fun x hx ↦ (Finset.mem_singleton.mp hx) ▸ le_rfl⟩
  obtain ⟨m, hm, hmall⟩ := hmax s hs
  refine ⟨m, (Finset.mem_filter.mp hm).2, fun C' hC' ↦ ?_⟩
  obtain ⟨x, hx⟩ := C'.carrier_nonempty
  exact hmall C' (Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩, hC'⟩)

/-- **Condensation initial-segment setup** (`Thesis.tex` L138, exported for `CaseTwoB`): given
`w ∉ D.outNeighborSet v` with an out-neighbor in `T₂ = D.induce (D.outNeighborSet v)`, there
exists an initial condensation segment `I ⊆ D.outNeighborSet v` (`s = I.ncard ≥ 1`) spanned by a
directed path `q` ending in `N^+(w)` such that every `x ∈ I` beats every `y ∈ T₂ - I` and every
`y ∈ T₂ - I` beats `w`. -/
theorem exists_directedPath_initial_segment_ending_in_out {V : Type*} [Finite V]
    {D : Digraph V} (hD : D.IsTournament) {v w : V} (hw : w ∉ D.outNeighborSet v)
    (hreach : ∃ u ∈ D.outNeighborSet v, D.Adj w u) :
    ∃ (I : Set V) (s : ℕ) (q : (orientedPath (s - 1) (directedDirs true (s - 1))).Copy D),
      I ⊆ D.outNeighborSet v ∧ I.ncard = s ∧ 1 ≤ s ∧ Set.range q = I ∧
      D.Adj w (q (Fin.last (s - 1))) ∧
      (∀ x ∈ I, ∀ y ∈ D.outNeighborSet v \ I, D.Adj x y) ∧
      (∀ y ∈ D.outNeighborSet v \ I, D.Adj y w) := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  let S₂ := D.outNeighborSet v
  let T₂ := D.induce S₂
  have hT₂ : T₂.IsTournament := hD.induce S₂
  obtain ⟨u₀, hu₀, hwu₀⟩ := hreach
  obtain ⟨C, ⟨u₁, hu₁C, hwu₁⟩, hCmax⟩ := exists_max_scc hT₂
    (P := fun C : T₂.SCC ↦ ∃ u : S₂, u ∈ C.carrier ∧ D.Adj w u.1)
    ⟨T₂.toSCC ⟨u₀, hu₀⟩, ⟨u₀, hu₀⟩, rfl, hwu₀⟩
  obtain ⟨m, q₀, hm, hqlast, hqrange⟩ := scc_initial_segment_directedPath_ending hT₂ C hu₁C
  let I : Set V := Subtype.val '' {u : S₂ | T₂.toSCC u ≤ C}
  have hI_sub : I ⊆ S₂ := by rintro _ ⟨u, _, rfl⟩; exact u.2
  have hI_card : I.ncard = m + 1 := by
    rw [Set.ncard_image_of_injective _ Subtype.val_injective, ← hm]
  let q : (orientedPath ((m + 1) - 1) (directedDirs true ((m + 1) - 1))).Copy D :=
    orientedPathCast (by omega) (fun _ ↦ rfl) ((Copy.induce D S₂).comp q₀)
  refine ⟨I, m + 1, q, hI_sub, hI_card, Nat.succ_pos m, ?_, ?_, ?_, ?_⟩
  · ext z
    simp only [Set.mem_range, q, orientedPathCast_apply, Copy.comp_apply, Copy.induce_apply,
      I, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨t, rfl⟩
      have hmem : q₀ (t.cast (by omega)) ∈ {u : S₂ | T₂.toSCC u ≤ C} := by
        rw [← hqrange]; exact ⟨_, rfl⟩
      exact ⟨q₀ (t.cast (by omega)), hmem, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      have hmem : u ∈ Set.range q₀ := by rw [hqrange]; exact hu
      obtain ⟨t, rfl⟩ := hmem
      exact ⟨t.cast (by omega), rfl⟩
  · have hqend : q (Fin.last ((m + 1) - 1)) = u₁.1 := by
      rw [show q (Fin.last ((m + 1) - 1)) = (q₀ (Fin.last m)).1 from by
        simp only [q, orientedPathCast_apply, Copy.comp_apply, Copy.induce_apply]
        congr 2]
      exact congrArg Subtype.val hqlast
    rw [hqend]; exact hwu₁
  · intro x hx y ⟨hyS2, hyNotI⟩
    rcases hx with ⟨ux, hux, rfl⟩
    have hnotle : ¬ T₂.toSCC ⟨y, hyS2⟩ ≤ C := fun hle ↦ hyNotI ⟨⟨y, hyS2⟩, hle, rfl⟩
    have hlt : T₂.toSCC ux < T₂.toSCC ⟨y, hyS2⟩ := by
      rcases hT₂.scc_le_total C (T₂.toSCC ⟨y, hyS2⟩) with hle | hle
      · exact lt_of_le_of_lt hux (lt_of_le_of_ne hle fun h ↦ hnotle (le_of_eq h.symm))
      · exact (hnotle hle).elim
    exact induce_adj.mp (hT₂.adj_of_toSCC_lt hlt rfl rfl)
  · intro y ⟨hyS2, hyNotI⟩
    have hne : y ≠ w := fun h ↦ hw (h ▸ hyS2)
    refine (hD.adj_or_adj hne).resolve_right fun hwy ↦ ?_
    have hle : T₂.toSCC ⟨y, hyS2⟩ ≤ C := hCmax (T₂.toSCC ⟨y, hyS2⟩) ⟨⟨y, hyS2⟩, rfl, hwy⟩
    exact hyNotI ⟨⟨y, hyS2⟩, hle, rfl⟩

end CondensationSetup

/-! ### Section 4: Case 2, Subcase $b_1 = 1$, $s > b_2$ (`Thesis.tex` L139) -/

section CaseTwoSGtB2

/-- **Case 2, Subcase `b₁ = 1`, `s > b₂`** (`Thesis.tex` L139): given the condensation initial
segment `I ⊆ D.outNeighborSet v` of size `s > b₂` spanned by a directed path `q` ending in
`N^+(v_i)`, `D` contains a spanning copy of `orientedPath k dirs`. -/
theorem case_two_s_gt_b2 {V : Type u} [Fintype V] {D : Digraph V} {n : ℕ}
    (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) (hcard : Fintype.card V = n) (hn5 : 5 ≤ n)
    {k : ℕ} (hk : k + 1 = n) (dirs : Fin k → Bool)
    {i : ℕ} (hmin : D.minInDegree = i) (hi1 : 1 ≤ i) (hi_le : i - 1 ≤ k)
    {v : V} (hv : D.inDegree v = i)
    (f₁ : (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) hi_le)).Copy
      (D.induce (D.inNeighborSet v)))
    (hb1 : firstBlockLen dirs (i - 1) = 1)
    {I : Set V} {s : ℕ} (q : (orientedPath (s - 1) (directedDirs true (s - 1))).Copy D)
    (hI_sub : I ⊆ D.outNeighborSet v) (hI_card : I.ncard = s) (hs1 : 1 ≤ s)
    (hq_range : Set.range q = I)
    (hq_last : D.Adj (f₁ (Fin.last (i - 1))).1 (q (Fin.last (s - 1))))
    (hs_gt : firstBlockLen (flipDirs dirs) i < s) :
    (orientedPath k dirs).ContainsCopy D := by
  classical
  have : Nonempty V := ⟨v⟩
  have hmin_le : i ≤ D.maxOutDegree := hmin ▸ hD.minInDegree_le_maxOutDegree
  have hmin_add : i + D.maxOutDegree = n - 1 := hmin ▸ hcard ▸ hD.minInDegree_add_maxOutDegree
  have hv_out : D.outDegree v = k - i := by have := hD.outDegree_add_inDegree v; omega
  let S₁ := D.inNeighborSet v
  let S₂ := D.outNeighborSet v
  have hS2_card : S₂.ncard = k - i := by rw [← outDegree_eq_ncard, hv_out]
  have hs_le : s ≤ k - i := by
    rw [← hI_card, ← hS2_card]; exact Set.ncard_le_ncard hI_sub (Set.toFinite S₂)
  set b₂ := firstBlockLen (flipDirs dirs) i
  have hd_i1 : dirs ⟨i - 1, by omega⟩ = true :=
    firstBlockLen_true_of_mem dirs (i := i - 1) le_rfl (by omega) (by omega)
  have hd_i : dirs ⟨i, by omega⟩ = false := by
    have hsp := (firstBlockLen_spec dirs (i - 1)).2 (by omega)
    simpa [hb1, Nat.sub_add_cancel hi1] using hsp
  have hb2_ge1 : 1 ≤ b₂ := one_le_firstBlockLen (flipDirs dirs) (by omega) (by simp [hd_i])
  have hd_b2 : ∀ t (ht1 : i ≤ t) (ht2 : t < i + b₂) (htk : t < k), dirs ⟨t, htk⟩ = false := by
    intro t ht1 ht2 htk
    have h := firstBlockLen_true_of_mem (flipDirs dirs) ht1 ht2 htk
    simpa [flipDirs_apply] using h
  have hd_after : dirs ⟨i + b₂, by omega⟩ = true := by
    have h := (firstBlockLen_spec (flipDirs dirs) i).2 (by omega)
    simpa [flipDirs_apply] using h
  let qSub := orientedPathSubslice q (s - b₂) (s - 1) (by omega) le_rfl
  let qRev := orientedPathReverse qSub
  let qRevCast : (orientedPath (b₂ - 1)
      (fun t : Fin (b₂ - 1) ↦ dirs ⟨i + t.val, by omega⟩)).Copy D :=
    orientedPathCast (by omega : (s - 1) - (s - b₂) = b₂ - 1)
      (fun t ↦ by
        simp only [reverseDirs_apply, sliceDirs_apply, directedDirs_apply, Bool.not_true]
        exact (hd_b2 (i + t.val) (by omega) (by omega) (by omega)).symm)
      qRev
  have hqRev_zero : qRevCast 0 = q (Fin.last (s - 1)) := by
    simp only [qRevCast, qRev, qSub, orientedPathCast_zero, orientedPathReverse_zero,
      orientedPathSubslice_last]; congr 1
  have hqRev_last : qRevCast (Fin.last (b₂ - 1)) = q ⟨s - b₂, by omega⟩ := by
    simp only [qRevCast, qRev, qSub, orientedPathCast_last, orientedPathReverse_last,
      orientedPathSubslice_zero]
  let U : Set V := Set.range qRevCast
  have hU_sub_I : U ⊆ I := by
    rw [← hq_range]
    rintro _ ⟨t, rfl⟩
    simp only [qRevCast, qRev, qSub, orientedPathCast_apply, orientedPathReverse_apply,
      orientedPathSubslice_apply]
    exact ⟨_, rfl⟩
  have hU_sub_S2 : U ⊆ S₂ := hU_sub_I.trans hI_sub
  have hU_card : U.ncard = b₂ := by
    have h := Set.ncard_range_of_injective qRevCast.injective
    simpa [U, Nat.card_eq_fintype_card, Nat.sub_add_cancel hb2_ge1] using h
  let u₁ : V := q ⟨s - b₂ - 1, by omega⟩
  have hu₁_I : u₁ ∈ I := by rw [← hq_range]; exact ⟨_, rfl⟩
  have hu₁_not_U : u₁ ∉ U := by
    rintro ⟨t, ht⟩
    simp only [qRevCast, qRev, qSub, orientedPathCast_apply, orientedPathReverse_apply,
      orientedPathSubslice_apply] at ht
    have hv' := congrArg Fin.val (q.injective ht)
    dsimp at hv'; omega
  have hu₁_adj_u₂ : D.Adj u₁ (q ⟨s - b₂, by omega⟩) := by
    have hstep := orientedPath_step q ⟨s - b₂ - 1, by omega⟩
    simp only [directedDirs_apply, orientedPathDirAdj_true] at hstep
    rwa [show (⟨s - b₂ - 1, by omega⟩ : Fin (s - 1)).castSucc = ⟨s - b₂ - 1, by omega⟩ from rfl,
      show (⟨s - b₂ - 1, by omega⟩ : Fin (s - 1)).succ = ⟨s - b₂, by omega⟩ from
        Fin.ext (by dsimp; omega)] at hstep
  let R : Set V := S₂ \ U
  have hR_card : R.ncard = k - (i + b₂) := by
    rw [Set.ncard_sdiff hU_sub_S2 (Set.toFinite U), hS2_card, hU_card]; omega
  let f₁D : (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) hi_le)).Copy D :=
    (Copy.induce D S₁).comp f₁
  let dTail := sliceDirs dirs (i + b₂ + 1) k le_rfl
  by_cases hR : (orientedPath (k - (i + b₂ + 1)) dTail).ContainsCopy (D.induce R)
  · obtain ⟨g⟩ := hR
    let gD : (orientedPath (k - (i + b₂ + 1)) dTail).Copy D := (Copy.induce D R).comp g
    have hgm : ∀ t, gD t ∈ R := fun t ↦ (g t).2
    obtain ⟨gV, hgV0, hgVr⟩ := orientedPathConsSlice (by omega : i + b₂ < k) rfl v gD
      (by rw [hd_after, orientedPathDirAdj_true]; exact (hgm 0).1)
      (by rintro ⟨t, ht⟩; exact not_mem_out_of_eq hD (hgm t).1 ht)
    let right := orientedPathJoin (dirs := sliceDirs dirs i k le_rfl)
      (by omega : (b₂ - 1) + 1 + (k - (i + b₂)) = k - i) qRevCast gV
      (by
        rw [sliceDirs_apply, show (⟨i + (b₂ - 1), by omega⟩ : Fin k) =
          ⟨i + b₂ - 1, by omega⟩ from Fin.ext (by dsimp; omega),
          hd_b2 (i + b₂ - 1) (by omega) (by omega) (by omega), orientedPathDirAdj_false, hgV0]
        exact hU_sub_S2 ⟨Fin.last (b₂ - 1), rfl⟩)
      (fun t₁ t₂ heq ↦ by
        have h1 : qRevCast t₁ ∈ U := ⟨t₁, rfl⟩
        have h2 : gV t₂ ∈ insert v (Set.range gD) := hgVr ▸ ⟨t₂, rfl⟩
        rw [← heq] at h2
        rcases Set.mem_insert_iff.mp h2 with hv' | ⟨t, ht⟩
        · exact not_mem_out_of_eq hD (hU_sub_S2 h1) hv'
        · exact (ht ▸ hgm t).2 h1)
      (fun _ ↦ by simp [sliceDirs_apply])
      (fun t ↦ by simp [sliceDirs_apply, show i + (b₂ - 1 + 1 + t.val) = i + b₂ + t.val by omega])
    refine ⟨orientedPathJoin (by omega : (i - 1) + 1 + (k - i) = k) f₁D right ?_ ?_
      (fun _ ↦ by simp)
      (fun t ↦ by simp [sliceDirs_apply, show i - 1 + 1 + t.val = i + t.val by omega])⟩
    · rw [hd_i1, orientedPathDirAdj_true, orientedPathJoin_zero, hqRev_zero]; exact hq_last
    · intro t₁ t₂ heq
      have h1 : f₁D t₁ ∈ S₁ := (f₁ t₁).2
      have hm : right t₂ ∈ Set.range right := ⟨t₂, rfl⟩
      rw [range_orientedPathJoin, hgVr, ← heq] at hm
      rcases hm with hU | hV
      · exact Set.disjoint_left.mp (inNeighborSet_disjoint_outNeighborSet hD v) h1 (hU_sub_S2 hU)
      · rcases Set.mem_insert_iff.mp hV with hv' | ⟨t, ht⟩
        · exact not_mem_in_of_eq hD h1 hv'
        · exact Set.disjoint_left.mp (inNeighborSet_disjoint_outNeighborSet hD v) h1 (ht ▸ hgm t).1
  · have hR_fcard : Fintype.card R = k - (i + b₂) := by rw [card_coe_eq_ncard, hR_card]
    have hnot_ex : ¬ ¬ ((D.induce R).IsGrunbaumException ∧
        (orientedPath (k - (i + b₂ + 1)) dTail).IsAntiDirected) := fun hok ↦
      hR ((rosenfeldIH_iff n).mp ih (D.induce R) (by omega) (hD.induce R)
        (k - (i + b₂ + 1)) dTail (by omega) hok)
    push Not at hnot_ex
    obtain ⟨hex, had⟩ := hnot_ex
    have had' : (orientedPath ((k - (i + b₂)) - 1)
        (sliceDirs (sliceDirs dirs (i + b₂) k le_rfl) 1 (k - (i + b₂)) le_rfl)).IsAntiDirected := by
      rw [isAntiDirected_orientedPath_iff] at had ⊢
      intro t ht
      simpa [dTail, sliceDirs_apply, Nat.add_assoc] using had t (by omega)
    have hv_not_R : v ∉ R := fun h ↦ hD.isLoopless.not_adj_self v h.1
    obtain ⟨g, hg0, hgrange⟩ := exists_copy_insert_source_of_grunbaum (A := R) ih hD hv_not_R
      (fun _ hy ↦ hy.1) (by omega) hex (by omega) had' ⟨hI_sub hu₁_I, hu₁_not_U⟩
    let right := orientedPathJoin (dirs := sliceDirs dirs i k le_rfl)
      (by omega : (b₂ - 1) + 1 + (k - (i + b₂)) = k - i) qRevCast g
      (by
        rw [sliceDirs_apply, show (⟨i + (b₂ - 1), by omega⟩ : Fin k) =
          ⟨i + b₂ - 1, by omega⟩ from Fin.ext (by dsimp; omega),
          hd_b2 (i + b₂ - 1) (by omega) (by omega) (by omega), orientedPathDirAdj_false,
          hqRev_last, hg0]
        exact hu₁_adj_u₂)
      (fun t₁ t₂ heq ↦ by
        have h1 : qRevCast t₁ ∈ U := ⟨t₁, rfl⟩
        have h2 : g t₂ ∈ insert v R := hgrange ⟨t₂, rfl⟩
        rw [heq] at h1
        rcases Set.mem_insert_iff.mp h2 with hv' | hR2
        · exact not_mem_out_of_eq hD (hU_sub_S2 h1) hv'
        · exact hR2.2 h1)
      (fun _ ↦ by simp [sliceDirs_apply])
      (fun t ↦ by simp [sliceDirs_apply, show i + (b₂ - 1 + 1 + t.val) = i + b₂ + t.val by omega])
    refine ⟨orientedPathJoin (by omega : (i - 1) + 1 + (k - i) = k) f₁D right ?_ ?_
      (fun _ ↦ by simp)
      (fun t ↦ by simp [sliceDirs_apply, show i - 1 + 1 + t.val = i + t.val by omega])⟩
    · rw [hd_i1, orientedPathDirAdj_true, orientedPathJoin_zero, hqRev_zero]; exact hq_last
    · intro t₁ t₂ heq
      have h1 : f₁D t₁ ∈ S₁ := (f₁ t₁).2
      have h2 : right t₂ ∈ insert v S₂ := by
        have hm : right t₂ ∈ Set.range right := ⟨t₂, rfl⟩
        rw [range_orientedPathJoin] at hm
        rcases hm with hU | hG
        · exact Set.mem_insert_of_mem v (hU_sub_S2 hU)
        · rcases Set.mem_insert_iff.mp (hgrange hG) with hv' | hR2
          · exact hv' ▸ Set.mem_insert v S₂
          · exact Set.mem_insert_of_mem v hR2.1
      rw [heq] at h1
      rcases Set.mem_insert_iff.mp h2 with hv' | hS2
      · exact not_mem_in_of_eq hD h1 hv'
      · exact Set.disjoint_left.mp (inNeighborSet_disjoint_outNeighborSet hD v) h1 hS2

end CaseTwoSGtB2

end Papers.arxiv_2011_14394
