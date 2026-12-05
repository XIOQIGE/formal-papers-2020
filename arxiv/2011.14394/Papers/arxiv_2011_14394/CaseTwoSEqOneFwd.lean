module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Charbel Bou Hanna, "Paths in tournaments, a simple proof of Rosenfeld's Conjecture",
arXiv:2011.14394 (v1), https://arxiv.org/abs/2011.14394v1. Original paper copyright (c) 2020
Charbel Bou Hanna, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2011_14394.CaseTwoA

/-!
# Case 2 (Part E): $T_1 \supseteq x_1 \dots x_i$ with $b_1 = 1, s = 1$, Forward Arc or $i = 1$

Formalizes the final subcase of Case 2 in the proof of Theorem 4 (`Thesis.tex` L250 end):
$b_1 = 1$, $s = 1$, $2 \le b_2$, and $(x_{i-1}, x_i) \in E(P)$ or $i = 1$, together with the
explicit symmetric $9$-vertex construction ($|T_1| = |T_2| = 4$) and the regularity/path-ending
helpers needed for the $|T_1| = |T_2|$ symmetry reduction, from Charbel Bou Hanna, "Paths in
tournaments, a simple proof of Rosenfeld's Conjecture" (`arXiv:2011.14394v1`).

## Main declarations

- `Papers.arxiv_2011_14394.case_two_s_eq_one_forward_or_residual`
- `Papers.arxiv_2011_14394.case_two_s_eq_one_fwd_card4_symm`
- `Papers.arxiv_2011_14394.exists_inNeighbor_in_T1_diff_sink_of_card_ge6`
- `Papers.arxiv_2011_14394.exists_copy_pThree_reverse_ending_at_of_tFourPlus`

## Source correspondence

- `arXiv:2011.14394v1` (`Thesis.tex`, Section 2, Proof of Theorem 4, Case 2, `L250`):
  - Forward-arc / $i = 1$ construction and $b_2 = 3$ resolution vs. $b_2 = 2$ Grünbaum residual
    (`case_two_s_eq_one_forward_or_residual`);
  - Explicit $9$-vertex symmetric configuration $Q' u_1 b c d b' a Q''$
    (`case_two_s_eq_one_fwd_card4_symm`);
  - Degree-counting helper for $|T_1| = |T_2| \in \{6, 8\}$
    (`exists_inNeighbor_in_T1_diff_sink_of_card_ge6`);
  - Reversed $4$-vertex path ending at any cyclic-triangle vertex in $T^+_4$
    (`exists_copy_pThree_reverse_ending_at_of_tFourPlus`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2011_14394

open Digraph Finset Function

universe u

/-! ### Section 0: Internal Set, Slice-Gluing, and Injectivity Helpers -/

section Helpers

private lemma card_coe_eq_ncard {V : Type*} (S : Set V) [Fintype S] :
    Fintype.card S = S.ncard :=
  Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq S)

private lemma inNeighborSet_disjoint_outNeighborSet {V : Type*} {D : Digraph V}
    (hD : D.IsTournament) (v : V) : Disjoint (D.inNeighborSet v) (D.outNeighborSet v) :=
  Set.disjoint_left.mpr fun _ hx hy ↦ hD.isOriented.not_adj_symm hx hy

private lemma injective_of_lt_ne {V : Type*} {m : ℕ} (p : Fin m → V)
    (h : ∀ i j : Fin m, i < j → p i ≠ p j) : Function.Injective p := fun i j hij ↦ by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact (h i j hlt hij).elim
  · rfl
  · exact (h j i hgt hij.symm).elim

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
  orientedPathJoin (by omega : 0 + 1 + (b - (a + 1)) = b - a)
    (orientedPathSingleton D w) f
    (by simpa [sliceDirs_apply, orientedPathSingleton_apply] using hadj)
    (fun i j h ↦ hw ⟨j, h.symm.trans (orientedPathSingleton_apply D w i)⟩)
    (fun i ↦ i.elim0)
    (fun i ↦ by simp only [sliceDirs_apply]; congr 1; ext; dsimp; omega)

private lemma sliceCons_zero {a b : ℕ} (hab : a + 1 ≤ b) (hbk : b ≤ k)
    {w : V} {f : (orientedPath (b - (a + 1)) (sliceDirs dirs (a + 1) b hbk)).Copy D}
    {hw : w ∉ Set.range f}
    {hadj : D.orientedPathDirAdj (dirs ⟨a, by omega⟩) w (f 0)} :
    sliceCons hab hbk w f hw hadj 0 = w := by simp [sliceCons]

private lemma range_sliceCons {a b : ℕ} (hab : a + 1 ≤ b) (hbk : b ≤ k)
    {w : V} {f : (orientedPath (b - (a + 1)) (sliceDirs dirs (a + 1) b hbk)).Copy D}
    {hw : w ∉ Set.range f}
    {hadj : D.orientedPathDirAdj (dirs ⟨a, by omega⟩) w (f 0)} :
    Set.range (sliceCons hab hbk w f hw hadj) = insert w (Set.range f) := by
  simp [sliceCons, range_orientedPathJoin, range_orientedPathSingleton]

private lemma containsCopy_of_sliceZero
    (f : (orientedPath (k - 0) (sliceDirs dirs 0 k le_rfl)).Copy D) :
    (orientedPath k dirs).ContainsCopy D :=
  ⟨orientedPathCast (Nat.sub_zero k) (fun t ↦ by simp [sliceDirs_apply]) f⟩

end SliceOps

end Helpers

/-! ### Section 1: Forward-Arc / $i = 1$ Construction and $b_2 = 2$ Residual -/

section ForwardOrResidual

/-- Build the prefix `v₁ ... v_{i-1} v` of `dirs[0 .. i-1)` ending at `v` inside
`insert v (D.inNeighborSet v \ {v_i})`, uniformly covering both `i = 1` and `2 ≤ i`. -/
private lemma build_forward_prefix {V : Type*} {D : Digraph V} (hD : D.IsTournament)
    {k i : ℕ} {dirs : Fin k → Bool} (hi1 : 1 ≤ i) (hi_le : i - 1 ≤ k) {v : V}
    (f₁ : (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) hi_le)).Copy
      (D.induce (D.inNeighborSet v)))
    (hfwd : i = 1 ∨ ∃ h : i - 2 < k, dirs ⟨i - 2, h⟩ = true) :
    ∃ pref : (orientedPath ((i - 1) - 0) (sliceDirs dirs 0 (i - 1) hi_le)).Copy D,
      pref (Fin.last ((i - 1) - 0)) = v ∧
        Set.range pref ⊆ insert v (D.inNeighborSet v \ {(f₁ (Fin.last (i - 1))).1}) := by
  set vi : V := (f₁ (Fin.last (i - 1))).1
  rcases hfwd with rfl | ⟨hi2_lt, hd_i2⟩
  · let pref : (orientedPath (0 - 0) (sliceDirs dirs 0 0 hi_le)).Copy D :=
      orientedPathCast rfl (fun t ↦ t.elim0) (orientedPathSingleton D v)
    refine ⟨pref, by simp [pref], ?_⟩
    rw [range_orientedPathCast, range_orientedPathSingleton]
    exact Set.singleton_subset_iff.mpr (Set.mem_insert v _)
  · by_cases hi_eq : i = 1
    · subst hi_eq
      let pref : (orientedPath (0 - 0) (sliceDirs dirs 0 0 hi_le)).Copy D :=
        orientedPathCast rfl (fun t ↦ t.elim0) (orientedPathSingleton D v)
      refine ⟨pref, by simp [pref], ?_⟩
      rw [range_orientedPathCast, range_orientedPathSingleton]
      exact Set.singleton_subset_iff.mpr (Set.mem_insert v _)
    · have hi2 : 2 ≤ i := by omega
      let sub0 : (orientedPath ((i - 2) - 0)
          (sliceDirs (sliceDirs dirs 0 (i - 1) hi_le) 0 (i - 2) (by omega))).Copy
            (D.induce (D.inNeighborSet v)) :=
        orientedPathSubslice f₁ 0 (i - 2) (Nat.zero_le _) (by omega)
      let sub : (orientedPath ((i - 2) - 0) (sliceDirs dirs 0 (i - 2) (by omega))).Copy D :=
        orientedPathCast rfl (fun t ↦ by simp [sliceDirs_apply])
          ((Copy.induce D (D.inNeighborSet v)).comp sub0)
      have hsub_range : Set.range sub ⊆ D.inNeighborSet v \ {vi} := by
        rintro x ⟨t, rfl⟩
        simp only [sub, sub0, orientedPathCast_apply, Copy.comp_apply, Copy.induce_apply,
          orientedPathSubslice_apply, Set.mem_sdiff, Set.mem_singleton_iff]
        refine ⟨(f₁ ⟨0 + (t.cast _).val, _⟩).2, fun heq ↦ ?_⟩
        have hfin : (⟨0 + (t.cast (congrArg (· + 1) rfl.symm)).val, by omega⟩ :
            Fin ((i - 1) + 1)) = Fin.last (i - 1) :=
          f₁.injective (Subtype.ext heq)
        have hval := congrArg Fin.val hfin
        simp only [Fin.val_last, Fin.val_cast, Nat.zero_add] at hval
        have ht_lt : t.val < (i - 2) - 0 + 1 := t.isLt
        omega
      have hv_not_sub : v ∉ Set.range sub := fun hv_mem ↦
        hD.isLoopless.not_adj_self v (hsub_range hv_mem).1
      have hsub_last_in : sub (Fin.last ((i - 2) - 0)) ∈ D.inNeighborSet v :=
        (hsub_range ⟨Fin.last ((i - 2) - 0), rfl⟩).1
      have hbridge : D.orientedPathDirAdj (dirs ⟨i - 2, by omega⟩)
          (sub (Fin.last ((i - 2) - 0))) v := by
        rw [show (⟨i - 2, by omega⟩ : Fin k) = ⟨i - 2, hi2_lt⟩ from rfl,
          hd_i2, orientedPathDirAdj_true]
        exact hsub_last_in
      let pref0 := sliceSnoc (dirs := dirs) (a := 0) (m := i - 2)
        (Nat.zero_le _) (by omega) sub v hv_not_sub hbridge
      let pref : (orientedPath ((i - 1) - 0) (sliceDirs dirs 0 (i - 1) hi_le)).Copy D :=
        orientedPathCast (by omega) (fun t ↦ by simp [sliceDirs_apply]) pref0
      refine ⟨pref, ?_, ?_⟩
      · simp only [pref, orientedPathCast_last]
        exact sliceSnoc_last (Nat.zero_le _) (by omega)
      · rw [range_orientedPathCast, range_sliceSnoc]
        exact Set.insert_subset_insert hsub_range

/-- **Case 2 ($b_1 = 1$, $s = 1$, $2 \le b_2$, forward arc or $i = 1$)** (`Thesis.tex` L250 end):
either `D` contains a spanning copy of `orientedPath k dirs`, or `b₂ = 2`,
`D.induce (D.outNeighborSet v \ {u₁})` is a Grünbaum exception, `i + 2 < k` with
`dirs ⟨i + 2, _⟩ = true`, and the tail `dirs[i + 2 .. k)` is anti-directed. -/
theorem case_two_s_eq_one_forward_or_residual {V : Type u} [Fintype V] {D : Digraph V} {n : ℕ}
    (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) (hcard : Fintype.card V = n) (hn5 : 5 ≤ n)
    {k : ℕ} (hk : k + 1 = n) (dirs : Fin k → Bool)
    {i : ℕ} (hmin : D.minInDegree = i) (hi1 : 1 ≤ i) (hi_le : i - 1 ≤ k)
    {v : V} (hv : D.inDegree v = i)
    (f₁ : (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) hi_le)).Copy
      (D.induce (D.inNeighborSet v)))
    (hb1 : firstBlockLen dirs (i - 1) = 1)
    (hfwd : i = 1 ∨ ∃ h : i - 2 < k, dirs ⟨i - 2, h⟩ = true)
    {u₁ : V} (hu₁ : u₁ ∈ D.outNeighborSet v)
    (hvi_u1 : D.Adj (f₁ (Fin.last (i - 1))).1 u₁)
    (hu₁_dom : ∀ y ∈ D.outNeighborSet v \ {u₁}, D.Adj u₁ y)
    (hR_dom : ∀ y ∈ D.outNeighborSet v \ {u₁}, D.Adj y (f₁ (Fin.last (i - 1))).1)
    (hb2 : 2 ≤ firstBlockLen (flipDirs dirs) i) :
    (orientedPath k dirs).ContainsCopy D ∨
      (firstBlockLen (flipDirs dirs) i = 2 ∧
        (∃ _ : Fintype ↑(D.outNeighborSet v \ {u₁}),
          (D.induce (D.outNeighborSet v \ {u₁})).IsGrunbaumException) ∧
        ∃ h : i + 2 < k, dirs ⟨i + 2, h⟩ = true ∧
          (orientedPath (k - (i + 2)) (sliceDirs dirs (i + 2) k le_rfl)).IsAntiDirected) := by
  classical
  let S₁ : Set V := D.inNeighborSet v
  let S₂ : Set V := D.outNeighborSet v
  let R : Set V := S₂ \ {u₁}
  set vi : V := (f₁ (Fin.last (i - 1))).1
  have hvi_S1 : vi ∈ S₁ := (f₁ (Fin.last (i - 1))).2
  have hdisj : Disjoint S₁ S₂ := inNeighborSet_disjoint_outNeighborSet hD v
  have hdeg_sum : D.outDegree v + D.inDegree v = Fintype.card V - 1 := hD.outDegree_add_inDegree v
  have hv_min : D.inDegree v = D.minInDegree := hv.trans hmin.symm
  have hi_le_k : i ≤ k := by rw [← hmin, ← hv_min]; omega
  have hS2_ncard : S₂.ncard = k - i := by
    change (D.outNeighborSet v).ncard = k - i
    rw [← outDegree_eq_ncard]
    omega
  have hb2_le : i + firstBlockLen (flipDirs dirs) i ≤ k :=
    add_firstBlockLen_le (flipDirs dirs) i hi_le_k
  have hi2_le_k : i + 2 ≤ k := by omega
  have hR_ncard : R.ncard = k - i - 1 := by
    change (S₂ \ {u₁}).ncard = k - i - 1
    rw [Set.ncard_sdiff_singleton_of_mem hu₁, hS2_ncard]
  have hR_card : Fintype.card R = k - i - 1 := by rw [card_coe_eq_ncard, hR_ncard]
  have hd_im1 : dirs ⟨i - 1, by omega⟩ = true :=
    firstBlockLen_true_of_mem dirs le_rfl (by omega) (by omega)
  have hd_b2 : ∀ (j : ℕ), i ≤ j → j < i + firstBlockLen (flipDirs dirs) i →
      ∀ (hj : j < k), dirs ⟨j, hj⟩ = false := fun j hij hjb hj ↦ by
    have hf := firstBlockLen_true_of_mem (flipDirs dirs) hij hjb hj
    simpa [flipDirs_apply] using hf
  have hd_i : dirs ⟨i, by omega⟩ = false := hd_b2 i le_rfl (by omega) (by omega)
  have hd_i1 : dirs ⟨i + 1, by omega⟩ = false := hd_b2 (i + 1) (by omega) (by omega) (by omega)
  obtain ⟨pref, hpref_last, hpref_range⟩ := build_forward_prefix hD hi1 hi_le f₁ hfwd
  have hpref_disj_aux : Disjoint (insert v (S₁ \ {vi})) (insert vi S₂) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff] at hx1 hx2
    rcases hx1 with rfl | ⟨hxS1, hxne⟩
    · rcases hx2 with hveq | hvS2
      · rw [← hveq] at hvi_S1
        exact hD.isLoopless.not_adj_self x hvi_S1
      · exact hD.isLoopless.not_adj_self x hvS2
    · rcases hx2 with rfl | hxS2
      · exact hxne rfl
      · exact Set.disjoint_left.mp hdisj hxS1 hxS2
  by_cases hQ : (orientedPath (k - (i + 2))
      (sliceDirs dirs (i + 2) k le_rfl)).ContainsCopy (D.induce R)
  · -- Branch 1: `R` contains `Q ≡ x_{i+3} ... x_n`; glue `pref u₁ v_i Q`.
    obtain ⟨Q₀⟩ := hQ
    let Q : (orientedPath (k - (i + 2)) (sliceDirs dirs (i + 2) k le_rfl)).Copy D :=
      (Copy.induce D R).comp Q₀
    have hQ_range : Set.range Q ⊆ R := by
      rintro _ ⟨t, rfl⟩; exact (Q₀ t).2
    have hQ0_R : Q 0 ∈ R := hQ_range ⟨0, rfl⟩
    have hvi_not_Q : vi ∉ Set.range Q := fun h ↦
      Set.disjoint_left.mp hdisj hvi_S1 (hQ_range h).1
    let viQ := sliceCons (dirs := dirs) (a := i + 1) (b := k) (by omega) le_rfl
      vi Q hvi_not_Q (by rw [hd_i1, orientedPathDirAdj_false]; exact hR_dom _ hQ0_R)
    have hviQ_range : Set.range viQ ⊆ insert vi R := by
      rw [range_sliceCons]; exact Set.insert_subset_insert hQ_range
    have hu1_not_viQ : u₁ ∉ Set.range viQ := fun h ↦ by
      rcases hviQ_range h with heq | hR
      · exact Set.disjoint_left.mp hdisj (heq ▸ hvi_S1) hu₁
      · exact hR.2 rfl
    let u₁ViQ := sliceCons (dirs := dirs) (a := i) (b := k) (by omega) le_rfl
      u₁ viQ hu1_not_viQ (by rw [hd_i, orientedPathDirAdj_false, sliceCons_zero]; exact hvi_u1)
    have hu1ViQ_range : Set.range u₁ViQ ⊆ insert vi S₂ := by
      rw [range_sliceCons]
      rintro x (rfl | hx)
      · exact .inr hu₁
      · rcases hviQ_range hx with rfl | hxR
        · exact .inl rfl
        · exact .inr hxR.1
    have hjoin_disj : Disjoint (Set.range pref) (Set.range u₁ViQ) :=
      hpref_disj_aux.mono hpref_range hu1ViQ_range
    have hbridge : D.orientedPathDirAdj (dirs ⟨i - 1, by omega⟩)
        (pref (Fin.last ((i - 1) - 0))) (u₁ViQ 0) := by
      rw [hd_im1, orientedPathDirAdj_true, hpref_last, sliceCons_zero]
      exact hu₁
    let full := sliceJoin (dirs := dirs) (a := 0) (m := i - 1) (b := k)
      (Nat.zero_le _) (by omega) le_rfl pref
      (orientedPathCast (by omega)
        (fun t ↦ by simp only [sliceDirs_apply]; congr 1; ext; dsimp; omega) u₁ViQ)
      (by simpa [orientedPathCast_zero] using hbridge)
      (by rwa [range_orientedPathCast])
    exact .inl (containsCopy_of_sliceZero full)
  · -- Branch 2: no `Q` in `R`; by `ih`, `R` is a Grünbaum exception and tail is anti-directed.
    have hR_lt : Fintype.card R < n := by omega
    have hR_len : (k - (i + 2)) + 1 = Fintype.card R := by omega
    have hbad : (D.induce R).IsGrunbaumException ∧
        (orientedPath (k - (i + 2)) (sliceDirs dirs (i + 2) k le_rfl)).IsAntiDirected := by
      by_contra hnot
      exact hQ ((rosenfeldIH_iff n).mp ih (D.induce R) hR_lt (hD.induce R) (k - (i + 2))
        (sliceDirs dirs (i + 2) k le_rfl) hR_len hnot)
    obtain ⟨hR_ex, htail_ad⟩ := hbad
    have hR_ge3 : 3 ≤ Fintype.card R := by rcases hR_ex.card_eq with h | h | h <;> omega
    have hi4_le_k : i + 4 ≤ k := by omega
    have hb2_lt4 : firstBlockLen (flipDirs dirs) i < 4 := by
      by_contra hge4
      have hd2 : dirs ⟨i + 2, by omega⟩ = false :=
        hd_b2 (i + 2) (by omega) (by omega) (by omega)
      have hd3 : dirs ⟨i + 3, by omega⟩ = false :=
        hd_b2 (i + 3) (by omega) (by omega) (by omega)
      have hne := (isAntiDirected_orientedPath_iff.mp htail_ad) 0 (by omega)
      simp only [sliceDirs_apply, Nat.add_zero] at hne
      have h3eq : (⟨i + 2 + 1, by omega⟩ : Fin k) = ⟨i + 3, by omega⟩ := Fin.ext rfl
      rw [h3eq, hd2, hd3] at hne
      exact hne rfl
    by_cases hb2_3 : firstBlockLen (flipDirs dirs) i = 3
    · -- Subcase `b₂ = 3`: pick any `a ∈ R`, `R \ {a}` has even cardinality so admits `Q₁`.
      have hd_i2 : dirs ⟨i + 2, by omega⟩ = false :=
        hd_b2 (i + 2) (by omega) (by omega) (by omega)
      have hR_ne : R.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
      obtain ⟨a, haR⟩ := hR_ne
      let R' : Set V := R \ {a}
      have hR'_card : Fintype.card R' = Fintype.card R - 1 := by
        rw [card_coe_eq_ncard, Set.ncard_sdiff_singleton_of_mem haR, ← card_coe_eq_ncard]
      have hR'_even : Even (Fintype.card R') := by
        rcases hR_ex.card_eq with h | h | h
        · exact ⟨1, by omega⟩
        · exact ⟨2, by omega⟩
        · exact ⟨3, by omega⟩
      have hR'_not_ex : ¬ (D.induce R').IsGrunbaumException :=
        not_isGrunbaumException_of_even_card hR'_even
      obtain ⟨Q₁₀⟩ := (rosenfeldIH_iff n).mp ih (D.induce R') (by omega) (hD.induce R')
        (k - (i + 3)) (sliceDirs dirs (i + 3) k le_rfl) (by omega) (fun h ↦ hR'_not_ex h.1)
      let Q₁ : (orientedPath (k - (i + 3)) (sliceDirs dirs (i + 3) k le_rfl)).Copy D :=
        (Copy.induce D R').comp Q₁₀
      have hQ₁_range : Set.range Q₁ ⊆ R' := by
        rintro _ ⟨t, rfl⟩; exact (Q₁₀ t).2
      have hQ₁0_R : Q₁ 0 ∈ R := (hQ₁_range ⟨0, rfl⟩).1
      have hvi_not_Q₁ : vi ∉ Set.range Q₁ := fun h ↦
        Set.disjoint_left.mp hdisj hvi_S1 (hQ₁_range h).1.1
      let viQ₁ := sliceCons (dirs := dirs) (a := i + 2) (b := k) (by omega) le_rfl
        vi Q₁ hvi_not_Q₁ (by rw [hd_i2, orientedPathDirAdj_false]; exact hR_dom _ hQ₁0_R)
      have hviQ₁_range : Set.range viQ₁ ⊆ insert vi R' := by
        rw [range_sliceCons]; exact Set.insert_subset_insert hQ₁_range
      have hu1_not_viQ₁ : u₁ ∉ Set.range viQ₁ := fun h ↦ by
        rcases hviQ₁_range h with heq | hR'
        · exact Set.disjoint_left.mp hdisj (heq ▸ hvi_S1) hu₁
        · exact hR'.1.2 rfl
      let u₁ViQ₁ := sliceCons (dirs := dirs) (a := i + 1) (b := k) (by omega) le_rfl
        u₁ viQ₁ hu1_not_viQ₁
        (by rw [hd_i1, orientedPathDirAdj_false, sliceCons_zero]; exact hvi_u1)
      have hu₁ViQ₁_range : Set.range u₁ViQ₁ ⊆ insert u₁ (insert vi R') := by
        rw [range_sliceCons]; exact Set.insert_subset_insert hviQ₁_range
      have ha_not_u₁ViQ₁ : a ∉ Set.range u₁ViQ₁ := fun h ↦ by
        rcases hu₁ViQ₁_range h with heq | heq | hR'
        · exact haR.2 heq
        · exact Set.disjoint_left.mp hdisj (heq ▸ hvi_S1) haR.1
        · exact hR'.2 rfl
      let aU₁ViQ₁ := sliceCons (dirs := dirs) (a := i) (b := k) (by omega) le_rfl
        a u₁ViQ₁ ha_not_u₁ViQ₁
        (by rw [hd_i, orientedPathDirAdj_false, sliceCons_zero]; exact hu₁_dom a haR)
      have haU₁ViQ₁_range : Set.range aU₁ViQ₁ ⊆ insert vi S₂ := by
        rw [range_sliceCons]
        rintro x (rfl | hx)
        · exact .inr haR.1
        · rcases hu₁ViQ₁_range hx with rfl | rfl | hxR'
          · exact .inr hu₁
          · exact .inl rfl
          · exact .inr hxR'.1.1
      have hjoin_disj : Disjoint (Set.range pref) (Set.range aU₁ViQ₁) :=
        hpref_disj_aux.mono hpref_range haU₁ViQ₁_range
      have hbridge : D.orientedPathDirAdj (dirs ⟨i - 1, by omega⟩)
          (pref (Fin.last ((i - 1) - 0))) (aU₁ViQ₁ 0) := by
        rw [hd_im1, orientedPathDirAdj_true, hpref_last, sliceCons_zero]
        exact haR.1
      let full := sliceJoin (dirs := dirs) (a := 0) (m := i - 1) (b := k)
        (Nat.zero_le _) (by omega) le_rfl pref
        (orientedPathCast (by omega)
          (fun t ↦ by simp only [sliceDirs_apply]; congr 1; ext; dsimp; omega) aU₁ViQ₁)
        (by simpa [orientedPathCast_zero] using hbridge)
        (by rwa [range_orientedPathCast])
      exact .inl (containsCopy_of_sliceZero full)
    · -- Subcase `b₂ = 2`: return the residual characterization.
      have hb2_eq : firstBlockLen (flipDirs dirs) i = 2 := by omega
      have hflip_false : flipDirs dirs ⟨i + 2, by omega⟩ = false := by
        have hspec := (firstBlockLen_spec (flipDirs dirs) i).2 (by omega)
        simpa [hb2_eq] using hspec
      have hd_i2 : dirs ⟨i + 2, by omega⟩ = true := by
        simpa [flipDirs_apply] using hflip_false
      exact .inr ⟨hb2_eq, ⟨inferInstance, hR_ex⟩, ⟨by omega, hd_i2, htail_ad⟩⟩

end ForwardOrResidual

/-! ### Section 2: Explicit Symmetric 9-Vertex Construction ($|T_1| = |T_2| = 4$) -/

section CardFourSymm

/-- Extract the cyclic triple `c₀ → c₁ → c₂ → c₀` from an isomorphism to
`cycTournamentFinThree`. -/
private lemma extract_cycThree {V : Type*} {D : Digraph V} {S : Set V}
    (hcyc : Nonempty ((D.induce S).Iso cycTournamentFinThree)) :
    ∃ c₀ c₁ c₂ : V,
      c₀ ∈ S ∧ c₁ ∈ S ∧ c₂ ∈ S ∧
      c₀ ≠ c₁ ∧ c₁ ≠ c₂ ∧ c₂ ≠ c₀ ∧
      D.Adj c₀ c₁ ∧ D.Adj c₁ c₂ ∧ D.Adj c₂ c₀ := by
  obtain ⟨φ⟩ := hcyc
  have hval_ne : ∀ {x y : Fin 3}, x ≠ y → (φ.symm x).1 ≠ (φ.symm y).1 := fun hxy h ↦
    hxy (φ.symm.injective (Subtype.ext h))
  have hadj : ∀ {x y : Fin 3}, cycTournamentFinThree.Adj x y →
      D.Adj (φ.symm x).1 (φ.symm y).1 := fun h ↦ by
    have h' := φ.symm.map_rel_iff.mpr h
    simpa [induce_adj] using h'
  exact ⟨(φ.symm 0).1, (φ.symm 1).1, (φ.symm 2).1,
    (φ.symm 0).2, (φ.symm 1).2, (φ.symm 2).2,
    hval_ne (by decide), hval_ne (by decide), hval_ne (by decide),
    hadj (by decide), hadj (by decide), hadj (by decide)⟩

/-- If `x` already has `4` distinct out-neighbors `y₁, y₂, y₃, y₄` and `D.outDegree x = 4`, then
any fifth vertex `z ∉ {x, y₁, y₂, y₃, y₄}` beats `x`. -/
private lemma adj_of_outDegree_four_of_four_out {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsTournament) {x z y₁ y₂ y₃ y₄ : V}
    (hx_out : D.outDegree x = 4) (hzx : z ≠ x)
    (h12 : y₁ ≠ y₂) (h13 : y₁ ≠ y₃) (h14 : y₁ ≠ y₄)
    (h23 : y₂ ≠ y₃) (h24 : y₂ ≠ y₄) (h34 : y₃ ≠ y₄)
    (hz1 : z ≠ y₁) (hz2 : z ≠ y₂) (hz3 : z ≠ y₃) (hz4 : z ≠ y₄)
    (ha1 : D.Adj x y₁) (ha2 : D.Adj x y₂) (ha3 : D.Adj x y₃) (ha4 : D.Adj x y₄) :
    D.Adj z x := by
  classical
  refine (hD.adj_or_adj hzx).resolve_right fun hxz ↦ ?_
  have hsub : ({z, y₁, y₂, y₃, y₄} : Finset V) ⊆ Finset.univ.filter fun w ↦ D.Adj x w := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    simp only [mem_filter, mem_univ, true_and]
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact hxz
    · exact ha1
    · exact ha2
    · exact ha3
    · exact ha4
  have hcard5 : ({z, y₁, y₂, y₃, y₄} : Finset V).card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [hz1, hz2, hz3, hz4]),
      Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]),
      Finset.card_pair h34]
  have hle : 5 ≤ D.outDegree x := by
    rw [outDegree_eq_card_filter]; exact hcard5 ▸ Finset.card_le_card hsub
  omega

/-- If `x` already has `4` distinct in-neighbors `y₁, y₂, y₃, y₄` and `D.inDegree x = 4`, then
`x` beats any fifth vertex `z ∉ {x, y₁, y₂, y₃, y₄}`. -/
private lemma adj_of_inDegree_four_of_four_in {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsTournament) {x z y₁ y₂ y₃ y₄ : V}
    (hx_in : D.inDegree x = 4) (hxz : x ≠ z)
    (h12 : y₁ ≠ y₂) (h13 : y₁ ≠ y₃) (h14 : y₁ ≠ y₄)
    (h23 : y₂ ≠ y₃) (h24 : y₂ ≠ y₄) (h34 : y₃ ≠ y₄)
    (hz1 : z ≠ y₁) (hz2 : z ≠ y₂) (hz3 : z ≠ y₃) (hz4 : z ≠ y₄)
    (ha1 : D.Adj y₁ x) (ha2 : D.Adj y₂ x) (ha3 : D.Adj y₃ x) (ha4 : D.Adj y₄ x) :
    D.Adj x z := by
  classical
  refine (hD.adj_or_adj hxz).resolve_right fun hzx ↦ ?_
  have hsub : ({z, y₁, y₂, y₃, y₄} : Finset V) ⊆ Finset.univ.filter fun w ↦ D.Adj w x := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    simp only [mem_filter, mem_univ, true_and]
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact hzx
    · exact ha1
    · exact ha2
    · exact ha3
    · exact ha4
  have hcard5 : ({z, y₁, y₂, y₃, y₄} : Finset V).card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [hz1, hz2, hz3, hz4]),
      Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]),
      Finset.card_pair h34]
  have hle : 5 ≤ D.inDegree x := by
    rw [inDegree_eq_card_filter]; exact hcard5 ▸ Finset.card_le_card hsub
  omega

/-- **Case 2 symmetric $9$-vertex construction** (`Thesis.tex` L250 end): when `D` is a
`4`-regular `9`-vertex tournament with `T₁ ≃ T₄^+` reversed (sink `a`), `T₂ ≃ T₄^+` (source `u₁`),
`a` beating all of `T₂ \ {u₁}`, and `dirs = ![true, false, true, true, false, false, true, false]`,
`D` contains the explicit spanning copy `![v, u₁, b, c, d, b', a, q, p]`. -/
theorem case_two_s_eq_one_fwd_card4_symm {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (hcard : Fintype.card V = 9) (dirs : Fin 8 → Bool)
    (hreg : ∀ w : V, D.inDegree w = 4 ∧ D.outDegree w = 4)
    {v u₁ a : V} (hu₁ : u₁ ∈ D.outNeighborSet v) (ha : a ∈ D.inNeighborSet v)
    (hu₁_dom : ∀ y ∈ D.outNeighborSet v \ {u₁}, D.Adj u₁ y)
    (hT2_cyc : Nonempty ((D.induce (D.outNeighborSet v \ {u₁})).Iso cycTournamentFinThree))
    (ha_sink : ∀ x ∈ D.inNeighborSet v \ {a}, D.Adj x a)
    (hT1_cyc : Nonempty ((D.induce (D.inNeighborSet v \ {a})).Iso cycTournamentFinThree))
    (ha_beats_R : ∀ y ∈ D.outNeighborSet v \ {u₁}, D.Adj a y)
    (hdirs : dirs = ![true, false, true, true, false, false, true, false]) :
    (orientedPath 8 dirs).ContainsCopy D := by
  classical
  let S₁ : Set V := D.inNeighborSet v
  let S₂ : Set V := D.outNeighborSet v
  have hdisj : Disjoint S₁ S₂ := inNeighborSet_disjoint_outNeighborSet hD v
  have hne12 : ∀ x ∈ S₁, ∀ y ∈ S₂, x ≠ y := fun x hx y hy h ↦
    Set.disjoint_left.mp hdisj hx (h ▸ hy)
  have hne1v : ∀ x ∈ S₁, x ≠ v := fun x hx h ↦ by
    subst h; exact hD.isLoopless.not_adj_self x hx
  have hne2v : ∀ y ∈ S₂, y ≠ v := fun y hy h ↦ by
    subst h; exact hD.isLoopless.not_adj_self y hy
  obtain ⟨b, c, d, hb, hc, hd, hbc_ne, hcd_ne, hdb_ne, hbc, hcd, _⟩ := extract_cycThree hT1_cyc
  obtain ⟨b', p, q, hb', hp, hq, hb'p_ne, hpq_ne, hqb'_ne, _, hpq, hqb'⟩ := extract_cycThree hT2_cyc
  have hb'_ne_u1 : b' ≠ u₁ := hb'.2
  have hp_ne_u1 : p ≠ u₁ := hp.2
  have hq_ne_u1 : q ≠ u₁ := hq.2
  have hvu₁ : D.Adj v u₁ := hu₁
  have ha_out : D.outDegree a = 4 := by
    have hsum := hD.outDegree_add_inDegree a
    have hin := (hreg a).1
    omega
  have hu₁_a : D.Adj u₁ a :=
    adj_of_outDegree_four_of_four_out hD ha_out (hne12 a ha u₁ hu₁).symm
      (hne2v b' hb'.1).symm (hne2v p hp.1).symm (hne2v q hq.1).symm
      hb'p_ne hqb'_ne.symm hpq_ne
      (hne2v u₁ hu₁) hb'_ne_u1.symm hp_ne_u1.symm hq_ne_u1.symm
      ha (ha_beats_R b' hb') (ha_beats_R p hp) (ha_beats_R q hq)
  have hb_u₁ : D.Adj b u₁ :=
    adj_of_outDegree_four_of_four_out hD (hreg u₁).2 (hne12 b hb.1 u₁ hu₁)
      (hne12 a ha b' hb'.1) (hne12 a ha p hp.1) (hne12 a ha q hq.1)
      hb'p_ne hqb'_ne.symm hpq_ne
      hb.2 (hne12 b hb.1 b' hb'.1) (hne12 b hb.1 p hp.1) (hne12 b hb.1 q hq.1)
      hu₁_a (hu₁_dom b' hb') (hu₁_dom p hp) (hu₁_dom q hq)
  have hb'_d : D.Adj b' d :=
    adj_of_inDegree_four_of_four_in hD (hreg b').1 (hne12 d hd.1 b' hb'.1).symm
      (hne2v u₁ hu₁).symm (hne1v a ha).symm (hne2v q hq.1).symm
      (hne12 a ha u₁ hu₁).symm hq_ne_u1.symm (hne12 a ha q hq.1)
      (hne1v d hd.1) (hne12 d hd.1 u₁ hu₁) hd.2 (hne12 d hd.1 q hq.1)
      hb'.1 (hu₁_dom b' hb') (ha_beats_R b' hb') hqb'
  let path : Fin 9 → V := ![v, u₁, b, c, d, b', a, q, p]
  have hpinj : Function.Injective path := injective_of_lt_ne path fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> try (exfalso; exact absurd hij (by decide))
    all_goals dsimp only [path, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · exact (hne2v u₁ hu₁).symm
    · exact (hne1v b hb.1).symm
    · exact (hne1v c hc.1).symm
    · exact (hne1v d hd.1).symm
    · exact (hne2v b' hb'.1).symm
    · exact (hne1v a ha).symm
    · exact (hne2v q hq.1).symm
    · exact (hne2v p hp.1).symm
    · exact (hne12 b hb.1 u₁ hu₁).symm
    · exact (hne12 c hc.1 u₁ hu₁).symm
    · exact (hne12 d hd.1 u₁ hu₁).symm
    · exact hb'_ne_u1.symm
    · exact (hne12 a ha u₁ hu₁).symm
    · exact hq_ne_u1.symm
    · exact hp_ne_u1.symm
    · exact hbc_ne
    · exact hdb_ne.symm
    · exact hne12 b hb.1 b' hb'.1
    · exact hb.2
    · exact hne12 b hb.1 q hq.1
    · exact hne12 b hb.1 p hp.1
    · exact hcd_ne
    · exact hne12 c hc.1 b' hb'.1
    · exact hc.2
    · exact hne12 c hc.1 q hq.1
    · exact hne12 c hc.1 p hp.1
    · exact hne12 d hd.1 b' hb'.1
    · exact hd.2
    · exact hne12 d hd.1 q hq.1
    · exact hne12 d hd.1 p hp.1
    · exact (hne12 a ha b' hb'.1).symm
    · exact hqb'_ne.symm
    · exact hb'p_ne
    · exact hne12 a ha q hq.1
    · exact hne12 a ha p hp.1
    · exact hpq_ne.symm
  exact ⟨ofOrientedPathDirAdj path hpinj fun t ↦ by
    fin_cases t <;>
      simp [path, hdirs, hvu₁, hb_u₁, hbc, hcd, hb'_d, ha_beats_R b' hb', ha_beats_R q hq, hpq]⟩

end CardFourSymm

/-! ### Section 3: $|T_1| = |T_2|$ Degree-Counting and $T^+_4$ Reversed-Path Helpers -/

section EqualSideHelpers

/-- When `6 ≤ i`, `D.outDegree v = i`, `D.induce (D.outNeighborSet v \ {u₁})` is a Grünbaum
exception, and `y ∈ D.outNeighborSet v \ {u₁}` has `i ≤ D.inDegree y`, `y` has at least two
in-neighbors in `D.inNeighborSet v`, hence at least one in `D.inNeighborSet v \ {a}` for any
vertex `a`. -/
theorem exists_inNeighbor_in_T1_diff_sink_of_card_ge6 {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) {i : ℕ} (hi6 : 6 ≤ i)
    {v u₁ : V} (hu₁ : u₁ ∈ D.outNeighborSet v) (hv_out : D.outDegree v = i)
    [Fintype ↑(D.outNeighborSet v \ {u₁})]
    (hex : (D.induce (D.outNeighborSet v \ {u₁})).IsGrunbaumException)
    (a : V) {y : V} (hy : y ∈ D.outNeighborSet v \ {u₁}) (hy_in : i ≤ D.inDegree y) :
    ∃ x ∈ D.inNeighborSet v \ {a}, D.Adj x y := by
  classical
  let S₁ : Set V := D.inNeighborSet v
  let S₂ : Set V := D.outNeighborSet v
  let R : Set V := S₂ \ {u₁}
  let N : Finset V := Finset.univ.filter fun w ↦ D.Adj w y
  let N₁ : Finset V := Finset.univ.filter fun w ↦ w ∈ S₁ ∧ D.Adj w y
  let N_R : Finset V := Finset.univ.filter fun w ↦ w ∈ R ∧ D.Adj w y
  have hsub : N ⊆ N₁ ∪ N_R ∪ ({v, u₁} : Finset V) := by
    intro w hw
    simp only [N, mem_filter, mem_univ, true_and] at hw
    simp only [mem_union, mem_insert, mem_singleton, N₁, N_R, mem_filter, mem_univ, true_and]
    by_cases hwv : w = v
    · exact .inr (.inl hwv)
    · rcases hD.adj_or_adj hwv with h1 | h2
      · exact .inl (.inl ⟨h1, hw⟩)
      · by_cases hwu : w = u₁
        · exact .inr (.inr hwu)
        · exact .inl (.inr ⟨⟨h2, hwu⟩, hw⟩)
  have hNR_eq : N_R.card = (D.induce R).inDegree ⟨y, hy⟩ := by
    rw [inDegree_eq_card_filter]
    refine Finset.card_bij
      (fun w hw ↦ ⟨w, by simp only [N_R, mem_filter, mem_univ, true_and] at hw; exact hw.1⟩)
      (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ ?_) (fun w hw ↦ ?_)
    · simp only [N_R, mem_filter, mem_univ, true_and, induce_adj] at hw ⊢; exact hw.2
    · exact congrArg Subtype.val h
    · simp only [mem_filter, mem_univ, true_and, induce_adj] at hw
      exact ⟨w.1, by simp [N_R, w.2, hw], Subtype.eta w w.2⟩
  have hR_card : Fintype.card R = i - 1 := by
    rw [card_coe_eq_ncard]
    change (S₂ \ {u₁}).ncard = i - 1
    rw [Set.ncard_sdiff_singleton_of_mem hu₁, ← outDegree_eq_ncard, hv_out]
  have hNR_bal : 2 * N_R.card + 1 = i - 1 := by
    rw [hNR_eq, ← hR_card]
    exact hex.two_mul_inDegree_add_one ⟨y, hy⟩
  have hN_card : N.card = D.inDegree y := (inDegree_eq_card_filter D y).symm
  have hcard_le : D.inDegree y ≤ N₁.card + N_R.card + 2 := calc
    D.inDegree y = N.card := hN_card.symm
    _ ≤ (N₁ ∪ N_R ∪ ({v, u₁} : Finset V)).card := Finset.card_le_card hsub
    _ ≤ (N₁ ∪ N_R).card + ({v, u₁} : Finset V).card := Finset.card_union_le _ _
    _ ≤ N₁.card + N_R.card + 2 :=
      Nat.add_le_add (Finset.card_union_le N₁ N_R) (Finset.card_le_two)
  have hN1_ge2 : 2 ≤ N₁.card := by omega
  have herase_pos : 0 < (N₁.erase a).card := by
    have h1 := Finset.pred_card_le_card_erase (s := N₁) (a := a)
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp herase_pos
  simp only [mem_erase, N₁, mem_filter, mem_univ, true_and] at hx
  exact ⟨x, ⟨hx.2.1, hx.1⟩, hx.2.2⟩

/-- In a `T^+_4` out-neighborhood (`u₁` dominating a cyclic triangle `D.outNeighborSet v \ {u₁}`),
every vertex `y ∈ D.outNeighborSet v \ {u₁}` is the endpoint `f (Fin.last 3)` of a spanning copy
`f` of `orientedPath 3 ![true, false, true]` in `(D.induce (D.outNeighborSet v)).reverse`. -/
theorem exists_copy_pThree_reverse_ending_at_of_tFourPlus {V : Type*} {D : Digraph V}
    {v u₁ : V} (hu₁ : u₁ ∈ D.outNeighborSet v)
    (hu₁_dom : ∀ y ∈ D.outNeighborSet v \ {u₁}, D.Adj u₁ y)
    (hT2_cyc : Nonempty ((D.induce (D.outNeighborSet v \ {u₁})).Iso cycTournamentFinThree))
    {y : V} (hy : y ∈ D.outNeighborSet v \ {u₁}) :
    ∃ f : (orientedPath 3 ![true, false, true]).Copy (D.induce (D.outNeighborSet v)).reverse,
      f (Fin.last 3) = ⟨y, hy.1⟩ := by
  obtain ⟨φ⟩ := hT2_cyc
  let j : Fin 3 := φ ⟨y, hy⟩
  let z_sub := φ.symm (j + 1)
  let x_sub := φ.symm (j + 2)
  have hy_eq : φ.symm j = ⟨y, hy⟩ := φ.symm_apply_apply ⟨y, hy⟩
  have hne1 : ∀ t : Fin 3, t ≠ t + 1 := by decide
  have hne2 : ∀ t : Fin 3, t ≠ t + 2 := by decide
  have hne12 : ∀ t : Fin 3, t + 1 ≠ t + 2 := by decide
  have hadj1 : ∀ t : Fin 3, cycTournamentFinThree.Adj t (t + 1) := by decide
  have hyz : D.Adj y z_sub.1 := by
    have h := φ.symm.map_rel_iff.mpr (hadj1 j)
    rw [hy_eq] at h
    simpa [induce_adj] using h
  have hxz_ne : x_sub.1 ≠ z_sub.1 := fun h ↦ (hne12 j).symm (φ.symm.injective (Subtype.ext h))
  have hxy_ne : x_sub.1 ≠ y := fun h ↦
    (hne2 j).symm (φ.symm.injective (by rw [hy_eq]; exact Subtype.ext h))
  have hzy_ne : z_sub.1 ≠ y := fun h ↦
    (hne1 j).symm (φ.symm.injective (by rw [hy_eq]; exact Subtype.ext h))
  let p : Fin 4 → ↑(D.outNeighborSet v) :=
    ![⟨x_sub.1, x_sub.2.1⟩, ⟨u₁, hu₁⟩, ⟨z_sub.1, z_sub.2.1⟩, ⟨y, hy.1⟩]
  have hpinj : Function.Injective p := injective_of_lt_ne p fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> try (exfalso; exact absurd hab (by decide))
    all_goals
      dsimp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      intro hsub
      have h := congrArg Subtype.val hsub
    · exact x_sub.2.2 h
    · exact hxz_ne h
    · exact hxy_ne h
    · exact z_sub.2.2 h.symm
    · exact hy.2 h.symm
    · exact hzy_ne h
  refine ⟨ofOrientedPathDirAdj p hpinj fun t ↦ ?_,
    ofOrientedPathDirAdj_apply p hpinj _ (Fin.last 3)⟩
  fin_cases t
  · simp [p, reverse_adj, induce_adj, hu₁_dom x_sub.1 x_sub.2]
  · simp [p, reverse_adj, induce_adj, hu₁_dom z_sub.1 z_sub.2]
  · simp [p, reverse_adj, induce_adj, hyz]

end EqualSideHelpers

end Papers.arxiv_2011_14394
