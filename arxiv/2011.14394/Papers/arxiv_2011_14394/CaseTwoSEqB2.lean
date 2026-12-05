module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Charbel Bou Hanna, "Paths in tournaments, a simple proof of Rosenfeld's Conjecture",
arXiv:2011.14394 (v1), https://arxiv.org/abs/2011.14394v1. Original paper copyright (c) 2020
Charbel Bou Hanna, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2011_14394.Lemmas
import Papers.arxiv_2011_14394.CaseTwoA

/-!
# Case 2 (Part B): $T_1 \supseteq x_1 \dots x_i$ with $b_1 = 1$ and $s = b_2$ (`Thesis.tex` L140)

Formalizes the subcase $b_1 = 1$, $s = b_2$ of Case 2 in the proof of Theorem 4 (`Thesis.tex` L140),
reducing to either a full spanning copy of the path or the exact residual $T^+_4$ configuration
dispatched to `CaseTwoFigures`, from Charbel Bou Hanna, "Paths in tournaments, a simple proof of
Rosenfeld's Conjecture" (`arXiv:2011.14394v1`).

## Main declarations

- `Papers.arxiv_2011_14394.case_two_s_eq_b2_or_tFourPlus_residual`
- `Papers.arxiv_2011_14394.case_two_s_eq_b2_non_tFourPlus`

## Source correspondence

- `arXiv:2011.14394v1` (`Thesis.tex`, Section 2, Proof of Theorem 4, Case 2, `L140`):
  - Subcase $s = b_2$ (`case_two_s_eq_b2_or_tFourPlus_residual`,
    `case_two_s_eq_b2_non_tFourPlus`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2011_14394

open Digraph Finset Function

universe u

section Helpers

private lemma card_coe_eq_ncard {V : Type*} (S : Set V) [Fintype S] :
    Fintype.card S = S.ncard :=
  Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq S)

private lemma inNeighborSet_disjoint_outNeighborSet {V : Type*} {D : Digraph V}
    (hD : D.IsTournament) (v : V) : Disjoint (D.inNeighborSet v) (D.outNeighborSet v) :=
  Set.disjoint_left.mpr fun _ hx hy ↦ hD.isOriented.not_adj_symm hx hy

private lemma not_mem_in_of_eq {V : Type*} {D : Digraph V} (hD : D.IsTournament)
    {v x : V} (hx : x ∈ D.inNeighborSet v) (h : x = v) : False :=
  hD.isLoopless.not_adj_self v (h ▸ hx)

private lemma not_mem_out_of_eq {V : Type*} {D : Digraph V} (hD : D.IsTournament)
    {v x : V} (hx : x ∈ D.outNeighborSet v) (h : x = v) : False :=
  hD.isLoopless.not_adj_self v (h ▸ hx)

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

private def orientedPathSnoc {V : Type*} {D : Digraph V} {k : ℕ} {dirs : Fin k → Bool}
    (hk : 1 ≤ k)
    (f : (orientedPath (k - 1) (sliceDirs dirs 0 (k - 1) (by omega))).Copy D) (w : V)
    (hbridge : D.orientedPathDirAdj (dirs ⟨k - 1, by omega⟩) (f (Fin.last (k - 1))) w)
    (hw : w ∉ Set.range f) :
    (orientedPath k dirs).Copy D :=
  orientedPathJoin (by omega : (k - 1) + 1 + 0 = k) f (orientedPathSingleton D w)
    (by simpa [orientedPathSingleton_apply] using hbridge)
    (fun i _ h ↦ hw ⟨i, by simpa [orientedPathSingleton_apply] using h⟩)
    (fun _ ↦ by simp) (fun i ↦ i.elim0)

private lemma range_orientedPathSnoc {V : Type*} {D : Digraph V} {k : ℕ} {dirs : Fin k → Bool}
    (hk : 1 ≤ k) (f : (orientedPath (k - 1) (sliceDirs dirs 0 (k - 1) (by omega))).Copy D)
    (w : V) (hbridge : D.orientedPathDirAdj (dirs ⟨k - 1, by omega⟩) (f (Fin.last (k - 1))) w)
    (hw : w ∉ Set.range f) :
    Set.range (orientedPathSnoc hk f w hbridge hw) = Set.range f ∪ {w} := by
  simp [orientedPathSnoc, range_orientedPathJoin, range_orientedPathSingleton]

private lemma orientedPathSnoc_last {V : Type*} {D : Digraph V} {k : ℕ} {dirs : Fin k → Bool}
    (hk : 1 ≤ k) (f : (orientedPath (k - 1) (sliceDirs dirs 0 (k - 1) (by omega))).Copy D)
    (w : V) (hbridge : D.orientedPathDirAdj (dirs ⟨k - 1, by omega⟩) (f (Fin.last (k - 1))) w)
    (hw : w ∉ Set.range f) :
    orientedPathSnoc hk f w hbridge hw (Fin.last k) = w := by
  simp [orientedPathSnoc]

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

private lemma exists_copy_insert_sink_avoiding_of_grunbaum {V : Type u} [Finite V] {D : Digraph V}
    {n : ℕ} (ih : RosenfeldIH.{u} n) (hD : D.IsTournament) {w : V} {R : Set V} [Fintype R]
    (hw : w ∉ R) (hsnk : ∀ y ∈ R, D.Adj y w) (hle : R.ncard ≤ n)
    (hex : (D.induce R).IsGrunbaumException) {a : V} (ha : a ∈ R)
    {m : ℕ} (hm : m + 1 = R.ncard) {d : Fin m → Bool}
    (had : (orientedPath m d).IsAntiDirected) :
    ∃ g : (orientedPath m d).Copy D, g 0 ∈ R \ {a} ∧ Set.range g ⊆ insert w (R \ {a}) := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  have hRcard : Fintype.card R = R.ncard := card_coe_eq_ncard R
  let A : Set V := R \ {a}
  have hA_card : A.ncard = R.ncard - 1 := by
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr ha) (Set.toFinite {a}), Set.ncard_singleton]
  have hw_not_A : w ∉ A := fun h ↦ hw h.1
  by_cases h3 : R.ncard = 3
  · have hm2 : m = 2 := by omega
    subst hm2
    have hA2 : A.ncard = 2 := by omega
    obtain ⟨b, c, hbc_ne, hAeq⟩ := Set.ncard_eq_two.mp hA2
    have hbA : b ∈ A := by rw [hAeq]; simp
    have hcA : c ∈ A := by rw [hAeq]; simp
    obtain ⟨x, y, hxA, hyA, hxy⟩ : ∃ x y : V, x ∈ A ∧ y ∈ A ∧ D.Adj x y := by
      rcases hD.adj_or_adj hbc_ne with hbc | hcb
      · exact ⟨b, c, hbA, hcA, hbc⟩
      · exact ⟨c, b, hcA, hbA, hcb⟩
    have hxy_ne : x ≠ y := hD.isLoopless.ne_of_adj hxy
    have hxw : D.Adj x w := hsnk x hxA.1
    have hyw : D.Adj y w := hsnk y hyA.1
    have hxw_ne : x ≠ w := hD.isLoopless.ne_of_adj hxw
    have hyw_ne : y ≠ w := hD.isLoopless.ne_of_adj hyw
    rw [isAntiDirected_orientedPath_iff] at had
    have hd01 : d 0 ≠ d 1 := had 0 (by omega)
    cases hd0 : d 0
    · have hd1 : d 1 = true := by rw [hd0] at hd01; cases h : d 1 <;> simp_all
      let f : Fin 3 → V := ![y, x, w]
      have hfinj : Function.Injective f := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [f, hxy_ne.symm, hxw_ne.symm, hyw_ne.symm]
      refine ⟨ofOrientedPathDirAdj f hfinj fun t ↦ ?_,
        by simp only [ofOrientedPathDirAdj_apply]; exact hyA, ?_⟩
      · fin_cases t
        · simp [f, hd0, hxy]
        · simp [f, hd1, hxw]
      · rintro _ ⟨t, rfl⟩
        simp only [ofOrientedPathDirAdj_apply, Set.mem_insert_iff]
        fin_cases t
        · exact Or.inr hyA
        · exact Or.inr hxA
        · exact Or.inl rfl
    · have hd1 : d 1 = false := by rw [hd0] at hd01; cases h : d 1 <;> simp_all
      let f : Fin 3 → V := ![x, w, y]
      have hfinj : Function.Injective f := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [f, hxy_ne.symm, hxw_ne.symm, hyw_ne.symm]
      refine ⟨ofOrientedPathDirAdj f hfinj fun t ↦ ?_,
        by simp only [ofOrientedPathDirAdj_apply]; exact hxA, ?_⟩
      · fin_cases t
        · simp [f, hd0, hxw]
        · simp [f, hd1, hyw]
      · rintro _ ⟨t, rfl⟩
        simp only [ofOrientedPathDirAdj_apply, Set.mem_insert_iff]
        fin_cases t
        · exact Or.inr hxA
        · exact Or.inl rfl
        · exact Or.inr hyA
  · have hR5 : 5 ≤ R.ncard := by rcases hex.card_eq with h | h | h <;> omega
    have hins_card : Fintype.card (insert w A : Set V) = R.ncard := by
      rw [card_coe_eq_ncard, Set.ncard_insert_of_notMem hw_not_A (Set.toFinite A)]; omega
    have hndir : ¬ IsDirectedDirs m d := by
      rw [isDirectedDirs_iff]
      rw [isAntiDirected_orientedPath_iff] at had
      have h01 := had 0 (by omega)
      rintro (ht | hf)
      · exact h01 ((ht ⟨0, by omega⟩).trans (ht ⟨1, by omega⟩).symm)
      · exact h01 ((hf ⟨0, by omega⟩).trans (hf ⟨1, by omega⟩).symm)
    obtain ⟨g, hg0⟩ := simple_lemma_dual_part_one ih (hD.induce (insert w A)) (by omega)
      (by omega) (outDegree_insert_eq_zero hD fun y hy ↦ hsnk y hy.1) (by omega) hndir
      (fun ⟨h3', _, _⟩ ↦ by omega)
    refine ⟨(Copy.induce D (insert w A)).comp g, ?_, ?_⟩
    · rcases Set.mem_insert_iff.mp (g 0).2 with h | h
      · exact (hg0 (Subtype.ext h)).elim
      · exact h
    · rintro _ ⟨t, rfl⟩; exact (g t).2

end Helpers

/-! ### Section 1: Case 2, Subcase $b_1 = 1$, $s = b_2$ (`Thesis.tex` L140) -/

section CaseTwoSEqB2

/-- **Case 2, Subcase `b₁ = 1`, `s = b₂`** (`Thesis.tex` L140): either `D` contains a spanning copy
of `orientedPath k dirs`, or we are in the exact residual `T^+_4` configuration
(`s = b₂ = 1`, `b₃ = 2`, `2 ≤ i`, `dirs ⟨i - 2⟩ = false`, `IsTFourPlus T₂`,
`T₂ - I` beats `v_{i-1}`, and `dirs` ends in `[T, F, T, T, F]`). -/
theorem case_two_s_eq_b2_or_tFourPlus_residual {V : Type u} [Fintype V] {D : Digraph V} {n : ℕ}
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
    (hI_dom : ∀ x ∈ I, ∀ y ∈ D.outNeighborSet v \ I, D.Adj x y)
    (hR_dom : ∀ y ∈ D.outNeighborSet v \ I, D.Adj y (f₁ (Fin.last (i - 1))).1)
    (hs_eq : s = firstBlockLen (flipDirs dirs) i) :
    (orientedPath k dirs).ContainsCopy D ∨
      (s = 1 ∧ firstBlockLen (flipDirs dirs) i = 1 ∧
        firstBlockLen dirs (i + 1) = 2 ∧ 2 ≤ i ∧
        (∃ h : i - 2 < k, dirs ⟨i - 2, h⟩ = false) ∧
        IsTFourPlus (D.induce (D.outNeighborSet v)) ∧
        (∀ y ∈ D.outNeighborSet v \ I,
          ∃ h : i - 2 < (i - 1) + 1, D.Adj y (f₁ ⟨i - 2, h⟩).1)) := by
  classical
  have : Nonempty V := ⟨v⟩
  have hmin_le : i ≤ D.maxOutDegree := hmin ▸ hD.minInDegree_le_maxOutDegree
  have hmin_add : i + D.maxOutDegree = n - 1 := hmin ▸ hcard ▸ hD.minInDegree_add_maxOutDegree
  have hv_out : D.outDegree v = k - i := by have := hD.outDegree_add_inDegree v; omega
  let S₁ := D.inNeighborSet v
  let S₂ := D.outNeighborSet v
  have hv_ne_S1 : ∀ x ∈ S₁, x ≠ v := fun _ hx h ↦ not_mem_in_of_eq hD hx h
  have hv_ne_S2 : ∀ x ∈ S₂, x ≠ v := fun _ hx h ↦ not_mem_out_of_eq hD hx h
  have hS1_disj_S2 : ∀ x ∈ S₁, x ∉ S₂ := fun _ hx h ↦
    Set.disjoint_left.mp (inNeighborSet_disjoint_outNeighborSet hD v) hx h
  have hS2_card : S₂.ncard = k - i := by rw [← outDegree_eq_ncard, hv_out]
  set b₂ := firstBlockLen (flipDirs dirs) i
  have hs_le : s ≤ k - i := by
    rw [← hI_card, ← hS2_card]; exact Set.ncard_le_ncard hI_sub (Set.toFinite S₂)
  have hd_i1 : dirs ⟨i - 1, by omega⟩ = true :=
    firstBlockLen_true_of_mem dirs (i := i - 1) le_rfl (by omega) (by omega)
  have hd_i : dirs ⟨i, by omega⟩ = false := by
    have hsp := (firstBlockLen_spec dirs (i - 1)).2 (by omega)
    simpa [hb1, Nat.sub_add_cancel hi1] using hsp
  have hd_b2 : ∀ t (ht1 : i ≤ t) (ht2 : t < i + b₂) (htk : t < k), dirs ⟨t, htk⟩ = false := by
    intro t ht1 ht2 htk
    have h := firstBlockLen_true_of_mem (flipDirs dirs) ht1 ht2 htk
    simpa [flipDirs_apply] using h
  let f₁D : (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) hi_le)).Copy D :=
    (Copy.induce D S₁).comp f₁
  let vi : V := (f₁ (Fin.last (i - 1))).1
  have hvi_S1 : vi ∈ S₁ := (f₁ (Fin.last (i - 1))).2
  let qRev : (orientedPath (s - 1) (reverseDirs (directedDirs true (s - 1)))).Copy D :=
    orientedPathReverse q
  have hqRev_range : Set.range qRev = I := by rw [range_orientedPathReverse, hq_range]
  have hqRev_zero : qRev 0 = q (Fin.last (s - 1)) := orientedPathReverse_zero q
  have hqRev_last : qRev (Fin.last (s - 1)) = q 0 := orientedPathReverse_last q
  -- Subcase 1: `I = S₂` (`s = k - i`, so `i + b₂ = k`)
  by_cases hfull : s = k - i
  · left
    let qRevC : (orientedPath (k - i - 1)
        (sliceDirs (sliceDirs dirs i k le_rfl) 0 (k - i - 1) (by omega))).Copy D :=
      orientedPathCast (by omega : s - 1 = k - i - 1)
        (fun t ↦ by
          simp only [reverseDirs_apply, directedDirs_apply, Bool.not_true, sliceDirs_apply]
          have h := (hd_b2 (i + t.val) (by omega) (by omega) (by omega)).symm
          exact h.trans (congrArg dirs (Fin.ext (by dsimp; omega))))
        qRev
    let qSnoc := orientedPathSnoc (dirs := sliceDirs dirs i k le_rfl) (by omega) qRevC v
      (by
        rw [sliceDirs_apply, show (⟨i + (k - i - 1), by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ from
          Fin.ext (by dsimp; omega), hd_b2 (k - 1) (by omega) (by omega) (by omega),
          orientedPathDirAdj_false, orientedPathCast_last, hqRev_last]
        exact hI_sub (hq_range ▸ ⟨0, rfl⟩))
      (by
        rintro ⟨t, ht⟩
        have hm : qRevC t ∈ I := by
          have : qRevC t ∈ Set.range qRevC := ⟨t, rfl⟩
          rwa [range_orientedPathCast, hqRev_range] at this
        exact hv_ne_S2 _ (hI_sub hm) ht)
    refine ⟨orientedPathJoin (by omega : (i - 1) + 1 + (k - i) = k) f₁D qSnoc ?_ ?_
      (fun _ ↦ by simp)
      (fun t ↦ by simp [sliceDirs_apply, show i - 1 + 1 + t.val = i + t.val by omega])⟩
    · rw [hd_i1, orientedPathDirAdj_true]
      have h0 : qSnoc 0 = q (Fin.last (s - 1)) := by
        simp only [qSnoc, orientedPathSnoc, orientedPathJoin_zero, qRevC, orientedPathCast_zero,
          hqRev_zero]
      rw [h0]; exact hq_last
    · intro t₁ t₂ heq
      have h1 : f₁D t₁ ∈ S₁ := (f₁ t₁).2
      have hm : qSnoc t₂ ∈ Set.range qSnoc := ⟨t₂, rfl⟩
      rw [range_orientedPathSnoc, range_orientedPathCast, hqRev_range, ← heq] at hm
      rcases hm with hI | hv'
      · exact hS1_disj_S2 _ h1 (hI_sub hI)
      · exact hv_ne_S1 _ h1 (Set.mem_singleton_iff.mp hv')
  -- Subcase 2: `R = S₂ \ I` is nonempty (`i + b₂ < k`)
  have hlt_k : i + b₂ < k := by omega
  have hd_after : dirs ⟨i + b₂, hlt_k⟩ = true := by
    have h := (firstBlockLen_spec (flipDirs dirs) i).2 hlt_k
    simpa [flipDirs_apply] using h
  let R : Set V := S₂ \ I
  have hR_card : R.ncard = k - (i + b₂) := by
    rw [Set.ncard_sdiff hI_sub (Set.toFinite I), hS2_card, hI_card]; omega
  let dTail := sliceDirs dirs (i + b₂ + 1) k le_rfl
  by_cases hR : (orientedPath (k - (i + b₂ + 1)) dTail).ContainsCopy (D.induce R)
  · left
    obtain ⟨g⟩ := hR
    let gD : (orientedPath (k - (i + b₂ + 1)) dTail).Copy D := (Copy.induce D R).comp g
    have hgm : ∀ t, gD t ∈ R := fun t ↦ (g t).2
    obtain ⟨gV, hgV0, hgVr⟩ := orientedPathConsSlice (by omega : i + b₂ < k) rfl v gD
      (by rw [hd_after, orientedPathDirAdj_true]; exact (hgm 0).1)
      (by rintro ⟨t, ht⟩; exact hv_ne_S2 _ (hgm t).1 ht)
    let qRevC : (orientedPath (b₂ - 1)
        (fun t : Fin (b₂ - 1) ↦ dirs ⟨i + t.val, by omega⟩)).Copy D :=
      orientedPathCast (by omega : s - 1 = b₂ - 1)
        (fun t ↦ by
          simp only [reverseDirs_apply, directedDirs_apply, Bool.not_true]
          exact (hd_b2 (i + t.val) (by omega) (by omega) (by omega)).symm)
        qRev
    let right := orientedPathJoin (dirs := sliceDirs dirs i k le_rfl)
      (by omega : (b₂ - 1) + 1 + (k - (i + b₂)) = k - i) qRevC gV
      (by
        rw [sliceDirs_apply, show (⟨i + (b₂ - 1), by omega⟩ : Fin k) =
          ⟨i + b₂ - 1, by omega⟩ from Fin.ext (by dsimp; omega),
          hd_b2 (i + b₂ - 1) (by omega) (by omega) (by omega), orientedPathDirAdj_false,
          hgV0, orientedPathCast_last, hqRev_last]
        exact hI_sub (hq_range ▸ ⟨0, rfl⟩))
      (fun t₁ t₂ heq ↦ by
        have h1 : qRevC t₁ ∈ I := by
          have : qRevC t₁ ∈ Set.range qRevC := ⟨t₁, rfl⟩
          rwa [range_orientedPathCast, hqRev_range] at this
        have h2 : gV t₂ ∈ insert v (Set.range gD) := hgVr ▸ ⟨t₂, rfl⟩
        rw [← heq] at h2
        rcases Set.mem_insert_iff.mp h2 with hv' | ⟨t, ht⟩
        · exact hv_ne_S2 _ (hI_sub h1) hv'
        · exact (ht ▸ hgm t).2 h1)
      (fun _ ↦ by simp [sliceDirs_apply])
      (fun t ↦ by simp [sliceDirs_apply, show i + (b₂ - 1 + 1 + t.val) = i + b₂ + t.val by omega])
    refine ⟨orientedPathJoin (by omega : (i - 1) + 1 + (k - i) = k) f₁D right ?_ ?_
      (fun _ ↦ by simp)
      (fun t ↦ by simp [sliceDirs_apply, show i - 1 + 1 + t.val = i + t.val by omega])⟩
    · rw [hd_i1, orientedPathDirAdj_true, orientedPathJoin_zero, orientedPathCast_zero, hqRev_zero]
      exact hq_last
    · intro t₁ t₂ heq
      have h1 : f₁D t₁ ∈ S₁ := (f₁ t₁).2
      have hm : right t₂ ∈ Set.range right := ⟨t₂, rfl⟩
      rw [range_orientedPathJoin, range_orientedPathCast, hqRev_range, hgVr, ← heq] at hm
      rcases hm with hI | hV
      · exact hS1_disj_S2 _ h1 (hI_sub hI)
      · rcases Set.mem_insert_iff.mp hV with hv' | ⟨t, ht⟩
        · exact hv_ne_S1 _ h1 hv'
        · exact hS1_disj_S2 _ h1 (ht ▸ hgm t).1
  -- Now `R` is a Grünbaum exception (`|R| ∈ {3, 5, 7}`) and `dTail` is anti-directed!
  have hR_fcard : Fintype.card R = k - (i + b₂) := by rw [card_coe_eq_ncard, hR_card]
  have hnot_ex : ¬ ¬ ((D.induce R).IsGrunbaumException ∧
      (orientedPath (k - (i + b₂ + 1)) dTail).IsAntiDirected) := fun hok ↦
    hR ((rosenfeldIH_iff n).mp ih (D.induce R) (by omega) (hD.induce R)
      (k - (i + b₂ + 1)) dTail (by omega) hok)
  push Not at hnot_ex
  obtain ⟨hex, had⟩ := hnot_ex
  have hR_ge3 : 3 ≤ R.ncard := by rcases hex.card_eq with h | h | h <;> omega
  have hvi_not_R : vi ∉ R := fun h ↦ hS1_disj_S2 vi hvi_S1 h.1
  -- Reusable glue: `fPref` in `(S₁ \ {vi}) ∪ {v}` + `a` + `qRev` + `g` in `(R \ {a}) ∪ {vi}`
  have hglue_with_a : ∀ (a : V) (haR : a ∈ R)
      (fPref : (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) hi_le)).Copy D),
      Set.range fPref ⊆ insert v (S₁ \ {vi}) → D.Adj (fPref (Fin.last (i - 1))) a →
      (orientedPath k dirs).ContainsCopy D := by
    intro a haR fPref hPref_range hPref_a
    obtain ⟨g, hg0, hgrange⟩ := exists_copy_insert_sink_avoiding_of_grunbaum (R := R) ih hD
      hvi_not_R hR_dom (by omega) hex haR (by omega) had
    let qRevG := orientedPathJoin (dirs := sliceDirs dirs (i + 1) k le_rfl)
      (by omega : (s - 1) + 1 + (k - (i + b₂ + 1)) = k - (i + 1)) qRev g
      (by
        rw [sliceDirs_apply, show (⟨i + 1 + (s - 1), by omega⟩ : Fin k) =
          ⟨i + b₂, hlt_k⟩ from Fin.ext (by dsimp; omega), hd_after, orientedPathDirAdj_true,
          hqRev_last]
        exact hI_dom (q 0) (hq_range ▸ ⟨0, rfl⟩) (g 0) hg0.1)
      (fun t₁ t₂ heq ↦ by
        have h1 : qRev t₁ ∈ I := hqRev_range ▸ ⟨t₁, rfl⟩
        have h2 : g t₂ ∈ insert vi (R \ {a}) := hgrange ⟨t₂, rfl⟩
        rw [← heq] at h2
        rcases Set.mem_insert_iff.mp h2 with hvi' | hR2
        · exact hS1_disj_S2 vi hvi_S1 (hvi' ▸ hI_sub h1)
        · exact hR2.1.2 h1)
      (fun t ↦ by
        simp only [reverseDirs_apply, directedDirs_apply, Bool.not_true, sliceDirs_apply]
        exact (hd_b2 (i + 1 + t.val) (by omega) (by omega) (by omega)).symm)
      (fun t ↦ by simp only [dTail, sliceDirs_apply]; congr 1; ext; dsimp; omega)
    obtain ⟨aRight, haR0, haRr⟩ := orientedPathConsSlice (by omega : i < k) rfl a qRevG
      (by
        rw [hd_i, orientedPathDirAdj_false, orientedPathJoin_zero, hqRev_zero]
        exact hI_dom (q (Fin.last (s - 1))) (hq_range ▸ ⟨_, rfl⟩) a haR)
      (by
        intro ha; rw [range_orientedPathJoin, hqRev_range] at ha
        rcases ha with haI | hG
        · exact haR.2 haI
        · rcases Set.mem_insert_iff.mp (hgrange hG) with hvi' | hR2
          · exact hvi_not_R (hvi' ▸ haR)
          · exact hR2.2 rfl)
    refine ⟨orientedPathJoin (by omega : (i - 1) + 1 + (k - i) = k) fPref aRight ?_ ?_
      (fun _ ↦ by simp)
      (fun t ↦ by simp [sliceDirs_apply, show i - 1 + 1 + t.val = i + t.val by omega])⟩
    · rw [hd_i1, orientedPathDirAdj_true, haR0]; exact hPref_a
    · intro t₁ t₂ heq
      have h1 : fPref t₁ ∈ insert v (S₁ \ {vi}) := hPref_range ⟨t₁, rfl⟩
      have hm : aRight t₂ ∈ Set.range aRight := ⟨t₂, rfl⟩
      rw [haRr, range_orientedPathJoin, hqRev_range, ← heq] at hm
      have h2 : fPref t₁ ∈ insert vi S₂ := by
        rcases Set.mem_insert_iff.mp hm with ha' | (hI | hG)
        · exact Set.mem_insert_of_mem vi (ha' ▸ haR.1)
        · exact Set.mem_insert_of_mem vi (hI_sub hI)
        · rcases Set.mem_insert_iff.mp (hgrange hG) with hvi' | hR2
          · exact hvi' ▸ Set.mem_insert vi S₂
          · exact Set.mem_insert_of_mem vi hR2.1.1
      rcases Set.mem_insert_iff.mp h1 with hv' | ⟨hS1, hne_vi⟩ <;>
        rcases Set.mem_insert_iff.mp h2 with hvi' | hS2
      · exact hv_ne_S1 vi hvi_S1 (hvi'.symm.trans hv')
      · exact hv_ne_S2 _ hS2 hv'
      · exact hne_vi hvi'
      · exact hS1_disj_S2 _ hS1 hS2
  -- Subcase 2a: `i = 1`
  by_cases hi_eq1 : i = 1
  · left
    obtain ⟨a, haR⟩ : R.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    let fPref : (orientedPath (i - 1) (sliceDirs dirs 0 (i - 1) hi_le)).Copy D :=
      orientedPathCast (by omega : 0 = i - 1) (fun t ↦ t.elim0) (orientedPathSingleton D v)
    refine hglue_with_a a haR fPref ?_ ?_
    · rw [range_orientedPathCast, range_orientedPathSingleton]
      exact Set.singleton_subset_iff.mpr (Set.mem_insert v _)
    · rw [show fPref (Fin.last (i - 1)) = v from by
        simp only [fPref, orientedPathCast_apply, orientedPathSingleton_apply]]
      exact haR.1
  have hi2 : 2 ≤ i := by omega
  let f₁Sub := orientedPathSubslice f₁D 0 (i - 2) (Nat.zero_le _) (by omega)
  have hf₁Sub_range : Set.range f₁Sub ⊆ S₁ \ {vi} := by
    rintro _ ⟨t, rfl⟩
    refine ⟨by simp only [f₁Sub, f₁D, orientedPathSubslice_apply, Copy.comp_apply,
      Copy.induce_apply]; exact (f₁ _).2, ?_⟩
    intro heq
    simp only [f₁Sub, f₁D, orientedPathSubslice_apply, Copy.comp_apply, Copy.induce_apply,
      Set.mem_singleton_iff] at heq
    have hv' := congrArg Fin.val (f₁.injective (Subtype.ext heq))
    simp only [Fin.val_last] at hv'; omega
  -- Subcase 2b: `(x_{i-1}, x_i) ∈ E(P)` (`dirs ⟨i - 2⟩ = true`)
  by_cases hd_i2 : dirs ⟨i - 2, by omega⟩ = true
  · left
    obtain ⟨a, haR⟩ : R.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    let fPref := orientedPathSnoc (dirs := sliceDirs dirs 0 (i - 1) hi_le) (by omega)
      (orientedPathCast (by omega : i - 2 = (i - 1) - 1)
        (fun t ↦ by simp [sliceDirs_apply]) f₁Sub)
      v
      (by
        rw [sliceDirs_apply,
          show (⟨0 + (⟨(i - 1) - 0 - 1, by omega⟩ : Fin ((i - 1) - 0)).val, by omega⟩ : Fin k) =
            ⟨i - 2, by omega⟩ from Fin.ext (by dsimp; omega),
          hd_i2, orientedPathDirAdj_true]
        rw [orientedPathCast_last]
        change D.Adj (f₁Sub (Fin.last ((i - 2) - 0))) v
        rw [orientedPathSubslice_last]
        exact (f₁ ⟨i - 2, by omega⟩).2)
      (by
        rintro ⟨t, ht⟩
        rw [orientedPathCast_apply] at ht
        exact hv_ne_S1 _ (hf₁Sub_range ⟨_, rfl⟩).1 ht)
    refine hglue_with_a a haR fPref ?_ ?_
    · rw [range_orientedPathSnoc, range_orientedPathCast]
      rintro x (hx | hv')
      · exact Set.mem_insert_of_mem v (hf₁Sub_range hx)
      · rw [Set.mem_singleton_iff.mp hv']; exact Set.mem_insert v _
    · rw [show fPref (Fin.last (i - 1)) = v from orientedPathSnoc_last _ _ _ _ _]; exact haR.1
  have hd_i2_false : dirs ⟨i - 2, by omega⟩ = false := Bool.eq_false_of_not_eq_true hd_i2
  let vim1 : V := (f₁ ⟨i - 2, by omega⟩).1
  -- Subcase 2c: `∃ a ∈ R, D.Adj v_{i-1} a`
  by_cases hreach_im1 : ∃ a ∈ R, D.Adj vim1 a
  · left
    obtain ⟨a, haR, hvim1_a⟩ := hreach_im1
    obtain ⟨fPref, hfPref_last, hfPref_range⟩ :=
      insert_sink_at_last_true_of_backward hD hi2
        (by simpa [sliceDirs_apply] using hd_i2_false) f₁
    exact hglue_with_a a haR fPref hfPref_range (hfPref_last ▸ hvim1_a)
  push Not at hreach_im1
  have hR_dom_im1 : ∀ y ∈ R, D.Adj y vim1 := fun y hy ↦
    (hD.adj_or_adj fun h ↦ hS1_disj_S2 _ (f₁ ⟨i - 2, by omega⟩).2 (h ▸ hy.1)).resolve_left
      (hreach_im1 y hy)
  -- Pick a cyclic triangle `a → b → c → a` in `R`
  obtain ⟨⟨a, haR⟩, ⟨b, hbR⟩, ⟨c, hcR⟩, hab, hbc, hca⟩ := hex.exists_cyclic_triangle
  rw [induce_adj] at hab hbc hca
  have hab_ne : a ≠ b := hD.isLoopless.ne_of_adj hab
  have hbc_ne : b ≠ c := hD.isLoopless.ne_of_adj hbc
  have hca_ne : c ≠ a := hD.isLoopless.ne_of_adj hca
  -- Reusable join of `f₁Sub` with any tail starting at index `i - 1` inside `{vi, v} ∪ S₂`
  have hjoin_f₁Sub : ∀ (tail : (orientedPath (k - (i - 1))
      (sliceDirs dirs (i - 1) k (by omega))).Copy D),
      D.Adj (tail 0) vim1 → Set.range tail ⊆ insert vi (insert v S₂) →
      (orientedPath k dirs).ContainsCopy D := by
    intro tail htail0 htailr
    refine ⟨orientedPathJoin (by omega : (i - 2) + 1 + (k - (i - 1)) = k) f₁Sub tail ?_ ?_
      (fun _ ↦ by simp [sliceDirs_apply])
      (fun t ↦ by simp [sliceDirs_apply, show i - 2 + 1 + t.val = i - 1 + t.val by omega])⟩
    · rw [hd_i2_false, orientedPathDirAdj_false]
      have hlast : f₁Sub (Fin.last (i - 2)) = vim1 := by simp [f₁Sub, f₁D, vim1]
      rw [hlast]; exact htail0
    · intro t₁ t₂ heq
      have h1 : f₁Sub t₁ ∈ S₁ \ {vi} := hf₁Sub_range ⟨t₁, rfl⟩
      have h2 : tail t₂ ∈ insert vi (insert v S₂) := htailr ⟨t₂, rfl⟩
      rw [← heq] at h2
      rcases Set.mem_insert_iff.mp h2 with hvi' | h2'
      · exact h1.2 hvi'
      · rcases Set.mem_insert_iff.mp h2' with hv' | hS2
        · exact hv_ne_S1 _ h1.1 hv'
        · exact hS1_disj_S2 _ h1.1 hS2
  -- Subcase 2d: `2 ≤ b₂`
  by_cases hb2_ge2 : 2 ≤ b₂
  · left
    let u₁ : V := q ⟨0, by omega⟩
    let u₂ : V := q ⟨1, by omega⟩
    have hu₁_I : u₁ ∈ I := hq_range ▸ ⟨_, rfl⟩
    have hu₂_I : u₂ ∈ I := hq_range ▸ ⟨_, rfl⟩
    have hu₁_adj_u₂ : D.Adj u₁ u₂ := by
      have hstep := orientedPath_step q ⟨0, by omega⟩
      simpa [u₁, u₂, directedDirs_apply, orientedPathDirAdj_true] using hstep
    let W : Set V := (R \ {a, b}) ∪ {u₁, u₂}
    have hW_sub_S2 : W ⊆ S₂ := by
      rintro x (hx | hx)
      · exact hx.1.1
      · rcases Set.mem_insert_iff.mp hx with rfl | hx2
        · exact hI_sub hu₁_I
        · exact hI_sub ((Set.mem_singleton_iff.mp hx2) ▸ hu₂_I)
    have hW_disj : Disjoint (R \ {a, b}) {u₁, u₂} :=
      Set.disjoint_left.mpr fun x hxR hxU ↦ by
        rcases Set.mem_insert_iff.mp hxU with rfl | hx2
        · exact hxR.1.2 hu₁_I
        · exact hxR.1.2 ((Set.mem_singleton_iff.mp hx2) ▸ hu₂_I)
    have hu₁₂_ne : u₁ ≠ u₂ := hD.isLoopless.ne_of_adj hu₁_adj_u₂
    have hW_card : W.ncard = R.ncard := by
      have hab_sub : ({a, b} : Set V) ⊆ R := Set.pair_subset haR hbR
      rw [Set.ncard_union_eq hW_disj (Set.toFinite _) (Set.toFinite _),
        Set.ncard_sdiff hab_sub (Set.toFinite {a, b}), Set.ncard_pair hab_ne,
        Set.ncard_pair hu₁₂_ne]
      omega
    have hu₁_inDeg0 : (D.induce W).inDegree ⟨u₁, Or.inr (Set.mem_insert u₁ {u₂})⟩ = 0 := by
      rw [inDegree_eq_zero_iff]
      rintro ⟨x, hx⟩ hxu
      rw [induce_adj] at hxu
      rcases hx with hxR | hxU
      · exact hD.isOriented.not_adj_symm (hI_dom u₁ hu₁_I x hxR.1) hxu
      · rcases Set.mem_insert_iff.mp hxU with rfl | hx2
        · exact hD.isLoopless.not_adj_self u₁ hxu
        · exact hD.isOriented.not_adj_symm hu₁_adj_u₂ ((Set.mem_singleton_iff.mp hx2) ▸ hxu)
    have hW_fcard : Fintype.card W = k - (i + b₂) := by rw [card_coe_eq_ncard, hW_card, hR_card]
    obtain ⟨g⟩ := (rosenfeldIH_iff n).mp ih (D.induce W) (by omega) (hD.induce W)
      (k - (i + b₂ + 1)) dTail (by omega)
      (fun h ↦ not_isGrunbaumException_of_inDegree_eq_zero hu₁_inDeg0 h.1)
    let gD : (orientedPath (k - (i + b₂ + 1)) dTail).Copy D := (Copy.induce D W).comp g
    have hgm : ∀ t, gD t ∈ W := fun t ↦ (g t).2
    have ha_not_W : a ∉ W := fun h ↦ by
      rcases h with h1 | h2
      · exact h1.2 (Or.inl rfl)
      · rcases Set.mem_insert_iff.mp h2 with h1 | h2
        · exact haR.2 (h1 ▸ hu₁_I)
        · exact haR.2 ((Set.mem_singleton_iff.mp h2) ▸ hu₂_I)
    have hb_not_W : b ∉ W := fun h ↦ by
      rcases h with h1 | h2
      · exact h1.2 (Or.inr rfl)
      · rcases Set.mem_insert_iff.mp h2 with h1 | h2
        · exact hbR.2 (h1 ▸ hu₁_I)
        · exact hbR.2 ((Set.mem_singleton_iff.mp h2) ▸ hu₂_I)
    obtain ⟨gV, hgV0, hgVr⟩ := orientedPathConsSlice (by omega : i + b₂ < k) rfl v gD
      (by rw [hd_after, orientedPathDirAdj_true]; exact hW_sub_S2 (hgm 0))
      (by rintro ⟨t, ht⟩; exact hv_ne_S2 _ (hW_sub_S2 (hgm t)) ht)
    have htailMid : ∃ f : (orientedPath (k - (i + 1)) (sliceDirs dirs (i + 1) k le_rfl)).Copy D,
        f 0 = b ∧ Set.range f ⊆ insert v (S₂ \ {a}) := by
      by_cases hb2_eq2 : b₂ = 2
      · obtain ⟨f, hf0, hfr⟩ := orientedPathConsSlice (by omega : i + 1 < k) (by omega) b gV
          (by rw [hd_b2 (i + 1) (by omega) (by omega) (by omega), orientedPathDirAdj_false, hgV0]
              exact hbR.1)
          (by
            intro hb; rw [hgVr] at hb
            rcases Set.mem_insert_iff.mp hb with hbv | ⟨t, ht⟩
            · exact hv_ne_S2 b hbR.1 hbv
            · exact hb_not_W (ht ▸ hgm t))
        refine ⟨f, hf0, fun x hx ↦ ?_⟩
        simp only [hfr, hgVr, Set.mem_insert_iff] at hx
        rcases hx with rfl | hxv | ⟨t, rfl⟩
        · exact Set.mem_insert_of_mem v ⟨hbR.1, hab_ne.symm⟩
        · rw [hxv]; exact Set.mem_insert v _
        · exact Set.mem_insert_of_mem v ⟨hW_sub_S2 (hgm t), fun h ↦ ha_not_W (h ▸ hgm t)⟩
      · have hb2_ge3 : 3 ≤ b₂ := by omega
        let qTail := orientedPathReverse (orientedPathSubslice q 2 (s - 1) (by omega) le_rfl)
        have hqTail_mem : ∀ t, qTail t ∈ I := fun t ↦ by
          rw [← hq_range]; simp only [qTail, orientedPathReverse_apply,
            orientedPathSubslice_apply]; exact ⟨_, rfl⟩
        let qTailGV := orientedPathJoin (dirs := sliceDirs dirs (i + 2) k le_rfl)
          (by omega : ((s - 1) - 2) + 1 + (k - (i + b₂)) = k - (i + 2)) qTail gV
          (by
            rw [sliceDirs_apply, show (⟨i + 2 + ((s - 1) - 2), by omega⟩ : Fin k) =
              ⟨i + b₂ - 1, by omega⟩ from Fin.ext (by dsimp; omega),
              hd_b2 (i + b₂ - 1) (by omega) (by omega) (by omega), orientedPathDirAdj_false, hgV0]
            exact hI_sub (hqTail_mem _))
          (fun t₁ t₂ heq ↦ by
            have h1 : qTail t₁ = q ⟨2 + (t₁.rev).val, by omega⟩ := by
              simp [qTail, orientedPathReverse_apply, orientedPathSubslice_apply]
            have hqI : q ⟨2 + (t₁.rev).val, by omega⟩ ∈ I := hq_range ▸ ⟨_, rfl⟩
            have h2 : gV t₂ ∈ insert v (Set.range gD) := hgVr ▸ ⟨t₂, rfl⟩
            rw [← heq, h1] at h2
            rcases Set.mem_insert_iff.mp h2 with hv' | ⟨t, ht⟩
            · exact hv_ne_S2 _ (hI_sub hqI) hv'
            · rcases (ht ▸ hgm t) with hR2 | hU2
              · exact hR2.1.2 hqI
              · rcases Set.mem_insert_iff.mp hU2 with h1' | h2'
                · have hv' := congrArg Fin.val (q.injective h1'); dsimp at hv'; omega
                · have hv' := congrArg Fin.val (q.injective (Set.mem_singleton_iff.mp h2'))
                  dsimp at hv'; omega)
          (fun t ↦ by
            simp only [reverseDirs_apply, sliceDirs_apply, directedDirs_apply, Bool.not_true]
            exact (hd_b2 (i + 2 + t.val) (by omega) (by omega) (by omega)).symm)
          (fun t ↦ by simp only [sliceDirs_apply]; congr 1; ext; dsimp; omega)
        obtain ⟨f, hf0, hfr⟩ := orientedPathConsSlice (by omega : i + 1 < k) rfl b qTailGV
          (by
            rw [hd_b2 (i + 1) (by omega) (by omega) (by omega), orientedPathDirAdj_false,
              orientedPathJoin_zero]
            exact hI_dom (qTail 0) (hqTail_mem 0) b hbR)
          (by
            intro hb; rw [range_orientedPathJoin, hgVr] at hb
            rcases hb with ⟨t, ht⟩ | hV
            · exact hbR.2 (ht ▸ hqTail_mem t)
            · rcases Set.mem_insert_iff.mp hV with hbv | ⟨t, ht⟩
              · exact hv_ne_S2 b hbR.1 hbv
              · exact hb_not_W (ht ▸ hgm t))
        refine ⟨f, hf0, fun x hx ↦ ?_⟩
        rw [hfr, range_orientedPathJoin, hgVr] at hx
        rcases Set.mem_insert_iff.mp hx with rfl | (⟨t, rfl⟩ | hV)
        · exact Set.mem_insert_of_mem v ⟨hbR.1, hab_ne.symm⟩
        · exact Set.mem_insert_of_mem v ⟨hI_sub (hqTail_mem t), fun h ↦ haR.2 (h ▸ hqTail_mem t)⟩
        · rcases Set.mem_insert_iff.mp hV with hxv | ⟨t, rfl⟩
          · rw [hxv]; exact Set.mem_insert v _
          · exact Set.mem_insert_of_mem v ⟨hW_sub_S2 (hgm t), fun h ↦ ha_not_W (h ▸ hgm t)⟩
    obtain ⟨fMid, hfMid0, hfMidr⟩ := htailMid
    obtain ⟨viR, hviR0, hviRr⟩ := orientedPathConsSlice (by omega : i < k) rfl vi fMid
      (by rw [hd_i, orientedPathDirAdj_false, hfMid0]; exact hR_dom b hbR)
      (by
        intro hvi
        rcases Set.mem_insert_iff.mp (hfMidr hvi) with h1 | h2
        · exact hv_ne_S1 vi hvi_S1 h1
        · exact hS1_disj_S2 vi hvi_S1 h2.1)
    obtain ⟨aViR, haViR0, haViRr⟩ := orientedPathConsSlice (by omega : i - 1 < k) (by omega) a viR
      (by rw [hd_i1, orientedPathDirAdj_true, hviR0]; exact hR_dom a haR)
      (by
        intro ha; rw [hviRr] at ha
        rcases Set.mem_insert_iff.mp ha with h1 | h2
        · exact hvi_not_R (h1 ▸ haR)
        · rcases Set.mem_insert_iff.mp (hfMidr h2) with h1' | h2'
          · exact hv_ne_S2 a haR.1 h1'
          · exact h2'.2 rfl)
    refine hjoin_f₁Sub aViR (haViR0 ▸ hR_dom_im1 a haR) fun x hx ↦ ?_
    simp only [haViRr, hviRr, Set.mem_insert_iff] at hx
    rcases hx with rfl | rfl | hmid
    · exact Set.mem_insert_of_mem vi (Set.mem_insert_of_mem v haR.1)
    · exact Set.mem_insert vi _
    · rcases Set.mem_insert_iff.mp (hfMidr hmid) with hxv | hS2
      · rw [hxv]; exact Set.mem_insert_of_mem vi (Set.mem_insert v S₂)
      · exact Set.mem_insert_of_mem vi (Set.mem_insert_of_mem v hS2.1)
  -- Now `b₂ = 1` (`s = 1`, `I = {u₁}`)
  have hb2_eq1 : b₂ = 1 := by omega
  have hs_eq1 : s = 1 := by omega
  let u₁ : V := q 0
  have hu₁_I : u₁ ∈ I := hq_range ▸ ⟨0, rfl⟩
  have hI_eq : I = {u₁} := by
    rw [← hq_range]; ext x; constructor
    · rintro ⟨t, rfl⟩
      have ht0 : t = 0 := Fin.ext (by have := t.isLt; omega)
      exact ht0 ▸ Set.mem_singleton u₁
    · intro hx; exact ⟨0, (Set.mem_singleton_iff.mp hx).symm⟩
  have hu₁_inDeg0_of : ∀ {T : Set V} [Fintype ↑(S₂ \ T)] (hu : u₁ ∉ T),
      (D.induce (S₂ \ T)).inDegree ⟨u₁, hI_sub hu₁_I, hu⟩ = 0 := by
    intro T _ hu; rw [inDegree_eq_zero_iff]
    rintro ⟨x, hx⟩ hxu; rw [induce_adj] at hxu
    by_cases hxu1 : x = u₁
    · exact hD.isLoopless.not_adj_self u₁ (hxu1 ▸ hxu)
    · have hxR : x ∈ R := ⟨hx.1, fun hxI ↦ hxu1 (Set.mem_singleton_iff.mp (hI_eq ▸ hxI))⟩
      exact hD.isOriented.not_adj_symm (hI_dom u₁ hu₁_I x hxR) hxu
  have hd_i1' : dirs ⟨i + 1, by omega⟩ = true := by simpa [hb2_eq1] using hd_after
  -- Subcase 2e: `dirs ⟨i + 2⟩ = false` (`b₃ = 1`): `v₁...v_{i-1} a v_i b c v g`
  by_cases hd_i2' : dirs ⟨i + 2, by omega⟩ = false
  · left
    have hd_i3' : dirs ⟨i + 3, by omega⟩ = true := by
      rw [isAntiDirected_orientedPath_iff] at had
      have h01 := had 0 (by omega)
      simp only [dTail, sliceDirs_apply, hb2_eq1] at h01
      cases h3 : dirs ⟨i + 3, by omega⟩
      · exfalso; exact h01 (by simp [hd_i2', h3])
      · rfl
    let W : Set V := S₂ \ {a, b, c}
    have hu₁_not3 : u₁ ∉ ({a, b, c} : Set V) := by
      rintro (rfl | rfl | rfl); exacts [haR.2 hu₁_I, hbR.2 hu₁_I, hcR.2 hu₁_I]
    have hW_card : W.ncard = R.ncard - 2 := by
      have hsub3 : ({a, b, c} : Set V) ⊆ S₂ := fun x hx ↦ by
        rcases hx with rfl | rfl | rfl; exacts [haR.1, hbR.1, hcR.1]
      have hc3 : ({a, b, c} : Set V).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem (by simp [hab_ne, hca_ne.symm]) (Set.toFinite _),
          Set.ncard_pair hbc_ne]
      rw [Set.ncard_sdiff hsub3 (Set.toFinite _), hc3, hS2_card]; omega
    have hW_fcard : Fintype.card W = k - (i + 3) := by
      rw [card_coe_eq_ncard, hW_card, hR_card]; omega
    let dRem := sliceDirs dirs (i + 4) k (by omega)
    obtain ⟨g⟩ := (rosenfeldIH_iff n).mp ih (D.induce W) (by omega) (hD.induce W)
      (k - (i + 4)) dRem (by omega)
      (fun h ↦ not_isGrunbaumException_of_inDegree_eq_zero (hu₁_inDeg0_of hu₁_not3) h.1)
    let gD : (orientedPath (k - (i + 4)) dRem).Copy D := (Copy.induce D W).comp g
    have hgm : ∀ t, gD t ∈ W := fun t ↦ (g t).2
    obtain ⟨g1, hg10, hg1r⟩ := orientedPathConsSlice (by omega : i + 3 < k) rfl v gD
      (by rw [hd_i3', orientedPathDirAdj_true]; exact (hgm 0).1)
      (by rintro ⟨t, ht⟩; exact hv_ne_S2 _ (hgm t).1 ht)
    obtain ⟨g2, hg20, hg2r⟩ := orientedPathConsSlice (by omega : i + 2 < k) rfl c g1
      (by rw [hd_i2', orientedPathDirAdj_false, hg10]; exact hcR.1)
      (by
        intro h; simp only [hg1r, Set.mem_insert_iff] at h
        rcases h with h1 | ⟨t, ht⟩
        · exact hv_ne_S2 c hcR.1 h1
        · exact (ht ▸ hgm t).2 (Or.inr (Or.inr rfl)))
    obtain ⟨g3, hg30, hg3r⟩ := orientedPathConsSlice (by omega : i + 1 < k) rfl b g2
      (by rw [hd_i1', orientedPathDirAdj_true, hg20]; exact hbc)
      (by
        intro h; simp only [hg2r, hg1r, Set.mem_insert_iff] at h
        rcases h with h1 | h2 | ⟨t, ht⟩
        · exact hbc_ne h1
        · exact hv_ne_S2 b hbR.1 h2
        · exact (ht ▸ hgm t).2 (Or.inr (Or.inl rfl)))
    obtain ⟨g4, hg40, hg4r⟩ := orientedPathConsSlice (by omega : i < k) rfl vi g3
      (by rw [hd_i, orientedPathDirAdj_false, hg30]; exact hR_dom b hbR)
      (by
        intro h; simp only [hg3r, hg2r, hg1r, Set.mem_insert_iff] at h
        rcases h with h1 | h2 | h3 | ⟨t, ht⟩
        · exact hS1_disj_S2 vi hvi_S1 (h1 ▸ hbR.1)
        · exact hS1_disj_S2 vi hvi_S1 (h2 ▸ hcR.1)
        · exact hv_ne_S1 vi hvi_S1 h3
        · exact hS1_disj_S2 vi hvi_S1 (ht ▸ hgm t).1)
    obtain ⟨g5, hg50, hg5r⟩ := orientedPathConsSlice (by omega : i - 1 < k) (by omega) a g4
      (by rw [hd_i1, orientedPathDirAdj_true, hg40]; exact hR_dom a haR)
      (by
        intro h; simp only [hg4r, hg3r, hg2r, hg1r, Set.mem_insert_iff] at h
        rcases h with h1 | h2 | h3 | h4 | ⟨t, ht⟩
        · exact hvi_not_R (h1 ▸ haR)
        · exact hab_ne h2
        · exact hca_ne.symm h3
        · exact hv_ne_S2 a haR.1 h4
        · exact (ht ▸ hgm t).2 (Or.inl rfl))
    refine hjoin_f₁Sub g5 (hg50 ▸ hR_dom_im1 a haR) fun x hx ↦ ?_
    simp only [hg5r, hg4r, hg3r, hg2r, hg1r, Set.mem_insert_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | hxv | ⟨t, rfl⟩
    · exact Set.mem_insert_of_mem vi (Set.mem_insert_of_mem v haR.1)
    · exact Set.mem_insert vi _
    · exact Set.mem_insert_of_mem vi (Set.mem_insert_of_mem v hbR.1)
    · exact Set.mem_insert_of_mem vi (Set.mem_insert_of_mem v hcR.1)
    · rw [hxv]; exact Set.mem_insert_of_mem vi (Set.mem_insert v S₂)
    · exact Set.mem_insert_of_mem vi (Set.mem_insert_of_mem v (hgm t).1)
  -- Now `dirs ⟨i + 2⟩ = true` and `dirs ⟨i + 3⟩ = false`, so `b₃ = 2`!
  have hd_i2_true : dirs ⟨i + 2, by omega⟩ = true := Bool.eq_true_of_not_eq_false hd_i2'
  have hd_i3_false : dirs ⟨i + 3, by omega⟩ = false := by
    rw [isAntiDirected_orientedPath_iff] at had
    have h01 := had 0 (by omega)
    simp only [dTail, sliceDirs_apply, hb2_eq1] at h01
    cases h3 : dirs ⟨i + 3, by omega⟩
    · rfl
    · exfalso; exact h01 (by simp [hd_i2_true, h3])
  have hb3_eq2 : firstBlockLen dirs (i + 1) = 2 := by
    rw [firstBlockLen_of_true dirs (by omega) hd_i1',
      firstBlockLen_of_true dirs (by omega) hd_i2_true,
      firstBlockLen_of_false dirs (by omega) hd_i3_false]
  -- Subcase 2f: `|R| = 3` (residual `T^+_4`) vs `|R| ∈ {5, 7}` (`v₁...v_{i-1} d v_i a b c v g`)
  by_cases hR3 : R.ncard = 3
  · right
    have hS2_card4 : Fintype.card S₂ = 4 := by rw [card_coe_eq_ncard, hS2_card]; omega
    have hu₁_T2_inDeg0 : (D.induce S₂).inDegree ⟨u₁, hI_sub hu₁_I⟩ = 0 := by
      rw [inDegree_eq_zero_iff]
      rintro ⟨x, hx⟩ hxu; rw [induce_adj] at hxu
      by_cases hxu1 : x = u₁
      · exact hD.isLoopless.not_adj_self u₁ (hxu1 ▸ hxu)
      · have hxR : x ∈ R := ⟨hx, fun hxI ↦ hxu1 (Set.mem_singleton_iff.mp (hI_eq ▸ hxI))⟩
        exact hD.isOriented.not_adj_symm (hI_dom u₁ hu₁_I x hxR) hxu
    have hR_cyc : Nonempty ((D.induce R).Iso cycTournamentFinThree) := by
      rw [isGrunbaumException_iff] at hex
      rcases hex with ⟨_, h⟩ | ⟨h5, _⟩ | ⟨h7, _⟩ <;> [exact h; omega; omega]
    obtain ⟨χ⟩ := hR_cyc
    let ψ : ((D.induce S₂).induce ({⟨u₁, hI_sub hu₁_I⟩}ᶜ : Set S₂)).Iso (D.induce R) :=
      { toEquiv :=
          { toFun := fun x ↦ ⟨x.1.1, x.1.2, fun hxI ↦
              x.2 (Subtype.ext (Set.mem_singleton_iff.mp (hI_eq ▸ hxI)))⟩
            invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, fun h ↦
              y.2.2 (hI_eq ▸ Set.mem_singleton_iff.mpr (congrArg Subtype.val h))⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        map_rel_iff' := fun {_ _} ↦ by simp only [induce_adj]; rfl }
    have hT4 : IsTFourPlus (D.induce S₂) :=
      (isTFourPlus_iff_exists_source_induce_cyc hS2_card4 (hD.induce S₂)).mpr
        ⟨⟨u₁, hI_sub hu₁_I⟩, hu₁_T2_inDeg0, ⟨ψ.trans χ⟩⟩
    exact ⟨hs_eq1, hb2_eq1, hb3_eq2, hi2, ⟨by omega, hd_i2_false⟩, hT4,
      fun y hy ↦ ⟨by omega, hR_dom_im1 y hy⟩⟩
  · left
    have hR_ge5 : 5 ≤ R.ncard := by rcases hex.card_eq with h | h | h <;> omega
    have hd_i4_true : dirs ⟨i + 4, by omega⟩ = true := by
      rw [isAntiDirected_orientedPath_iff] at had
      have h12 := had 1 (by omega)
      simp only [dTail, sliceDirs_apply, hb2_eq1] at h12
      cases h4 : dirs ⟨i + 4, by omega⟩
      · exfalso; exact h12 (by simp [hd_i3_false, h4])
      · rfl
    have hR_diff_ne : (R \ {a, b, c}).Nonempty := by
      refine Set.nonempty_of_ncard_ne_zero ?_
      have hsub3 : ({a, b, c} : Set V) ⊆ R := fun x hx ↦ by
        rcases hx with rfl | rfl | rfl; exacts [haR, hbR, hcR]
      have hc3 : ({a, b, c} : Set V).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem (by simp [hab_ne, hca_ne.symm]) (Set.toFinite _),
          Set.ncard_pair hbc_ne]
      rw [Set.ncard_sdiff hsub3 (Set.toFinite _), hc3]; omega
    obtain ⟨d, hdR, hd_not3⟩ := hR_diff_ne
    have hda_ne : d ≠ a := fun h ↦ hd_not3 (Or.inl h)
    have hdb_ne : d ≠ b := fun h ↦ hd_not3 (Or.inr (Or.inl h))
    have hdc_ne : d ≠ c := fun h ↦ hd_not3 (Or.inr (Or.inr h))
    let W : Set V := S₂ \ {a, b, c, d}
    have hu₁_not4 : u₁ ∉ ({a, b, c, d} : Set V) := by
      rintro (rfl | rfl | rfl | rfl); exacts [haR.2 hu₁_I, hbR.2 hu₁_I, hcR.2 hu₁_I, hdR.2 hu₁_I]
    have hW_card : W.ncard = R.ncard - 3 := by
      have hsub4 : ({a, b, c, d} : Set V) ⊆ S₂ := fun x hx ↦ by
        rcases hx with rfl | rfl | rfl | rfl; exacts [haR.1, hbR.1, hcR.1, hdR.1]
      have hc4 : ({a, b, c, d} : Set V).ncard = 4 := by
        rw [Set.ncard_insert_of_notMem (by simp [hab_ne, hca_ne.symm, hda_ne.symm])
            (Set.toFinite _),
          Set.ncard_insert_of_notMem (by simp [hbc_ne, hdb_ne.symm]) (Set.toFinite _),
          Set.ncard_pair hdc_ne.symm]
      rw [Set.ncard_sdiff hsub4 (Set.toFinite _), hc4, hS2_card]; omega
    have hW_fcard : Fintype.card W = k - (i + 4) := by
      rw [card_coe_eq_ncard, hW_card, hR_card]; omega
    let dRem := sliceDirs dirs (i + 5) k (by omega)
    obtain ⟨g⟩ := (rosenfeldIH_iff n).mp ih (D.induce W) (by omega) (hD.induce W)
      (k - (i + 5)) dRem (by omega)
      (fun h ↦ not_isGrunbaumException_of_inDegree_eq_zero (hu₁_inDeg0_of hu₁_not4) h.1)
    let gD : (orientedPath (k - (i + 5)) dRem).Copy D := (Copy.induce D W).comp g
    have hgm : ∀ t, gD t ∈ W := fun t ↦ (g t).2
    obtain ⟨g1, hg10, hg1r⟩ := orientedPathConsSlice (by omega : i + 4 < k) rfl v gD
      (by rw [hd_i4_true, orientedPathDirAdj_true]; exact (hgm 0).1)
      (by rintro ⟨t, ht⟩; exact hv_ne_S2 _ (hgm t).1 ht)
    obtain ⟨g2, hg20, hg2r⟩ := orientedPathConsSlice (by omega : i + 3 < k) rfl c g1
      (by rw [hd_i3_false, orientedPathDirAdj_false, hg10]; exact hcR.1)
      (by
        intro h; simp only [hg1r, Set.mem_insert_iff] at h
        rcases h with h1 | ⟨t, ht⟩
        · exact hv_ne_S2 c hcR.1 h1
        · exact (ht ▸ hgm t).2 (Or.inr (Or.inr (Or.inl rfl))))
    obtain ⟨g3, hg30, hg3r⟩ := orientedPathConsSlice (by omega : i + 2 < k) rfl b g2
      (by rw [hd_i2_true, orientedPathDirAdj_true, hg20]; exact hbc)
      (by
        intro h; simp only [hg2r, hg1r, Set.mem_insert_iff] at h
        rcases h with h1 | h2 | ⟨t, ht⟩
        · exact hbc_ne h1
        · exact hv_ne_S2 b hbR.1 h2
        · exact (ht ▸ hgm t).2 (Or.inr (Or.inl rfl)))
    obtain ⟨g4, hg40, hg4r⟩ := orientedPathConsSlice (by omega : i + 1 < k) rfl a g3
      (by rw [hd_i1', orientedPathDirAdj_true, hg30]; exact hab)
      (by
        intro h; simp only [hg3r, hg2r, hg1r, Set.mem_insert_iff] at h
        rcases h with h1 | h2 | h3 | ⟨t, ht⟩
        · exact hab_ne h1
        · exact hca_ne.symm h2
        · exact hv_ne_S2 a haR.1 h3
        · exact (ht ▸ hgm t).2 (Or.inl rfl))
    obtain ⟨g5, hg50, hg5r⟩ := orientedPathConsSlice (by omega : i < k) rfl vi g4
      (by rw [hd_i, orientedPathDirAdj_false, hg40]; exact hR_dom a haR)
      (by
        intro h; simp only [hg4r, hg3r, hg2r, hg1r, Set.mem_insert_iff] at h
        rcases h with h1 | h2 | h3 | h4 | ⟨t, ht⟩
        · exact hS1_disj_S2 vi hvi_S1 (h1 ▸ haR.1)
        · exact hS1_disj_S2 vi hvi_S1 (h2 ▸ hbR.1)
        · exact hS1_disj_S2 vi hvi_S1 (h3 ▸ hcR.1)
        · exact hv_ne_S1 vi hvi_S1 h4
        · exact hS1_disj_S2 vi hvi_S1 (ht ▸ hgm t).1)
    obtain ⟨g6, hg60, hg6r⟩ := orientedPathConsSlice (by omega : i - 1 < k) (by omega) d g5
      (by rw [hd_i1, orientedPathDirAdj_true, hg50]; exact hR_dom d hdR)
      (by
        intro h; simp only [hg5r, hg4r, hg3r, hg2r, hg1r, Set.mem_insert_iff] at h
        rcases h with h1 | h2 | h3 | h4 | h5 | ⟨t, ht⟩
        · exact hvi_not_R (h1 ▸ hdR)
        · exact hda_ne h2
        · exact hdb_ne h3
        · exact hdc_ne h4
        · exact hv_ne_S2 d hdR.1 h5
        · exact (ht ▸ hgm t).2 (Or.inr (Or.inr (Or.inr rfl))))
    refine hjoin_f₁Sub g6 (hg60 ▸ hR_dom_im1 d hdR) fun x hx ↦ ?_
    simp only [hg6r, hg5r, hg4r, hg3r, hg2r, hg1r, Set.mem_insert_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | hxv | ⟨t, rfl⟩
    · exact Set.mem_insert_of_mem vi (Set.mem_insert_of_mem v hdR.1)
    · exact Set.mem_insert vi _
    · exact Set.mem_insert_of_mem vi (Set.mem_insert_of_mem v haR.1)
    · exact Set.mem_insert_of_mem vi (Set.mem_insert_of_mem v hbR.1)
    · exact Set.mem_insert_of_mem vi (Set.mem_insert_of_mem v hcR.1)
    · rw [hxv]; exact Set.mem_insert_of_mem vi (Set.mem_insert v S₂)
    · exact Set.mem_insert_of_mem vi (Set.mem_insert_of_mem v (hgm t).1)

/-- **Case 2, Subcase `b₁ = 1`, `s = b₂`, `¬ IsTFourPlus T₂`** (`Thesis.tex` L140): immediate
corollary of `case_two_s_eq_b2_or_tFourPlus_residual`. -/
theorem case_two_s_eq_b2_non_tFourPlus {V : Type u} [Fintype V] {D : Digraph V} {n : ℕ}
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
    (hI_dom : ∀ x ∈ I, ∀ y ∈ D.outNeighborSet v \ I, D.Adj x y)
    (hR_dom : ∀ y ∈ D.outNeighborSet v \ I, D.Adj y (f₁ (Fin.last (i - 1))).1)
    (hs_eq : s = firstBlockLen (flipDirs dirs) i)
    (hnotT4 : ¬ IsTFourPlus (D.induce (D.outNeighborSet v))) :
    (orientedPath k dirs).ContainsCopy D :=
  (case_two_s_eq_b2_or_tFourPlus_residual ih hD hcard hn5 hk dirs hmin hi1 hi_le hv f₁ hb1 q
    hI_sub hI_card hs1 hq_range hq_last hI_dom hR_dom hs_eq).resolve_right
    fun h ↦ hnotT4 h.2.2.2.2.2.1

end CaseTwoSEqB2

end Papers.arxiv_2011_14394
