module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Huang, Ying Ying Ye, "Chordality of
   locally semicomplete and weakly quasi-transitive digraphs", arXiv:2008.03568,
   https://arxiv.org/abs/2008.03568, DOI: https://doi.org/10.1016/j.disc.2021.112362. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2008_03568.Defs

/-!
# Section 2: Locally Semicomplete Chordal Digraphs

This module formalizes Section 2 of `main.tex` (lines 411–687)
on canonical `Digraph` carriers under the standard Lean axioms:

1. **Induced directed cycles and Lemma `\ref{dicycle}` (`main.tex:413–426`)**:
   - `induce_directedCycle_not_chordal`: the subdigraph induced by an induced directed cycle of
     non-symmetric arcs in `D`, or an induced directed cycle of length at least `4` in `S(D)`,
     has no di-simplicial vertex and hence is not chordal.
   - `lemma_dicycle`: every chordal digraph is free of induced asymmetric directed cycles and its
     symmetric part `S(D)` contains no induced directed cycle of length at least `4`.
2. **Lemma `\ref{S(D)IsChordal}` (`main.tex:428–436`, Meister–Telle)**:
   - `lemma_symmPart_isDiSimplicial` and `chordal_symmPart_of_chordal`.
3. **Violating triples, Type 1 / Type 2 vertices, and Lemma `\ref{canonical}`
   (`main.tex:438–510`)**:
   - `violating_triple_iff_exists` and `typeOne_or_typeTwo_iff`.
   - `lemma_canonical_left`, `lemma_canonical_right`, `lemma_canonical`,
     `exists_canonical_violating_triple`, and `typeOne_exists_canonical_both_diSimplicial`.
4. **Theorem `\ref{LSCD}` (`main.tex:512–687`)**:
   - `theorem_lscd_exists_isDiSimplicial`, `theorem_lscd`, and
     `exists_lsc_chordal_and_minimal_non_chordal_witnesses`.
-/

public section

namespace Papers.arxiv_2008_03568

open Digraph

/-! ### 1. Induced Directed Cycles and Lemma `\ref{dicycle}` -/

section InducedDirectedCycles

private lemma mod_succ_eq_ite {x L : ℕ} (hx : x < L) :
    (x + 1) % L = if x + 1 < L then x + 1 else 0 := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show x + 1 = L by omega, Nat.mod_self]

private lemma cycle_prev_next {L i : ℕ} (h3 : 3 ≤ L) (hi : i < L) :
    ∃ p q : ℕ, p < L ∧ q < L ∧ (p + 1) % L = i ∧ (i + 1) % L = q ∧ p ≠ q ∧
      (p + 1) % L ≠ q ∧ (L = 3 → (q + 1) % L = p) ∧ (4 ≤ L → (q + 1) % L ≠ p) := by
  let p := if i = 0 then L - 1 else i - 1
  let q := if i + 1 < L then i + 1 else 0
  have hp : p < L := by dsimp [p]; split_ifs <;> omega
  have hq : q < L := by dsimp [q]; split_ifs <;> omega
  have hp1 : (p + 1) % L = i := by rw [mod_succ_eq_ite hp]; dsimp [p]; split_ifs <;> omega
  have hq1 : (i + 1) % L = q := by rw [mod_succ_eq_ite hi]
  refine ⟨p, q, hp, hq, hp1, hq1, by dsimp [p, q]; split_ifs <;> omega,
    by rw [hp1]; dsimp [q]; split_ifs <;> omega, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · rw [mod_succ_eq_ite hq]; dsimp [p, q]; split_ifs <;> omega
  · rw [mod_succ_eq_ite hq]; dsimp [p, q]; split_ifs <;> omega

/-- The subdigraph of `D` induced by the vertices of an induced directed cycle of non-symmetric
arcs in `D`, or of an induced directed cycle of length at least `4` in `D.symmPart`, has no
di-simplicial vertex and hence is not chordal. -/
theorem induce_directedCycle_not_chordal {V : Type*} {D : Digraph V} {C : List V}
    (h : D.IsInducedAsymCycle C ∨ (D.symmPart.IsInducedDirectedCycle C ∧ 4 ≤ C.length)) :
    ¬ (D.induce {v : V | v ∈ C}).IsChordal := by
  let S : Set V := {v : V | v ∈ C}
  have hne : C ≠ [] := h.elim (fun hc ↦ hc.1.ne_nil) (fun hc ↦ hc.1.1.ne_nil)
  have : Nonempty S := let ⟨v, hv⟩ := List.exists_mem_of_ne_nil C hne; ⟨⟨v, hv⟩⟩
  refine not_isChordal_of_forall_not_isDiSimplicial fun v hv ↦ ?_
  obtain ⟨i, hi, hiv⟩ := List.getElem_of_mem v.2
  rcases h with hC | ⟨hC, h4⟩
  · obtain ⟨p, q, hp, hq, hp1, hq1, hpq, hpq1, h3c, h4c⟩ :=
      cycle_prev_next hC.three_le_length hi
    let u : S := ⟨C[p], List.getElem_mem hp⟩
    let w : S := ⟨C[q], List.getElem_mem hq⟩
    have huw_ne : u ≠ w := fun heq ↦ hpq (Fin.mk.inj
      ((List.nodup_iff_injective_getElem.mp hC.2.1.nodup)
        (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩) (Subtype.mk.inj heq)))
    have huv_adj : D.Adj C[p] v.1 := by
      simpa only [hp1, hiv] using (hC.1.adj_mod_succ ⟨p, hp⟩).1
    have hvw_adj : D.Adj v.1 C[q] := by
      simpa only [hq1, hiv] using (hC.1.adj_mod_succ ⟨i, hi⟩).1
    have huw : D.Adj C[p] C[q] :=
      induce_adj.mp (hv (induce_adj.mpr huv_adj) (induce_adj.mpr hvw_adj) huw_ne)
    have hsg : D.toSimpleGraphInclusive.Adj C[p] C[q] :=
      (toSimpleGraphInclusive_adj D _ _).mpr ⟨Subtype.coe_ne_coe.mpr huw_ne, .inl huw⟩
    rcases hC.2.2 (i := ⟨p, hp⟩) (j := ⟨q, hq⟩) hsg with h1 | h2
    · exact hpq1 h1
    · by_cases h4 : 4 ≤ C.length
      · exact h4c h4 h2
      · have h3 : C.length = 3 := by have := hC.three_le_length; omega
        have hqp := hC.1.adj_mod_succ ⟨q, hq⟩
        simp only [h3c h3] at hqp
        exact hqp.2 huw
  · obtain ⟨p, q, hp, hq, hp1, hq1, hpq, hpq1, _, h4c⟩ :=
      cycle_prev_next (by omega : 3 ≤ C.length) hi
    let u : S := ⟨C[p], List.getElem_mem hp⟩
    let w : S := ⟨C[q], List.getElem_mem hq⟩
    have huw_ne : u ≠ w := fun heq ↦ hpq (Fin.mk.inj
      ((List.nodup_iff_injective_getElem.mp hC.1.nodup)
        (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩) (Subtype.mk.inj heq)))
    have huv_sym : D.Adj C[p] v.1 ∧ D.Adj v.1 C[p] := (symmPart_adj D _ _).mp (by
      simpa only [hp1, hiv] using hC.1.adj_mod_succ ⟨p, hp⟩)
    have hvw_sym : D.Adj v.1 C[q] ∧ D.Adj C[q] v.1 := (symmPart_adj D _ _).mp (by
      simpa only [hq1, hiv] using hC.1.adj_mod_succ ⟨i, hi⟩)
    have huw : D.Adj C[p] C[q] :=
      induce_adj.mp (hv (induce_adj.mpr huv_sym.1) (induce_adj.mpr hvw_sym.1) huw_ne)
    have hwu : D.Adj C[q] C[p] :=
      induce_adj.mp (hv (induce_adj.mpr hvw_sym.2) (induce_adj.mpr huv_sym.2) huw_ne.symm)
    have hsg : D.symmPart.toSimpleGraphInclusive.Adj C[p] C[q] :=
      (toSimpleGraphInclusive_adj D.symmPart _ _).mpr
        ⟨Subtype.coe_ne_coe.mpr huw_ne, .inl ((symmPart_adj D _ _).mpr ⟨huw, hwu⟩)⟩
    rcases hC.2 (i := ⟨p, hp⟩) (j := ⟨q, hq⟩) hsg with h1 | h2
    · exact hpq1 h1
    · exact h4c h4 h2

/-- A chordal digraph contains no induced directed cycle of non-symmetric arcs, and its
symmetric part `D.symmPart` contains no induced directed cycle of length at least `4`. -/
theorem lemma_dicycle {V : Type*} {D : Digraph V} (hD : D.IsChordal) :
    (¬ ∃ C : List V, D.IsInducedAsymCycle C) ∧
      (¬ ∃ C : List V, D.symmPart.IsInducedDirectedCycle C ∧ 4 ≤ C.length) :=
  ⟨fun ⟨_, hC⟩ ↦ induce_directedCycle_not_chordal (.inl hC) (hD.induce _),
   fun ⟨_, hC, h4⟩ ↦ induce_directedCycle_not_chordal (.inr ⟨hC, h4⟩) (hD.induce _)⟩

end InducedDirectedCycles

/-! ### 2. Symmetric Part Di-Simpliciality and Chordality -/

section SymmPartChordal

/-- Every di-simplicial vertex of a digraph `D` is also a di-simplicial vertex of its symmetric
part `D.symmPart`. -/
theorem lemma_symmPart_isDiSimplicial {V : Type*} {D : Digraph V} {v : V}
    (hv : D.IsDiSimplicial v) : D.symmPart.IsDiSimplicial v :=
  hv.symmPart

/-- If a digraph `D` is chordal, then its symmetric part `D.symmPart` is also chordal. -/
theorem chordal_symmPart_of_chordal {V : Type*} {D : Digraph V} (hD : D.IsChordal) :
    D.symmPart.IsChordal := fun S hS ↦
  let ⟨v, hv⟩ := hD S hS
  ⟨v, symmPart_induce D S ▸ lemma_symmPart_isDiSimplicial hv⟩

end SymmPartChordal

/-! ### 3. Violating Triples, Type 1 / Type 2 Vertices, and Canonical Triples -/

section ViolatingAndCanonical

/-- A vertex `v` that is di-simplicial in `D.symmPart` fails to be di-simplicial in `D` if and
only if there exists a violating triple `(u, v, w)` centered at `v`. -/
theorem violating_triple_iff_exists {V : Type*} {D : Digraph V} {v : V}
    (hs : D.symmPart.IsDiSimplicial v) :
    ¬ D.IsDiSimplicial v ↔ ∃ u w : V, D.IsViolatingTriple u v w :=
  ⟨exists_isViolatingTriple_of_not_isDiSimplicial hs, fun ⟨_, _, h⟩ ↦ h.not_isDiSimplicial⟩

/-- Every vertex that is di-simplicial in `D.symmPart` but not in `D` is either Type 1 or
Type 2, and never both. -/
theorem typeOne_or_typeTwo_iff {V : Type*} {D : Digraph V} {v : V}
    (hs : D.symmPart.IsDiSimplicial v) (hns : ¬ D.IsDiSimplicial v) :
    (D.IsTypeOne v ∨ D.IsTypeTwo v) ∧ ¬ (D.IsTypeOne v ∧ D.IsTypeTwo v) :=
  ⟨isTypeOne_or_isTypeTwo_of_symmPart_isDiSimplicial_of_not_isDiSimplicial hs hns,
   fun ⟨h1, h2⟩ ↦ h1.not_isTypeTwo h2⟩

/-- **Canonical Violating Triple Lemma (left leg)**: in a finite loopless locally semicomplete
digraph whose symmetric part is chordal, with no induced asymmetric directed cycle and none of the
four forbidden semicomplete subdigraphs, any violating triple `(u, v, w)` with non-symmetric
`(u, v)` can be replaced on the left by `(u', v, w)` with `u'` di-simplicial in `D.symmPart` and
`(u', v)` non-symmetric. -/
theorem lemma_canonical_left {V : Type*} [Finite V] {D : Digraph V} (hL : D.IsLoopless)
    (hlsc : D.IsLocallySemicomplete) (hS : D.symmPart.IsChordal)
    (hnocyc : ¬ ∃ C : List V, D.IsInducedAsymCycle C) (hnforb : ¬ HasForbiddenFigureOne D)
    {u v w : V} (hviol : D.IsViolatingTriple u v w) (huv : D.asymPart.Adj u v) :
    ∃ u' : V, D.symmPart.IsDiSimplicial u' ∧ D.IsViolatingTriple u' v w ∧ D.asymPart.Adj u' v :=
  hlsc.exists_isCanonicalViolatingTriple_left hL hS hnocyc
    (not_hasForbiddenFigureOne_iff.mp hnforb) hviol huv

/-- **Canonical Violating Triple Lemma (right leg)**: in a finite loopless locally semicomplete
digraph whose symmetric part is chordal, with no induced asymmetric directed cycle and none of the
four forbidden semicomplete subdigraphs, any violating triple `(u, v, w)` with non-symmetric
`(v, w)` can be replaced on the right by `(u, v, w')` with `w'` di-simplicial in `D.symmPart` and
`(v, w')` non-symmetric. -/
theorem lemma_canonical_right {V : Type*} [Finite V] {D : Digraph V} (hL : D.IsLoopless)
    (hlsc : D.IsLocallySemicomplete) (hS : D.symmPart.IsChordal)
    (hnocyc : ¬ ∃ C : List V, D.IsInducedAsymCycle C) (hnforb : ¬ HasForbiddenFigureOne D)
    {u v w : V} (hviol : D.IsViolatingTriple u v w) (hvw : D.asymPart.Adj v w) :
    ∃ w' : V, D.symmPart.IsDiSimplicial w' ∧ D.IsViolatingTriple u v w' ∧ D.asymPart.Adj v w' :=
  hlsc.exists_isCanonicalViolatingTriple_right hL hS hnocyc
    (not_hasForbiddenFigureOne_iff.mp hnforb) hviol hvw

/-- **Canonical Violating Triple Lemma**: combined left-leg and right-leg replacement statements
for a violating triple `(u, v, w)` under the locally semicomplete chordality hypotheses. -/
theorem lemma_canonical {V : Type*} [Finite V] {D : Digraph V} (hL : D.IsLoopless)
    (hlsc : D.IsLocallySemicomplete) (hS : D.symmPart.IsChordal)
    (hnocyc : ¬ ∃ C : List V, D.IsInducedAsymCycle C) (hnforb : ¬ HasForbiddenFigureOne D)
    {u v w : V} (hviol : D.IsViolatingTriple u v w) :
    (D.asymPart.Adj u v →
      ∃ u' : V, D.symmPart.IsDiSimplicial u' ∧ D.IsViolatingTriple u' v w ∧
        D.asymPart.Adj u' v) ∧
    (D.asymPart.Adj v w →
      ∃ w' : V, D.symmPart.IsDiSimplicial w' ∧ D.IsViolatingTriple u v w' ∧
        D.asymPart.Adj v w') :=
  ⟨lemma_canonical_left hL hlsc hS hnocyc hnforb hviol,
   lemma_canonical_right hL hlsc hS hnocyc hnforb hviol⟩

/-- Whenever `(u, v, w)` is a violating triple under the locally semicomplete chordality
hypotheses, there exists a canonical violating triple centered at `v`. -/
theorem exists_canonical_violating_triple {V : Type*} [Finite V] {D : Digraph V}
    (hL : D.IsLoopless) (hlsc : D.IsLocallySemicomplete) (hS : D.symmPart.IsChordal)
    (hnocyc : ¬ ∃ C : List V, D.IsInducedAsymCycle C) (hnforb : ¬ HasForbiddenFigureOne D)
    {u v w : V} (hviol : D.IsViolatingTriple u v w) :
    ∃ u' w' : V, D.IsCanonicalViolatingTriple u' v w' :=
  hlsc.exists_isCanonicalViolatingTriple hL hS hnocyc
    (not_hasForbiddenFigureOne_iff.mp hnforb) hviol

/-- If `v` is a Type 1 vertex under the locally semicomplete chordality hypotheses, then there
exists a canonical violating triple `(u', v, w')` for `v` in which both `u'` and `w'` are
di-simplicial in `D.symmPart`. -/
theorem typeOne_exists_canonical_both_diSimplicial {V : Type*} [Finite V] {D : Digraph V}
    (hL : D.IsLoopless) (hlsc : D.IsLocallySemicomplete) (hS : D.symmPart.IsChordal)
    (hnocyc : ¬ ∃ C : List V, D.IsInducedAsymCycle C) (hnforb : ¬ HasForbiddenFigureOne D)
    {v : V} (ht1 : D.IsTypeOne v) :
    ∃ u' w' : V, D.IsCanonicalViolatingTriple u' v w' ∧
      D.symmPart.IsDiSimplicial u' ∧ D.symmPart.IsDiSimplicial w' := by
  obtain ⟨u, w, hviol⟩ := (violating_triple_iff_exists ht1.1).mp ht1.2.1
  obtain ⟨u', w', hcan⟩ := exists_canonical_violating_triple hL hlsc hS hnocyc hnforb hviol
  have hasym := ht1.2.2 hcan.isViolatingTriple
  exact ⟨u', w', hcan, hcan.2.1 hasym.1, hcan.2.2 hasym.2⟩

end ViolatingAndCanonical

/-! ### 4. Locally Semicomplete Chordal Digraphs and Sharpness Witnesses -/

section LocallySemicompleteChordal

/-- Every nonempty finite loopless locally semicomplete digraph whose symmetric part is chordal,
with no induced asymmetric directed cycle and none of the four forbidden semicomplete
subdigraphs, possesses at least one di-simplicial vertex. -/
theorem theorem_lscd_exists_isDiSimplicial {V : Type*} [Finite V] [Nonempty V] {D : Digraph V}
    (hL : D.IsLoopless) (hlsc : D.IsLocallySemicomplete) (hS : D.symmPart.IsChordal)
    (hnocyc : ¬ ∃ C : List V, D.IsInducedAsymCycle C) (hnforb : ¬ HasForbiddenFigureOne D) :
    ∃ v : V, D.IsDiSimplicial v :=
  hlsc.exists_isDiSimplicial hL hS hnocyc (not_hasForbiddenFigureOne_iff.mp hnforb)

/-- **Huang–Ye Chordality Characterization**: a finite loopless locally semicomplete digraph `D`
is chordal if and only if `D.symmPart` is chordal, `D` contains no induced directed cycle of
non-symmetric arcs, and `D` contains none of the four forbidden semicomplete subdigraphs. -/
theorem theorem_lscd {V : Type*} [Finite V] {D : Digraph V} (hL : D.IsLoopless)
    (hlsc : D.IsLocallySemicomplete) :
    D.IsChordal ↔
      D.symmPart.IsChordal ∧ (¬ ∃ C : List V, D.IsInducedAsymCycle C) ∧
        ¬ HasForbiddenFigureOne D :=
  (hlsc.isChordal_iff hL).trans
    (and_congr_right fun _ ↦ and_congr_right fun _ ↦ not_hasForbiddenFigureOne_iff.symm)

/-- Non-vacuity and sharpness witnesses on `Fin 4`: `lscChordalFinFour` is a finite loopless
locally semicomplete chordal digraph that is not semicomplete, while `directedCycle 4` is a
finite loopless locally semicomplete non-semicomplete digraph whose symmetric part is chordal and
that contains no forbidden semicomplete subdigraph yet fails chordality via `[0, 1, 2, 3]`. -/
theorem exists_lsc_chordal_and_minimal_non_chordal_witnesses :
    (lscChordalFinFour.IsLoopless ∧ lscChordalFinFour.IsLocallySemicomplete ∧
      ¬ lscChordalFinFour.IsSemicomplete ∧ lscChordalFinFour.IsChordal ∧
      lscChordalFinFour.symmPart.IsChordal ∧
      (¬ ∃ C : List (Fin 4), lscChordalFinFour.IsInducedAsymCycle C) ∧
      ¬ HasForbiddenFigureOne lscChordalFinFour) ∧
    ((directedCycle 4).IsLoopless ∧ (directedCycle 4).IsLocallySemicomplete ∧
      ¬ (directedCycle 4).IsSemicomplete ∧
      (directedCycle 4).symmPart.IsChordal ∧ ¬ HasForbiddenFigureOne (directedCycle 4) ∧
      (directedCycle 4).IsInducedAsymCycle [0, 1, 2, 3] ∧ ¬ (directedCycle 4).IsChordal) := by
  obtain ⟨⟨h4L, h4lsc, h4S, h4free, h4cyc, h4nc⟩, ⟨hL, hlsc, hns, hch⟩⟩ :=
    exists_fin_four_localSemicomplete_witnesses
  obtain ⟨hS, hnocyc, hnforb⟩ := (theorem_lscd hL hlsc).mp hch
  have h4ns : ¬ (directedCycle 4).IsSemicomplete :=
    (directedCycle_asym_locallySemicomplete_not_chordal (n := 4) (by decide)).2.2.2.2 (by decide)
  exact ⟨⟨hL, hlsc, hns, hch, hS, hnocyc, hnforb⟩,
    ⟨h4L, h4lsc, h4ns, h4S, not_hasForbiddenFigureOne_iff.mpr h4free, h4cyc, h4nc⟩⟩

end LocallySemicompleteChordal

end Papers.arxiv_2008_03568
