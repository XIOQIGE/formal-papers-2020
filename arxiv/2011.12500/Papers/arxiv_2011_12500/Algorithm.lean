module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Sheng, "Solving the r-pseudoforest
   Deletion Problem in Time Independent of r", arXiv:2011.12500 (v1),
   https://arxiv.org/abs/2011.12500. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_12500.Branching

import TauCeti.Combinatorics.Graph.Delete
import Mathlib.Tactic.Ring

/-!
# FPT Branching Algorithm and Search-Tree Complexity (Algorithm 1 and Theorem 1)

This module formalizes the recursive branching decision algorithm (`solveRPseudoforestDeletion` for
arbitrary `r ≥ 1` and `solvePseudoforestDeletion` for `r = 1`), search-tree leaf counts
(`rPseudoforestSearchTreeLeaves` and `pseudoforestSearchTreeLeaves`), soundness and completeness
theorems (`solveRPseudoforestDeletion_iff` and `solvePseudoforestDeletion_iff`), and exponential
search-tree bounds (`rPseudoforestSearchTreeLeaves_le` and `pseudoforestSearchTreeLeaves_le`) for
Algorithm 1 and Theorem 1 of Bin Sheng's preprint *Solving the $r$-pseudoforest Deletion Problem in
Time Independent of $r$* (`arXiv:2011.12500v1`).

## Main declarations

* `Papers.«arxiv-2011.12500».solveRPseudoforestDeletion`,
  `Papers.«arxiv-2011.12500».solveRPseudoforestDeletion_iff`: repaired recursive FPT branching
  decision procedure for arbitrary `1 ≤ r` (applying `reduceInstance`, bounded-size subset search
  `decideSmallInstance` when `|V(G')| < 6rk'`, and branching on top-`(2r + 1)k'` degree vertices
  otherwise), proved equivalent to `IsYesInstance G r k`.
* `Papers.«arxiv-2011.12500».rPseudoforestSearchTreeLeaves`,
  `Papers.«arxiv-2011.12500».rPseudoforestSearchTreeLeaves_le`: exact search-tree leaf bound
  `((2 * r + 1) * k.toNat) ^ k.toNat` for `1 ≤ r` and `0 ≤ k`.
* `Papers.«arxiv-2011.12500».solvePseudoforestDeletion`,
  `Papers.«arxiv-2011.12500».solvePseudoforestDeletion_iff`,
  `Papers.«arxiv-2011.12500».pseudoforestSearchTreeLeaves`,
  `Papers.«arxiv-2011.12500».pseudoforestSearchTreeLeaves_le`: exact `r = 1` Pseudoforest Deletion
  algorithm branching on top-`10k'` degree vertices when `|V(G')| > 51k'`, proved equivalent to
  `IsYesInstance G 1 k` with search-tree leaf bound `(10 * k.toNat) ^ k.toNat`.

## Source correspondence

Source file: `r-pseudoforest_deletion.tex` (`arXiv:2011.12500v1`):

* Section 3, Algorithm 1 (lines 430–443): `solveRPseudoforestDeletion`,
  `solvePseudoforestDeletion`.
* Section 3, Theorem 1 (lines 445–447): `solveRPseudoforestDeletion_iff`,
  `rPseudoforestSearchTreeLeaves_le`, `solvePseudoforestDeletion_iff`,
  `pseudoforestSearchTreeLeaves_le`.

## Formalization Notes

Algorithm 1 Step 4 (lines 440–442) branches on `V'_{10k}` for all `r ≥ 1`, and Theorem 1
(lines 445–447) claims an `O*((10k)^k)` running time independent of `r`. Because Lemma 4 fails for
large `r` (see `Papers/arxiv_2011_12500/ErrataCounterexamples.lean` and
`README.md#formalization-notes`), branching only on `V'_{10k}` can miss all valid deletion sets
when `r` is large, invalidating the preprint's proof of Theorem 1. Here `solvePseudoforestDeletion`
verifies the exact `(10k)^k` algorithm for `r = 1`, while `solveRPseudoforestDeletion` repairs the
general `r ≥ 1` algorithm by branching on `V'_{(2r + 1)k}` above threshold `6rk` (giving
search-tree size `((2r + 1)k)^k`).
-/

public section

open Set
open scoped Graph

namespace Papers.arxiv_2011_12500

section BranchingHelpers

universe u v
variable {α : Type u} {β : Type v}

private noncomputable def decideIsRPseudoforest (r : ℕ) (G : Graph α β) : Bool := by
  classical
  exact decide (IsRPseudoforest r G)

@[simp]
private theorem decideIsRPseudoforest_eq_true (r : ℕ) (G : Graph α β) :
    decideIsRPseudoforest r G = true ↔ IsRPseudoforest r G := by
  classical
  simp [decideIsRPseudoforest]

private theorem deleteVerts_insert_eq (G : Graph α β) (u : α) (X : Set α) :
    G.deleteVerts (insert u X) = (G.deleteVerts {u}).deleteVerts X := by
  refine Graph.ext ?_ fun e x y ↦ ?_
  · simp only [Graph.vertexSet_deleteVerts]
    ext z
    simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
    tauto
  · simp only [Graph.deleteVerts_isLink, mem_insert_iff, mem_singleton_iff]
    tauto

private theorem isYesInstance_deleteVerts_singleton_imp {G : Graph α β} {r : ℕ} {k : ℤ}
    {u : α} (hu : u ∈ V(G)) (hdel : IsYesInstance (G.deleteVerts {u}) r (k - 1)) :
    IsYesInstance G r k := by
  obtain ⟨X', hX'⟩ := hdel
  have huX' : u ∉ X' := fun h ↦ by
    have hm := hX'.vertexSet_subset h
    rw [Graph.vertexSet_deleteVerts] at hm
    exact hm.2 rfl
  have hsub : insert u X' ⊆ V(G) :=
    insert_subset hu (hX'.vertexSet_subset.trans (by simp))
  have hfin : (insert u X').Finite := hX'.finite.insert u
  have hcard : ((insert u X').ncard : ℤ) ≤ k := by
    rw [ncard_insert_of_notMem huX' hX'.finite]
    have := hX'.ncard_le
    omega
  have hps : IsRPseudoforest r (G.deleteVerts (insert u X')) := by
    rw [deleteVerts_insert_eq]
    exact hX'.isRPseudoforest
  exact isYesInstance_of_deletionSet (isRPseudoforestDeletionSet_mk hsub hfin hcard hps)

private theorem exists_mem_isYesInstance_deleteVerts_singleton {G : Graph α β} {r : ℕ} {k : ℤ}
    {X S : Set α} (hX : IsRPseudoforestDeletionSet G r k X) (hne : (X ∩ S).Nonempty) :
    ∃ u ∈ S, IsYesInstance (G.deleteVerts {u}) r (k - 1) := by
  obtain ⟨u, huX, huS⟩ := hne
  refine ⟨u, huS, X \ {u}, isRPseudoforestDeletionSet_mk ?_
    (hX.finite.subset sdiff_subset) ?_ ?_⟩
  · rw [Graph.vertexSet_deleteVerts]
    exact sdiff_subset_sdiff_left hX.vertexSet_subset
  · have hstep := ncard_sdiff_singleton_add_one huX hX.finite
    have := hX.ncard_le
    omega
  · rw [← deleteVerts_insert_eq, insert_sdiff_self_of_mem huX]
    exact hX.isRPseudoforest

private theorem not_isYesInstance_of_not_isRPseudoforest_of_le_zero
    {G : Graph α β} {r : ℕ} {k : ℤ} (hnot : ¬ IsRPseudoforest r G) (hk : k ≤ 0) :
    ¬ IsYesInstance G r k := by
  rintro ⟨X, hX⟩
  have hcard0 : X.ncard = 0 := by
    have := hX.ncard_le
    omega
  have hXempty : X = ∅ := (ncard_eq_zero hX.finite).mp hcard0
  have hFG : G.deleteVerts X = G := by simp [hXempty]
  exact hnot (hFG ▸ hX.isRPseudoforest)

private theorem finite_vertexSet_deleteVerts_singleton (G : Graph α β) [Finite V(G)] (u : α) :
    Finite V(G.deleteVerts {u}) := by
  rw [Graph.vertexSet_deleteVerts]
  infer_instance

private theorem finite_edgeSet_deleteVerts_singleton (G : Graph α β) [Finite E(G)] (u : α) :
    Finite E(G.deleteVerts {u}) :=
  (Set.toFinite E(G)).subset Graph.deleteVerts_le.edgeSet_mono

private theorem topDegreeVerts_subset {G : Graph α β} [Finite V(G)] (q : ℕ) :
    (topDegreeVerts G q : Set α) ⊆ V(G) :=
  (isTopDegreeSubset_topDegreeVerts G q).1

private theorem card_topDegreeVerts_le {G : Graph α β} [Finite V(G)] (q : ℕ) :
    (topDegreeVerts G q).card ≤ q := by
  rw [← Set.ncard_coe_finset, (isTopDegreeSubset_topDegreeVerts G q).2.2.1]
  exact Nat.min_le_left _ _

end BranchingHelpers

section GenericBranchingEngine

universe u v

private noncomputable def reduceInstanceState {α : Type u} {β : Type v}
    (G : Graph α β) (r : ℕ) (k : ℤ) [Finite V(G)] [Finite E(G)] :
    Option (Σ' G' : Graph α β,
      { k' : ℤ // Finite V(G') ∧ Finite E(G') ∧ IsReduced G' r k' ∧ k' ≤ k ∧
        (IsYesInstance G' r k' ↔ IsYesInstance G r k) }) :=
  match hred : reduceInstance G r k with
  | none => none
  | some (G', k') =>
    let h := hred ▸ reduceInstance_spec G r k
    some ⟨G', ⟨k', h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩⟩

private theorem not_isYesInstance_of_reduceInstanceState_eq_none {α : Type u} {β : Type v}
    {G : Graph α β} {r : ℕ} {k : ℤ} [Finite V(G)] [Finite E(G)]
    (h : reduceInstanceState G r k = none) : ¬ IsYesInstance G r k := by
  have hspec := reduceInstance_spec G r k
  unfold reduceInstanceState at h
  split at h
  · rename_i hred
    rwa [hred] at hspec
  · contradiction

private noncomputable def branchingSolveAux {α : Type u} {β : Type v}
    (r : ℕ) (thresh q : ℕ → ℕ) :
    ℕ → ∀ (G : Graph α β) [Finite V(G)] [Finite E(G)], Bool :=
  WellFounded.fix Nat.lt_wfRel.wf fun k ih G _ _ ↦
    if decideIsRPseudoforest r G then true
    else if k = 0 then false
    else
      match reduceInstanceState G r (k : ℤ) with
      | none => false
      | some ⟨G', ⟨k', hV', hE', _, hk'le, _⟩⟩ =>
        if decideIsRPseudoforest r G' then true
        else if hk' : k' ≤ 0 then false
        else if V(G').ncard < thresh k'.toNat then
          @decideSmallInstance α β G' r k'.toNat hV'
        else
          let S := @topDegreeVerts α β G' (q k'.toNat) hV'
          S.attach.toList.any fun ⟨u, _⟩ ↦
            @ih (k'.toNat - 1) (show k'.toNat - 1 < k by omega) (G'.deleteVerts {u})
              (@finite_vertexSet_deleteVerts_singleton α β G' hV' u)
              (@finite_edgeSet_deleteVerts_singleton α β G' hE' u)

private theorem branchingSolveAux_iff {α : Type u} {β : Type v}
    (r : ℕ) (thresh q : ℕ → ℕ)
    (hbranch : ∀ (G' : Graph α β) [Finite V(G')] [Finite E(G')] (k' : ℕ),
      1 ≤ k' → IsReduced G' r (k' : ℤ) → thresh k' ≤ V(G').ncard →
      ∀ X, IsRPseudoforestDeletionSet G' r (k' : ℤ) X →
        (X ∩ (topDegreeVerts G' (q k') : Set α)).Nonempty)
    (k : ℕ) (G : Graph α β) [Finite V(G)] [Finite E(G)] :
    branchingSolveAux r thresh q k G = true ↔ IsYesInstance G r (k : ℤ) := by
  refine (Nat.lt_wfRel.wf).induction
    (C := fun k ↦ ∀ (G : Graph α β) [Finite V(G)] [Finite E(G)],
      branchingSolveAux r thresh q k G = true ↔ IsYesInstance G r (k : ℤ))
    k (fun k ih G _ _ ↦ ?_) G
  unfold branchingSolveAux
  rw [WellFounded.fix_eq]
  dsimp only
  by_cases h1 : decideIsRPseudoforest r G = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
    rw [decideIsRPseudoforest_eq_true] at h1
    exact iff_of_true rfl (isYesInstance_of_isRPseudoforest (by omega) h1)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
    rw [decideIsRPseudoforest_eq_true] at h1
    by_cases h2 : k = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
      subst h2
      exact ⟨fun h ↦ False.elim (Bool.false_ne_true h),
        fun h ↦ False.elim (not_isYesInstance_of_not_isRPseudoforest_of_le_zero h1 le_rfl h)⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
      cases hred : reduceInstanceState G r (k : ℤ) with
      | none =>
        exact ⟨fun h ↦ False.elim (Bool.false_ne_true h),
          fun h ↦ False.elim (not_isYesInstance_of_reduceInstanceState_eq_none hred h)⟩
      | some gk =>
        rcases gk with ⟨G', ⟨k', hV', hE', hred', hk'le, heq_inst⟩⟩
        dsimp only
        refine Iff.trans ?_ heq_inst
        by_cases h3 : decideIsRPseudoforest r G' = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)]
          rw [decideIsRPseudoforest_eq_true] at h3
          exact iff_of_true rfl (isYesInstance_of_isRPseudoforest hred'.nonneg_k h3)
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h3)]
          rw [decideIsRPseudoforest_eq_true] at h3
          by_cases hk' : k' ≤ 0
          · rw [dite_eq_left_of_eq_true (eq_true hk')]
            exact ⟨fun h ↦ False.elim (Bool.false_ne_true h),
              fun h ↦ False.elim (not_isYesInstance_of_not_isRPseudoforest_of_le_zero h3 hk' h)⟩
          · rw [dite_eq_right_of_eq_false (eq_false hk')]
            by_cases hsmall : V(G').ncard < thresh k'.toNat
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hsmall)]
              have hk'eq : ((k'.toNat : ℕ) : ℤ) = k' := by omega
              have hdec := @decideSmallInstance_iff α β G' r k'.toNat hV'
              rwa [hk'eq] at hdec
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hsmall)]
              have hk'pos : 1 ≤ k'.toNat := by omega
              have hk'eq : ((k'.toNat : ℕ) : ℤ) = k' := by omega
              have hk'sub : ((k'.toNat - 1 : ℕ) : ℤ) = k' - 1 := by omega
              have hlt : k'.toNat - 1 < k := by omega
              set S := @topDegreeVerts α β G' (q k'.toNat) hV'
              have hany :
                  (S.attach.toList.any fun ⟨u, _⟩ ↦
                    @branchingSolveAux α β r thresh q (k'.toNat - 1) (G'.deleteVerts {u})
                      (@finite_vertexSet_deleteVerts_singleton α β G' hV' u)
                      (@finite_edgeSet_deleteVerts_singleton α β G' hE' u)) = true ↔
                  ∃ u ∈ S, IsYesInstance (G'.deleteVerts {u}) r (k' - 1) := by
                rw [List.any_eq_true]
                constructor
                · rintro ⟨⟨u, huS⟩, _, hrec⟩
                  have hrec' := (@ih (k'.toNat - 1) hlt (G'.deleteVerts {u})
                    (@finite_vertexSet_deleteVerts_singleton α β G' hV' u)
                    (@finite_edgeSet_deleteVerts_singleton α β G' hE' u)).mp hrec
                  rw [hk'sub] at hrec'
                  exact ⟨u, huS, hrec'⟩
                · rintro ⟨u, huS, hdel⟩
                  refine ⟨⟨u, huS⟩, Finset.mem_toList.mpr (Finset.mem_attach S ⟨u, huS⟩), ?_⟩
                  have hrec := (@ih (k'.toNat - 1) hlt (G'.deleteVerts {u})
                    (@finite_vertexSet_deleteVerts_singleton α β G' hV' u)
                    (@finite_edgeSet_deleteVerts_singleton α β G' hE' u)).mpr
                  rw [hk'sub] at hrec
                  exact hrec hdel
              refine hany.trans ?_
              constructor
              · rintro ⟨u, huS, hdel⟩
                have huV : u ∈ V(G') :=
                  (@topDegreeVerts_subset α β G' hV' (q k'.toNat)) huS
                exact isYesInstance_deleteVerts_singleton_imp huV hdel
              · rintro ⟨X, hX⟩
                have hX' : IsRPseudoforestDeletionSet G' r (k'.toNat : ℤ) X := hk'eq ▸ hX
                have hred'' : IsReduced G' r (k'.toNat : ℤ) := hk'eq ▸ hred'
                have hne := @hbranch G' hV' hE' k'.toNat hk'pos hred'' (not_lt.mp hsmall) X hX'
                exact exists_mem_isYesInstance_deleteVerts_singleton hX hne

private noncomputable def branchingLeavesAux {α : Type u} {β : Type v}
    (r : ℕ) (thresh q : ℕ → ℕ) :
    ℕ → ∀ (G : Graph α β) [Finite V(G)] [Finite E(G)], ℕ :=
  WellFounded.fix Nat.lt_wfRel.wf fun k ih G _ _ ↦
    if decideIsRPseudoforest r G then 1
    else if k = 0 then 1
    else
      match reduceInstanceState G r (k : ℤ) with
      | none => 1
      | some ⟨G', ⟨k', hV', hE', _, hk'le, _⟩⟩ =>
        if decideIsRPseudoforest r G' then 1
        else if hk' : k' ≤ 0 then 1
        else if V(G').ncard < thresh k'.toNat then 1
        else
          let S := @topDegreeVerts α β G' (q k'.toNat) hV'
          ∑ u ∈ S.attach,
            @ih (k'.toNat - 1) (show k'.toNat - 1 < k by omega) (G'.deleteVerts {u.1})
              (@finite_vertexSet_deleteVerts_singleton α β G' hV' u.1)
              (@finite_edgeSet_deleteVerts_singleton α β G' hE' u.1)

private theorem branchingLeavesAux_le {α : Type u} {β : Type v}
    (r : ℕ) (thresh q : ℕ → ℕ)
    (hq_mono : Monotone q) (hq_pos : ∀ m, 1 ≤ m → 1 ≤ q m)
    (k : ℕ) (G : Graph α β) [Finite V(G)] [Finite E(G)] :
    branchingLeavesAux r thresh q k G ≤ (q k) ^ k := by
  refine (Nat.lt_wfRel.wf).induction
    (C := fun k ↦ ∀ (G : Graph α β) [Finite V(G)] [Finite E(G)],
      branchingLeavesAux r thresh q k G ≤ (q k) ^ k)
    k (fun k ih G _ _ ↦ ?_) G
  have hone : 1 ≤ (q k) ^ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · exact Nat.one_le_pow k (q k) (hq_pos k hk)
  unfold branchingLeavesAux
  rw [WellFounded.fix_eq]
  dsimp only
  by_cases h1 : decideIsRPseudoforest r G = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
    exact hone
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
    by_cases h2 : k = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
      exact hone
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
      cases reduceInstanceState G r (k : ℤ) with
      | none => exact hone
      | some gk =>
        rcases gk with ⟨G', ⟨k', hV', hE', _, hk'le, _⟩⟩
        dsimp only
        by_cases h3 : decideIsRPseudoforest r G' = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)]
          exact hone
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h3)]
          by_cases hk' : k' ≤ 0
          · rw [dite_eq_left_of_eq_true (eq_true hk')]
            exact hone
          · rw [dite_eq_right_of_eq_false (eq_false hk')]
            by_cases hsmall : V(G').ncard < thresh k'.toNat
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hsmall)]
              exact hone
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hsmall)]
              have hkpos : 1 ≤ k := by omega
              have hk'sub_lt : k'.toNat - 1 < k := by omega
              have hk'sub_le : k'.toNat - 1 ≤ k - 1 := by omega
              have hk'le_k : k'.toNat ≤ k := by omega
              set S := @topDegreeVerts α β G' (q k'.toNat) hV'
              have hScard : S.attach.card ≤ q k := by
                rw [Finset.card_attach]
                exact (@card_topDegreeVerts_le α β G' hV' (q k'.toNat)).trans (hq_mono hk'le_k)
              have hterm : ∀ u ∈ S.attach,
                  @branchingLeavesAux α β r thresh q (k'.toNat - 1) (G'.deleteVerts {u.1})
                    (@finite_vertexSet_deleteVerts_singleton α β G' hV' u.1)
                    (@finite_edgeSet_deleteVerts_singleton α β G' hE' u.1) ≤
                  (q k) ^ (k - 1) := by
                intro u _
                have hrec := @ih (k'.toNat - 1) hk'sub_lt (G'.deleteVerts {u.1})
                  (@finite_vertexSet_deleteVerts_singleton α β G' hV' u.1)
                  (@finite_edgeSet_deleteVerts_singleton α β G' hE' u.1)
                have hpow1 : (q (k'.toNat - 1)) ^ (k'.toNat - 1) ≤ (q k) ^ (k'.toNat - 1) :=
                  Nat.pow_le_pow_left (hq_mono (hk'sub_le.trans (Nat.sub_le k 1))) _
                have hpow2 : (q k) ^ (k'.toNat - 1) ≤ (q k) ^ (k - 1) :=
                  Nat.pow_le_pow_right (hq_pos k hkpos) hk'sub_le
                exact hrec.trans (hpow1.trans hpow2)
              calc
                (∑ u ∈ S.attach,
                  @branchingLeavesAux α β r thresh q (k'.toNat - 1) (G'.deleteVerts {u.1})
                    (@finite_vertexSet_deleteVerts_singleton α β G' hV' u.1)
                    (@finite_edgeSet_deleteVerts_singleton α β G' hE' u.1))
                    ≤ ∑ _u ∈ S.attach, (q k) ^ (k - 1) := Finset.sum_le_sum hterm
                _ = S.attach.card * (q k) ^ (k - 1) := by rw [Finset.sum_const, smul_eq_mul]
                _ ≤ q k * (q k) ^ (k - 1) := Nat.mul_le_mul_right _ hScard
                _ = (q k) ^ ((k - 1) + 1) := (pow_succ' (q k) (k - 1)).symm
                _ = (q k) ^ k := by rw [Nat.sub_add_cancel hkpos]

end GenericBranchingEngine

section PublicAlgorithms

universe u v
variable {α : Type u} {β : Type v}

/-- Repaired recursive FPT branching algorithm for `r`-Pseudoforest Deletion (`1 ≤ r`):
exhaustively applies Reduction Rules 1–6 via `reduceInstance`, solves instances with
`|V(G')| < 6 * r * k'` directly via `decideSmallInstance`, and otherwise branches recursively
on the `(2 * r + 1) * k'` largest-degree vertices `topDegreeVerts G' ((2 * r + 1) * k')`. -/
noncomputable def solveRPseudoforestDeletion (G : Graph α β) (r : ℕ) (k : ℤ)
    [Finite V(G)] [Finite E(G)] : Bool :=
  if k < 0 then false
  else branchingSolveAux r (fun m ↦ 6 * r * m) (fun m ↦ (2 * r + 1) * m) k.toNat G

/-- **Repaired Theorem 1 (Algorithm 1, `arXiv:2011.12500v1`, general `1 ≤ r`)**:
for every finite multigraph `G`, every `1 ≤ r`, and every `k : ℤ`,
`solveRPseudoforestDeletion G r k = true` if and only if `(G, r, k)` is a yes-instance of
`r`-Pseudoforest Deletion. -/
theorem solveRPseudoforestDeletion_iff (G : Graph α β) {r : ℕ} (hr : 1 ≤ r) (k : ℤ)
    [Finite V(G)] [Finite E(G)] :
    solveRPseudoforestDeletion G r k = true ↔ IsYesInstance G r k := by
  dsimp only [solveRPseudoforestDeletion]
  split
  · rename_i hk
    exact ⟨fun h ↦ False.elim (Bool.false_ne_true h),
      fun h ↦ False.elim (not_isYesInstance_of_neg hk h)⟩
  · have hkeq : (k.toNat : ℤ) = k := by omega
    have hiff := branchingSolveAux_iff (α := α) (β := β) r
      (fun m ↦ 6 * r * m) (fun m ↦ (2 * r + 1) * m)
      (fun G' _ _ k' hk' hred hn X hX ↦
        lemma5_repaired_general hr hk' hred hn (isTopDegreeSubset_topDegreeVerts G' _) hX)
      k.toNat G
    rwa [hkeq] at hiff

/-- Number of search-tree leaves explored by `solveRPseudoforestDeletion` on `(G, r, k)`. -/
noncomputable def rPseudoforestSearchTreeLeaves (G : Graph α β) (r : ℕ) (k : ℤ)
    [Finite V(G)] [Finite E(G)] : ℕ :=
  if k < 0 then 1
  else branchingLeavesAux r (fun m ↦ 6 * r * m) (fun m ↦ (2 * r + 1) * m) k.toNat G

/-- **Repaired Theorem 1 Search-Tree Bound (`arXiv:2011.12500v1`, general `1 ≤ r`)**:
for `1 ≤ r` and `0 ≤ k`, the branching search tree of `solveRPseudoforestDeletion` has at most
`((2 * r + 1) * k.toNat) ^ k.toNat` leaves. -/
theorem rPseudoforestSearchTreeLeaves_le (G : Graph α β) {r : ℕ} (hr : 1 ≤ r)
    {k : ℤ} (hk : 0 ≤ k) [Finite V(G)] [Finite E(G)] :
    rPseudoforestSearchTreeLeaves G r k ≤ ((2 * r + 1) * k.toNat) ^ k.toNat := by
  dsimp only [rPseudoforestSearchTreeLeaves]
  split
  · omega
  · refine branchingLeavesAux_le r (fun m ↦ 6 * r * m) (fun m ↦ (2 * r + 1) * m)
      (fun a b hab ↦ Nat.mul_le_mul_left _ hab) (fun m hm ↦ ?_) k.toNat G
    have h1 : 3 ≤ 2 * r + 1 := by omega
    exact le_trans (by omega) (Nat.mul_le_mul h1 hm)

/-- Exact Algorithm 1 (`arXiv:2011.12500v1`) for `1`-Pseudoforest Deletion
(`r = 1`): exhaustively applies Reduction Rules 1–6 via `reduceInstance`, solves reduced
instances with `|V(G')| ≤ 51 * k'` directly via `decideSmallInstance`, and otherwise branches
recursively on the `10 * k'` largest-degree vertices `topDegreeVerts G' (10 * k')`. -/
noncomputable def solvePseudoforestDeletion (G : Graph α β) (k : ℤ)
    [Finite V(G)] [Finite E(G)] : Bool :=
  if k < 0 then false
  else branchingSolveAux 1 (fun m ↦ 51 * m + 1) (fun m ↦ 10 * m) k.toNat G

/-- **Theorem 1 (Algorithm 1, `arXiv:2011.12500v1`, `r = 1` Pseudoforest Deletion)**:
for every finite multigraph `G` and every `k : ℤ`, `solvePseudoforestDeletion G k = true` if and
only if `(G, 1, k)` is a yes-instance of Pseudoforest Deletion. -/
theorem solvePseudoforestDeletion_iff (G : Graph α β) (k : ℤ)
    [Finite V(G)] [Finite E(G)] :
    solvePseudoforestDeletion G k = true ↔ IsYesInstance G 1 k := by
  dsimp only [solvePseudoforestDeletion]
  split
  · rename_i hk
    exact ⟨fun h ↦ False.elim (Bool.false_ne_true h),
      fun h ↦ False.elim (not_isYesInstance_of_neg hk h)⟩
  · have hkeq : (k.toNat : ℤ) = k := by omega
    have hiff := branchingSolveAux_iff (α := α) (β := β) 1
      (fun m ↦ 51 * m + 1) (fun m ↦ 10 * m)
      (fun G' _ _ k' hk' hred hn X hX ↦
        lemma5_repaired_r_one hk' hred (by omega) (isTopDegreeSubset_topDegreeVerts G' _) hX)
      k.toNat G
    rwa [hkeq] at hiff

/-- Number of search-tree leaves explored by `solvePseudoforestDeletion` on `(G, k)`. -/
noncomputable def pseudoforestSearchTreeLeaves (G : Graph α β) (k : ℤ)
    [Finite V(G)] [Finite E(G)] : ℕ :=
  if k < 0 then 1
  else branchingLeavesAux 1 (fun m ↦ 51 * m + 1) (fun m ↦ 10 * m) k.toNat G

/-- **Theorem 1 Search-Tree Bound (`arXiv:2011.12500v1`, `r = 1` Pseudoforest Deletion)**:
for every finite multigraph `G` and `0 ≤ k`, the branching search tree of
`solvePseudoforestDeletion` has at most `(10 * k.toNat) ^ k.toNat` leaves. -/
theorem pseudoforestSearchTreeLeaves_le (G : Graph α β) {k : ℤ} (hk : 0 ≤ k)
    [Finite V(G)] [Finite E(G)] :
    pseudoforestSearchTreeLeaves G k ≤ (10 * k.toNat) ^ k.toNat := by
  dsimp only [pseudoforestSearchTreeLeaves]
  split
  · omega
  · refine branchingLeavesAux_le 1 (fun m ↦ 51 * m + 1) (fun m ↦ 10 * m)
      (fun a b hab ↦ Nat.mul_le_mul_left _ hab) (fun m hm ↦ by omega) k.toNat G

end PublicAlgorithms

end Papers.arxiv_2011_12500
