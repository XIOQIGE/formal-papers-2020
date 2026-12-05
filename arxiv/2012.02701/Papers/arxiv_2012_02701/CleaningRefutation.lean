module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simeon Kublenz, Sebastian Siebertz,
   Alexandre Vigny, "Constant round distributed domination on graph classes with bounded
   expansion", arXiv:2012.02701, https://arxiv.org/abs/2012.02701. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_02701.CleaningGraph
public import Papers.arxiv_2012_02701.DomSequences

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section 5: Refutation of the Cleaning-Up Lemma and `crl:d3`

Case-2 formal refutation (strictly under standard Lean axioms) of the unnamed cleaning-up lemma
(`main.tex:837-840`) and Corollary `crl:d3` (`main.tex:862-865`) on the connected bounded-expansion
graph family `cleaningCounterexample M` constructed in `CleaningGraph.lean`.

## Main results

- `cleaningCounterexample_b_notMem_closedNeighborSet_phase2Set`: none of $B_1$ is dominated by
  $D_2 = \mathrm{phase2Set}(G(M), 8, 5)$.
- `cleaningCounterexample_uncovered_ge`: at least $M$ neighbors of `v1` avoid $N[D_2]$ and
  $|D_3| \ge M$.
- `standingHypotheses_nonvacuous`: unconditional non-vacuity witness for the combined standing
  hypotheses.
- `refute_cleaning_neighborhood_bound`: disproof of the Section 5 unnamed lemma
  (`main.tex:837-840`).
- `refute_crl_d3_unbounded`, `refute_crl_d3`: disproof of `crl:d3` (`main.tex:862-865`) and of
  any constant-factor bound $|D_3| \le C \cdot \gamma(G)$ on bounded-expansion graphs.
-/

public section

namespace Papers.arxiv_2012_02701

open SimpleGraph

section Phase2Analysis

/-- Every vertex outside `{v1, v2, v3} ∪ {z i}` has closed neighborhood of size $\le 10 < \ell(8)$
and open neighborhood of size at most $9 < \ell(8)$. -/
private lemma cleaning_small_closedNeighbor_card {M : ℕ} (x : CleaningVert M)
    (hx : x ≠ .v1 ∧ x ≠ .v2 ∧ x ≠ .v3 ∧ ∀ i, x ≠ .z i) :
    (closedNeighborSet (cleaningCounterexample M) x).ncard ≤ 10 := by
  let G := cleaningCounterexample M
  have hsub : closedNeighborSet G x ⊆ insert x (G.neighborSet x) := fun w hw ↦
    mem_closedNeighborSet.mp hw
  have hnb : (G.neighborSet x).ncard ≤ 9 := by
    cases x with
    | v1 => exact (hx.1 rfl).elim
    | v2 => exact (hx.2.1 rfl).elim
    | v3 => exact (hx.2.2.1 rfl).elim
    | z i => exact (hx.2.2.2 i rfl).elim
    | b j =>
      have hs : G.neighborSet (.b j) ⊆ {.v1, .v2} := fun w hw ↦ cleaningCounterexample_adj_b.mp hw
      have hle : ({.v1, .v2} : Set (CleaningVert M)).ncard ≤ 2 :=
        (Set.ncard_insert_le _ _).trans (by simp)
      exact ((Set.ncard_le_ncard hs (Set.toFinite _)).trans hle).trans (by omega)
    | u j =>
      have hs : G.neighborSet (.u j) ⊆ {.v1, .v2, .v3, .z 0} := fun w hw ↦
        cleaningCounterexample_adj_u.mp hw
      have hle : ({.v1, .v2, .v3, .z 0} : Set (CleaningVert M)).ncard ≤ 4 :=
        (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
          ((Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
            ((Set.ncard_insert_le _ _).trans (by simp)) 1)) 1)
      exact ((Set.ncard_le_ncard hs (Set.toFinite _)).trans hle).trans (by omega)
    | r i j =>
      have hs : G.neighborSet (.r i j) ⊆ {.v3, .z i, .p1} := fun w hw ↦ by
        rcases cleaningCounterexample_adj_r.mp hw with h | h | ⟨_, _, h⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      have hle : ({.v3, .z i, .p1} : Set (CleaningVert M)).ncard ≤ 3 :=
        (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
          ((Set.ncard_insert_le _ _).trans (by simp)) 1)
      exact ((Set.ncard_le_ncard hs (Set.toFinite _)).trans hle).trans (by omega)
    | p1 =>
      have hs : G.neighborSet .p1 ⊆ {.r 1 0, .c 0} := fun w hw ↦
        cleaningCounterexample_adj_p1.mp hw
      have hle : ({.r 1 0, .c 0} : Set (CleaningVert M)).ncard ≤ 2 :=
        (Set.ncard_insert_le _ _).trans (by simp)
      exact ((Set.ncard_le_ncard hs (Set.toFinite _)).trans hle).trans (by omega)
    | c k =>
      have hc9 : (Set.range (CleaningVert.c (M := M))).ncard = 9 := by
        rw [Set.ncard_range_of_injective (fun _ _ h ↦ CleaningVert.c.inj h), Nat.card_fin]
      have hs2 : G.neighborSet (.c k) ⊆ insert .p1 (Set.range CleaningVert.c \ {.c k}) := by
        intro w hw
        rcases cleaningCounterexample_adj_c.mp hw with ⟨_, rfl⟩ | ⟨k', hne, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨k', rfl⟩, fun h ↦ hne (CleaningVert.c.inj h.symm)⟩
      have hdiff := Set.ncard_sdiff_singleton_of_mem
        (Set.mem_range_self k : CleaningVert.c k ∈ Set.range (CleaningVert.c (M := M)))
      rw [hc9] at hdiff
      have hle := (Set.ncard_le_ncard hs2 (Set.toFinite _)).trans (Set.ncard_insert_le _ _)
      omega
  have hle_all := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_insert_le _ _)
  change (closedNeighborSet G x).ncard ≤ 10
  omega

/-- No vertex `b j` belongs to `phase2Set (cleaningCounterexample M) 8 5`. -/
private lemma cleaning_b_notMem_phase2Set {M : ℕ} (j : Fin M) :
    CleaningVert.b j ∉ phase2Set (cleaningCounterexample M) 8 5 := by
  let G := cleaningCounterexample M
  intro hmem
  obtain ⟨v, L, hmax, hlast⟩ := mem_phase2Set_iff.mp hmem
  obtain ⟨_, h0, hv0, hP, B, hB0, _, hBcard⟩ :=
    isDomSequence_iff.mp (isMaxDomSequence_iff.mp hmax).1
  cases hlen : L.length with
  | zero => omega
  | succ s' =>
    cases s' with
    | zero =>
      -- `L = [b j]`, contradicting `domSeqBound 8 5 1 ≤ |N(b j)| ≤ 2`.
      have hL0 : L[0]'h0 = .b j := by
        rw [← hlast, List.getLast_eq_getElem (List.ne_nil_of_length_pos h0)]
        congr 1; omega
      have hvb : v = .b j := hv0.symm.trans hL0
      have hB0_le : (B ⟨0, h0⟩).ncard ≤ 2 := by
        have hsub : G.neighborSet (.b j) ⊆ {.v1, .v2} := fun w hw ↦
          cleaningCounterexample_adj_b.mp hw
        exact (Set.ncard_le_ncard (hB0.trans (hvb ▸ hsub)) (Set.toFinite _)).trans
          ((Set.ncard_insert_le _ _).trans (by simp))
      have hB0_ge : domSeqBound 8 5 1 ≤ (B ⟨0, h0⟩).ncard := hBcard ⟨0, h0⟩
      rw [domSeqBound_eq, paramQ_eq] at hB0_ge
      norm_num at hB0_ge
      omega
    | succ s'' =>
      -- `L[s'' + 1] = b j ∈ pseudoCoverElemsAt G 8 L[s'']`, impossible as `|N[b j]| ≤ 10 < 2049`.
      have hs_lt : s'' + 1 < L.length := by omega
      have hlast_eq : L[s'' + 1]'hs_lt = .b j := by
        rw [← hlast, List.getLast_eq_getElem (List.ne_nil_of_length_pos h0)]
        congr 1; omega
      have hmemP := hP s'' hs_lt
      rw [hlast_eq, mem_pseudoCoverElemsAt_iff] at hmemP
      obtain ⟨_, S, hSpc, hbS⟩ := hmemP
      obtain ⟨idx, hidx, hSidx⟩ := List.mem_iff_getElem.mp hbS
      have hstep := ((isPseudoCover_iff.mp (mem_pseudoCoversAt_iff.mp hSpc)).2.2 idx hidx).2
      rw [hSidx] at hstep
      have hle10 :
          (closedNeighborSet (cleaningCounterexample M) (.b j) ∩
            uncoveredAfter (cleaningCounterexample M)
              ((cleaningCounterexample M).neighborSet L[s'']) (S.take idx)).ncard ≤ 10 :=
        (Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)).trans
          (cleaning_small_closedNeighbor_card (.b j) ⟨by simp, by simp, by simp, fun _ ↦ by simp⟩)
      rw [paramEll_eq] at hstep
      norm_num at hstep
      omega

/-- Neither `v1` nor `v2` lies in `pseudoCoverElemsAt (cleaningCounterexample M) 8 y` for
`y = v3` or `y = z i` (whenever `1 ≤ M`). -/
private lemma cleaning_v12_notMem_pseudoCover_v3_or_z {M : ℕ} (hM : 1 ≤ M)
    {x y : CleaningVert M} (hx : x = .v1 ∨ x = .v2) (hy : y = .v3 ∨ ∃ i, y = .z i) :
    x ∉ pseudoCoverElemsAt (cleaningCounterexample M) 8 y := by
  classical
  let G := cleaningCounterexample M
  intro hmem
  obtain ⟨_, S, hSpc, hxS⟩ := mem_pseudoCoverElemsAt_iff.mp hmem
  have hpc := isPseudoCover_iff.mp (mem_pseudoCoversAt_iff.mp hSpc)
  obtain ⟨idx, hidx, hSidx⟩ := List.mem_iff_getElem.mp hxS
  have htake_len : (S.take idx).length ≤ 7 := by
    rw [List.length_take]
    have := hpc.2.1
    omega
  have hstep := hpc.2.2 idx hidx
  rw [hSidx] at hstep
  let Wprev := uncoveredAfter G (G.neighborSet y) (S.take idx)
  -- Pick an index `i₀ : Fin 8` whose entire block `R_{i₀}` lies in `N(y)` and neither `v3` nor
  -- `z i₀`
  -- appears in `S.take idx`.
  have hex_i0 : ∃ i₀ : Fin 8,
      (∀ j : Fin (100 * M + 1), CleaningVert.r i₀ j ∈ G.neighborSet y) ∧
      CleaningVert.v3 ∉ S.take idx ∧ CleaningVert.z i₀ ∉ S.take idx := by
    -- First show `v3 ∉ S.take idx` (if `v3 ∈ S.take idx`, then `v3` covers all of `N(y)`, leaving
    -- `Wprev = ∅`, contradicting `paramEll 8 ≤ |N[x] ∩ Wprev|`).
    have hv3_not : CleaningVert.v3 ∉ S.take idx := by
      intro hv3
      have hemp : Wprev = ∅ := by
        ext w
        simp only [Wprev, mem_uncoveredAfter_iff, Set.mem_empty_iff_false, iff_false, not_and,
          not_not]
        intro hw
        rw [mem_setClosedNeighborSet_iff]
        rcases hy with rfl | ⟨i, rfl⟩
        · exact Or.inr ⟨.v3, hv3, hw⟩
        · rcases cleaningCounterexample_adj_z.mp hw with ⟨_, j, rfl⟩ | ⟨j, rfl⟩
          · exact Or.inr ⟨.v3, hv3, cleaningCounterexample_adj_v3.mpr (Or.inl ⟨j, rfl⟩)⟩
          · exact Or.inr ⟨.v3, hv3, cleaningCounterexample_adj_v3.mpr (Or.inr ⟨i, j, rfl⟩)⟩
      have h2 := hstep.2
      change paramEll 8 ≤ (closedNeighborSet G x ∩ Wprev).ncard at h2
      rw [hemp, Set.inter_empty, Set.ncard_empty, paramEll_eq] at h2
      omega
    rcases hy with rfl | ⟨i, rfl⟩
    · -- `y = v3`: at most 7 vertices of `Fin 8` can appear as `z i ∈ S.take idx`.
      have hex_z : ∃ i₀ : Fin 8, CleaningVert.z i₀ ∉ S.take idx := by
        by_contra hall
        push Not at hall
        have hsub : Set.range (CleaningVert.z (M := M)) ⊆ {w | w ∈ S.take idx} := by
          rintro _ ⟨i, rfl⟩; exact hall i
        have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [Set.ncard_range_of_injective (fun _ _ h ↦ CleaningVert.z.inj h), Nat.card_fin] at h1
        have h2 : ({w : CleaningVert M | w ∈ S.take idx} : Set _).ncard ≤ (S.take idx).length := by
          have heq : ({w : CleaningVert M | w ∈ S.take idx} : Set _) =
              ((S.take idx).toFinset : Set _) := by ext w; simp
          rw [heq, Set.ncard_coe_finset]
          exact List.toFinset_card_le _
        omega
      obtain ⟨i₀, hi₀⟩ := hex_z
      exact ⟨i₀, fun j ↦ cleaningCounterexample_adj_v3.mpr (Or.inr ⟨i₀, j, rfl⟩), hv3_not, hi₀⟩
    · -- `y = z i`: `z i ∉ S.take idx` (otherwise `z i` covers all of `N(z i)`).
      have hzi_not : CleaningVert.z i ∉ S.take idx := by
        intro hzi
        have hemp : Wprev = ∅ := by
          ext w
          simp only [Wprev, mem_uncoveredAfter_iff, Set.mem_empty_iff_false, iff_false, not_and,
            not_not]
          intro hw
          exact mem_setClosedNeighborSet_iff.mpr (Or.inr ⟨.z i, hzi, hw⟩)
        have h2 := hstep.2
        change paramEll 8 ≤ (closedNeighborSet G x ∩ Wprev).ncard at h2
        rw [hemp, Set.inter_empty, Set.ncard_empty, paramEll_eq] at h2
        omega
      exact ⟨i, fun j ↦ cleaningCounterexample_adj_z.mpr (Or.inr ⟨j, rfl⟩), hv3_not, hzi_not⟩
  obtain ⟨i₀, hi₀_sub, hv3_not, hzi₀_not⟩ := hex_i0
  -- Each vertex in `S.take idx` covers ≤ 1 vertex of `R_{i₀}` (as `v3, z i₀ ∉ S.take idx`).
  let Ri0 : Set (CleaningVert M) := Set.range (CleaningVert.r i₀)
  have hRi0_card : Ri0.ncard = 100 * M + 1 := by
    rw [Set.ncard_range_of_injective (fun _ _ h ↦ (CleaningVert.r.inj h).2), Nat.card_fin]
  have hcov_one : ∀ w ∈ S.take idx, (closedNeighborSet G w ∩ Ri0).ncard ≤ 1 := by
    intro w hw
    have hw_ne_v3 : w ≠ .v3 := fun h ↦ hv3_not (h ▸ hw)
    have hw_ne_z : w ≠ .z i₀ := fun h ↦ hzi₀_not (h ▸ hw)
    by_cases hwr : ∃ i j, w = .r i j
    · obtain ⟨i, j, rfl⟩ := hwr
      have hsub : closedNeighborSet G (.r i j) ∩ Ri0 ⊆ {.r i j} := by
        rintro q ⟨hq1, j', rfl⟩
        rcases mem_closedNeighborSet.mp hq1 with h | hadj
        · exact h
        · rcases cleaningCounterexample_adj_r.mp hadj with h | h | ⟨_, _, h⟩ <;> cases h
      exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)
    · by_cases hwp : w = .p1
      · subst hwp
        have hsub : closedNeighborSet G .p1 ∩ Ri0 ⊆ {.r 1 0} := by
          rintro q ⟨hq1, j', rfl⟩
          rcases mem_closedNeighborSet.mp hq1 with h | hadj
          · cases h
          · rcases cleaningCounterexample_adj_p1.mp hadj with h | h
            · exact h
            · cases h
        exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)
      · have hemp : closedNeighborSet G w ∩ Ri0 = ∅ := by
          ext q
          simp only [Set.mem_inter_iff, mem_closedNeighborSet, Set.mem_empty_iff_false, iff_false,
            not_and, Ri0, Set.mem_range]
          rintro (rfl | hadj) ⟨j, hq⟩
          · exact hwr ⟨i₀, j, hq.symm⟩
          · subst hq
            rcases cleaningCounterexample_adj_r.mp hadj.symm with h | h | ⟨_, _, h⟩
            · exact hw_ne_v3 h
            · exact hw_ne_z h
            · exact hwp h
        rw [hemp, Set.ncard_empty]; omega
  -- Hence at least `(100 * M + 1) - 7` vertices of `Ri0` remain in `Wprev`.
  have hWprev_ge : 100 * M + 1 - 7 ≤ Wprev.ncard := by
    let covSet : Set (CleaningVert M) :=
      ⋃ w ∈ ((S.take idx).toFinset : Set (CleaningVert M)), closedNeighborSet G w ∩ Ri0
    have hsub_Ri0 : Ri0 ⊆ Wprev ∪ covSet := by
      rintro _ ⟨j, rfl⟩
      by_cases hc : CleaningVert.r i₀ j ∈ setClosedNeighborSet G {w | w ∈ S.take idx}
      · right
        rw [mem_setClosedNeighborSet_iff] at hc
        rcases hc with hmem | ⟨w, hw, hadj⟩
        · exact Set.mem_biUnion (List.mem_toFinset.mpr hmem)
            ⟨mem_closedNeighborSet.mpr (Or.inl rfl), ⟨j, rfl⟩⟩
        · exact Set.mem_biUnion (List.mem_toFinset.mpr hw)
            ⟨mem_closedNeighborSet.mpr (Or.inr hadj), ⟨j, rfl⟩⟩
      · exact Or.inl (mem_uncoveredAfter_iff.mpr ⟨hi₀_sub j, hc⟩)
    have hcov_le7 : covSet.ncard ≤ 7 := by
      have hsum : ∀ T : Finset (CleaningVert M),
          (⋃ w ∈ (T : Set (CleaningVert M)), closedNeighborSet G w ∩ Ri0).ncard ≤
            ∑ w ∈ T, (closedNeighborSet G w ∩ Ri0).ncard := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | @insert a R ha ihR =>
          rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert ha]
          exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ihR _)
      have h1 := hsum (S.take idx).toFinset
      have h2 : ∑ w ∈ (S.take idx).toFinset, (closedNeighborSet G w ∩ Ri0).ncard ≤
          ∑ _w ∈ (S.take idx).toFinset, 1 :=
        Finset.sum_le_sum fun w hw ↦ hcov_one w (List.mem_toFinset.mp hw)
      rw [Finset.sum_const, smul_eq_mul, mul_one] at h2
      have h3 : (S.take idx).toFinset.card ≤ 7 := (List.toFinset_card_le _).trans htake_len
      exact h1.trans (h2.trans h3)
    have hle := (Set.ncard_le_ncard hsub_Ri0 (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    omega
  -- On the other hand, `closedNeighborSet G x ∩ Wprev ⊆ Set.range CleaningVert.u`, of size `M`.
  have hhit_le_M : (closedNeighborSet G x ∩ Wprev).ncard ≤ M := by
    have hsub_u : closedNeighborSet G x ∩ Wprev ⊆ Set.range (CleaningVert.u (M := M)) := by
      intro w ⟨hwx, hwW⟩
      have hwNy : w ∈ G.neighborSet y := (mem_uncoveredAfter_iff.mp hwW).1
      have hno_v12b : ∀ w : CleaningVert M,
          (w = .v1 ∨ w = .v2 ∨ ∃ j, w = .b j) → ¬ G.Adj y w := by
        intro w hw hadj
        rcases hy with rfl | ⟨i, rfl⟩
        · rcases cleaningCounterexample_adj_v3.mp hadj with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
            rcases hw with h | h | ⟨_, h⟩ <;> cases h
        · rcases cleaningCounterexample_adj_z.mp hadj with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;>
            rcases hw with h | h | ⟨_, h⟩ <;> cases h
      rcases hx with rfl | rfl
      · rcases mem_closedNeighborSet.mp hwx with rfl | hadj
        · exact (hno_v12b .v1 (Or.inl rfl) hwNy).elim
        · rcases cleaningCounterexample_adj_v1.mp hadj with ⟨j, rfl⟩ | ⟨j, rfl⟩
          · exact (hno_v12b (.b j) (Or.inr (Or.inr ⟨j, rfl⟩)) hwNy).elim
          · exact ⟨j, rfl⟩
      · rcases mem_closedNeighborSet.mp hwx with rfl | hadj
        · exact (hno_v12b .v2 (Or.inr (Or.inl rfl)) hwNy).elim
        · rcases cleaningCounterexample_adj_v2.mp hadj with ⟨j, rfl⟩ | ⟨j, rfl⟩
          · exact (hno_v12b (.b j) (Or.inr (Or.inr ⟨j, rfl⟩)) hwNy).elim
          · exact ⟨j, rfl⟩
    have hcard_u : (Set.range (CleaningVert.u (M := M))).ncard = M := by
      rw [Set.ncard_range_of_injective (fun _ _ h ↦ CleaningVert.u.inj h), Nat.card_fin]
    exact (Set.ncard_le_ncard hsub_u (Set.toFinite _)).trans (by omega)
  -- Contradiction with `(1/8) * |Wprev| ≤ |N[x] ∩ Wprev|`.
  have hstr := isAlphaStrong_iff.mp hstep.1
  change ((8 : ℕ) : ℝ)⁻¹ * (Wprev.ncard : ℝ) ≤ ((closedNeighborSet G x ∩ Wprev).ncard : ℝ) at hstr
  have h1 : (100 * M + 1 - 7 : ℕ) ≤ 8 * M := by
    have hreal : (Wprev.ncard : ℝ) ≤ 8 * ((closedNeighborSet G x ∩ Wprev).ncard : ℝ) := by
      push_cast at hstr
      linarith
    have hnat : Wprev.ncard ≤ 8 * (closedNeighborSet G x ∩ Wprev).ncard := by exact_mod_cast hreal
    omega
  omega

/-- Helper: `[v2] ∈ pseudoCoversAt (cleaningCounterexample M) 8 v1` (and symmetrically `[v1]` at
`v2`)
and `[v3, v1] ∈ pseudoCoversAt (cleaningCounterexample M) 8 v2` (and `[v3, v2]` at `v1`) whenever
`paramEll 8 ≤ M`. -/
private lemma cleaning_v12_pseudoCovers {M : ℕ} (hM : paramEll 8 ≤ M) :
    CleaningVert.v2 ∈ pseudoCoverElemsAt (cleaningCounterexample M) 8 .v1 ∧
    CleaningVert.v1 ∈ pseudoCoverElemsAt (cleaningCounterexample M) 8 .v2 ∧
    CleaningVert.v3 ∈ pseudoCoverElemsAt (cleaningCounterexample M) 8 .v2 ∧
    CleaningVert.v3 ∈ pseudoCoverElemsAt (cleaningCounterexample M) 8 .v1 := by
  let G := cleaningCounterexample M
  let B1 : Set (CleaningVert M) := Set.range CleaningVert.b
  let U : Set (CleaningVert M) := Set.range CleaningVert.u
  have hB1_card : B1.ncard = M := by
    rw [Set.ncard_range_of_injective (fun _ _ h ↦ CleaningVert.b.inj h), Nat.card_fin]
  have hU_card : U.ncard = M := by
    rw [Set.ncard_range_of_injective (fun _ _ h ↦ CleaningVert.u.inj h), Nat.card_fin]
  have hdisj_BU : Disjoint B1 U := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, rfl⟩ ⟨_, h⟩
    cases h
  have hNv1_eq : G.neighborSet .v1 = B1 ∪ U := by
    ext w
    rw [mem_neighborSet]
    change (cleaningCounterexample M).Adj .v1 w ↔ w ∈ B1 ∪ U
    rw [cleaningCounterexample_adj_v1]
    simp only [Set.mem_union, B1, U, Set.mem_range, eq_comm]
  have hNv2_eq : G.neighborSet .v2 = B1 ∪ U := by
    ext w
    rw [mem_neighborSet]
    change (cleaningCounterexample M).Adj .v2 w ↔ w ∈ B1 ∪ U
    rw [cleaningCounterexample_adj_v2]
    simp only [Set.mem_union, B1, U, Set.mem_range, eq_comm]
  have hNv_card : (B1 ∪ U).ncard = 2 * M := by
    rw [Set.ncard_union_eq hdisj_BU (Set.toFinite _) (Set.toFinite _), hB1_card, hU_card, two_mul]
  have hdeg_gt : paramEll 8 < (B1 ∪ U).ncard := by
    rw [hNv_card]
    have := one_le_paramEll 8
    omega
  -- Helper for `[a] ∈ pseudoCoversAt G 8 b` when `N(a) = N(b) = B1 ∪ U`.
  have hsingle : ∀ a b : CleaningVert M, G.neighborSet a = B1 ∪ U → G.neighborSet b = B1 ∪ U →
      a ∈ pseudoCoverElemsAt G 8 b := by
    intro a b hNa hNb
    refine mem_pseudoCoverElemsAt_iff.mpr ⟨hNb ▸ hdeg_gt, [a], ?_, by simp⟩
    rw [mem_pseudoCoversAt_iff, isPseudoCover_iff]
    refine ⟨?_, by simp, ?_⟩
    · have hemp : uncoveredAfter G (G.neighborSet b) [a] = ∅ := by
        ext w
        simp only [mem_uncoveredAfter_iff, mem_setClosedNeighborSet_iff, Set.mem_ofPred_eq,
          List.mem_singleton, Set.mem_empty_iff_false, iff_false, not_and, not_not]
        intro hw
        have hw' : w ∈ G.neighborSet a := by rw [hNa, ← hNb]; exact hw
        exact Or.inr ⟨a, rfl, hw'⟩
      rw [hemp, Set.ncard_empty]
      exact Nat.zero_le _
    · intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      have hinter : closedNeighborSet G a ∩ (B1 ∪ U) = B1 ∪ U := by
        refine Set.inter_eq_right.mpr ?_
        rw [← hNa]
        exact neighborSet_subset_closedNeighborSet G a
      simp only [List.take_zero, uncoveredAfter_nil, List.getElem_cons_zero, hNb, hinter, hNv_card]
      refine ⟨?_, by omega⟩
      rw [isAlphaStrong_iff, hinter, hNv_card]
      push_cast
      have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      linarith
  -- Helper for `[v3, a] ∈ pseudoCoversAt G 8 b` when `N(a) = N(b) = B1 ∪ U`.
  have hpair : ∀ a b : CleaningVert M, G.neighborSet a = B1 ∪ U → G.neighborSet b = B1 ∪ U →
      CleaningVert.v3 ∈ pseudoCoverElemsAt G 8 b := by
    intro a b hNa hNb
    refine mem_pseudoCoverElemsAt_iff.mpr ⟨hNb ▸ hdeg_gt, [.v3, a], ?_, by simp⟩
    rw [mem_pseudoCoversAt_iff, isPseudoCover_iff]
    refine ⟨?_, by simp, ?_⟩
    · have hemp : uncoveredAfter G (G.neighborSet b) [.v3, a] = ∅ := by
        ext w
        simp only [mem_uncoveredAfter_iff, mem_setClosedNeighborSet_iff, Set.mem_ofPred_eq,
          List.mem_cons, Set.mem_empty_iff_false, iff_false, not_and, not_not]
        intro hw
        have hw' : w ∈ G.neighborSet a := by rw [hNa, ← hNb]; exact hw
        exact Or.inr ⟨a, Or.inr (Or.inl rfl), hw'⟩
      rw [hemp, Set.ncard_empty]
      exact Nat.zero_le _
    · intro i hi
      have hi_cases : i = 0 ∨ i = 1 := by simp at hi; omega
      rcases hi_cases with rfl | rfl
      · -- Step 0: `v3` on `B1 ∪ U` covers `U` of size `M ≥ (1/8) * (2M)` and `≥ paramEll 8`.
        have hinter : closedNeighborSet G .v3 ∩ (B1 ∪ U) = U := by
          ext w
          simp only [Set.mem_inter_iff, mem_closedNeighborSet, Set.mem_union, B1, U,
            Set.mem_range]
          constructor
          · rintro ⟨rfl | hadj, ⟨j, h⟩ | ⟨j, h⟩⟩
            · cases h
            · cases h
            · rw [← h] at hadj
              rcases cleaningCounterexample_adj_v3.mp hadj with ⟨_, hc⟩ | ⟨_, _, hc⟩ <;> cases hc
            · exact ⟨j, h⟩
          · rintro ⟨j, rfl⟩
            exact ⟨Or.inr (cleaningCounterexample_adj_v3.mpr (Or.inl ⟨j, rfl⟩)), Or.inr ⟨j, rfl⟩⟩
        simp only [List.take_zero, uncoveredAfter_nil, List.getElem_cons_zero, hNb, hinter,
          hU_card]
        refine ⟨?_, hM⟩
        rw [isAlphaStrong_iff, hinter, hNv_card, hU_card]
        push_cast
        have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
        linarith
      · -- Step 1: `a` on `uncoveredAfter G (B1 ∪ U) [v3] = B1` covers all of `B1` (size `M`).
        have hW1 : uncoveredAfter G (G.neighborSet b) [.v3] = B1 := by
          ext w
          simp only [mem_uncoveredAfter_iff, mem_setClosedNeighborSet_iff, Set.mem_ofPred_eq,
            List.mem_singleton, hNb, Set.mem_union, B1, U, Set.mem_range]
          constructor
          · rintro ⟨⟨j, rfl⟩ | ⟨j, rfl⟩, hnot⟩
            · exact ⟨j, rfl⟩
            · exfalso
              exact hnot (Or.inr ⟨.v3, rfl, cleaningCounterexample_adj_v3.mpr (Or.inl ⟨j, rfl⟩)⟩)
          · rintro ⟨j, rfl⟩
            refine ⟨Or.inl ⟨j, rfl⟩, ?_⟩
            rintro (h | ⟨_, rfl, hadj⟩)
            · cases h
            · rcases cleaningCounterexample_adj_v3.mp hadj with ⟨_, hc⟩ | ⟨_, _, hc⟩ <;> cases hc
        have hinter : closedNeighborSet G a ∩ B1 = B1 := by
          refine Set.inter_eq_right.mpr ?_
          intro w hw
          have hw' : w ∈ G.neighborSet a := by rw [hNa]; exact Or.inl hw
          exact neighborSet_subset_closedNeighborSet G a hw'
        simp only [List.take_succ_cons, List.take_zero, List.getElem_cons_succ,
          List.getElem_cons_zero, hW1, hinter, hB1_card]
        refine ⟨?_, hM⟩
        rw [isAlphaStrong_iff, hinter, hB1_card]
        push_cast
        have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
        linarith
  exact ⟨hsingle .v2 .v1 hNv2_eq hNv1_eq, hsingle .v1 .v2 hNv1_eq hNv2_eq,
    hpair .v1 .v2 hNv1_eq hNv2_eq, hpair .v2 .v1 hNv2_eq hNv1_eq⟩

/-- Neither `v1` nor `v2` belongs to `phase2Set (cleaningCounterexample M) 8 5` whenever
`domSeqBound 8 5 1 ≤ M`. -/
private lemma cleaning_v12_notMem_phase2Set {M : ℕ} (hM : domSeqBound 8 5 1 ≤ M) :
    CleaningVert.v1 ∉ phase2Set (cleaningCounterexample M) 8 5 ∧
    CleaningVert.v2 ∉ phase2Set (cleaningCounterexample M) 8 5 := by
  let G := cleaningCounterexample M
  have hM_ell : paramEll 8 ≤ M :=
    (paramEll_lt_domSeqBound (k := 8) (t := 5) (s := 1) (by omega) le_rfl (by omega)).le.trans hM
  have hM_pos : 1 ≤ M := (one_le_paramEll 8).trans hM_ell
  have hPC := cleaning_v12_pseudoCovers hM_ell
  -- Shared contradiction lemma: no maximal `IsMaxDomSequence G 8 5 v L` ends in `v1` or `v2`.
  have hno_end : ∀ (x : CleaningVert M), (x = .v1 ∨ x = .v2) → x ∉ phase2Set G 8 5 := by
    intro x hx hmem
    obtain ⟨v, L, hmax, hlast⟩ := mem_phase2Set_iff.mp hmem
    obtain ⟨hseq, hnomore⟩ := isMaxDomSequence_iff.mp hmax
    obtain ⟨hnd, h0, hv0, hP, _, _, _, _⟩ := isDomSequence_iff.mp hseq
    -- Step 1: every vertex in `L` lies in `{v1, v2}` (backwards induction from `L[L.length - 1]`).
    have hall_v12 : ∀ (d : ℕ) (hd : d < L.length),
        L[L.length - 1 - d]'(by omega) = .v1 ∨ L[L.length - 1 - d]'(by omega) = .v2 := by
      intro d
      induction d with
      | zero =>
        intro _
        have hEq : L[L.length - 1 - 0]'(by omega) = x := by
          simp only [Nat.sub_zero]
          rw [← List.getLast_eq_getElem (List.ne_nil_of_length_pos h0)]
          exact hlast
        rw [hEq]
        exact hx
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        let idx := L.length - 1 - (d + 1)
        have hidx1 : idx + 1 < L.length := by omega
        have hidx_eq : idx + 1 = L.length - 1 - d := by omega
        have hnext_v12 : L[idx + 1]'hidx1 = .v1 ∨ L[idx + 1]'hidx1 = .v2 := by
          simpa [hidx_eq] using hprev
        have hmemP := hP idx hidx1
        let y := L[idx]'(Nat.lt_of_succ_lt hidx1)
        by_contra hnot
        push Not at hnot
        by_cases hy3 : y = .v3
        · exact cleaning_v12_notMem_pseudoCover_v3_or_z hM_pos hnext_v12 (Or.inl hy3) hmemP
        · by_cases hyz : ∃ i, y = .z i
          · exact cleaning_v12_notMem_pseudoCover_v3_or_z hM_pos hnext_v12 (Or.inr hyz) hmemP
          · push Not at hyz
            have hdeg := (mem_pseudoCoverElemsAt_iff.mp hmemP).1
            have hle10 := cleaning_small_closedNeighbor_card y ⟨hnot.1, hnot.2, hy3, hyz⟩
            have hle_nb : (G.neighborSet y).ncard ≤ 10 :=
              (Set.ncard_le_ncard (neighborSet_subset_closedNeighborSet G y) (Set.toFinite _)).trans
                hle10
            rw [paramEll_eq] at hdeg
            norm_num at hdeg
            change 2049 < (G.neighborSet y).ncard at hdeg
            omega
    have hmem_v12 : ∀ w ∈ L, w = .v1 ∨ w = .v2 := by
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
      have h := hall_v12 (L.length - 1 - i) (by omega)
      have heq : L.length - 1 - (L.length - 1 - i) = i := by omega
      simpa [heq] using h
    -- Since `L.Nodup` and every element is in `{v1, v2}`, `L.length ≤ 2`.
    have hlen_le2 : L.length ≤ 2 := by
      have hsub : (L.toFinset : Set (CleaningVert M)) ⊆ {.v1, .v2} := by
        intro w hw
        exact hmem_v12 w (List.mem_toFinset.mp hw)
      have h2 : ({.v1, .v2} : Set (CleaningVert M)).ncard ≤ 2 :=
        (Set.ncard_insert_le _ _).trans (by simp)
      have h1 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans h2
      rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd] at h1
      exact h1
    -- Helper: `U = Set.range CleaningVert.u` has size `M ≥ domSeqBound 8 5 i` for all `i ≥ 1`
    -- and is contained in `N(v1)`, `N(v2)`, `N(v3)`.
    let U : Set (CleaningVert M) := Set.range CleaningVert.u
    have hU_card : U.ncard = M := by
      rw [Set.ncard_range_of_injective (fun _ _ h ↦ CleaningVert.u.inj h), Nat.card_fin]
    have hU_ge : ∀ i : ℕ, 1 ≤ i → domSeqBound 8 5 i ≤ U.ncard := by
      intro i hi
      rw [hU_card]
      have hmono : domSeqBound 8 5 i ≤ domSeqBound 8 5 1 := by
        rw [domSeqBound_eq, domSeqBound_eq]
        have h1 : 8 ^ (5 - i) ≤ 8 ^ (5 - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : 2 * 5 - i + (5 - i) * paramQ 8 ≤ 2 * 5 - 1 + (5 - 1) * paramQ 8 := by
          have hq : (5 - i) * paramQ 8 ≤ (5 - 1) * paramQ 8 := Nat.mul_le_mul_right _ (by omega)
          omega
        exact Nat.mul_le_mul h1 h2
      exact hmono.trans hM
    have hU_sub : ∀ w : CleaningVert M, (w = .v1 ∨ w = .v2 ∨ w = .v3) → U ⊆ G.neighborSet w := by
      rintro w hw _ ⟨j, rfl⟩
      rcases hw with rfl | rfl | rfl
      · exact cleaningCounterexample_adj_v1.mpr (Or.inr ⟨j, rfl⟩)
      · exact cleaningCounterexample_adj_v2.mpr (Or.inr ⟨j, rfl⟩)
      · exact cleaningCounterexample_adj_v3.mpr (Or.inl ⟨j, rfl⟩)
    -- Case split on the 4 possible lists `[v1]`, `[v2]`, `[v1, v2]`, `[v2, v1]`: each extends!
    have hlen_cases : L.length = 1 ∨ L.length = 2 := by omega
    rcases hlen_cases with hlen1 | hlen2
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen1
      have hva : a = v := hv0
      subst hva
      rcases hmem_v12 a (by simp) with rfl | rfl
      · -- `[v1]` extends to `[v1, v2]`.
        apply hnomore .v2
        rw [isDomSequence_iff]
        refine ⟨by simp, by simp, rfl, ?_, fun _ ↦ U, hU_sub .v1 (Or.inl rfl), ?_,
          fun i ↦ hU_ge (i.1 + 1) (by omega)⟩
        · intro i hi
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          exact hPC.1
        · intro i hi
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          exact Set.subset_inter (hU_sub .v2 (Or.inr (Or.inl rfl))) Set.Subset.rfl
      · -- `[v2]` extends to `[v2, v1]`.
        apply hnomore .v1
        rw [isDomSequence_iff]
        refine ⟨by simp, by simp, rfl, ?_, fun _ ↦ U, hU_sub .v2 (Or.inr (Or.inl rfl)), ?_,
          fun i ↦ hU_ge (i.1 + 1) (by omega)⟩
        · intro i hi
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          exact hPC.2.1
        · intro i hi
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          exact Set.subset_inter (hU_sub .v1 (Or.inl rfl)) Set.Subset.rfl
    · obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hlen2
      have hva : a = v := hv0
      subst hva
      have hab : a ≠ b := by
        rw [List.nodup_cons] at hnd
        exact fun h ↦ hnd.1 (by simp [h])
      rcases hmem_v12 a (by simp) with rfl | rfl <;> rcases hmem_v12 b (by simp) with rfl | rfl
      · exact (hab rfl).elim
      · -- `[v1, v2]` extends to `[v1, v2, v3]`.
        apply hnomore .v3
        rw [isDomSequence_iff]
        refine ⟨by simp, by simp, rfl, ?_, fun _ ↦ U, hU_sub .v1 (Or.inl rfl), ?_,
          fun i ↦ hU_ge (i.1 + 1) (by omega)⟩
        · intro i hi
          have hic : i = 0 ∨ i = 1 := by simp at hi; omega
          rcases hic with rfl | rfl
          · exact hPC.1
          · exact hPC.2.2.1
        · intro i hi
          have hic : i = 0 ∨ i = 1 := by simp at hi; omega
          rcases hic with rfl | rfl
          · exact Set.subset_inter (hU_sub .v2 (Or.inr (Or.inl rfl))) Set.Subset.rfl
          · exact Set.subset_inter (hU_sub .v3 (Or.inr (Or.inr rfl))) Set.Subset.rfl
      · -- `[v2, v1]` extends to `[v2, v1, v3]`.
        apply hnomore .v3
        rw [isDomSequence_iff]
        refine ⟨by simp, by simp, rfl, ?_, fun _ ↦ U, hU_sub .v2 (Or.inr (Or.inl rfl)), ?_,
          fun i ↦ hU_ge (i.1 + 1) (by omega)⟩
        · intro i hi
          have hic : i = 0 ∨ i = 1 := by simp at hi; omega
          rcases hic with rfl | rfl
          · exact hPC.2.1
          · exact hPC.2.2.2
        · intro i hi
          have hic : i = 0 ∨ i = 1 := by simp at hi; omega
          rcases hic with rfl | rfl
          · exact Set.subset_inter (hU_sub .v1 (Or.inl rfl)) Set.Subset.rfl
          · exact Set.subset_inter (hU_sub .v3 (Or.inr (Or.inr rfl))) Set.Subset.rfl
      · exact (hab rfl).elim
  exact ⟨hno_end .v1 (Or.inl rfl), hno_end .v2 (Or.inr rfl)⟩

/-- Key structural consequence on `cleaningCounterexample M` ($M \ge \mathrm{domSeqBound}(8,5,1)$):
no vertex of $B_1$ is dominated by $D_2 = \mathrm{phase2Set}(G(M), 8, 5)$. -/
theorem cleaningCounterexample_b_notMem_closedNeighborSet_phase2Set {M : ℕ}
    (hM : domSeqBound 8 5 1 ≤ M) (j : Fin M) :
    CleaningVert.b j ∉
      setClosedNeighborSet (cleaningCounterexample M)
        (phase2Set (cleaningCounterexample M) 8 5) := by
  have hv12 := cleaning_v12_notMem_phase2Set hM
  rw [mem_setClosedNeighborSet_iff]
  rintro (hself | ⟨w, hwD2, hadj⟩)
  · exact cleaning_b_notMem_phase2Set j hself
  · rcases cleaningCounterexample_adj_b.mp hadj.symm with rfl | rfl
    · exact hv12.1 hwD2
    · exact hv12.2 hwD2

/-- Therefore, for $M \ge \mathrm{domSeqBound}(8, 5, 1)$, at least $M$ neighbors of `v1` avoid
$N[D_2]$ (and hence also avoid $N(D_2)$), and $|D_3| \ge M$. -/
theorem cleaningCounterexample_uncovered_ge {M : ℕ} (hM : domSeqBound 8 5 1 ≤ M) :
    M ≤ ({w ∈ (cleaningCounterexample M).neighborSet .v1 |
      w ∉ setClosedNeighborSet (cleaningCounterexample M)
        (phase2Set (cleaningCounterexample M) 8 5)} : Set (CleaningVert M)).ncard ∧
    M ≤ (phase3Set (cleaningCounterexample M)
      (phase2Set (cleaningCounterexample M) 8 5)).ncard := by
  let G := cleaningCounterexample M
  let D2 := phase2Set G 8 5
  have hsub1 : Set.range (CleaningVert.b (M := M)) ⊆
      {w ∈ G.neighborSet .v1 | w ∉ setClosedNeighborSet G D2} := by
    rintro _ ⟨j, rfl⟩
    exact ⟨cleaningCounterexample_adj_v1.mpr (Or.inl ⟨j, rfl⟩),
      cleaningCounterexample_b_notMem_closedNeighborSet_phase2Set hM j⟩
  have hsub2 : Set.range (CleaningVert.b (M := M)) ⊆ phase3Set G D2 := by
    rintro _ ⟨j, rfl⟩
    exact mem_phase3Set_iff.mpr (cleaningCounterexample_b_notMem_closedNeighborSet_phase2Set hM j)
  have hB1_card : (Set.range (CleaningVert.b (M := M))).ncard = M := by
    rw [Set.ncard_range_of_injective (fun _ _ h ↦ CleaningVert.b.inj h), Nat.card_fin]
  exact ⟨hB1_card.symm.le.trans (Set.ncard_le_ncard hsub1 (Set.toFinite _)),
    hB1_card.symm.le.trans (Set.ncard_le_ncard hsub2 (Set.toFinite _))⟩

end Phase2Analysis

section RefutationTheorems

private lemma cleaningCounterexample_standingHyps {M : ℕ} (hM : 13 ≤ M) :
    (cleaningCounterexample M).Connected ∧
    (∀ r : ℕ, grad (cleaningCounterexample M) r = 4) ∧
    ((8 : ℕ) : ℝ) = 2 * grad (cleaningCounterexample M) 1 ∧
    (5 : ℕ) < 8 ∧
    completeBipartiteGraph (Fin (5 - 1)) (Fin (5 - 1)) ⊑ cleaningCounterexample M ∧
    ¬ completeBipartiteGraph (Fin 5) (Fin 5) ⊑ cleaningCounterexample M ∧
    badDomAllSet (cleaningCounterexample M) (2 * grad (cleaningCounterexample M) 1) = ∅ ∧
    (∀ D : Set (CleaningVert M), (cleaningCounterexample M).IsDominatingSet D →
      D.ncard = dominationNumber (cleaningCounterexample M) →
      (badDomFromSet (cleaningCounterexample M) D
        (2 * grad (cleaningCounterexample M) 1)).ncard ≤
        2 * dominationNumber (cleaningCounterexample M)) :=
  ⟨cleaningCounterexample_connected (by omega),
    fun r ↦ cleaningCounterexample_grad_eq_four M r,
    by rw [cleaningCounterexample_grad_eq_four M 1]; norm_num,
    by omega,
    cleaningCounterexample_k44 (by omega),
    cleaningCounterexample_not_k55 M,
    cleaningCounterexample_badDomAllSet_empty M,
    fun D hDdom hDmin ↦ cleaningCounterexample_lemma2_holds hM hDdom hDmin⟩

/-- Unconditional non-vacuity witness for the combined standing hypotheses of Sections 2–6:
there exists a finite connected graph `G` with exact integer $k = 2\nabla_1(G) = 8$,
$\nabla_r(G) = 4$ for all $r$, minimal biclique exclusion $t = 5 < k$
($K_{4,4} \sqsubseteq G$ and $K_{5,5} \not\sqsubseteq G$), Phase-1 standing assumption
$D_1 = \emptyset$, and Lemma 2 holding for every minimum dominating set `D`, together with a
nontrivial maximal dominating sequence (indeed `v3 ∈ phase2Set G 8 5`). -/
theorem standingHypotheses_nonvacuous :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V) (k t : ℕ),
      G.Connected ∧
      (∀ r : ℕ, grad G r = 4) ∧
      (k : ℝ) = 2 * grad G 1 ∧
      1 ≤ k ∧ 2 ≤ t ∧ t < k ∧
      completeBipartiteGraph (Fin (t - 1)) (Fin (t - 1)) ⊑ G ∧
      ¬ completeBipartiteGraph (Fin t) (Fin t) ⊑ G ∧
      badDomAllSet G (2 * grad G 1) = ∅ ∧
      (∀ D : Set V, G.IsDominatingSet D → D.ncard = dominationNumber G →
        (badDomFromSet G D (2 * grad G 1)).ncard ≤ 2 * dominationNumber G) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := cleaningCounterexample_standingHyps (M := 13) le_rfl
  exact ⟨CleaningVert 13, inferInstance, cleaningCounterexample 13, 8, 5,
    h1, h2, h3, by omega, by omega, h4, h5, h6, h7, h8⟩

/-- **Case-2 Refutation of the Section 5 Unnamed Lemma (`main.tex:837-840`)**:
under **all** standing assumptions of Sections 2–5 (connected graph of uniformly bounded expansion
$\nabla_r(G) = 4$, exact integer $k = 2\nabla_1(G) = 8$, exact minimal $t = 5 < k$ with
$K_{4,4} \sqsubseteq G$ and $K_{5,5} \not\sqsubseteq G$, Phase-1 standing assumption
$D_1 = \emptyset$, and Lemma 2 holding for every minimum dominating set `D`), there exists a
vertex `v` whose open neighborhood contains at least `domSeqBound k t 1` vertices outside both
$N[D_2]$ and $N(D_2)$, directly contradicting
$|\{v' \in N(v) : v' \notin N(D_2)\}| < k^{t-1}(2t - 1 + (t - 1)q)$. -/
theorem refute_cleaning_neighborhood_bound :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V) (k t : ℕ) (v : V),
      G.Connected ∧
      (∀ r : ℕ, grad G r = 4) ∧
      (k : ℝ) = 2 * grad G 1 ∧
      t < k ∧
      completeBipartiteGraph (Fin (t - 1)) (Fin (t - 1)) ⊑ G ∧
      ¬ completeBipartiteGraph (Fin t) (Fin t) ⊑ G ∧
      badDomAllSet G (2 * grad G 1) = ∅ ∧
      (∀ D : Set V, G.IsDominatingSet D → D.ncard = dominationNumber G →
        (badDomFromSet G D (2 * grad G 1)).ncard ≤ 2 * dominationNumber G) ∧
      domSeqBound k t 1 ≤
        ({w ∈ G.neighborSet v | w ∉ setClosedNeighborSet G (phase2Set G k t)} : Set V).ncard ∧
      domSeqBound k t 1 ≤
        ({w ∈ G.neighborSet v | w ∉ setOpenNeighborSet G (phase2Set G k t)} : Set V).ncard := by
  let M : ℕ := domSeqBound 8 5 1
  have hM13 : 13 ≤ M := by
    dsimp only [M]
    rw [domSeqBound_eq, paramQ_eq]
    norm_num
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := cleaningCounterexample_standingHyps hM13
  have hunc := (cleaningCounterexample_uncovered_ge (M := M) le_rfl).1
  have hsub_open :
      ({w ∈ (cleaningCounterexample M).neighborSet .v1 |
        w ∉ setClosedNeighborSet (cleaningCounterexample M)
          (phase2Set (cleaningCounterexample M) 8 5)} : Set (CleaningVert M)) ⊆
      {w ∈ (cleaningCounterexample M).neighborSet .v1 |
        w ∉ setOpenNeighborSet (cleaningCounterexample M)
          (phase2Set (cleaningCounterexample M) 8 5)} :=
    fun _ ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h2 (setOpenNeighborSet_subset_setClosedNeighborSet _ _ h)⟩
  exact ⟨CleaningVert M, inferInstance, cleaningCounterexample M, 8, 5, .v1,
    h1, h2, h3, h4, h5, h6, h7, h8, hunc,
    hunc.trans (Set.ncard_le_ncard hsub_open (Set.toFinite _))⟩

private lemma cleaningCounterexample_d3_gt {M C : ℕ}
    (hM_bound : domSeqBound 8 5 1 ≤ M) (hM_C : C * 12 + 1 ≤ M) :
    C * dominationNumber (cleaningCounterexample M) <
      (phase3Set (cleaningCounterexample M) (phase2Set (cleaningCounterexample M) 8 5)).ncard ∧
    C * dominationNumber (cleaningCounterexample M) <
      (phase3OpenSet (cleaningCounterexample M)
        (phase2Set (cleaningCounterexample M) 8 5)).ncard := by
  have hM13 : 13 ≤ M := by
    have : 13 ≤ domSeqBound 8 5 1 := by rw [domSeqBound_eq, paramQ_eq]; norm_num
    omega
  have hdom := (cleaningCounterexample_dominationNumber_bounds (M := M) (by omega)).2
  have hd3 := (cleaningCounterexample_uncovered_ge hM_bound).2
  have hd3_open : (phase3Set (cleaningCounterexample M)
      (phase2Set (cleaningCounterexample M) 8 5)).ncard ≤
      (phase3OpenSet (cleaningCounterexample M)
        (phase2Set (cleaningCounterexample M) 8 5)).ncard :=
    Set.ncard_le_ncard (phase3Set_subset_phase3OpenSet _ _) (Set.toFinite _)
  have hlt : C * dominationNumber (cleaningCounterexample M) <
      (phase3Set (cleaningCounterexample M) (phase2Set (cleaningCounterexample M) 8 5)).ncard := by
    have hmul : C * dominationNumber (cleaningCounterexample M) ≤ C * 12 :=
      Nat.mul_le_mul_left C hdom
    omega
  exact ⟨hlt, lt_of_lt_of_le hlt hd3_open⟩

/-- **Case-2 Refutation of `crl:d3` (`main.tex:862-865`) and Any Constant Factor**:
for **every** constant $C \in \mathbb{N}$ (in particular $C = \mathrm{domSeqBound}(8, 5, 1)$),
there exists a connected graph $G$ from the bounded-expansion family $\nabla_r(G) = 4$ satisfying
all standing hypotheses ($k = 2\nabla_1(G) = 8$, exact minimal $t = 5 < k$, $D_1 = \emptyset$,
and Lemma 2 on every minimum dominating set) for which
$C \cdot \gamma(G) < |D_3|$ (for both closed `phase3Set` and open `phase3OpenSet`). -/
theorem refute_crl_d3_unbounded (C : ℕ) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V) (k t : ℕ),
      G.Connected ∧
      (∀ r : ℕ, grad G r = 4) ∧
      (k : ℝ) = 2 * grad G 1 ∧
      t < k ∧
      completeBipartiteGraph (Fin (t - 1)) (Fin (t - 1)) ⊑ G ∧
      ¬ completeBipartiteGraph (Fin t) (Fin t) ⊑ G ∧
      badDomAllSet G (2 * grad G 1) = ∅ ∧
      (∀ D : Set V, G.IsDominatingSet D → D.ncard = dominationNumber G →
        (badDomFromSet G D (2 * grad G 1)).ncard ≤ 2 * dominationNumber G) ∧
      C * dominationNumber G < (phase3Set G (phase2Set G k t)).ncard ∧
      C * dominationNumber G < (phase3OpenSet G (phase2Set G k t)).ncard := by
  let M : ℕ := max (domSeqBound 8 5 1) (C * 12 + 1)
  have hM13 : 13 ≤ M := by
    have : 13 ≤ domSeqBound 8 5 1 := by rw [domSeqBound_eq, paramQ_eq]; norm_num
    exact this.trans (le_max_left _ _)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := cleaningCounterexample_standingHyps hM13
  obtain ⟨h9, h10⟩ := cleaningCounterexample_d3_gt (le_max_left _ _) (le_max_right _ _)
  exact ⟨CleaningVert M, inferInstance, cleaningCounterexample M, 8, 5,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- Direct specialization of `refute_crl_d3_unbounded` to the paper's stated bound
$k^{t-1}(2t - 1 + (t - 1)q) \cdot \gamma(G)$ (`crl:d3`, `main.tex:862-865`). -/
theorem refute_crl_d3 :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V) (k t : ℕ),
      G.Connected ∧
      (∀ r : ℕ, grad G r = 4) ∧
      (k : ℝ) = 2 * grad G 1 ∧
      t < k ∧
      completeBipartiteGraph (Fin (t - 1)) (Fin (t - 1)) ⊑ G ∧
      ¬ completeBipartiteGraph (Fin t) (Fin t) ⊑ G ∧
      badDomAllSet G (2 * grad G 1) = ∅ ∧
      (∀ D : Set V, G.IsDominatingSet D → D.ncard = dominationNumber G →
        (badDomFromSet G D (2 * grad G 1)).ncard ≤ 2 * dominationNumber G) ∧
      domSeqBound k t 1 * dominationNumber G < (phase3Set G (phase2Set G k t)).ncard ∧
      domSeqBound k t 1 * dominationNumber G < (phase3OpenSet G (phase2Set G k t)).ncard := by
  let M : ℕ := domSeqBound 8 5 1 * 12 + 1
  have hM13 : 13 ≤ M := by
    have : 13 ≤ domSeqBound 8 5 1 := by rw [domSeqBound_eq, paramQ_eq]; norm_num
    omega
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := cleaningCounterexample_standingHyps hM13
  obtain ⟨h9, h10⟩ := cleaningCounterexample_d3_gt (C := domSeqBound 8 5 1) (by omega) le_rfl
  exact ⟨CleaningVert M, inferInstance, cleaningCounterexample M, 8, 5,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

end RefutationTheorems

end Papers.arxiv_2012_02701
