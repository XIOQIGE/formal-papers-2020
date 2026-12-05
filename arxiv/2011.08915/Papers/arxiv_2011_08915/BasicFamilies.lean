module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Gates, Robert Kelvey, "Relator
   Games on Groups", arXiv:2011.08915v2, https://arxiv.org/abs/2011.08915v2, DOI:
   https://doi.org/10.5281/zenodo.10939703. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Papers.arxiv_2011_08915.Games

import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.FinCases

/-!
# Basic Group Families for Relator Achievement and Avoidance Games

Formalizes the cyclic, quaternion, complete bipartite, and complete Cayley-graph results from
Section 2, as well as the general order-two $\mathrm{RAV}$ criterion and its semidirect-product
and generalized-dihedral applications from Section 3.3, of Zachary Gates and Robert Kelvey,
*Relator Games on Groups* (`arXiv:2011.08915v2`).

## Main declarations

* `Papers.arxiv_2011_08915.one_notMem_cyclicGenSet`,
  `Papers.arxiv_2011_08915.closure_cyclicGenSet`,
  `Papers.arxiv_2011_08915.hasWinningStrategyREL_cyclic_even`,
  `Papers.arxiv_2011_08915.hasWinningStrategyRAV_cyclic_even`,
  `Papers.arxiv_2011_08915.hasWinningStrategyREL_cyclic_odd`,
  `Papers.arxiv_2011_08915.hasWinningStrategyRAV_cyclic_odd`: cyclic group outcomes on
  `Multiplicative (ZMod n)` (`n ≥ 3`).
* `Papers.arxiv_2011_08915.hasWinningStrategyREL_completeBipartite`,
  `Papers.arxiv_2011_08915.hasWinningStrategyRAV_completeBipartite`,
  `Papers.arxiv_2011_08915.hasWinningStrategy_completeBipartite`: winning strategies for
  complete bipartite Cayley graphs of order `2 * n` (`n ≥ 2`), together with the index-`2`
  subgroup specialization and the quaternion group `QuaternionGroup 2` (`{xa 0, xa 1}`).
* `Papers.arxiv_2011_08915.hasWinningStrategyREL_completeGraph`,
  `Papers.arxiv_2011_08915.hasWinningStrategyRAV_completeGraph_even`,
  `Papers.arxiv_2011_08915.hasWinningStrategyRAV_completeGraph_odd`,
  `Papers.arxiv_2011_08915.hasWinningStrategy_completeGraph`: winning strategies for complete
  Cayley graphs (`Nat.card G ≥ 3`), together with the `({1}ᶜ : Set G)` specialization.
* `Papers.arxiv_2011_08915.hasWinningStrategyRAV_of_mem_orderOf_eq_two`: Player 1 winning
  strategy for $\mathrm{RAV}(G, S)$ whenever `S` contains an element of order `2`.
* `Papers.arxiv_2011_08915.hasWinningStrategyRAV_zmod_prod_zmod_two`,
  `Papers.arxiv_2011_08915.hasWinningStrategyRAV_semidirect_zmod_two`,
  `Papers.arxiv_2011_08915.generalizedDihedralAction`,
  `Papers.arxiv_2011_08915.hasWinningStrategyRAV_generalizedDihedral`,
  `Papers.arxiv_2011_08915.exists_genSet_hasWinningStrategyRAV_of_even_card`: applications to
  $\mathbb{Z}_n \times \mathbb{Z}_2$, semidirect products $H \rtimes \mathbb{Z}_2$, generalized
  dihedral groups, and arbitrary even-order finite groups.

## Source correspondence

* Example 2.3 (`RelatorGames.tex:166-170`).
* Example 2.4 (`RelatorGames.tex:172-219`).
* Theorem 2.5 and index-`2` remark (`RelatorGames.tex:221-231`).
* Theorem 2.6 and `S = G - {e}` remark (`RelatorGames.tex:233-242`).
* Theorem 3.9 (`RelatorGames.tex:654-666`).
* Example 3.10 (`RelatorGames.tex:670-672`).
* Example 3.11 (`RelatorGames.tex:674-683`).
* Remark 3.12 (`RelatorGames.tex:686-688`).
-/

@[expose] public section

namespace Papers.arxiv_2011_08915

/-! ### 1. Shared Cayley-Graph and State Helpers -/

section Helpers

private lemma visited_eq_word_cons_tail {G : Type*} [Group G] (st : RelatorState G) :
    st.visited = st.word :: st.visited.tail := by
  rcases st with ⟨_ | ⟨a, ms⟩⟩ <;> simp

private lemma visited_length_eq_turn_add_one {G : Type*} [Group G] (st : RelatorState G) :
    st.visited.length = st.turn + 1 := by
  rcases st with ⟨ms⟩
  induction ms with
  | nil =>
      change (initialState G).visited.length = (initialState G).turn + 1
      simp
  | cons s ms ih =>
      change ((⟨ms⟩ : RelatorState G).step s).visited.length =
        ((⟨ms⟩ : RelatorState G).step s).turn + 1
      rw [RelatorState.visited_step, List.length_cons, RelatorState.turn_step, ih]

private lemma word_notMem_visited_tail {G : Type*} [Group G] {st : RelatorState G}
    (hno : st.IsNoRepeat) : st.word ∉ st.visited.tail := by
  rcases st with ⟨_ | ⟨a, ms⟩⟩
  · change (initialState G).word ∉ (initialState G).visited.tail
    simp
  · have hstep : ((⟨ms⟩ : RelatorState G).step a).IsNoRepeat := hno
    rw [RelatorState.isNoRepeat_step_iff, RelatorState.isRelatorMove_def] at hstep
    simpa [RelatorState.word_mk_cons, RelatorState.visited_mk_cons] using hstep.1

private lemma word_mul_inv_lastMove_mem_visited {G : Type*} [Group G]
    {st : RelatorState G} {prev : G} (hprev : prev ∈ st.lastMove) :
    st.word * prev⁻¹ ∈ st.visited := by
  rcases st with ⟨_ | ⟨a, ms⟩⟩
  · change (initialState G).lastMove = some prev at hprev
    rw [RelatorState.lastMove_initial] at hprev
    cases hprev
  · simp only [RelatorState.lastMove_mk_cons, Option.mem_def, Option.some.injEq] at hprev
    subst hprev
    simp [RelatorState.word_mk_cons]

private lemma adj_of_mem_symmGenSet_ne {G : Type*} [Group G] {S : Set G} (u : G) {s : G}
    (hs : s ∈ symmGenSet S) (hne : s ≠ 1) :
    (SimpleGraph.mulCayley S).Adj u (u * s) := by
  rw [SimpleGraph.mulCayley_adj]
  refine ⟨fun h ↦ hne (mul_left_cancel (h.symm.trans (mul_one u).symm)), ?_⟩
  rcases hs with h | h
  · exact Or.inl (by simpa using h)
  · exact Or.inr (by simpa using h)

private lemma mem_symmGenSet_of_mulCayley_adj {G : Type*} [Group G] {S : Set G} {u v : G}
    (hadj : (SimpleGraph.mulCayley S).Adj u v) : u⁻¹ * v ∈ symmGenSet S := by
  rw [SimpleGraph.mulCayley_adj] at hadj
  rcases hadj.2 with h | h
  · exact Or.inl h
  · right
    simpa [mul_inv_rev] using h

end Helpers

/-! ### 2. Cyclic Groups -/

section Cyclic

private lemma cyclicGen_ne_one {n : ℕ} (hn : 3 ≤ n) :
    (Multiplicative.ofAdd (1 : ZMod n)) ≠ 1 := by
  intro h
  have h1 : ((1 : ℕ) : ZMod n) = 0 := by simpa using Multiplicative.ofAdd.injective h
  rw [ZMod.natCast_eq_zero_iff] at h1
  have hle : n ≤ 1 := Nat.le_of_dvd (by decide) h1
  omega

private lemma cyclicGen_ne_inv {n : ℕ} (hn : 3 ≤ n) :
    (Multiplicative.ofAdd (1 : ZMod n)) ≠ (Multiplicative.ofAdd (1 : ZMod n))⁻¹ := by
  intro h
  have h1 : (1 : ZMod n) = -1 := Multiplicative.ofAdd.injective h
  have h2 : ((2 : ℕ) : ZMod n) = 0 := by
    calc
      ((2 : ℕ) : ZMod n) = (1 : ZMod n) + 1 := by norm_num
      _ = -1 + 1 := by nth_rw 1 [h1]
      _ = 0 := neg_add_cancel 1
  rw [ZMod.natCast_eq_zero_iff] at h2
  have hle : n ≤ 2 := Nat.le_of_dvd (by decide) h2
  omega

/-- The identity `1` does not belong to `{ofAdd 1}` in `Multiplicative (ZMod n)` for `n ≥ 3`. -/
theorem one_notMem_cyclicGenSet {n : ℕ} (hn : 3 ≤ n) :
    (1 : Multiplicative (ZMod n)) ∉
      ({Multiplicative.ofAdd (1 : ZMod n)} : Set (Multiplicative (ZMod n))) := by
  simpa using (cyclicGen_ne_one hn).symm

/-- `{ofAdd 1}` generates `Multiplicative (ZMod n)` for every `n ≥ 1`. -/
theorem closure_cyclicGenSet (n : ℕ) [NeZero n] :
    Subgroup.closure ({Multiplicative.ofAdd (1 : ZMod n)} : Set (Multiplicative (ZMod n))) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hpow : (Multiplicative.ofAdd (1 : ZMod n)) ^ (Multiplicative.toAdd x).val = x := by
    change Multiplicative.ofAdd ((Multiplicative.toAdd x).val • (1 : ZMod n)) = x
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rfl
  rw [← hpow]
  exact Subgroup.pow_mem _ (Subgroup.subset_closure rfl) _

private lemma orderOf_cyclicGen (n : ℕ) :
    orderOf (Multiplicative.ofAdd (1 : ZMod n)) = n := by
  rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]

private lemma orderOf_mem_symmGenSet_cyclic {n : ℕ} {a : Multiplicative (ZMod n)}
    (ha : a ∈ symmGenSet ({Multiplicative.ofAdd (1 : ZMod n)} : Set (Multiplicative (ZMod n)))) :
    orderOf a = n := by
  simp only [mem_symmGenSet, Set.mem_singleton_iff] at ha
  rcases ha with rfl | h
  · exact orderOf_cyclicGen n
  · have ha_eq : a = (Multiplicative.ofAdd (1 : ZMod n))⁻¹ := by rw [← inv_inv a, h]
    rw [ha_eq, orderOf_inv, orderOf_cyclicGen]

private lemma cyclic_replicate_props {G : Type*} [Group G] {a : G} {k : ℕ}
    (hk : k < orderOf a) {st : RelatorState G} (hm : st.moves = List.replicate k a) :
    st.turn = k ∧ st.word = a ^ k ∧
      (∀ x : G, x ∈ st.visited ↔ ∃ j ≤ k, x = a ^ j) ∧ st.IsNoRepeat := by
  induction k generalizing st with
  | zero =>
      rcases st with ⟨ms⟩
      simp only [List.replicate_zero] at hm
      subst hm
      refine ⟨rfl, (pow_zero a).symm, fun x ↦ ?_, RelatorState.isNoRepeat_initial⟩
      simp
  | succ m ih =>
      rcases st with ⟨ms⟩
      simp only [List.replicate_succ] at hm
      subst hm
      have hm_lt : m < orderOf a := Nat.lt_of_succ_lt hk
      obtain ⟨hturn, hword, hvis, hno⟩ := ih hm_lt (st := ⟨List.replicate m a⟩) rfl
      have hnot : a ^ (m + 1) ∉ (⟨List.replicate m a⟩ : RelatorState G).visited := by
        intro hmem
        obtain ⟨j, hj, heq⟩ := (hvis (a ^ (m + 1))).mp hmem
        have hsub : a ^ (m + 1 - j) = 1 := by
          have hmul : a ^ (m + 1 - j) * a ^ j = a ^ (m + 1) := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
          rw [← heq] at hmul
          exact mul_right_cancel (hmul.trans (one_mul (a ^ (m + 1))).symm)
        have hle : orderOf a ≤ m + 1 - j :=
          Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hsub)
        omega
      refine ⟨?_, ?_, fun x ↦ ?_, ?_⟩
      · change ((⟨List.replicate m a⟩ : RelatorState G).step a).turn = m + 1
        rw [RelatorState.turn_step, hturn]
      · rw [RelatorState.word_mk_cons, hword, pow_succ]
      · rw [RelatorState.visited_mk_cons, List.mem_cons, hword, ← pow_succ, hvis]
        exact ⟨by rintro (rfl | ⟨j, hj, rfl⟩); exacts [⟨m + 1, le_rfl, rfl⟩,
          ⟨j, Nat.le_succ_of_le hj, rfl⟩],
          by rintro ⟨j, hj, rfl⟩; rcases Nat.eq_or_lt_of_le hj with rfl | hlt
             · exact Or.inl rfl
             · exact Or.inr ⟨j, Nat.lt_succ_iff.mp hlt, rfl⟩⟩
      · change ((⟨List.replicate m a⟩ : RelatorState G).step a).IsNoRepeat
        rw [RelatorState.isNoRepeat_step_iff]
        exact ⟨by simpa [RelatorState.isRelatorMove_def, hword, ← pow_succ] using hnot, hno⟩

private lemma cyclic_isLegalMove_succ {n : ℕ} {a : Multiplicative (ZMod n)}
    (ha : a ∈ symmGenSet ({Multiplicative.ofAdd (1 : ZMod n)} : Set (Multiplicative (ZMod n))))
    {k : ℕ} {st : RelatorState (Multiplicative (ZMod n))}
    (hm : st.moves = List.replicate (k + 1) a) {s : Multiplicative (ZMod n)}
    (hs : st.IsLegalMove {Multiplicative.ofAdd (1 : ZMod n)} s) : s = a := by
  have hlast : st.lastMove = some a := by
    rcases st with ⟨ms⟩
    simp only [List.replicate_succ] at hm
    subst hm
    simp
  rw [RelatorState.isLegalMove_iff] at hs
  have hne : s ≠ a⁻¹ := hs.2 a (by simp [hlast])
  have hgen := hs.1
  simp only [mem_symmGenSet, Set.mem_singleton_iff] at ha hgen
  rcases ha with rfl | ha <;> rcases hgen with rfl | hgen
  · rfl
  · exfalso
    exact hne (by rw [← inv_inv s, hgen])
  · have ha_eq : a = (Multiplicative.ofAdd (1 : ZMod n))⁻¹ := by rw [← inv_inv a, ha]
    exfalso
    apply hne
    rw [ha_eq, inv_inv]
  · exact inv_injective (hgen.trans ha.symm)

private def cyclicInv (n : ℕ) (st : RelatorState (Multiplicative (ZMod n))) : Prop :=
  st = initialState _ ∨
    ∃ a ∈ symmGenSet ({Multiplicative.ofAdd (1 : ZMod n)} : Set (Multiplicative (ZMod n))),
      st.moves = List.replicate st.turn a ∧ 1 ≤ st.turn ∧ st.turn ≤ n - 1

private def cyclicStrategy (n : ℕ) : RelatorStrategy (Multiplicative (ZMod n)) :=
  fun st ↦ st.lastMove.getD (Multiplicative.ofAdd 1)

private lemma cyclicInv_isNoRepeat {n : ℕ} (hn : 3 ≤ n)
    {st : RelatorState (Multiplicative (ZMod n))} (hinv : cyclicInv n st) :
    st.IsNoRepeat := by
  rcases hinv with rfl | ⟨a, ha, hm, _, hle⟩
  · exact RelatorState.isNoRepeat_initial
  · exact (cyclic_replicate_props (by rw [orderOf_mem_symmGenSet_cyclic ha]; omega) hm).2.2.2

private lemma cyclic_step_preserves {n : ℕ} (hn : 3 ≤ n)
    {st : RelatorState (Multiplicative (ZMod n))} (hinv : cyclicInv n st)
    {s : Multiplicative (ZMod n)}
    (hs : st.IsLegalMove {Multiplicative.ofAdd (1 : ZMod n)} s)
    (hlt : st.turn < n - 1) :
    ¬ st.IsRelatorMove s ∧ cyclicInv n (st.step s) := by
  rcases hinv with rfl | ⟨a, ha, hm, h1, hle⟩
  · rw [RelatorState.isLegalMove_initial_iff] at hs
    have hord : orderOf s = n := orderOf_mem_symmGenSet_cyclic hs
    have hne1 : s ≠ 1 := fun h ↦ by rw [h, orderOf_one] at hord; omega
    refine ⟨by simpa [RelatorState.isRelatorMove_def] using hne1, Or.inr ⟨s, hs, ?_, ?_, ?_⟩⟩
    · rw [RelatorState.step_moves, initialState_moves, RelatorState.turn_step,
        RelatorState.turn_initial]
      rfl
    · simp
    · simp only [RelatorState.turn_step, RelatorState.turn_initial]
      omega
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : st.turn ≠ 0)
    have hsa : s = a := cyclic_isLegalMove_succ ha (by simpa [hk] using hm) hs
    subst hsa
    have hord : orderOf s = n := orderOf_mem_symmGenSet_cyclic ha
    obtain ⟨_, hword, hvis, _⟩ := cyclic_replicate_props (by omega : st.turn < orderOf s) hm
    have hnot : ¬ st.IsRelatorMove s := by
      rw [RelatorState.isRelatorMove_def, hword, ← pow_succ, hvis]
      rintro ⟨j, hj, heq⟩
      have hsub : s ^ (st.turn + 1 - j) = 1 := by
        have hmul : s ^ (st.turn + 1 - j) * s ^ j = s ^ (st.turn + 1) := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        rw [← heq] at hmul
        exact mul_right_cancel (hmul.trans (one_mul (s ^ (st.turn + 1))).symm)
      have hle_ord : orderOf s ≤ st.turn + 1 - j :=
        Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hsub)
      omega
    refine ⟨hnot, Or.inr ⟨s, ha, ?_, ?_, ?_⟩⟩
    · rw [RelatorState.step_moves, RelatorState.turn_step, hm, List.replicate_succ]
    · simp only [RelatorState.turn_step]; omega
    · simp only [RelatorState.turn_step]; omega

private lemma cyclic_relator_at_pred {n : ℕ} (hn : 3 ≤ n)
    {st : RelatorState (Multiplicative (ZMod n))} (hinv : cyclicInv n st)
    (heq : st.turn = n - 1) {s : Multiplicative (ZMod n)}
    (hs : st.IsLegalMove {Multiplicative.ofAdd (1 : ZMod n)} s) :
    st.IsRelatorMove s := by
  rcases hinv with rfl | ⟨a, ha, hm, _, _⟩
  · simp only [RelatorState.turn_initial] at heq; omega
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : st.turn ≠ 0)
    have hsa : s = a := cyclic_isLegalMove_succ ha (by simpa [hk] using hm) hs
    subst hsa
    have hord : orderOf s = n := orderOf_mem_symmGenSet_cyclic ha
    obtain ⟨_, hword, _, _⟩ := cyclic_replicate_props (by omega : st.turn < orderOf s) hm
    have hpow : s ^ n = 1 := by simpa [hord] using pow_orderOf_eq_one s
    rw [RelatorState.isRelatorMove_def, hword, ← pow_succ, heq, Nat.sub_add_cancel (by omega),
      hpow]
    exact RelatorState.one_mem_visited st

private lemma cyclicStrategy_isLegalMove {n : ℕ} (hn : 3 ≤ n)
    {st : RelatorState (Multiplicative (ZMod n))} (hinv : cyclicInv n st) :
    st.IsLegalMove {Multiplicative.ofAdd (1 : ZMod n)} (cyclicStrategy n st) := by
  rcases hinv with rfl | ⟨a, ha, hm, h1, _⟩
  · simp [cyclicStrategy, RelatorState.isLegalMove_initial_iff]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : st.turn ≠ 0)
    have hms : st.moves = a :: List.replicate k a := by simpa [hk, List.replicate_succ] using hm
    have hlast : st.lastMove = some a := by
      rcases st with ⟨ms⟩
      simp only at hms
      subst hms
      simp
    have hσ : cyclicStrategy n st = a := by simp [cyclicStrategy, hlast]
    rw [hσ, RelatorState.isLegalMove_iff]
    refine ⟨ha, fun prev hprev ↦ ?_⟩
    have hpa : prev = a := by simpa [hlast, eq_comm] using hprev
    rw [hpa]
    simp only [mem_symmGenSet, Set.mem_singleton_iff] at ha
    rcases ha with rfl | ha
    · exact cyclicGen_ne_inv hn
    · have ha_eq : a = (Multiplicative.ofAdd (1 : ZMod n))⁻¹ := by rw [← inv_inv a, ha]
      intro hbad
      rw [ha_eq, inv_inv] at hbad
      exact (cyclicGen_ne_inv hn).symm hbad

private lemma cyclic_rel_of_parity {n : ℕ} [NeZero n] (hn : 3 ≤ n) (player : Fin 2)
    (hpar : ∀ st : RelatorState (Multiplicative (ZMod n)), cyclicInv n st →
      st.turn % 2 ≠ player.val → st.turn < n - 1) :
    HasWinningStrategyREL
      ({Multiplicative.ofAdd (1 : ZMod n)} : Set (Multiplicative (ZMod n))) player := by
  refine hasWinningStrategyREL_of_invariant (cyclicStrategy n) (cyclicInv n)
    (Or.inl rfl) (fun _ h ↦ cyclicInv_isNoRepeat hn h) ?_ ?_
  · intro st hinv _
    have hleg := cyclicStrategy_isLegalMove hn hinv
    refine ⟨hleg, ?_⟩
    have hle : st.turn ≤ n - 1 := by
      rcases hinv with rfl | ⟨_, _, _, _, h⟩
      · simp
      · exact h
    by_cases heq : st.turn = n - 1
    · exact Or.inl (cyclic_relator_at_pred hn hinv heq hleg)
    · exact Or.inr (cyclic_step_preserves hn hinv hleg (by omega)).2
  · intro st hinv hturn s hs
    exact cyclic_step_preserves hn hinv hs (hpar st hinv hturn)

private lemma cyclic_rav_of_parity {n : ℕ} [NeZero n] (hn : 3 ≤ n) (player : Fin 2)
    (hpar : ∀ st : RelatorState (Multiplicative (ZMod n)), cyclicInv n st →
      st.turn % 2 = player.val → st.turn < n - 1) :
    HasWinningStrategyRAV
      ({Multiplicative.ofAdd (1 : ZMod n)} : Set (Multiplicative (ZMod n))) player := by
  refine hasWinningStrategyRAV_of_invariant (cyclicStrategy n) (cyclicInv n)
    (Or.inl rfl) (fun _ h ↦ cyclicInv_isNoRepeat hn h) ?_ ?_
  · intro st hinv hturn
    have hleg := cyclicStrategy_isLegalMove hn hinv
    obtain ⟨hnot, hnext⟩ := cyclic_step_preserves hn hinv hleg (hpar st hinv hturn)
    exact ⟨hleg, hnot, hnext⟩
  · intro st hinv _ s hs hnotrel
    have hle : st.turn ≤ n - 1 := by
      rcases hinv with rfl | ⟨_, _, _, _, h⟩
      · simp
      · exact h
    by_cases heq : st.turn = n - 1
    · exact False.elim (hnotrel (cyclic_relator_at_pred hn hinv heq hs))
    · exact (cyclic_step_preserves hn hinv hs (by omega)).2

/-- For even `n ≥ 3`, Player 2 has a winning strategy in
`REL(Multiplicative (ZMod n), {ofAdd 1})`. -/
theorem hasWinningStrategyREL_cyclic_even {n : ℕ} [NeZero n] (hn : 3 ≤ n) (heven : Even n) :
    HasWinningStrategyREL
      ({Multiplicative.ofAdd (1 : ZMod n)} : Set (Multiplicative (ZMod n))) 1 := by
  refine cyclic_rel_of_parity hn 1 fun st hinv hturn ↦ ?_
  obtain ⟨m, rfl⟩ := heven
  rcases hinv with rfl | ⟨_, _, _, _, hle⟩
  · simp only [RelatorState.turn_initial]; omega
  · simp only [Fin.val_one] at hturn; omega

/-- For even `n ≥ 3`, Player 1 has a winning strategy in
`RAV(Multiplicative (ZMod n), {ofAdd 1})`. -/
theorem hasWinningStrategyRAV_cyclic_even {n : ℕ} [NeZero n] (hn : 3 ≤ n) (heven : Even n) :
    HasWinningStrategyRAV
      ({Multiplicative.ofAdd (1 : ZMod n)} : Set (Multiplicative (ZMod n))) 0 := by
  refine cyclic_rav_of_parity hn 0 fun st hinv hturn ↦ ?_
  obtain ⟨m, rfl⟩ := heven
  rcases hinv with rfl | ⟨_, _, _, _, hle⟩
  · simp only [RelatorState.turn_initial]; omega
  · simp only [Fin.val_zero] at hturn; omega

/-- For odd `n ≥ 3`, Player 1 has a winning strategy in
`REL(Multiplicative (ZMod n), {ofAdd 1})`. -/
theorem hasWinningStrategyREL_cyclic_odd {n : ℕ} [NeZero n] (hn : 3 ≤ n) (hodd : Odd n) :
    HasWinningStrategyREL
      ({Multiplicative.ofAdd (1 : ZMod n)} : Set (Multiplicative (ZMod n))) 0 := by
  refine cyclic_rel_of_parity hn 0 fun st hinv hturn ↦ ?_
  obtain ⟨m, rfl⟩ := hodd
  rcases hinv with rfl | ⟨_, _, _, _, hle⟩
  · simp at hturn
  · simp only [Fin.val_zero] at hturn; omega

/-- For odd `n ≥ 3`, Player 2 has a winning strategy in
`RAV(Multiplicative (ZMod n), {ofAdd 1})`. -/
theorem hasWinningStrategyRAV_cyclic_odd {n : ℕ} [NeZero n] (hn : 3 ≤ n) (hodd : Odd n) :
    HasWinningStrategyRAV
      ({Multiplicative.ofAdd (1 : ZMod n)} : Set (Multiplicative (ZMod n))) 1 := by
  refine cyclic_rav_of_parity hn 1 fun st hinv hturn ↦ ?_
  obtain ⟨m, rfl⟩ := hodd
  rcases hinv with rfl | ⟨_, _, _, _, hle⟩
  · simp at hturn
  · simp only [Fin.val_one] at hturn; omega

end Cyclic

/-! ### 3. Complete Bipartite Cayley Graphs and Quaternions -/

section CompleteBipartite

private lemma exists_ne_one_of_closure_eq_top {G : Type*} [Group G] {S : Set G}
    (hGen : Subgroup.closure S = ⊤) (hCard : 2 ≤ Nat.card G) :
    ∃ s ∈ S, s ≠ 1 := by
  by_contra hno
  push Not at hno
  have hsub : Subgroup.closure S ≤ ⊥ := by
    rw [Subgroup.closure_le]
    exact fun s hs ↦ hno s hs
  rw [hGen] at hsub
  have htriv : Subsingleton G := ⟨fun x y ↦ by
    have hx : x = 1 := Subgroup.mem_bot.mp (hsub (Subgroup.mem_top x))
    have hy : y = 1 := Subgroup.mem_bot.mp (hsub (Subgroup.mem_top y))
    exact hx.trans hy.symm⟩
  have h1 : Nat.card G = 1 := Nat.card_unique
  omega

private lemma completeBipartite_adj_iff_isLeft_ne {V W : Type*} (a b : V ⊕ W) :
    (completeBipartiteGraph V W).Adj a b ↔ a.isLeft ≠ b.isLeft := by
  rcases a with v | w <;> rcases b with v' | w' <;> simp

private lemma card_parts_of_completeBipartiteIso {G V W : Type*} [Group G] [Fintype G]
    [Fintype V] [Fintype W] {S : Set G} (hGen : Subgroup.closure S = ⊤)
    {n : ℕ} (hCard : Fintype.card G = 2 * n) (hn : 1 ≤ n)
    (φ : SimpleGraph.Iso (SimpleGraph.mulCayley S) (completeBipartiteGraph V W)) :
    Fintype.card V = n ∧ Fintype.card W = n := by
  classical
  have hG2 : 2 ≤ Nat.card G := by rw [Nat.card_eq_fintype_card, hCard]; omega
  obtain ⟨s, hs, hs1⟩ := exists_ne_one_of_closure_eq_top hGen hG2
  have hadjVW : (completeBipartiteGraph V W).Adj (φ 1) (φ s) :=
    φ.map_rel_iff.mpr (by simpa using adj_of_mem_symmGenSet_ne 1 (Or.inl hs) hs1)
  have hneV : Nonempty V := by
    rcases h1 : φ 1 with v | w <;> rcases h2 : φ s with v' | w'
    · simp [h1, h2] at hadjVW
    · exact ⟨v⟩
    · exact ⟨v'⟩
    · simp [h1, h2] at hadjVW
  have hneW : Nonempty W := by
    rcases h1 : φ 1 with v | w <;> rcases h2 : φ s with v' | w'
    · simp [h1, h2] at hadjVW
    · exact ⟨w'⟩
    · exact ⟨w⟩
    · simp [h1, h2] at hadjVW
  obtain ⟨v₀⟩ := hneV
  obtain ⟨w₀⟩ := hneW
  let u : G := φ.symm (Sum.inl v₀)
  let v : G := φ.symm (Sum.inr w₀)
  let eL1 : {x : G // (SimpleGraph.mulCayley S).Adj u x} ≃
      {y : V ⊕ W // (completeBipartiteGraph V W).Adj (Sum.inl v₀) y} :=
    Equiv.subtypeEquiv φ.toEquiv (fun x ↦ by
      rw [← φ.map_rel_iff]
      simp [u])
  let eL2 : {y : V ⊕ W // (completeBipartiteGraph V W).Adj (Sum.inl v₀) y} ≃ W :=
    { toFun := fun y ↦ match y with
        | ⟨Sum.inl _, hy⟩ => False.elim (by simp at hy)
        | ⟨Sum.inr w, _⟩ => w
      invFun := fun w ↦ ⟨Sum.inr w, by simp⟩
      left_inv := by rintro ⟨v' | w, h⟩ <;> simp at h ⊢
      right_inv := fun _ ↦ rfl }
  let eR1 : {x : G // (SimpleGraph.mulCayley S).Adj v x} ≃
      {y : V ⊕ W // (completeBipartiteGraph V W).Adj (Sum.inr w₀) y} :=
    Equiv.subtypeEquiv φ.toEquiv (fun x ↦ by
      rw [← φ.map_rel_iff]
      simp [v])
  let eR2 : {y : V ⊕ W // (completeBipartiteGraph V W).Adj (Sum.inr w₀) y} ≃ V :=
    { toFun := fun y ↦ match y with
        | ⟨Sum.inl v', _⟩ => v'
        | ⟨Sum.inr _, hy⟩ => False.elim (by simp at hy)
      invFun := fun v' ↦ ⟨Sum.inl v', by simp⟩
      left_inv := by rintro ⟨v' | w, h⟩ <;> simp at h ⊢
      right_inv := fun _ ↦ rfl }
  let eL := eL1.trans eL2
  let eR := eR1.trans eR2
  let eUV : {x : G // (SimpleGraph.mulCayley S).Adj u x} ≃
      {x : G // (SimpleGraph.mulCayley S).Adj v x} :=
    { toFun := fun x ↦ ⟨v * u⁻¹ * x.1, by
        have h := SimpleGraph.mulCayley_adj_mul_iff_right (d := v * u⁻¹).mpr x.2
        simpa [mul_assoc] using h⟩
      invFun := fun y ↦ ⟨u * v⁻¹ * y.1, by
        have h := SimpleGraph.mulCayley_adj_mul_iff_right (d := u * v⁻¹).mpr y.2
        simpa [mul_assoc] using h⟩
      left_inv := fun x ↦ Subtype.ext (by simp [mul_assoc])
      right_inv := fun y ↦ Subtype.ext (by simp [mul_assoc]) }
  have hVW : Fintype.card W = Fintype.card V :=
    (Fintype.card_congr eL).symm.trans ((Fintype.card_congr eUV).trans (Fintype.card_congr eR))
  have hsum : Fintype.card V + Fintype.card W = 2 * n := by
    rw [← Fintype.card_sum, ← Fintype.card_congr φ.toEquiv, hCard]
  omega

private def sameSide {G V W : Type*} [Group G] {S : Set G}
    (φ : SimpleGraph.Iso (SimpleGraph.mulCayley S) (completeBipartiteGraph V W)) (g : G) : Prop :=
  (φ g).isLeft = (φ 1).isLeft

private instance {G V W : Type*} [Group G] {S : Set G}
    (φ : SimpleGraph.Iso (SimpleGraph.mulCayley S) (completeBipartiteGraph V W)) :
    DecidablePred (sameSide φ) :=
  fun g ↦ inferInstanceAs (Decidable ((φ g).isLeft = (φ 1).isLeft))

private lemma mulCayley_adj_iff_sameSide_ne {G V W : Type*} [Group G] {S : Set G}
    (φ : SimpleGraph.Iso (SimpleGraph.mulCayley S) (completeBipartiteGraph V W)) (x y : G) :
    (SimpleGraph.mulCayley S).Adj x y ↔ (sameSide φ x ↔ ¬ sameSide φ y) := by
  rw [← φ.map_rel_iff, completeBipartite_adj_iff_isLeft_ne]
  simp only [sameSide]
  cases (φ x).isLeft <;> cases (φ y).isLeft <;> cases (φ 1).isLeft <;> decide

private lemma card_sameSide_eq {G V W : Type*} [Group G] [Fintype G] [Fintype V] [Fintype W]
    {S : Set G} {n : ℕ} (hV : Fintype.card V = n) (hW : Fintype.card W = n)
    (φ : SimpleGraph.Iso (SimpleGraph.mulCayley S) (completeBipartiteGraph V W)) :
    (Finset.univ.filter (sameSide φ)).card = n ∧
      (Finset.univ.filter (fun x : G ↦ ¬ sameSide φ x)).card = n := by
  classical
  let eLeft : {y : V ⊕ W // y.isLeft = true} ≃ V :=
    { toFun := fun y ↦ match y with
        | ⟨Sum.inl v, _⟩ => v
        | ⟨Sum.inr _, h⟩ => False.elim (by simp at h)
      invFun := fun v ↦ ⟨Sum.inl v, rfl⟩
      left_inv := by rintro ⟨v | w, h⟩ <;> simp at h ⊢
      right_inv := fun _ ↦ rfl }
  let eRight : {y : V ⊕ W // y.isLeft = false} ≃ W :=
    { toFun := fun y ↦ match y with
        | ⟨Sum.inl _, h⟩ => False.elim (by simp at h)
        | ⟨Sum.inr w, _⟩ => w
      invFun := fun w ↦ ⟨Sum.inr w, rfl⟩
      left_inv := by rintro ⟨v | w, h⟩ <;> simp at h ⊢
      right_inv := fun _ ↦ rfl }
  have hs1 : (Finset.univ.filter (fun x : G ↦ (φ x).isLeft = true)).card = Fintype.card V := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr ((Equiv.subtypeEquiv φ.toEquiv (fun _ ↦ Iff.rfl)).trans eLeft)
  have hs2 : (Finset.univ.filter (fun x : G ↦ (φ x).isLeft = false)).card = Fintype.card W := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr ((Equiv.subtypeEquiv φ.toEquiv (fun _ ↦ Iff.rfl)).trans eRight)
  rcases h1 : (φ 1).isLeft with _ | _
  · have ha : Finset.univ.filter (sameSide φ) =
        Finset.univ.filter (fun x : G ↦ (φ x).isLeft = false) := by
      ext x; simp [sameSide, h1]
    have hb : Finset.univ.filter (fun x : G ↦ ¬ sameSide φ x) =
        Finset.univ.filter (fun x : G ↦ (φ x).isLeft = true) := by
      ext x; simp [sameSide, h1]
    rw [ha, hb]; exact ⟨hs2.trans hW, hs1.trans hV⟩
  · have ha : Finset.univ.filter (sameSide φ) =
        Finset.univ.filter (fun x : G ↦ (φ x).isLeft = true) := by
      ext x; simp [sameSide, h1]
    have hb : Finset.univ.filter (fun x : G ↦ ¬ sameSide φ x) =
        Finset.univ.filter (fun x : G ↦ (φ x).isLeft = false) := by
      ext x; simp [sameSide, h1]
    rw [ha, hb]; exact ⟨hs1.trans hV, hs2.trans hW⟩

/-- If `G` is a finite group of order `2 * n` (`n ≥ 2`) and `S` is a generating set (`1 ∉ S`)
whose Cayley graph `mulCayley S` is isomorphic to `completeBipartiteGraph V W`, then Player 2
has a winning strategy for `REL(G, S)`. -/
theorem hasWinningStrategyREL_completeBipartite {G V W : Type*} [Group G] [Finite G]
    {S : Set G} (h1 : (1 : G) ∉ S) (hGen : Subgroup.closure S = ⊤)
    {n : ℕ} (hCard : Nat.card G = 2 * n) (hn : 2 ≤ n)
    (hiso : Nonempty (SimpleGraph.Iso (SimpleGraph.mulCayley S) (completeBipartiteGraph V W))) :
    HasWinningStrategyREL S 1 := by
  classical
  obtain ⟨φ⟩ := hiso
  have := Fintype.ofFinite G
  have : Finite V := Finite.of_injective (fun v ↦ φ.symm (Sum.inl v)) fun _ _ h ↦ by
    simpa using φ.symm.injective h
  have : Finite W := Finite.of_injective (fun w ↦ φ.symm (Sum.inr w)) fun _ _ h ↦ by
    simpa using φ.symm.injective h
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  have hCardF : Fintype.card G = 2 * n := (Nat.card_eq_fintype_card (α := G)).symm.trans hCard
  obtain ⟨hV, hW⟩ := card_parts_of_completeBipartiteIso hGen hCardF (by omega) φ
  obtain ⟨hSameCard, _⟩ := card_sameSide_eq hV hW φ
  have h1mem : (1 : G) ∈ Finset.univ.filter (sameSide φ) := by simp [sameSide]
  have hsub_ne : (Finset.univ.filter (sameSide φ) \ {1}).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr h1mem),
      Finset.card_singleton]
    omega
  obtain ⟨a₂, ha₂_mem⟩ := hsub_ne
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton] at ha₂_mem
  obtain ⟨ha₂_side, ha₂_ne⟩ := ha₂_mem
  let σ : RelatorStrategy G := fun st ↦ if st.turn = 1 then st.word⁻¹ * a₂ else st.word⁻¹
  refine ⟨σ, ?_⟩
  rw [isWinningStrategyREL_iff RelatorState.isNoRepeat_initial]
  split_ifs with hturn₀
  · exfalso; simp at hturn₀
  · intro s₁ hs₁_leg
    rw [RelatorState.isLegalMove_initial_iff] at hs₁_leg
    have hs₁_ne : s₁ ≠ 1 := fun h ↦ by
      have hmem : (1 : G) ∈ symmGenSet S := h ▸ hs₁_leg
      simp only [mem_symmGenSet, inv_one, or_self] at hmem
      exact h1 hmem
    have hs₁_notrel : ¬ (initialState G).IsRelatorMove s₁ := by
      simpa [RelatorState.isRelatorMove_def] using hs₁_ne
    refine ⟨hs₁_notrel, ?_⟩
    let st₁ := (initialState G).step s₁
    have hno₁ : st₁.IsNoRepeat :=
      RelatorState.isNoRepeat_step_iff.mpr ⟨hs₁_notrel, RelatorState.isNoRepeat_initial⟩
    have hadj₁ : (SimpleGraph.mulCayley S).Adj 1 s₁ := by
      simpa using adj_of_mem_symmGenSet_ne 1 hs₁_leg hs₁_ne
    have hs₁_opp : ¬ sameSide φ s₁ :=
      ((mulCayley_adj_iff_sameSide_ne φ 1 s₁).mp hadj₁).mp (by simp [sameSide])
    rw [isWinningStrategyREL_iff hno₁]
    split_ifs with hturn₁
    · rw [show σ st₁ = s₁⁻¹ * a₂ by simp [σ, st₁]]
      have hadj₂ : (SimpleGraph.mulCayley S).Adj s₁ a₂ :=
        (mulCayley_adj_iff_sameSide_ne φ s₁ a₂).mpr
          ⟨fun h ↦ False.elim (hs₁_opp h), fun h ↦ absurd ha₂_side h⟩
      have hs₂_leg : st₁.IsLegalMove S (s₁⁻¹ * a₂) := by
        rw [RelatorState.isLegalMove_step_iff]
        refine ⟨mem_symmGenSet_of_mulCayley_adj hadj₂, fun heq ↦ ha₂_ne ?_⟩
        simpa using congrArg (s₁ * ·) heq
      have hs₂_notrel : ¬ st₁.IsRelatorMove (s₁⁻¹ * a₂) := by
        simp only [st₁, RelatorState.isRelatorMove_def, RelatorState.word_step,
          RelatorState.word_initial, one_mul, mul_inv_cancel_left, RelatorState.visited_step,
          RelatorState.visited_initial, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun h ↦ hs₁_opp (h ▸ ha₂_side), ha₂_ne⟩
      refine ⟨hs₂_leg, Or.inr ?_⟩
      let st₂ := st₁.step (s₁⁻¹ * a₂)
      have hno₂ : st₂.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hs₂_notrel, hno₁⟩
      rw [isWinningStrategyREL_iff hno₂]
      split_ifs with hturn₂
      · exfalso; simp [st₂, st₁] at hturn₂
      · intro s₃ hs₃_leg
        have hs₃_gen := (RelatorState.isLegalMove_step_iff.mp hs₃_leg).1
        have hs₃_back := (RelatorState.isLegalMove_step_iff.mp hs₃_leg).2
        have hs₃_ne : s₃ ≠ 1 := fun h ↦ by
          have hmem : (1 : G) ∈ symmGenSet S := h ▸ hs₃_gen
          simp only [mem_symmGenSet, inv_one, or_self] at hmem
          exact h1 hmem
        have hs₃_opp : ¬ sameSide φ (a₂ * s₃) :=
          ((mulCayley_adj_iff_sameSide_ne φ a₂ (a₂ * s₃)).mp
            (adj_of_mem_symmGenSet_ne a₂ hs₃_gen hs₃_ne)).mp ha₂_side
        have hs₃_notrel : ¬ st₂.IsRelatorMove s₃ := by
          simp only [st₂, st₁, RelatorState.isRelatorMove_def, RelatorState.word_step,
            RelatorState.word_initial, one_mul, mul_inv_cancel_left, RelatorState.visited_step,
            RelatorState.visited_initial, List.mem_cons, List.not_mem_nil, or_false, not_or]
          refine ⟨fun h ↦ hs₃_ne (mul_left_cancel (h.trans (mul_one a₂).symm)),
            fun h ↦ hs₃_back ?_, fun h ↦ hs₃_opp (h ▸ by simp [sameSide])⟩
          calc
            s₃ = a₂⁻¹ * (a₂ * s₃) := (inv_mul_cancel_left a₂ s₃).symm
            _ = a₂⁻¹ * s₁ := by rw [h]
            _ = (s₁⁻¹ * a₂)⁻¹ := by simp [mul_inv_rev]
        refine ⟨hs₃_notrel, ?_⟩
        let st₃ := st₂.step s₃
        rw [isWinningStrategyREL_iff (RelatorState.isNoRepeat_step_iff.mpr ⟨hs₃_notrel, hno₂⟩)]
        split_ifs with hturn₃
        · rw [show σ st₃ = st₃.word⁻¹ by simp [σ, st₃, st₂, st₁]]
          have hword₃ : st₃.word = a₂ * s₃ := by simp [st₃, st₂, st₁]
          have hadj₄ : (SimpleGraph.mulCayley S).Adj (a₂ * s₃) 1 :=
            (mulCayley_adj_iff_sameSide_ne φ (a₂ * s₃) 1).mpr
              ⟨fun h ↦ False.elim (hs₃_opp h), fun h ↦ False.elim (h (by simp [sameSide]))⟩
          have hs₄_leg : st₃.IsLegalMove S st₃.word⁻¹ := by
            rw [hword₃, RelatorState.isLegalMove_step_iff]
            refine ⟨by simpa using mem_symmGenSet_of_mulCayley_adj hadj₄, fun heq ↦ ha₂_ne ?_⟩
            exact mul_right_cancel ((inv_injective heq).trans (one_mul s₃).symm)
          refine ⟨hs₄_leg, Or.inl ?_⟩
          rw [RelatorState.isRelatorMove_def, mul_inv_cancel]
          exact RelatorState.one_mem_visited st₃
        · exfalso; apply hturn₃; simp [st₂, st₁]
    · exfalso; apply hturn₁; simp [st₁]

private def bipartiteRAVInv {G V W : Type*} [Group G] {S : Set G}
    (φ : SimpleGraph.Iso (SimpleGraph.mulCayley S) (completeBipartiteGraph V W))
    (st : RelatorState G) : Prop :=
  st.IsNoRepeat ∧
    (if st.turn % 2 = 0 then sameSide φ st.word else ¬ sameSide φ st.word) ∧
    (st.visited.filter (fun x ↦ decide (sameSide φ x))).length = st.turn / 2 + 1 ∧
    (st.visited.filter (fun x ↦ decide (¬ sameSide φ x))).length = (st.turn + 1) / 2

/-- If `G` is a finite group of order `2 * n` (`n ≥ 1`) and `S` is a generating set whose Cayley
graph `mulCayley S` is isomorphic to `completeBipartiteGraph V W`, then Player 1 has a winning
strategy for `RAV(G, S)`. -/
theorem hasWinningStrategyRAV_completeBipartite {G V W : Type*} [Group G] [Finite G]
    {S : Set G} (hGen : Subgroup.closure S = ⊤) {n : ℕ} (hCard : Nat.card G = 2 * n)
    (hn : 1 ≤ n)
    (hiso : Nonempty (SimpleGraph.Iso (SimpleGraph.mulCayley S) (completeBipartiteGraph V W))) :
    HasWinningStrategyRAV S 0 := by
  classical
  obtain ⟨φ⟩ := hiso
  have := Fintype.ofFinite G
  have : Finite V := Finite.of_injective (fun v ↦ φ.symm (Sum.inl v)) fun _ _ h ↦ by
    simpa using φ.symm.injective h
  have : Finite W := Finite.of_injective (fun w ↦ φ.symm (Sum.inr w)) fun _ _ h ↦ by
    simpa using φ.symm.injective h
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  have hCardF : Fintype.card G = 2 * n := (Nat.card_eq_fintype_card (α := G)).symm.trans hCard
  obtain ⟨hV, hW⟩ := card_parts_of_completeBipartiteIso hGen hCardF hn φ
  obtain ⟨hSameCard, hOppCard⟩ := card_sameSide_eq hV hW φ
  let σ : RelatorStrategy G := fun st ↦
    if h : ∃ w : G, ¬ sameSide φ w ∧ w ∉ st.visited then
      st.word⁻¹ * Classical.choose h
    else 1
  refine hasWinningStrategyRAV_of_invariant σ (bipartiteRAVInv φ)
    ⟨RelatorState.isNoRepeat_initial, by simp [sameSide], by simp [sameSide], by simp [sameSide]⟩
    (fun _ h ↦ h.1) ?_ ?_
  · intro st ⟨hno, hside, hlenA, hlenB⟩ hturn
    simp only [Fin.val_zero] at hturn
    simp only [hturn, ↓reduceIte] at hside
    have hsubA : (st.visited.filter (fun x ↦ decide (sameSide φ x))).toFinset ⊆
        Finset.univ.filter (sameSide φ) := fun x hx ↦ by
      rw [List.mem_toFinset, List.mem_filter] at hx; simpa using hx.2
    have hleA : (st.visited.filter (fun x ↦ decide (sameSide φ x))).length ≤ n := by
      rw [← List.toFinset_card_of_nodup (hno.filter _), ← hSameCard]
      exact Finset.card_le_card hsubA
    have hsubB : (st.visited.filter (fun x ↦ decide (¬ sameSide φ x))).toFinset ⊆
        Finset.univ.filter (fun x : G ↦ ¬ sameSide φ x) := fun x hx ↦ by
      rw [List.mem_toFinset, List.mem_filter] at hx; simpa using hx.2
    have hlt_card : (st.visited.filter (fun x ↦ decide (¬ sameSide φ x))).toFinset.card <
        (Finset.univ.filter (fun x : G ↦ ¬ sameSide φ x)).card := by
      rw [List.toFinset_card_of_nodup (hno.filter _), hlenB, hOppCard]; omega
    have hex_diff : ((Finset.univ.filter (fun x : G ↦ ¬ sameSide φ x)) \
        (st.visited.filter (fun x ↦ decide (¬ sameSide φ x))).toFinset).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsubB]; omega
    have hex : ∃ w : G, ¬ sameSide φ w ∧ w ∉ st.visited := by
      obtain ⟨w, hw⟩ := hex_diff
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_toFinset, List.mem_filter, decide_eq_true_eq, not_and] at hw
      exact ⟨w, hw.1, fun hmem ↦ hw.2 hmem hw.1⟩
    set w := Classical.choose hex
    obtain ⟨hw_opp, hw_not⟩ := Classical.choose_spec hex
    rw [show σ st = st.word⁻¹ * w by simp [σ, hex, w]]
    have hadj : (SimpleGraph.mulCayley S).Adj st.word w :=
      (mulCayley_adj_iff_sameSide_ne φ st.word w).mpr ⟨fun _ ↦ hw_opp, fun _ ↦ hside⟩
    have hs_leg : st.IsLegalMove S (st.word⁻¹ * w) := by
      rw [RelatorState.isLegalMove_iff]
      refine ⟨mem_symmGenSet_of_mulCayley_adj hadj, fun prev hprev heq ↦ ?_⟩
      have hmem := word_mul_inv_lastMove_mem_visited hprev
      have : w = st.word * prev⁻¹ := by simpa using congrArg (st.word * ·) heq
      rw [← this] at hmem
      exact hw_not hmem
    have hs_notrel : ¬ st.IsRelatorMove (st.word⁻¹ * w) := by
      simpa [RelatorState.isRelatorMove_def] using hw_not
    refine ⟨hs_leg, hs_notrel, RelatorState.isNoRepeat_step_iff.mpr ⟨hs_notrel, hno⟩, ?_, ?_, ?_⟩
    · simp only [show (st.step (st.word⁻¹ * w)).turn % 2 ≠ 0 by
        simp only [RelatorState.turn_step]; omega, ↓reduceIte, RelatorState.word_step,
        mul_inv_cancel_left]
      exact hw_opp
    · simp only [RelatorState.visited_step, mul_inv_cancel_left, RelatorState.turn_step]
      rw [List.filter_cons]
      split_ifs with hd
      · exfalso; simp only [decide_eq_true_eq] at hd; exact hw_opp hd
      · rw [hlenA]; omega
    · simp only [RelatorState.visited_step, mul_inv_cancel_left, RelatorState.turn_step]
      rw [List.filter_cons]
      split_ifs with hd
      · rw [List.length_cons, hlenB]; omega
      · exfalso; exact hd (by simpa using hw_opp)
  · intro st ⟨hno, hside, hlenA, hlenB⟩ hturn s hs_leg hnotrel
    simp only [Fin.val_zero] at hturn
    simp only [hturn, ↓reduceIte] at hside
    have hs_ne : s ≠ 1 := fun h ↦ hnotrel (by
      rw [RelatorState.isRelatorMove_def, h, mul_one]; exact RelatorState.word_mem_visited st)
    have hadj : (SimpleGraph.mulCayley S).Adj st.word (st.word * s) :=
      adj_of_mem_symmGenSet_ne st.word (RelatorState.isLegalMove_iff.mp hs_leg).1 hs_ne
    have hside' : sameSide φ (st.word * s) := by
      by_contra hbad
      exact hside (((mulCayley_adj_iff_sameSide_ne φ st.word (st.word * s)).mp hadj).mpr hbad)
    refine ⟨RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel, hno⟩, ?_, ?_, ?_⟩
    · simp only [show (st.step s).turn % 2 = 0 by
        simp only [RelatorState.turn_step]; omega, ↓reduceIte, RelatorState.word_step]
      exact hside'
    · simp only [RelatorState.visited_step, RelatorState.turn_step]
      rw [List.filter_cons]
      split_ifs with hd
      · rw [List.length_cons, hlenA]; omega
      · exfalso; apply hd; simp [hside']
    · simp only [RelatorState.visited_step, RelatorState.turn_step]
      rw [List.filter_cons]
      split_ifs with hd
      · exfalso; simp only [decide_eq_true_eq] at hd; exact hd hside'
      · rw [hlenB]; omega

/-- Combined `REL` and `RAV` result for a finite group `G` of order `2 * n` (`n ≥ 2`) with
generating set `S` (`1 ∉ S`) whose Cayley graph `mulCayley S` is complete bipartite. -/
theorem hasWinningStrategy_completeBipartite {G V W : Type*} [Group G] [Finite G]
    {S : Set G} (h1 : (1 : G) ∉ S) (hGen : Subgroup.closure S = ⊤)
    {n : ℕ} (hCard : Nat.card G = 2 * n) (hn : 2 ≤ n)
    (hiso : Nonempty (SimpleGraph.Iso (SimpleGraph.mulCayley S) (completeBipartiteGraph V W))) :
    HasWinningStrategyREL S 1 ∧ HasWinningStrategyRAV S 0 :=
  ⟨hasWinningStrategyREL_completeBipartite h1 hGen hCard hn hiso,
   hasWinningStrategyRAV_completeBipartite hGen hCard (by omega) hiso⟩

/-- If `H` is a subgroup of index `2` in `G`, then `G \ H` generates `G`. -/
theorem closure_compl_of_index_two {G : Type*} [Group G] {H : Subgroup G}
    (hH : H.index = 2) : Subgroup.closure (Hᶜ : Set G) = ⊤ := by
  have hex : ∃ g₀ : G, g₀ ∉ H := by
    by_contra h
    push Not at h
    have htop : H = ⊤ := eq_top_iff.mpr fun x _ ↦ h x
    rw [htop, Subgroup.index_top] at hH
    omega
  obtain ⟨g₀, hg₀⟩ := hex
  rw [eq_top_iff]
  intro g _
  by_cases hg : g ∈ H
  · have hg' : g₀⁻¹ * g ∉ H := by
      rw [Subgroup.mul_mem_iff_of_index_two hH, Subgroup.inv_mem_iff]
      exact fun hiff ↦ hg₀ (hiff.mpr hg)
    rw [← mul_inv_cancel_left g₀ g]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure hg₀) (Subgroup.subset_closure hg')
  · exact Subgroup.subset_closure hg

/-- If `H` is a subgroup of index `2` in `G`, then `mulCayley (Hᶜ : Set G)` is isomorphic to
`completeBipartiteGraph H H`. -/
noncomputable def mulCayley_compl_iso_of_index_two {G : Type*} [Group G] {H : Subgroup G}
    (hH : H.index = 2) :
    SimpleGraph.Iso (SimpleGraph.mulCayley (Hᶜ : Set G)) (completeBipartiteGraph H H) := by
  classical
  have hex : ∃ g₀ : G, g₀ ∉ H := by
    by_contra h
    push Not at h
    have htop : H = ⊤ := eq_top_iff.mpr fun x _ ↦ h x
    rw [htop, Subgroup.index_top] at hH
    omega
  let g₀ := Classical.choose hex
  have hg₀ : g₀ ∉ H := Classical.choose_spec hex
  refine
    { toFun := fun x ↦ if hx : x ∈ H then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨g₀⁻¹ * x, by
        rw [Subgroup.mul_mem_iff_of_index_two hH, Subgroup.inv_mem_iff]
        exact iff_of_false hg₀ hx⟩
      invFun := fun
        | Sum.inl x => x.1
        | Sum.inr y => g₀ * y.1
      left_inv := fun x ↦ by by_cases hx : x ∈ H <;> simp [hx]
      right_inv := by
        rintro (x | y)
        · simp [x.2]
        · have hy : g₀ * (y : G) ∉ H := by
            rw [Subgroup.mul_mem_iff_of_index_two hH]
            exact fun hiff ↦ hg₀ (hiff.mpr y.2)
          simp [hy]
      map_rel_iff' := @fun x y ↦ by
        have hmul : (SimpleGraph.mulCayley (Hᶜ : Set G)).Adj x y ↔ (x ∈ H ↔ y ∉ H) := by
          rw [SimpleGraph.mulCayley_adj]
          constructor
          · rintro ⟨_, h | h⟩ <;>
              simp only [Set.mem_compl_iff, SetLike.mem_coe,
                Subgroup.mul_mem_iff_of_index_two hH, Subgroup.inv_mem_iff] at h <;> tauto
          · intro hiff
            refine ⟨fun h ↦ by subst h; tauto, Or.inl ?_⟩
            simp only [Set.mem_compl_iff, SetLike.mem_coe,
              Subgroup.mul_mem_iff_of_index_two hH, Subgroup.inv_mem_iff]
            tauto
        rw [hmul]
        by_cases hx : x ∈ H <;> by_cases hy : y ∈ H <;> simp [hx, hy] }

/-- If `H` is an index-`2` subgroup of a finite group `G` of order `2 * n` (`n ≥ 2`), then Player 2
wins `REL(G, Hᶜ)` and Player 1 wins `RAV(G, Hᶜ)`. -/
theorem hasWinningStrategy_compl_of_index_two {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} (hH : H.index = 2) {n : ℕ} (hCard : Nat.card G = 2 * n) (hn : 2 ≤ n) :
    HasWinningStrategyREL (Hᶜ : Set G) 1 ∧ HasWinningStrategyRAV (Hᶜ : Set G) 0 :=
  hasWinningStrategy_completeBipartite (by simp) (closure_compl_of_index_two hH) hCard hn
    ⟨mulCayley_compl_iso_of_index_two hH⟩

private lemma symmGenSet_quaternionGroup_two :
    symmGenSet ({QuaternionGroup.xa 0, QuaternionGroup.xa 1} : Set (QuaternionGroup 2)) =
      {x | ∃ i : ZMod 4, x = QuaternionGroup.xa i} := by
  ext x
  simp only [mem_symmGenSet, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ((rfl | rfl) | (h | h))
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, by rw [← inv_inv x, h]; rfl⟩
    · exact ⟨3, by rw [← inv_inv x, h]; rfl⟩
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

/-- `1` does not lie in `{xa 0, xa 1}` inside `QuaternionGroup 2`. -/
theorem one_notMem_quaternionGenSet :
    (1 : QuaternionGroup 2) ∉
      ({QuaternionGroup.xa 0, QuaternionGroup.xa 1} : Set (QuaternionGroup 2)) := by
  rintro (h | h) <;> cases h

/-- `{xa 0, xa 1}` generates `QuaternionGroup 2`. -/
theorem closure_quaternionGenSet :
    Subgroup.closure
      ({QuaternionGroup.xa 0, QuaternionGroup.xa 1} : Set (QuaternionGroup 2)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hxa0 : QuaternionGroup.xa (0 : ZMod 4) ∈ Subgroup.closure
      ({QuaternionGroup.xa 0, QuaternionGroup.xa 1} : Set (QuaternionGroup 2)) :=
    Subgroup.subset_closure (Or.inl rfl)
  have hxa1 : QuaternionGroup.xa (1 : ZMod 4) ∈ Subgroup.closure
      ({QuaternionGroup.xa 0, QuaternionGroup.xa 1} : Set (QuaternionGroup 2)) :=
    Subgroup.subset_closure (Or.inr rfl)
  have ha1 : (QuaternionGroup.a 1 : QuaternionGroup 2) ∈ Subgroup.closure
      ({QuaternionGroup.xa 0, QuaternionGroup.xa 1} : Set (QuaternionGroup 2)) := by
    have hmul : QuaternionGroup.xa (1 : ZMod 4) * QuaternionGroup.xa (0 : ZMod 4) =
        (QuaternionGroup.a 1 : QuaternionGroup 2) := by decide
    rw [← hmul]
    exact Subgroup.mul_mem _ hxa1 hxa0
  rcases x with i | i
  · have hi : (QuaternionGroup.a (1 : ZMod (2 * 2))) ^ i.val = QuaternionGroup.a i := by
      rw [QuaternionGroup.a_one_pow, ZMod.natCast_zmod_val]
    rw [← hi]
    exact Subgroup.pow_mem _ ha1 _
  · have hi : QuaternionGroup.xa (0 : ZMod (2 * 2)) * QuaternionGroup.a i =
        QuaternionGroup.xa i := by
      simp [QuaternionGroup.xa_mul_a]
    have hai : QuaternionGroup.a i ∈ Subgroup.closure
        ({QuaternionGroup.xa 0, QuaternionGroup.xa 1} : Set (QuaternionGroup 2)) := by
      have hi' : (QuaternionGroup.a (1 : ZMod (2 * 2))) ^ i.val = QuaternionGroup.a i := by
        rw [QuaternionGroup.a_one_pow, ZMod.natCast_zmod_val]
      rw [← hi']
      exact Subgroup.pow_mem _ ha1 _
    rw [← hi]
    exact Subgroup.mul_mem _ hxa0 hai

/-- Canonical bijection between `QuaternionGroup 2` and `Fin 4 ⊕ Fin 4` separating `±1, ±k` from
`±i, ±j`. -/
def quaternionGroupTwoEquiv : QuaternionGroup 2 ≃ Fin 4 ⊕ Fin 4 where
  toFun
    | QuaternionGroup.a i => Sum.inl i
    | QuaternionGroup.xa i => Sum.inr i
  invFun
    | Sum.inl i => QuaternionGroup.a i
    | Sum.inr i => QuaternionGroup.xa i
  left_inv := by rintro (i | i) <;> rfl
  right_inv := by rintro (i | i) <;> rfl

/-- Adjacency in `completeBipartiteGraph (Fin 4) (Fin 4)` via `quaternionGroupTwoEquiv` matches
adjacency in `mulCayley {xa 0, xa 1}` on `QuaternionGroup 2`. -/
theorem quaternionGroupTwoEquiv_adj_iff (u v : QuaternionGroup 2) :
    (completeBipartiteGraph (Fin 4) (Fin 4)).Adj
        (quaternionGroupTwoEquiv u) (quaternionGroupTwoEquiv v) ↔
      (SimpleGraph.mulCayley
        ({QuaternionGroup.xa 0, QuaternionGroup.xa 1} : Set (QuaternionGroup 2))).Adj u v := by
  have hmem_xa (k : ZMod 4) : QuaternionGroup.xa k ∈ symmGenSet
      ({QuaternionGroup.xa 0, QuaternionGroup.xa 1} : Set (QuaternionGroup 2)) := by
    rw [symmGenSet_quaternionGroup_two]
    exact ⟨k, rfl⟩
  have hxa_ne1 (k : ZMod 4) : (QuaternionGroup.xa k : QuaternionGroup 2) ≠ 1 := by
    intro h; cases h
  have hinv_a (k : ZMod 4) : (QuaternionGroup.a k : QuaternionGroup 2)⁻¹ = QuaternionGroup.a (-k) :=
    rfl
  have hinv_xa (k : ZMod 4) :
      (QuaternionGroup.xa k : QuaternionGroup 2)⁻¹ = QuaternionGroup.xa (2 + k) := rfl
  have hxa_mul (i j : ZMod (2 * 2)) :
      QuaternionGroup.xa i * QuaternionGroup.xa (2 + i + j) = QuaternionGroup.a j := by
    fin_cases i <;> fin_cases j <;> decide
  rw [completeBipartite_adj_iff_isLeft_ne]
  rcases u with i | i <;> rcases v with j | j
  · dsimp [quaternionGroupTwoEquiv, Sum.isLeft]
    simp only [not_true_eq_false, false_iff]
    rw [SimpleGraph.mulCayley_adj]
    rintro ⟨_, h | h⟩
    · simp [hinv_a] at h
    · simp [hinv_a] at h
  · dsimp [quaternionGroupTwoEquiv, Sum.isLeft]
    simp only [Bool.true_eq_false, not_false_eq_true, true_iff]
    have hadj := adj_of_mem_symmGenSet_ne (QuaternionGroup.a i) (hmem_xa (j + i)) (hxa_ne1 _)
    have hmul : QuaternionGroup.a i * QuaternionGroup.xa (j + i) = QuaternionGroup.xa j := by
      simp [QuaternionGroup.a_mul_xa]
    rwa [hmul] at hadj
  · dsimp [quaternionGroupTwoEquiv, Sum.isLeft]
    simp only [Bool.false_eq_true, not_false_eq_true, true_iff]
    have hadj := adj_of_mem_symmGenSet_ne (QuaternionGroup.xa i)
      (hmem_xa (2 + i + j)) (hxa_ne1 _)
    rwa [hxa_mul i j] at hadj
  · dsimp [quaternionGroupTwoEquiv, Sum.isLeft]
    simp only [not_true_eq_false, false_iff]
    rw [SimpleGraph.mulCayley_adj]
    rintro ⟨_, h | h⟩
    · simp [hinv_xa, QuaternionGroup.xa_mul_xa] at h
    · simp [hinv_xa, QuaternionGroup.xa_mul_xa] at h

/-- Explicit graph isomorphism between the Cayley graph of `QuaternionGroup 2` with generators
`{xa 0, xa 1}` and `completeBipartiteGraph (Fin 4) (Fin 4)`. -/
def mulCayley_quaternionGroup_two_iso :
    SimpleGraph.Iso
      (SimpleGraph.mulCayley
        ({QuaternionGroup.xa 0, QuaternionGroup.xa 1} : Set (QuaternionGroup 2)))
      (completeBipartiteGraph (Fin 4) (Fin 4)) where
  toEquiv := quaternionGroupTwoEquiv
  map_rel_iff' := @fun u v ↦ quaternionGroupTwoEquiv_adj_iff u v

/-- Player 2 has a winning strategy for `REL(QuaternionGroup 2, {xa 0, xa 1})`. -/
theorem hasWinningStrategyREL_quaternionGroup_two :
    HasWinningStrategyREL
      ({QuaternionGroup.xa 0, QuaternionGroup.xa 1} : Set (QuaternionGroup 2)) 1 :=
  hasWinningStrategyREL_completeBipartite (n := 4) one_notMem_quaternionGenSet
    closure_quaternionGenSet (by rw [Nat.card_eq_fintype_card, QuaternionGroup.card]) (by decide)
    ⟨mulCayley_quaternionGroup_two_iso⟩

/-- Player 1 has a winning strategy for `RAV(QuaternionGroup 2, {xa 0, xa 1})`. -/
theorem hasWinningStrategyRAV_quaternionGroup_two :
    HasWinningStrategyRAV
      ({QuaternionGroup.xa 0, QuaternionGroup.xa 1} : Set (QuaternionGroup 2)) 0 :=
  hasWinningStrategyRAV_completeBipartite (n := 4) closure_quaternionGenSet
    (by rw [Nat.card_eq_fintype_card, QuaternionGroup.card]) (by decide)
    ⟨mulCayley_quaternionGroup_two_iso⟩

end CompleteBipartite

/-! ### 4. Complete Cayley Graphs -/

section CompleteGraph

/-- Any isomorphism between `mulCayley S` and `SimpleGraph.completeGraph V` forces
`mulCayley S = SimpleGraph.completeGraph G`. -/
theorem mulCayley_eq_completeGraph_of_iso {G V : Type*} [Group G] {S : Set G}
    (φ : SimpleGraph.Iso (SimpleGraph.mulCayley S) (SimpleGraph.completeGraph V)) :
    SimpleGraph.mulCayley S = SimpleGraph.completeGraph G := by
  ext u v
  rw [← φ.map_rel_iff]
  simp [φ.injective.eq_iff]

/-- If `G` is a finite group with `Nat.card G ≥ 3` and `S` (`1 ∉ S`) has complete Cayley graph
`mulCayley S = completeGraph G`, then Player 1 has a winning strategy for `REL(G, S)`. -/
theorem hasWinningStrategyREL_completeGraph {G : Type*} [Group G] [Finite G]
    {S : Set G} (h1 : (1 : G) ∉ S) (hCard : 3 ≤ Nat.card G)
    (hComplete : SimpleGraph.mulCayley S = SimpleGraph.completeGraph G) :
    HasWinningStrategyREL S 0 := by
  classical
  have := Fintype.ofFinite G
  have h1lt : 1 < Fintype.card G := by rw [← Nat.card_eq_fintype_card]; omega
  have hne : (Finset.univ.erase (1 : G)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  obtain ⟨a, ha⟩ := hne
  have ha1 : a ≠ 1 := (Finset.mem_erase.mp ha).1
  let σ : RelatorStrategy G := fun st ↦ if st.turn = 0 then a else st.word⁻¹
  refine ⟨σ, ?_⟩
  rw [isWinningStrategyREL_iff RelatorState.isNoRepeat_initial]
  simp only [RelatorState.turn_initial, Nat.zero_mod, Fin.val_zero, ↓reduceIte,
    show σ (initialState G) = a by simp [σ]]
  have hadj₁ : (SimpleGraph.mulCayley S).Adj 1 a := by rw [hComplete]; exact ha1.symm
  have ha_leg : (initialState G).IsLegalMove S a := by
    simpa [RelatorState.isLegalMove_initial_iff] using mem_symmGenSet_of_mulCayley_adj hadj₁
  have ha_notrel : ¬ (initialState G).IsRelatorMove a := by
    simpa [RelatorState.isRelatorMove_def] using ha1
  refine ⟨ha_leg, Or.inr ?_⟩
  let st₁ := (initialState G).step a
  have hno₁ : st₁.IsNoRepeat :=
    RelatorState.isNoRepeat_step_iff.mpr ⟨ha_notrel, RelatorState.isNoRepeat_initial⟩
  rw [isWinningStrategyREL_iff hno₁]
  simp only [show st₁.turn % 2 ≠ (0 : Fin 2).val by simp [st₁], ↓reduceIte]
  intro s₂ hs₂_leg
  have hs₂_gen := (RelatorState.isLegalMove_step_iff.mp hs₂_leg).1
  have hs₂_back := (RelatorState.isLegalMove_step_iff.mp hs₂_leg).2
  have hs₂_ne : s₂ ≠ 1 := fun h ↦ by
    have hmem : (1 : G) ∈ symmGenSet S := h ▸ hs₂_gen
    simp only [mem_symmGenSet, inv_one, or_self] at hmem
    exact h1 hmem
  have has₂_ne1 : a * s₂ ≠ 1 := fun h ↦ hs₂_back (eq_inv_of_mul_eq_one_right h)
  have hs₂_notrel : ¬ st₁.IsRelatorMove s₂ := by
    simp only [st₁, RelatorState.isRelatorMove_def, RelatorState.word_step,
      RelatorState.word_initial, one_mul, RelatorState.visited_step,
      RelatorState.visited_initial, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun h ↦ hs₂_ne (mul_left_cancel (h.trans (mul_one a).symm)), has₂_ne1⟩
  refine ⟨hs₂_notrel, ?_⟩
  let st₂ := st₁.step s₂
  rw [isWinningStrategyREL_iff (RelatorState.isNoRepeat_step_iff.mpr ⟨hs₂_notrel, hno₁⟩)]
  split_ifs with hturn₂
  · rw [show σ st₂ = st₂.word⁻¹ by simp [σ, st₂, st₁]]
    have hword₂ : st₂.word = a * s₂ := by simp [st₂, st₁]
    have hs₃_gen : (a * s₂)⁻¹ ∈ symmGenSet S := by
      have hadj : (SimpleGraph.mulCayley S).Adj (a * s₂) 1 := by rw [hComplete]; exact has₂_ne1
      simpa using mem_symmGenSet_of_mulCayley_adj hadj
    have hs₃_leg : st₂.IsLegalMove S st₂.word⁻¹ := by
      rw [hword₂, RelatorState.isLegalMove_step_iff]
      refine ⟨hs₃_gen, fun heq ↦ ha1 ?_⟩
      exact mul_right_cancel ((inv_injective heq).trans (one_mul s₂).symm)
    refine ⟨hs₃_leg, Or.inl ?_⟩
    rw [RelatorState.isRelatorMove_def, mul_inv_cancel]
    exact RelatorState.one_mem_visited st₂
  · exfalso
    apply hturn₂
    simp [st₁]

private lemma completeGraph_rav_of_parity {G : Type*} [Group G] [Finite G]
    {S : Set G} (hComplete : SimpleGraph.mulCayley S = SimpleGraph.completeGraph G)
    (player : Fin 2) (hpar : ∀ st : RelatorState G, st.IsNoRepeat →
      st.turn % 2 = player.val → st.visited.length < Nat.card G) :
    HasWinningStrategyRAV S player := by
  classical
  have := Fintype.ofFinite G
  let σ : RelatorStrategy G := fun st ↦
    if h : ∃ w : G, w ∉ st.visited then st.word⁻¹ * Classical.choose h else 1
  refine hasWinningStrategyRAV_of_invariant σ RelatorState.IsNoRepeat
    RelatorState.isNoRepeat_initial (fun _ h ↦ h) ?_ ?_
  · intro st hno hturn
    have hlt : st.visited.toFinset.card < Fintype.card G := by
      rw [List.toFinset_card_of_nodup hno, ← Nat.card_eq_fintype_card]
      exact hpar st hno hturn
    have hdiff : (Finset.univ \ st.visited.toFinset).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      omega
    have hex : ∃ w : G, w ∉ st.visited := by
      obtain ⟨w, hw⟩ := hdiff
      simp only [Finset.mem_sdiff, Finset.mem_univ, List.mem_toFinset, true_and] at hw
      exact ⟨w, hw⟩
    set w := Classical.choose hex
    have hw_not : w ∉ st.visited := Classical.choose_spec hex
    rw [show σ st = st.word⁻¹ * w by simp [σ, hex, w]]
    have hadj : (SimpleGraph.mulCayley S).Adj st.word w := by
      rw [hComplete]
      exact fun h ↦ hw_not (h ▸ RelatorState.word_mem_visited st)
    have hs_leg : st.IsLegalMove S (st.word⁻¹ * w) := by
      rw [RelatorState.isLegalMove_iff]
      refine ⟨mem_symmGenSet_of_mulCayley_adj hadj, fun prev hprev heq ↦ ?_⟩
      have hmem := word_mul_inv_lastMove_mem_visited hprev
      have : w = st.word * prev⁻¹ := by simpa using congrArg (st.word * ·) heq
      exact hw_not (this ▸ hmem)
    have hs_notrel : ¬ st.IsRelatorMove (st.word⁻¹ * w) := by
      simpa [RelatorState.isRelatorMove_def] using hw_not
    exact ⟨hs_leg, hs_notrel, RelatorState.isNoRepeat_step_iff.mpr ⟨hs_notrel, hno⟩⟩
  · intro _ hno _ _ _ hnotrel
    exact RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel, hno⟩

/-- If `G` is a finite group of even order with `mulCayley S = completeGraph G`, then Player 1
wins `RAV(G, S)`. -/
theorem hasWinningStrategyRAV_completeGraph_even {G : Type*} [Group G] [Finite G]
    {S : Set G} (heven : Even (Nat.card G))
    (hComplete : SimpleGraph.mulCayley S = SimpleGraph.completeGraph G) :
    HasWinningStrategyRAV S 0 := by
  refine completeGraph_rav_of_parity hComplete 0 fun st hno hturn ↦ ?_
  have hle := RelatorState.length_visited_le_card hno
  rw [visited_length_eq_turn_add_one] at hle ⊢
  obtain ⟨k, hk⟩ := heven
  simp only [Fin.val_zero] at hturn
  omega

/-- If `G` is a finite group of odd order with `mulCayley S = completeGraph G`, then Player 2
wins `RAV(G, S)`. -/
theorem hasWinningStrategyRAV_completeGraph_odd {G : Type*} [Group G] [Finite G]
    {S : Set G} (hodd : Odd (Nat.card G))
    (hComplete : SimpleGraph.mulCayley S = SimpleGraph.completeGraph G) :
    HasWinningStrategyRAV S 1 := by
  refine completeGraph_rav_of_parity hComplete 1 fun st hno hturn ↦ ?_
  have hle := RelatorState.length_visited_le_card hno
  rw [visited_length_eq_turn_add_one] at hle ⊢
  obtain ⟨k, hk⟩ := hodd
  simp only [Fin.val_one] at hturn
  omega

/-- Combined `REL` and `RAV` results for any finite group `G` of order at least `3` with `1 ∉ S`
and `mulCayley S = completeGraph G`. -/
theorem hasWinningStrategy_completeGraph {G : Type*} [Group G] [Finite G]
    {S : Set G} (h1 : (1 : G) ∉ S) (hCard : 3 ≤ Nat.card G)
    (hComplete : SimpleGraph.mulCayley S = SimpleGraph.completeGraph G) :
    HasWinningStrategyREL S 0 ∧
      (Even (Nat.card G) → HasWinningStrategyRAV S 0) ∧
      (Odd (Nat.card G) → HasWinningStrategyRAV S 1) :=
  ⟨hasWinningStrategyREL_completeGraph h1 hCard hComplete,
   fun he ↦ hasWinningStrategyRAV_completeGraph_even he hComplete,
   fun ho ↦ hasWinningStrategyRAV_completeGraph_odd ho hComplete⟩

/-- Graph-isomorphism variant of `hasWinningStrategy_completeGraph`. -/
theorem hasWinningStrategy_completeGraph_of_iso {G V : Type*} [Group G] [Finite G]
    {S : Set G} (h1 : (1 : G) ∉ S) (hCard : 3 ≤ Nat.card G)
    (hiso : Nonempty (SimpleGraph.Iso (SimpleGraph.mulCayley S) (SimpleGraph.completeGraph V))) :
    HasWinningStrategyREL S 0 ∧
      (Even (Nat.card G) → HasWinningStrategyRAV S 0) ∧
      (Odd (Nat.card G) → HasWinningStrategyRAV S 1) := by
  obtain ⟨φ⟩ := hiso
  exact hasWinningStrategy_completeGraph h1 hCard (mulCayley_eq_completeGraph_of_iso φ)

/-- Specialization of `hasWinningStrategy_completeGraph` to `S = ({1}ᶜ : Set G)` for any finite
group `G` with `Nat.card G ≥ 3`. -/
theorem hasWinningStrategy_compl_singleton_one {G : Type*} [Group G] [Finite G]
    (hCard : 3 ≤ Nat.card G) :
    HasWinningStrategyREL ({1}ᶜ : Set G) 0 ∧
      (Even (Nat.card G) → HasWinningStrategyRAV ({1}ᶜ : Set G) 0) ∧
      (Odd (Nat.card G) → HasWinningStrategyRAV ({1}ᶜ : Set G) 1) :=
  hasWinningStrategy_completeGraph (by simp) hCard SimpleGraph.mulCayley_compl_singleton_one

end CompleteGraph

/-! ### 5. Groups with an Element of Order Two -/

section OrderTwo

private def orderTwoInv {G : Type*} [Group G] (s : G) (st : RelatorState G) : Prop :=
  st.IsNoRepeat ∧
    if st.turn % 2 = 0 then
      (∀ prev ∈ st.lastMove, prev ≠ s) ∧
      ∀ x ∈ st.visited.tail, x * s ∈ st.visited.tail
    else
      st.lastMove = some s ∧
      ∀ x ∈ st.visited, x * s ∈ st.visited

/-- If `G` is a finite group and `S : Set G` contains an element `s` of order `2`, then Player 1
has a winning strategy for `RAV(G, S)` by always choosing `s`. -/
theorem hasWinningStrategyRAV_of_mem_orderOf_eq_two {G : Type*} [Group G] [Finite G]
    {S : Set G} {s : G} (hs : s ∈ S) (hord : orderOf s = 2) :
    HasWinningStrategyRAV S 0 := by
  have hsq : s * s = 1 := by rw [← sq, ← hord, pow_orderOf_eq_one]
  have hinv_eq : s⁻¹ = s := inv_eq_of_mul_eq_one_right hsq
  have hne1 : s ≠ 1 := fun h ↦ by rw [h, orderOf_one] at hord; omega
  refine hasWinningStrategyRAV_of_invariant (fun _ ↦ s) (orderTwoInv s)
    ⟨RelatorState.isNoRepeat_initial, by simp [RelatorState.turn_initial]⟩ (fun _ h ↦ h.1) ?_ ?_
  · intro st ⟨hno, hpar⟩ hturn
    simp only [Fin.val_zero] at hturn
    simp only [hturn, ↓reduceIte] at hpar
    obtain ⟨hlast, hclosed⟩ := hpar
    have hs_leg : st.IsLegalMove S s := by
      rw [RelatorState.isLegalMove_iff]
      refine ⟨Or.inl hs, fun prev hprev hbad ↦ hlast prev hprev ?_⟩
      simpa [hinv_eq] using (congrArg (·⁻¹) hbad).symm
    have hs_notrel : ¬ st.IsRelatorMove s := by
      rw [RelatorState.isRelatorMove_def, visited_eq_word_cons_tail, List.mem_cons]
      rintro (heq | hmem)
      · exact hne1 (mul_left_cancel (heq.trans (mul_one st.word).symm))
      · have hmem2 := hclosed (st.word * s) hmem
        rw [mul_assoc, hsq, mul_one] at hmem2
        exact word_notMem_visited_tail hno hmem2
    refine ⟨hs_leg, hs_notrel, RelatorState.isNoRepeat_step_iff.mpr ⟨hs_notrel, hno⟩, ?_⟩
    simp only [show (st.step s).turn % 2 ≠ 0 by
      simp only [RelatorState.turn_step]; omega, ↓reduceIte, RelatorState.lastMove_step, true_and]
    intro x hx
    rw [RelatorState.visited_step, visited_eq_word_cons_tail, List.mem_cons, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · rw [mul_assoc, hsq, mul_one, RelatorState.visited_step]
      exact List.mem_cons_of_mem _ (RelatorState.word_mem_visited st)
    · rw [RelatorState.visited_step]; exact List.mem_cons_self
    · rw [RelatorState.visited_step, visited_eq_word_cons_tail]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hclosed x hx))
  · intro st ⟨hno, hpar⟩ hturn t ht_leg hnotrel
    simp only [Fin.val_zero] at hturn
    simp only [hturn, ↓reduceIte] at hpar
    obtain ⟨hlast, hclosed⟩ := hpar
    refine ⟨RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel, hno⟩, ?_⟩
    simp only [show (st.step t).turn % 2 = 0 by
      simp only [RelatorState.turn_step]; omega, ↓reduceIte, RelatorState.visited_step,
      List.tail_cons]
    refine ⟨fun prev hprev ↦ ?_, hclosed⟩
    rw [RelatorState.lastMove_step, Option.mem_def, Option.some.injEq] at hprev
    subst hprev
    have ht_back := (RelatorState.isLegalMove_iff.mp ht_leg).2 s (by simp [hlast])
    rwa [hinv_eq] at ht_back

/-- The canonical generators `(ofAdd 1, 1)` and `(1, ofAdd 1)` generate
`Multiplicative (ZMod n) × Multiplicative (ZMod 2)` for `n ≥ 1`. -/
theorem closure_zmod_prod_zmod_two (n : ℕ) [NeZero n] :
    Subgroup.closure
      ({(Multiplicative.ofAdd (1 : ZMod n), (1 : Multiplicative (ZMod 2))),
        ((1 : Multiplicative (ZMod n)), Multiplicative.ofAdd (1 : ZMod 2))} :
          Set (Multiplicative (ZMod n) × Multiplicative (ZMod 2))) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨a, b⟩ _
  set x : Multiplicative (ZMod n) × Multiplicative (ZMod 2) :=
    (Multiplicative.ofAdd (1 : ZMod n), (1 : Multiplicative (ZMod 2)))
  set s : Multiplicative (ZMod n) × Multiplicative (ZMod 2) :=
    ((1 : Multiplicative (ZMod n)), Multiplicative.ofAdd (1 : ZMod 2))
  have hx : x ∈ Subgroup.closure ({x, s} : Set _) := Subgroup.subset_closure (Or.inl rfl)
  have hs : s ∈ Subgroup.closure ({x, s} : Set _) := Subgroup.subset_closure (Or.inr rfl)
  have ha : (a, (1 : Multiplicative (ZMod 2))) = x ^ (Multiplicative.toAdd a).val := by
    ext
    · change a = Multiplicative.ofAdd ((Multiplicative.toAdd a).val • (1 : ZMod n))
      rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]; rfl
    · simp [x]
  have hb : ((1 : Multiplicative (ZMod n)), b) = s ^ (Multiplicative.toAdd b).val := by
    ext
    · simp [s]
    · change b = Multiplicative.ofAdd ((Multiplicative.toAdd b).val • (1 : ZMod 2))
      rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]; rfl
  have hab : (a, b) = (a, (1 : Multiplicative (ZMod 2))) * ((1 : Multiplicative (ZMod n)), b) := by
    ext <;> simp
  rw [hab, ha, hb]
  exact Subgroup.mul_mem _ (Subgroup.pow_mem _ hx _) (Subgroup.pow_mem _ hs _)

/-- Player 1 has a winning strategy for
`RAV(Multiplicative (ZMod n) × Multiplicative (ZMod 2), {(ofAdd 1, 1), (1, ofAdd 1)})`. -/
theorem hasWinningStrategyRAV_zmod_prod_zmod_two (n : ℕ) [NeZero n] :
    HasWinningStrategyRAV
      ({(Multiplicative.ofAdd (1 : ZMod n), (1 : Multiplicative (ZMod 2))),
        ((1 : Multiplicative (ZMod n)), Multiplicative.ofAdd (1 : ZMod 2))} :
          Set (Multiplicative (ZMod n) × Multiplicative (ZMod 2))) 0 := by
  let s : Multiplicative (ZMod n) × Multiplicative (ZMod 2) :=
    ((1 : Multiplicative (ZMod n)), Multiplicative.ofAdd (1 : ZMod 2))
  have hord : orderOf s = 2 := by
    rw [Prod.orderOf, orderOf_one, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
    simp
  exact hasWinningStrategyRAV_of_mem_orderOf_eq_two (Or.inr rfl) hord

/-- If `1 ∉ T`, then `1` does not lie in
`(SemidirectProduct.inl '' T) ∪ {SemidirectProduct.inr (ofAdd 1)}`. -/
theorem one_notMem_semidirectGenSet {H : Type*} [Group H]
    {φ : Multiplicative (ZMod 2) →* MulAut H} {T : Set H} (h1 : (1 : H) ∉ T) :
    (1 : H ⋊[φ] Multiplicative (ZMod 2)) ∉
      ((SemidirectProduct.inl '' T) ∪
        {SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 2))}) := by
  rintro (⟨t, ht, h⟩ | h)
  · exact h1 ((SemidirectProduct.inl_injective (h.trans SemidirectProduct.inl.map_one.symm)) ▸ ht)
  · have h' : (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd 1 := by
      simpa using (congrArg SemidirectProduct.right h).symm
    exact absurd h' (by decide)

/-- If `T` generates `H`, then `(SemidirectProduct.inl '' T) ∪ {SemidirectProduct.inr (ofAdd 1)}`
generates `H ⋊[φ] Multiplicative (ZMod 2)`. -/
theorem closure_semidirectGenSet {H : Type*} [Group H]
    {φ : Multiplicative (ZMod 2) →* MulAut H} {T : Set H} (hT : Subgroup.closure T = ⊤) :
    Subgroup.closure
      (((SemidirectProduct.inl '' T) ∪
        {SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 2))}) :
          Set (H ⋊[φ] Multiplicative (ZMod 2))) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨h, b⟩ _
  set S : Set (H ⋊[φ] Multiplicative (ZMod 2)) :=
    (SemidirectProduct.inl '' T) ∪ {SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 2))}
  have hinl : SemidirectProduct.inl h ∈ Subgroup.closure S := by
    have hle : Subgroup.closure T ≤ (Subgroup.closure S).comap SemidirectProduct.inl := by
      rw [Subgroup.closure_le]
      exact fun t ht ↦ Subgroup.subset_closure (Or.inl ⟨t, ht, rfl⟩)
    exact hle (hT ▸ Subgroup.mem_top h)
  have hinr : SemidirectProduct.inr b ∈ Subgroup.closure S := by
    fin_cases b
    · exact (Subgroup.closure S).one_mem
    · exact Subgroup.subset_closure (Or.inr rfl)
  rw [← SemidirectProduct.inl_left_mul_inr_right ⟨h, b⟩]
  exact Subgroup.mul_mem _ hinl hinr

/-- Finiteness of a semidirect product of finite groups. -/
scoped instance instFiniteSemidirectProduct {N G : Type*} [Group N] [Group G]
    {φ : G →* MulAut N} [Finite N] [Finite G] : Finite (N ⋊[φ] G) :=
  Finite.of_injective (fun x ↦ (x.left, x.right)) fun _ _ h ↦
    SemidirectProduct.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2

/-- Example 3.11: Player 1 has a winning strategy for
`RAV(H ⋊[φ] Multiplicative (ZMod 2), inl '' T ∪ {inr (ofAdd 1)})`. -/
theorem hasWinningStrategyRAV_semidirect_zmod_two {H : Type*} [Group H] [Finite H]
    (φ : Multiplicative (ZMod 2) →* MulAut H) (T : Set H) :
    HasWinningStrategyRAV
      (((SemidirectProduct.inl '' T) ∪
        {SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 2))}) :
          Set (H ⋊[φ] Multiplicative (ZMod 2))) 0 := by
  let s : H ⋊[φ] Multiplicative (ZMod 2) := SemidirectProduct.inr (Multiplicative.ofAdd 1)
  have hord : orderOf s = 2 := by
    dsimp [s]
    rw [orderOf_injective SemidirectProduct.inr SemidirectProduct.inr_injective,
      orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  exact hasWinningStrategyRAV_of_mem_orderOf_eq_two (Or.inr rfl) hord

/-- The inversion action of `Multiplicative (ZMod 2)` on a commutative group `H`, forming the
generalized dihedral group `H ⋊[generalizedDihedralAction H] Multiplicative (ZMod 2)`
(Example 3.11). -/
def generalizedDihedralAction (H : Type*) [CommGroup H] :
    Multiplicative (ZMod 2) →* MulAut H where
  toFun g := if Multiplicative.toAdd g = 0 then 1 else MulEquiv.inv H
  map_one' := rfl
  map_mul' a b := by
    fin_cases a <;> fin_cases b <;> try rfl
    ext x
    change (if ((1 : ZMod 2) + 1) = 0 then (1 : MulAut H) else MulEquiv.inv H) x =
      (MulEquiv.inv H * MulEquiv.inv H) x
    rw [ite_eq_left (by decide : ((1 : ZMod 2) + 1) = 0)]
    simp

/-- Example 3.11 (generalized dihedral specialization): Player 1 has a winning strategy for
`RAV(H ⋊[generalizedDihedralAction H] Multiplicative (ZMod 2), inl '' T ∪ {inr (ofAdd 1)})`. -/
theorem hasWinningStrategyRAV_generalizedDihedral {H : Type*} [CommGroup H] [Finite H]
    (T : Set H) :
    HasWinningStrategyRAV
      (((SemidirectProduct.inl '' T) ∪
        {SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 2))}) :
          Set (H ⋊[generalizedDihedralAction H] Multiplicative (ZMod 2))) 0 :=
  hasWinningStrategyRAV_semidirect_zmod_two (generalizedDihedralAction H) T

/-- Any generating set of the generalized dihedral group
`H ⋊[generalizedDihedralAction H] Multiplicative (ZMod 2)` containing a reflection
`⟨g, ofAdd 1⟩` yields a Player 1 winning strategy for `RAV`. -/
theorem hasWinningStrategyRAV_generalizedDihedral_of_refl_mem {H : Type*} [CommGroup H]
    [Finite H] {S : Set (H ⋊[generalizedDihedralAction H] Multiplicative (ZMod 2))} {g : H}
    (hg : (⟨g, Multiplicative.ofAdd (1 : ZMod 2)⟩ :
      H ⋊[generalizedDihedralAction H] Multiplicative (ZMod 2)) ∈ S) :
    HasWinningStrategyRAV S 0 := by
  let r : H ⋊[generalizedDihedralAction H] Multiplicative (ZMod 2) :=
    ⟨g, Multiplicative.ofAdd (1 : ZMod 2)⟩
  have hr_ne : r ≠ 1 := by
    intro h
    have hr : Multiplicative.ofAdd (1 : ZMod 2) = 1 := congrArg SemidirectProduct.right h
    exact absurd hr (by decide)
  have hr_sq : r ^ 2 = 1 := by
    rw [sq]
    apply SemidirectProduct.ext
    · change g * generalizedDihedralAction H (Multiplicative.ofAdd 1) g = 1
      change g * (if (1 : ZMod 2) = 0 then (1 : MulAut H) else MulEquiv.inv H) g = 1
      rw [ite_eq_right (by decide : (1 : ZMod 2) ≠ 0)]
      exact mul_inv_cancel g
    · change Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1
      decide
  exact hasWinningStrategyRAV_of_mem_orderOf_eq_two hg (orderOf_eq_prime hr_sq hr_ne)

/-- Every finite group `G` of even order admits a generating set `S` with `1 ∉ S` such that
Player 1 has a winning strategy for `RAV(G, S)`. -/
theorem exists_genSet_hasWinningStrategyRAV_of_even_card {G : Type*} [Group G] [Finite G]
    (hEven : Even (Nat.card G)) :
    ∃ S : Set G, (1 : G) ∉ S ∧ Subgroup.closure S = ⊤ ∧ HasWinningStrategyRAV S 0 := by
  have hdvd : 2 ∣ Nat.card G := by obtain ⟨k, hk⟩ := hEven; exact ⟨k, by omega⟩
  have hprime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨s, hs⟩ := exists_prime_orderOf_dvd_card' 2 hdvd
  have hs1 : s ≠ 1 := fun h ↦ by rw [h, orderOf_one] at hs; omega
  refine ⟨({1}ᶜ : Set G), by simp, ?_, hasWinningStrategyRAV_of_mem_orderOf_eq_two hs1 hs⟩
  rw [eq_top_iff]
  intro x _
  by_cases hx : x = 1
  · subst hx; exact (Subgroup.closure _).one_mem
  · exact Subgroup.subset_closure hx

end OrderTwo

end Papers.arxiv_2011_08915

end
