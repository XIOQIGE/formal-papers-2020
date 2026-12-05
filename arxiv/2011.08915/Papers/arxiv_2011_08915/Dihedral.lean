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

public import Papers.arxiv_2011_08915.DihedralCoxeter
public import Papers.arxiv_2011_08915.DihedralSquares

/-!
# Relator Achievement and Avoidance Games on Dihedral Groups

Formalizes Section 3 of Zachary Gates and Robert Kelvey, *Relator Games on Groups*
(`arXiv:2011.08915v2`), covering the complete classification of $\mathrm{REL}(D_n, \{r, s\})$ and
Player 1's winning strategy in $\mathrm{RAV}(D_n, \{r, s\})$ for $n \ge 3$, and re-exporting
`DihedralCoxeter` and `DihedralSquares`.

## Main declarations

* `Papers.arxiv_2011_08915.hasWinningStrategyREL_dihedral_p1_iff`,
  `Papers.arxiv_2011_08915.hasWinningStrategyREL_dihedral_p2_iff`: complete classification of
  $\mathrm{REL}(D_n, \{r, s\})$ for $n \ge 3$ (P1 wins iff $n$ is odd or $n \equiv 2 \pmod 6$).
* `Papers.arxiv_2011_08915.alwaysS`, `Papers.arxiv_2011_08915.hasWinningStrategyRAV_dihedral`:
  Player 1 always wins $\mathrm{RAV}(D_n, \{r, s\})$ for $n \ge 3$ by always choosing the
  reflection $s$.

## Source correspondence

* Theorem 3.2 (`RelatorGames.tex:279-281, 383-536`).
* Theorem 3.8 (`RelatorGames.tex:542-551`).
-/

@[expose] public section

namespace Papers.arxiv_2011_08915

/-! ### 4. Complete Classification of `REL(D_n, {r, s})` -/

section ClassificationREL

private def ParityInv (n : ℕ) (p : Fin 2) (st : RelatorState (DihedralGroup n)) : Prop :=
  st.IsNoRepeat ∧ ∃ m : ℕ, ∃ side : Bool,
    1 ≤ m ∧ m ≤ n ∧ (m + (if side then 1 else 0)) % 2 = st.turn % 2 ∧
    (side = true ∨ m ≤ n - 1) ∧ st.word = ladderVertex n m side ∧
    (if st.turn % 2 = p.val then
      (m < n ∧ (st.lastMove = some (ladderStep n side) ∨ st.lastMove = some (DihedralGroup.sr 0))) ∨
        (m = n ∧ side = true ∧ st.lastMove = some (DihedralGroup.r (-1)))
    else st.lastMove = some (ladderStep n side)) ∧
    (∀ v ∈ st.visited,
      (∃ j : ℕ, (j < m ∨ ((side = false ∨ st.lastMove = some (DihedralGroup.sr 0)) ∧ j = m)) ∧
        v = DihedralGroup.r (j : ZMod n)) ∨
      (∃ j : ℕ, 1 ≤ j ∧
        (j < m ∨ ((side = true ∨ st.lastMove = some (DihedralGroup.sr 0)) ∧ j = m)) ∧
        v = DihedralGroup.sr (-(j : ZMod n))))

private lemma parityInv_not_mem {n m : ℕ} {st : RelatorState (DihedralGroup n)} (side : Bool)
    (hm : m < n)
    (hvis : ∀ v ∈ st.visited,
      (∃ j : ℕ, (j < m ∨ ((side = false ∨ st.lastMove = some (DihedralGroup.sr 0)) ∧ j = m)) ∧
        v = DihedralGroup.r (j : ZMod n)) ∨
      (∃ j : ℕ, 1 ≤ j ∧
        (j < m ∨ ((side = true ∨ st.lastMove = some (DihedralGroup.sr 0)) ∧ j = m)) ∧
        v = DihedralGroup.sr (-(j : ZMod n)))) :
    (∀ a, m ≤ a → a < n →
      ((side = true ∧ st.lastMove ≠ some (DihedralGroup.sr 0)) ∨ m < a) →
      DihedralGroup.r (a : ZMod n) ∉ st.visited) ∧
    (∀ a, 1 ≤ a → m ≤ a → a < n →
      ((side = false ∧ st.lastMove ≠ some (DihedralGroup.sr 0)) ∨ m < a) →
      DihedralGroup.sr (-(a : ZMod n)) ∉ st.visited) := by
  refine ⟨fun a ha1 han ha2 hmem ↦ ?_, fun a ha0 ha1 han ha2 hmem ↦ ?_⟩
  · rcases hvis _ hmem with ⟨j, hj, heq⟩ | ⟨j, _, _, heq⟩
    · have hjlt : j < n := by rcases hj with h | ⟨_, rfl⟩ <;> omega
      rw [DihedralGroup.r.injEq, natCast_zmod_injOn han hjlt] at heq
      by_cases hlm : st.lastMove = some (DihedralGroup.sr 0) <;>
        cases side <;> simp [hlm] at hj ha2 <;> omega
    · cases heq
  · rcases hvis _ hmem with ⟨j, _, heq⟩ | ⟨j, _, hj, heq⟩
    · cases heq
    · have hjlt : j < n := by rcases hj with h | ⟨_, rfl⟩ <;> omega
      rw [DihedralGroup.sr.injEq, neg_inj, natCast_zmod_injOn han hjlt] at heq
      by_cases hlm : st.lastMove = some (DihedralGroup.sr 0) <;>
        cases side <;> simp [hlm] at hj ha2 <;> omega

private lemma canForceREL_parity_of_r_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (p : Fin 2)
    (hp : (n - 1) % 2 = p.val) :
    CanForceREL (dihedralGenSet n) p (fun _ ↦ False)
      ((initialState (DihedralGroup n)).step (DihedralGroup.r 1)) := by
  have h1ne : (DihedralGroup.r 1 : DihedralGroup n) ≠ 1 := by
    intro h
    have heq : ((1 : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by
      simpa [DihedralGroup.one_def] using DihedralGroup.r.inj h
    rw [natCast_zmod_injOn (by omega) (by omega)] at heq; omega
  have hinit_no : ((initialState (DihedralGroup n)).step (DihedralGroup.r 1)).IsNoRepeat := by
    rw [RelatorState.isNoRepeat_step_iff]
    exact ⟨by simp [RelatorState.isRelatorMove_def, h1ne], RelatorState.isNoRepeat_initial⟩
  refine canForceREL_of_invariant (ParityInv n p) (fun _ h ↦ h.1) ?_ ?_ ?_
  · intro st ⟨hno, m, side, hm1, hmn, hpar, hside_lt, hword, hlast, hvis⟩ hturn
    simp only [hturn, ↓reduceIte] at hlast
    have hm_ne_p : m < n → side = true → m ≠ n - 1 := by
      intro hlt hs hmeq; subst hmeq; simp [hs] at hpar; omega
    rcases hlast with ⟨hmlt, hlast_or⟩ | ⟨hmeq, rfl, hlast_eq⟩
    · have hleg_step : st.IsLegalMove (dihedralGenSet n) (ladderStep n side) := by
        rcases hlast_or with hl | hl
        · rw [dihedral_legal_of_last_ladderStep hn side hl]; exact Or.inl rfl
        · rw [dihedral_legal_of_last_sr_zero_ladder side hl]; exact Or.inl rfl
      refine ⟨ladderStep n side, hleg_step, ?_⟩
      by_cases hwin : side = false ∧ m = n - 1
      · left
        rcases hwin with ⟨rfl, rfl⟩
        rw [RelatorState.isRelatorMove_def, hword]
        have hmul : ladderVertex n (n - 1) false * ladderStep n false = 1 := by
          rw [ladderVertex_mul_step, show n - 1 + 1 = n by omega, DihedralGroup.one_def]
          simp [ladderVertex_def]
        rw [hmul]
        exact RelatorState.one_mem_visited st
      · right
        have hm1lt : m + 1 < n := by
          rcases side
          · simp at hwin; omega
          · have := hm_ne_p hmlt rfl; omega
        have hnv := parityInv_not_mem side hmlt hvis
        have hnotrel : ¬ st.IsRelatorMove (ladderStep n side) := by
          rw [RelatorState.isRelatorMove_def, hword, ladderVertex_mul_step]
          cases side
          · exact hnv.1 (m + 1) (by omega) hm1lt (Or.inr (by omega))
          · exact hnv.2 (m + 1) (by omega) (by omega) hm1lt (Or.inr (by omega))
        refine ⟨RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel, hno⟩, m + 1, side,
          by omega, by omega, ?_, ?_, by simp [hword, ladderVertex_mul_step], ?_, ?_⟩
        · simp only [RelatorState.turn_step]; omega
        · cases side
          · right; omega
          · left; rfl
        · split_ifs with h
          · exfalso; simp only [RelatorState.turn_step] at h; omega
          · rfl
        · intro v hv
          simp only [RelatorState.visited_step, hword, ladderVertex_mul_step, List.mem_cons] at hv
          rcases hv with rfl | hvst
          · cases side
            · exact Or.inl ⟨m + 1, Or.inr ⟨Or.inl rfl, rfl⟩, rfl⟩
            · exact Or.inr ⟨m + 1, by omega, Or.inr ⟨Or.inl rfl, rfl⟩, rfl⟩
          · rcases hvis v hvst with ⟨j, hj, heq⟩ | ⟨j, hj1, hj, heq⟩
            · exact Or.inl ⟨j, Or.inl (by rcases hj with h | ⟨_, rfl⟩ <;> omega), heq⟩
            · exact Or.inr ⟨j, hj1, Or.inl (by rcases hj with h | ⟨_, rfl⟩ <;> omega), heq⟩
    · have hleg_s : st.IsLegalMove (dihedralGenSet n) (DihedralGroup.sr 0) := by
        rw [dihedral_legal_of_last_r_neg_one hn hlast_eq]; exact Or.inr rfl
      refine ⟨DihedralGroup.sr 0, hleg_s, Or.inl ?_⟩
      rw [RelatorState.isRelatorMove_def, hword, hmeq, ladderVertex_mul_sr_zero]
      simp only [ladderVertex_def, Bool.not_true, ZMod.natCast_self]
      rw [← DihedralGroup.one_def]
      exact RelatorState.one_mem_visited st
  · intro st ⟨hno, m, side, hm1, hmn, hpar, hside_lt, hword, hlast, hvis⟩ hturn s hs_leg
    simp only [hturn, ↓reduceIte] at hlast
    have hmlt : m < n := by
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · rcases hside_lt with rfl | hle
        · simp at hpar; exfalso; exact hturn (by omega)
        · omega
      · exact hlt
    have hlast_ne : st.lastMove ≠ some (DihedralGroup.sr 0) := by
      rw [hlast]; intro h; cases side <;> simp [ladderStep_def] at h
    have hnv := parityInv_not_mem side hmlt hvis
    rw [dihedral_legal_of_last_ladderStep hn side hlast] at hs_leg
    rcases hs_leg with rfl | rfl
    · have hm1lt : side = true ∨ m + 1 < n := by
        cases side
        · simp at hpar; right; omega
        · left; rfl
      have hnotrel : ¬ st.IsRelatorMove (ladderStep n side) := by
        rw [RelatorState.isRelatorMove_def, hword, ladderVertex_mul_step]
        cases side
        · have hm1_lt_n : m + 1 < n := hm1lt.resolve_left Bool.false_ne_true
          exact hnv.1 (m + 1) (by omega) hm1_lt_n (Or.inr (by omega))
        · rcases eq_or_lt_of_le hmn with h | hlt
          · omega
          · rcases eq_or_lt_of_le (show m + 1 ≤ n by omega) with hm1eq | hm1lt'
            · simp only [ladderVertex_def, hm1eq, ZMod.natCast_self, neg_zero]
              intro hmem
              rcases hvis _ hmem with ⟨_, _, heq⟩ | ⟨j, hj1, hj, heq⟩
              · cases heq
              · simp only [↓reduceIte] at heq
                rw [DihedralGroup.sr.injEq, eq_comm, neg_eq_zero] at heq
                have hjlt : j < n := by rcases hj with h | ⟨_, rfl⟩ <;> omega
                have heq' : ((j : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by simpa using heq
                rw [natCast_zmod_injOn hjlt (by omega)] at heq'
                omega
            · exact hnv.2 (m + 1) (by omega) (by omega) hm1lt' (Or.inr (by omega))
      refine ⟨hnotrel, RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel, hno⟩, m + 1, side,
        by omega, by omega, ?_, ?_, by simp [hword, ladderVertex_mul_step], ?_, ?_⟩
      · simp only [RelatorState.turn_step]; omega
      · cases side
        · right
          rcases hm1lt with h | h
          · cases h
          · omega
        · left; rfl
      · split_ifs with h
        · by_cases hm1eq : m + 1 = n
          · have hs_t : side = true := by
              rcases hm1lt with h' | h'
              · exact h'
              · omega
            subst hs_t; exact Or.inr ⟨hm1eq, rfl, rfl⟩
          · exact Or.inl ⟨by omega, Or.inl rfl⟩
        · exfalso; simp only [RelatorState.turn_step] at h; omega
      · intro v hv
        simp only [RelatorState.visited_step, hword, ladderVertex_mul_step, List.mem_cons] at hv
        rcases hv with rfl | hvst
        · cases side
          · exact Or.inl ⟨m + 1, Or.inr ⟨Or.inl rfl, rfl⟩, rfl⟩
          · exact Or.inr ⟨m + 1, by omega, Or.inr ⟨Or.inl rfl, rfl⟩, rfl⟩
        · rcases hvis v hvst with ⟨j, hj, heq⟩ | ⟨j, hj1, hj, heq⟩
          · exact Or.inl ⟨j, Or.inl (by rcases hj with h | ⟨_, rfl⟩ <;> omega), heq⟩
          · exact Or.inr ⟨j, hj1, Or.inl (by rcases hj with h | ⟨_, rfl⟩ <;> omega), heq⟩
    · have hnotrel : ¬ st.IsRelatorMove (DihedralGroup.sr 0) := by
        rw [RelatorState.isRelatorMove_def, hword, ladderVertex_mul_sr_zero]
        cases side
        · exact hnv.2 m hm1 (by omega) hmlt (Or.inl ⟨rfl, hlast_ne⟩)
        · exact hnv.1 m (by omega) hmlt (Or.inl ⟨rfl, hlast_ne⟩)
      refine ⟨hnotrel, RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel, hno⟩, m, !side,
        hm1, by omega, ?_, ?_, by simp [hword, ladderVertex_mul_sr_zero], ?_, ?_⟩
      · cases side <;> simp [RelatorState.turn_step] at hpar ⊢ <;> omega
      · cases side
        · left; rfl
        · right; omega
      · split_ifs with h
        · exact Or.inl ⟨hmlt, Or.inr rfl⟩
        · exfalso; simp only [RelatorState.turn_step] at h; omega
      · intro v hv
        simp only [RelatorState.visited_step, hword, ladderVertex_mul_sr_zero, List.mem_cons] at hv
        rcases hv with rfl | hvst
        · cases side
          · exact Or.inr ⟨m, hm1, Or.inr ⟨Or.inl rfl, rfl⟩, rfl⟩
          · exact Or.inl ⟨m, Or.inr ⟨Or.inl rfl, rfl⟩, rfl⟩
        · rcases hvis v hvst with ⟨j, hj, heq⟩ | ⟨j, hj1, hj, heq⟩
          · refine Or.inl ⟨j, ?_, heq⟩
            rcases hj with h | ⟨_, rfl⟩
            · exact Or.inl h
            · exact Or.inr ⟨Or.inr rfl, rfl⟩
          · refine Or.inr ⟨j, hj1, ?_, heq⟩
            rcases hj with h | ⟨_, rfl⟩
            · exact Or.inl h
            · exact Or.inr ⟨Or.inr rfl, rfl⟩
  · refine ⟨hinit_no, 1, false, le_rfl, by omega, by simp, Or.inr (by omega),
      by simp [ladderVertex_def], ?_, ?_⟩
    · split_ifs
      · exact Or.inl ⟨by omega, Or.inl rfl⟩
      · rfl
    · intro v hv
      simp only [RelatorState.visited_step, RelatorState.word_initial, one_mul,
        RelatorState.visited_initial, List.mem_cons, List.mem_nil_iff, or_false] at hv
      rcases hv with rfl | rfl
      · exact Or.inl ⟨1, Or.inr ⟨Or.inl rfl, rfl⟩, by simp⟩
      · exact Or.inl ⟨0, Or.inl (by omega), by rw [DihedralGroup.one_def, Nat.cast_zero]⟩

private lemma hasWinningStrategyREL_dihedral_of_odd {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hodd : Odd n) : HasWinningStrategyREL (dihedralGenSet n) 0 := by
  have hp : (n - 1) % 2 = (0 : Fin 2).val := by
    rcases hodd with ⟨k, rfl⟩
    rw [Nat.add_sub_cancel]
    simp
  have hc := canForceREL_to_currentWinsREL (canForceREL_parity_of_r_one hn 0 hp)
  simp only [RelatorState.turn_step, RelatorState.turn_initial, Nat.zero_add,
    show 1 % 2 ≠ (0 : Fin 2).val by decide, ↓reduceIte] at hc
  rw [hasWinningStrategyREL_p1_iff, currentWinsREL_iff RelatorState.isNoRepeat_initial]
  exact ⟨DihedralGroup.r 1, by simp [RelatorState.isLegalMove_initial_iff], Or.inr hc⟩

private lemma not_currentWinsREL_even_of_r_one {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    (heven : Even n) :
    currentWinsREL (dihedralGenSet n)
      ((initialState (DihedralGroup n)).step (DihedralGroup.r 1)) := by
  have hp : (n - 1) % 2 = (1 : Fin 2).val := by
    rcases heven with ⟨k, rfl⟩
    omega
  have hc := canForceREL_to_currentWinsREL (canForceREL_parity_of_r_one (by omega) 1 hp)
  simpa using hc

private lemma not_currentWinsREL_even_of_r_neg_one {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    (heven : Even n) :
    currentWinsREL (dihedralGenSet n)
      ((initialState (DihedralGroup n)).step (DihedralGroup.r (-1))) := by
  have hm : mapState (flipRot n) ((initialState (DihedralGroup n)).step (DihedralGroup.r 1)) =
      (initialState (DihedralGroup n)).step (DihedralGroup.r (-1)) := by
    rw [mapState_step]
    have h0 : mapState (flipRot n) (initialState (DihedralGroup n)) =
        initialState (DihedralGroup n) := by
      ext; simp [mapState_moves]
    rw [h0, flipRot_r]
  rw [← hm, currentWinsREL_mapState_iff (flipRot n) flipRot_mem_symmGenSet]
  · exact not_currentWinsREL_even_of_r_one hn heven
  · rw [RelatorState.isNoRepeat_step_iff]
    refine ⟨?_, RelatorState.isNoRepeat_initial⟩
    simp only [RelatorState.isRelatorMove_def, RelatorState.word_initial, one_mul,
      RelatorState.visited_initial, List.mem_singleton]
    intro h
    have heq : ((1 : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by
      simpa [DihedralGroup.one_def] using DihedralGroup.r.inj h
    rw [natCast_zmod_injOn (by omega) (by omega)] at heq; omega

private lemma canForceREL_endgame {n : ℕ} [NeZero n] (hn : 4 ≤ n) (player : Fin 2)
    (side : Bool) {st : RelatorState (DihedralGroup n)}
    (hturn : st.turn % 2 ≠ player.val)
    (hinv : LadderInv n (n - 3) side st)
    (htarget : ladderVertex n n (!side) ∈ st.visited) :
    CanForceREL (dihedralGenSet n) player (fun _ ↦ False) st := by
  have hn3 : 3 ≤ n := by omega
  rcases hinv with ⟨hno, hword, hlast, _, hvis, hunvis, _⟩
  have hn32 : n - 3 + 1 = n - 2 := by omega
  have hn21 : n - 2 + 1 = n - 1 := by omega
  have hn10 : n - 1 + 1 = n := by omega
  have hn23 : n - 2 - 1 = n - 3 := by omega
  refine canForceREL_step_opp hno hturn fun s1 hs1 ↦ ?_
  rw [dihedral_legal_of_last_ladderStep hn3 side hlast] at hs1
  rcases hs1 with rfl | rfl
  · have hrel1 : ¬ st.IsRelatorMove (ladderStep n side) := by
      rw [RelatorState.isRelatorMove_def, hword, ladderVertex_mul_step, hn32]
      exact not_mem_ladderVertex_of_bound (by omega) (by omega) side hvis
    have hno1 := RelatorState.isNoRepeat_step_iff.mpr ⟨hrel1, hno⟩
    have hleg_s : (st.step (ladderStep n side)).IsLegalMove (dihedralGenSet n)
        (DihedralGroup.sr 0) := by
      rw [dihedral_legal_of_last_ladderStep hn3 side rfl]; exact Or.inr rfl
    have hrel2 : ¬ (st.step (ladderStep n side)).IsRelatorMove (DihedralGroup.sr 0) := by
      rw [RelatorState.isRelatorMove_def, RelatorState.word_step, hword,
        ladderVertex_mul_step, hn32,
        ladderVertex_mul_sr_zero, RelatorState.visited_step, hword, ladderVertex_mul_step, hn32]
      simp only [List.mem_cons]
      rintro (h | h)
      · exact ladderVertex_ne_opp n (n - 2) (n - 2) side h.symm
      · exact not_mem_ladderVertex_of_bound (by omega) (by omega) (!side) hvis h
    set st2 := (st.step (ladderStep n side)).step (DihedralGroup.sr 0)
    have hno2 := RelatorState.isNoRepeat_step_iff.mpr ⟨hrel2, hno1⟩
    have hword2 : st2.word = ladderVertex n (n - 2) (!side) := by
      dsimp only [st2]
      simp only [RelatorState.word_step, hword, ladderVertex_mul_step, hn32,
        ladderVertex_mul_sr_zero]
    refine ⟨hrel1, canForceREL_step_player hno1 (by simp only [RelatorState.turn_step]; omega)
      hleg_s (Or.inr ?_)⟩
    refine canForceREL_step_opp hno2 (by simp only [RelatorState.turn_step]; omega)
      fun s2 hs2 ↦ ?_
    rw [dihedral_legal_of_last_sr_zero_ladder side rfl] at hs2
    rcases hs2 with rfl | rfl
    · have hrel3 : ¬ st2.IsRelatorMove (ladderStep n side) := by
        rw [RelatorState.isRelatorMove_def, hword2, ladderVertex_mul_step_opp' (by omega), hn23]
        dsimp only [st2]
        simp only [RelatorState.visited_step, RelatorState.word_step, hword,
          ladderVertex_mul_step, hn32, ladderVertex_mul_sr_zero, List.mem_cons]
        rintro (h | h | h)
        · exact absurd (ladderVertex_inj_eq h (by omega) (by omega)) (by omega)
        · exact ladderVertex_ne_opp' n (n - 3) (n - 2) side h
        · exact hunvis h
      set st3 := st2.step (ladderStep n side)
      have hleg3 : st3.IsLegalMove (dihedralGenSet n) (DihedralGroup.sr 0) := by
        rw [dihedral_legal_of_last_ladderStep hn3 side rfl]; exact Or.inr rfl
      refine ⟨hrel3, canForceREL_step_player (RelatorState.isNoRepeat_step_iff.mpr ⟨hrel3, hno2⟩)
        (by dsimp only [st3, st2]; simp only [RelatorState.turn_step]; omega) hleg3 (Or.inl ?_)⟩
      dsimp only [st3]
      rw [RelatorState.isRelatorMove_def, RelatorState.word_step, hword2,
        ladderVertex_mul_step_opp' (by omega), hn23, ladderVertex_mul_sr_zero', ← hword]
      dsimp only [st2]
      rw [RelatorState.visited_step, List.mem_cons]; right
      rw [RelatorState.visited_step, List.mem_cons]; right
      rw [RelatorState.visited_step, List.mem_cons]; right
      exact RelatorState.word_mem_visited st
    · have hrel3 : ¬ st2.IsRelatorMove (ladderStep n (!side)) := by
        rw [RelatorState.isRelatorMove_def, hword2, ladderVertex_mul_step, hn21]
        dsimp only [st2]
        simp only [RelatorState.visited_step, RelatorState.word_step, hword,
          ladderVertex_mul_step, hn32, ladderVertex_mul_sr_zero, List.mem_cons]
        rintro (h | h | h)
        · exact absurd (ladderVertex_inj_eq h (by omega) (by omega)) (by omega)
        · exact ladderVertex_ne_opp' n (n - 1) (n - 2) side h
        · exact not_mem_ladderVertex_of_bound (by omega) (by omega) (!side) hvis h
      set st3 := st2.step (ladderStep n (!side))
      have hleg3 : st3.IsLegalMove (dihedralGenSet n) (ladderStep n (!side)) := by
        rw [dihedral_legal_of_last_ladderStep hn3 (!side) rfl]; exact Or.inl rfl
      refine ⟨hrel3, canForceREL_step_player (RelatorState.isNoRepeat_step_iff.mpr ⟨hrel3, hno2⟩)
        (by dsimp only [st3, st2]; simp only [RelatorState.turn_step]; omega) hleg3 (Or.inl ?_)⟩
      dsimp only [st3]
      rw [RelatorState.isRelatorMove_def, RelatorState.word_step, hword2,
        ladderVertex_mul_step, hn21,
        ladderVertex_mul_step, hn10]
      dsimp only [st2]
      rw [RelatorState.visited_step, List.mem_cons]; right
      rw [RelatorState.visited_step, List.mem_cons]; right
      rw [RelatorState.visited_step, List.mem_cons]; right
      exact htarget
  · have hrel1 : ¬ st.IsRelatorMove (DihedralGroup.sr 0) := by
      rw [RelatorState.isRelatorMove_def, hword, ladderVertex_mul_sr_zero]; exact hunvis
    have hno1 := RelatorState.isNoRepeat_step_iff.mpr ⟨hrel1, hno⟩
    have hleg_r : (st.step (DihedralGroup.sr 0)).IsLegalMove (dihedralGenSet n)
        (ladderStep n (!side)) := by
      rw [dihedral_legal_of_last_sr_zero_ladder side rfl]; exact Or.inr rfl
    have hrel2 : ¬ (st.step (DihedralGroup.sr 0)).IsRelatorMove (ladderStep n (!side)) := by
      rw [RelatorState.isRelatorMove_def, RelatorState.word_step, hword, ladderVertex_mul_sr_zero,
        ladderVertex_mul_step, hn32, RelatorState.visited_step, hword, ladderVertex_mul_sr_zero]
      simp only [List.mem_cons]
      rintro (h | h)
      · exact absurd (ladderVertex_inj_eq h (by omega) (by omega)) (by omega)
      · exact not_mem_ladderVertex_of_bound (by omega) (by omega) (!side) hvis h
    set st2 := (st.step (DihedralGroup.sr 0)).step (ladderStep n (!side))
    have hno2 := RelatorState.isNoRepeat_step_iff.mpr ⟨hrel2, hno1⟩
    have hword2 : st2.word = ladderVertex n (n - 2) (!side) := by
      dsimp only [st2]
      simp only [RelatorState.word_step, hword, ladderVertex_mul_sr_zero,
        ladderVertex_mul_step, hn32]
    refine ⟨hrel1, canForceREL_step_player hno1 (by simp only [RelatorState.turn_step]; omega)
      hleg_r (Or.inr ?_)⟩
    refine canForceREL_step_opp hno2 (by simp only [RelatorState.turn_step]; omega)
      fun s2 hs2 ↦ ?_
    rw [dihedral_legal_of_last_ladderStep hn3 (!side) rfl] at hs2
    rcases hs2 with rfl | rfl
    · have hrel3 : ¬ st2.IsRelatorMove (ladderStep n (!side)) := by
        rw [RelatorState.isRelatorMove_def, hword2, ladderVertex_mul_step, hn21]
        dsimp only [st2]
        simp only [RelatorState.visited_step, RelatorState.word_step, hword,
          ladderVertex_mul_sr_zero, ladderVertex_mul_step, hn32, List.mem_cons]
        rintro (h | h | h)
        · exact absurd (ladderVertex_inj_eq h (by omega) (by omega)) (by omega)
        · exact absurd (ladderVertex_inj_eq h (by omega) (by omega)) (by omega)
        · exact not_mem_ladderVertex_of_bound (by omega) (by omega) (!side) hvis h
      set st3 := st2.step (ladderStep n (!side))
      have hleg3 : st3.IsLegalMove (dihedralGenSet n) (ladderStep n (!side)) := by
        rw [dihedral_legal_of_last_ladderStep hn3 (!side) rfl]; exact Or.inl rfl
      refine ⟨hrel3, canForceREL_step_player (RelatorState.isNoRepeat_step_iff.mpr ⟨hrel3, hno2⟩)
        (by dsimp only [st3, st2]; simp only [RelatorState.turn_step]; omega) hleg3 (Or.inl ?_)⟩
      dsimp only [st3]
      rw [RelatorState.isRelatorMove_def, RelatorState.word_step, hword2,
        ladderVertex_mul_step, hn21,
        ladderVertex_mul_step, hn10]
      dsimp only [st2]
      rw [RelatorState.visited_step, List.mem_cons]; right
      rw [RelatorState.visited_step, List.mem_cons]; right
      rw [RelatorState.visited_step, List.mem_cons]; right
      exact htarget
    · have hrel3 : ¬ st2.IsRelatorMove (DihedralGroup.sr 0) := by
        rw [RelatorState.isRelatorMove_def, hword2, ladderVertex_mul_sr_zero']
        dsimp only [st2]
        simp only [RelatorState.visited_step, RelatorState.word_step, hword,
          ladderVertex_mul_sr_zero, ladderVertex_mul_step, hn32, List.mem_cons]
        rintro (h | h | h)
        · exact ladderVertex_ne_opp n (n - 2) (n - 2) side h
        · exact ladderVertex_ne_opp n (n - 2) (n - 3) side h
        · exact not_mem_ladderVertex_of_bound (by omega) (by omega) side hvis h
      set st3 := st2.step (DihedralGroup.sr 0)
      have hleg3 : st3.IsLegalMove (dihedralGenSet n) (ladderStep n (!side)) := by
        rw [dihedral_legal_of_last_sr_zero_ladder side rfl]; exact Or.inr rfl
      refine ⟨hrel3, canForceREL_step_player (RelatorState.isNoRepeat_step_iff.mpr ⟨hrel3, hno2⟩)
        (by dsimp only [st3, st2]; simp only [RelatorState.turn_step]; omega) hleg3 (Or.inl ?_)⟩
      dsimp only [st3]
      rw [RelatorState.isRelatorMove_def, RelatorState.word_step, hword2, ladderVertex_mul_sr_zero',
        ladderVertex_mul_step_opp (by omega), hn23, ← hword]
      dsimp only [st2]
      rw [RelatorState.visited_step, List.mem_cons]; right
      rw [RelatorState.visited_step, List.mem_cons]; right
      rw [RelatorState.visited_step, List.mem_cons]; right
      exact RelatorState.word_mem_visited st

private lemma ladder_reach {n : ℕ} [NeZero n] (hn : 4 ≤ n) (player : Fin 2)
    (steps m : ℕ) (side : Bool) (hm1 : 1 ≤ m) (hbound : m + 3 * steps = n - 3)
    {st : RelatorState (DihedralGroup n)}
    (hturn : st.turn % 2 ≠ player.val) (hinv : LadderInv n m side st) :
    CanForceREL (dihedralGenSet n) player
      (fun st' ↦ LadderInv n (n - 3) (xor side (decide (steps % 2 = 1))) st' ∧
        st'.turn % 2 ≠ player.val ∧ ∀ x ∈ st.visited, x ∈ st'.visited) st := by
  induction steps generalizing m side st with
  | zero =>
    have hmeq : m = n - 3 := by omega
    subst hmeq
    exact canForceREL_here hinv.1 ⟨by simpa using hinv, hturn, fun _ h ↦ h⟩
  | succ d ih =>
    have hstep := three_forward_one_over_aux (k := m + 4) (by omega) (by omega) player side hturn
      (by simpa [show m + 4 - 4 = m by omega] using hinv) (Or.inl (by omega))
    simp only [show m + 4 - 1 = m + 3 by omega] at hstep
    refine canForceREL_trans hstep fun st1 ⟨hinv1, hturn1, hsub1⟩ ↦ ?_
    have hnext := ih (m + 3) (!side) (by omega) (by omega) hturn1 hinv1
    have h1 : (d + 1) % 2 = 1 ↔ d % 2 ≠ 1 := by omega
    have hxor : xor (!side) (decide (d % 2 = 1)) = xor side (decide ((d + 1) % 2 = 1)) := by
      cases side <;> by_cases hd : d % 2 = 1 <;> simp [hd, h1]
    rw [hxor] at hnext
    exact canForceREL_trans hnext fun st2 ⟨hinv2, hturn2, hsub2⟩ ↦
      canForceREL_here hinv2.1 ⟨hinv2, hturn2, fun x hx ↦ hsub2 x (hsub1 x hx)⟩

private lemma ladderInv_st2_init {n : ℕ} (hn : 4 ≤ n) :
    let st1 := (initialState (DihedralGroup n)).step (DihedralGroup.sr 0)
    let st2 := st1.step (DihedralGroup.r (-1))
    LadderInv n 1 true st2 ∧ st2.turn = 2 := by
  intro st1 st2
  have h1s : (DihedralGroup.sr 0 : DihedralGroup n) ≠ 1 := by
    rw [DihedralGroup.one_def]; intro h; cases h
  have hrel1 : ¬ (initialState (DihedralGroup n)).IsRelatorMove (DihedralGroup.sr 0) := by
    simp [RelatorState.isRelatorMove_def, h1s]
  have hno1 := RelatorState.isNoRepeat_step_iff.mpr ⟨hrel1, RelatorState.isNoRepeat_initial⟩
  have hleg1 : st1.IsLegalMove (dihedralGenSet n) (DihedralGroup.r (-1)) := by
    rw [dihedral_legal_of_last_sr_zero rfl]; exact Or.inr rfl
  have h0_ne : ∀ b : ℕ, 1 ≤ b → b ≤ 2 → ((0 : ℕ) : ZMod n) ≠ (b : ZMod n) := by
    intro b hb1 hb2 h
    rw [natCast_zmod_injOn (by omega) (by omega)] at h
    omega
  have hrel2 : ¬ st1.IsRelatorMove (DihedralGroup.r (-1)) := by
    dsimp only [st1]
    simp only [RelatorState.isRelatorMove_def, RelatorState.word_step, RelatorState.word_initial,
      one_mul, DihedralGroup.sr_mul_r, RelatorState.visited_step,
      RelatorState.visited_initial, List.mem_cons, List.mem_nil_iff, or_false]
    rintro (h | h)
    · rw [DihedralGroup.sr.injEq, zero_add, neg_eq_zero] at h
      exact h0_ne 1 le_rfl (by omega) (by simpa using h.symm)
    · rw [DihedralGroup.one_def] at h; cases h
  have hr_ne : ∀ b : ℕ, 1 ≤ b → b ≤ 2 →
      (DihedralGroup.r (0 : ZMod n) : DihedralGroup n) ≠ DihedralGroup.r (b : ZMod n) :=
    fun b hb1 hb2 h ↦ h0_ne b hb1 hb2 (by simpa using DihedralGroup.r.inj h)
  have hsr_ne : ∀ b : ℕ, 1 ≤ b → b ≤ 2 →
      (DihedralGroup.sr (0 : ZMod n) : DihedralGroup n) ≠ DihedralGroup.sr (-(b : ZMod n)) :=
    fun b hb1 hb2 h ↦ h0_ne b hb1 hb2
      (by have h' := congrArg Neg.neg (DihedralGroup.sr.inj h); simpa using h')
  refine ⟨⟨RelatorState.isNoRepeat_step_iff.mpr ⟨hrel2, hno1⟩, ?_, rfl, ?_, ?_, ?_, ?_⟩, rfl⟩
  · dsimp only [st2, st1]; simp [ladderVertex_def]
  · refine ⟨st1, DihedralGroup.r (-1), rfl, hleg1, rfl,
      Or.inr (Or.inl (by dsimp only [st2, st1]; simp)), ?_⟩
    · intro e he
      dsimp only [st1] at he
      simp only [traversedEdges_step, traversedEdges_initial, RelatorState.word_initial, one_mul,
        List.mem_cons, List.not_mem_nil, or_false] at he
      subst he
      intro he2
      rw [DihedralGroup.one_def] at he2
      simp only [mem_squareEdges, Sym2.eq_iff, or_assoc] at he2
      rcases he2 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩
      all_goals first
        | cases h
        | exact absurd h (hr_ne 1 le_rfl (by omega))
        | exact absurd h (hr_ne 2 (by omega) le_rfl)
        | exact absurd h (hsr_ne 1 le_rfl (by omega))
  · intro v hv
    dsimp only [st2, st1] at hv
    simp only [RelatorState.visited_step, RelatorState.word_initial, one_mul,
      RelatorState.visited_initial, List.mem_cons, List.mem_nil_iff, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact Or.inr ⟨1, le_rfl, by simp⟩
    · exact Or.inr ⟨0, by omega, by simp⟩
    · exact Or.inl ⟨0, by omega, by rw [DihedralGroup.one_def, Nat.cast_zero]⟩
  · dsimp only [st2, st1]
    simp only [Bool.not_true, ladderVertex_def, RelatorState.visited_step,
      RelatorState.word_initial,
      one_mul, RelatorState.visited_initial, List.mem_cons, List.mem_nil_iff, or_false]
    rintro (h | h | h)
    · cases h
    · cases h
    · rw [DihedralGroup.one_def] at h
      exact absurd h.symm (hr_ne 1 le_rfl (by omega))
  · intro e he
    dsimp only [st2, st1] at he
    simp only [traversedEdges_step, traversedEdges_initial, RelatorState.word_initial, one_mul,
      List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨1, le_rfl, by omega, by simp [squareEdges_def]⟩
    · exact ⟨1, le_rfl, by omega, by rw [DihedralGroup.one_def]; simp [squareEdges_def]⟩

private lemma ladderInv_st3_init {n : ℕ} (hn : 6 ≤ n) :
    let st1 := (initialState (DihedralGroup n)).step (DihedralGroup.sr 0)
    let st2 := st1.step (DihedralGroup.r (-1))
    let st3 := st2.step (DihedralGroup.r (-1))
    LadderInv n 2 true st3 ∧ st3.turn = 3 ∧
      DihedralGroup.sr 0 ∈ st3.visited ∧
      (∀ e ∈ traversedEdges st3, ∃ i, 1 ≤ i ∧ i ≤ 2 ∧ e ∈ squareEdges n i) := by
  intro st1 st2 st3
  have ⟨⟨hno2, hword2, _, _, hvis2, _, _⟩, _⟩ := ladderInv_st2_init (by omega : 4 ≤ n)
  have hnv2 := not_mem_ladderVertex_of_bound (by omega : 1 < 2) (by omega) true hvis2
  have hrel3 : ¬ st2.IsRelatorMove (DihedralGroup.r (-1)) := by
    rw [RelatorState.isRelatorMove_def, hword2, ladderVertex_mul_r_neg_one]; exact hnv2
  have hno3 := RelatorState.isNoRepeat_step_iff.mpr ⟨hrel3, hno2⟩
  have hleg3 : st2.IsLegalMove (dihedralGenSet n) (DihedralGroup.r (-1)) := by
    rw [dihedral_legal_of_last_r_neg_one (by omega) rfl]; exact Or.inl rfl
  have hedges2_strict : ∀ e ∈ traversedEdges st2, e ∈ squareEdges n 1 := by
    intro e he
    dsimp only [st2, st1] at he
    simp only [traversedEdges_step, traversedEdges_initial, RelatorState.word_initial, one_mul,
      List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · simp [squareEdges_def]
    · rw [DihedralGroup.one_def]; simp [squareEdges_def]
  have hedges3_strict : ∀ e ∈ traversedEdges st3, ∃ i, 1 ≤ i ∧ i ≤ 2 ∧ e ∈ squareEdges n i := by
    intro e he
    dsimp only [st3] at he
    simp only [traversedEdges_step, List.mem_cons] at he
    rcases he with rfl | he2
    · exact ⟨2, by omega, le_rfl,
        by rw [hword2]; exact ladderEdge_forward_mem_r_neg_one (n := n) (i := 2) (by omega)⟩
    · exact ⟨1, le_rfl, by omega, hedges2_strict e he2⟩
  refine ⟨⟨hno3, ?_, rfl, ?_, ?_, ?_, fun e he ↦ ?_⟩, rfl,
    by simp [st3, st2, st1], hedges3_strict⟩
  · dsimp only [st3]; rw [RelatorState.word_step, hword2, ladderVertex_mul_r_neg_one]
  · refine ⟨st2, DihedralGroup.r (-1), rfl, hleg3, rfl,
      Or.inr (Or.inl (by dsimp only [st3]; rw [RelatorState.word_step, hword2,
        ladderVertex_mul_r_neg_one]; rfl)), ?_⟩
    intro e he
    exact squareEdges_disjoint_of_index (i := 1) (k := 3) le_rfl (by omega) (by omega) (by omega)
      (Or.inl (by omega)) (hedges2_strict e he)
  · intro v hv
    dsimp only [st3] at hv
    simp only [RelatorState.visited_step, List.mem_cons] at hv
    rcases hv with rfl | hv2
    · rw [hword2, ladderVertex_mul_r_neg_one]
      exact Or.inr ⟨2, le_rfl, rfl⟩
    · rcases hvis2 v hv2 with ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩
      · exact Or.inl ⟨i, by omega, heq⟩
      · exact Or.inr ⟨i, by omega, heq⟩
  · dsimp only [st3]
    simp only [Bool.not_true, ladderVertex_def, RelatorState.visited_step, List.mem_cons]
    rintro (h | h)
    · rw [hword2, ladderVertex_mul_r_neg_one, ladderVertex_def] at h; cases h
    · exact not_mem_ladderVertex_of_bound (by omega : 1 < 2) (by omega) false hvis2 h
  · obtain ⟨i, hi1, hi2, hei⟩ := hedges3_strict e he
    exact ⟨i, hi1, by omega, hei⟩

private lemma ladderInv_st4_init {n : ℕ} (hn : 6 ≤ n) :
    let st1 := (initialState (DihedralGroup n)).step (DihedralGroup.sr 0)
    let st2 := st1.step (DihedralGroup.r (-1))
    let st3 := st2.step (DihedralGroup.r (-1))
    let st4 := st3.step (DihedralGroup.r (-1))
    LadderInv n 3 true st4 ∧ st4.turn = 4 := by
  intro st1 st2 st3 st4
  have ⟨⟨hno3, hword3, _, _, hvis3, _, _⟩, _, _, hedges3⟩ := ladderInv_st3_init hn
  have hnv3 := not_mem_ladderVertex_of_bound (by omega : 2 < 3) (by omega) true hvis3
  have hrel4 : ¬ st3.IsRelatorMove (DihedralGroup.r (-1)) := by
    rw [RelatorState.isRelatorMove_def, hword3, ladderVertex_mul_r_neg_one]; exact hnv3
  have hno4 := RelatorState.isNoRepeat_step_iff.mpr ⟨hrel4, hno3⟩
  have hleg4 : st3.IsLegalMove (dihedralGenSet n) (DihedralGroup.r (-1)) := by
    rw [dihedral_legal_of_last_r_neg_one (by omega) rfl]; exact Or.inl rfl
  refine ⟨⟨hno4, ?_, rfl, ?_, ?_, ?_, ?_⟩, rfl⟩
  · dsimp only [st4]; rw [RelatorState.word_step, hword3, ladderVertex_mul_r_neg_one]
  · refine ⟨st3, DihedralGroup.r (-1), rfl, hleg4, rfl,
      Or.inr (Or.inl (by dsimp only [st4]; rw [RelatorState.word_step, hword3,
        ladderVertex_mul_r_neg_one]; rfl)), ?_⟩
    intro e he
    obtain ⟨i, hi1, hi2, hei⟩ := hedges3 e he
    exact squareEdges_disjoint_of_index hi1 (k := 4) (by omega) (by omega) (by omega)
      (Or.inl (by omega)) hei
  · intro v hv
    dsimp only [st4] at hv
    simp only [RelatorState.visited_step, List.mem_cons] at hv
    rcases hv with rfl | hv3
    · rw [hword3, ladderVertex_mul_r_neg_one]
      exact Or.inr ⟨3, le_rfl, rfl⟩
    · rcases hvis3 v hv3 with ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩
      · exact Or.inl ⟨i, by omega, heq⟩
      · exact Or.inr ⟨i, by omega, heq⟩
  · dsimp only [st4]
    simp only [Bool.not_true, ladderVertex_def, RelatorState.visited_step, List.mem_cons]
    rintro (h | h)
    · rw [hword3, ladderVertex_mul_r_neg_one, ladderVertex_def] at h; cases h
    · exact not_mem_ladderVertex_of_bound (by omega : 2 < 3) (by omega) false hvis3 h
  · intro e he
    dsimp only [st4] at he
    simp only [traversedEdges_step, List.mem_cons] at he
    rcases he with rfl | he3
    · exact ⟨3, by omega, by omega,
        by rw [hword3]; exact ladderEdge_forward_mem_r_neg_one (n := n) (i := 3) (by omega)⟩
    · obtain ⟨i, hi1, hi2, hei⟩ := hedges3 e he3
      exact ⟨i, hi1, by omega, hei⟩

private lemma hasWinningStrategyREL_dihedral_of_mod_six_eq_two {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (_hmod : n % 6 = 2) : HasWinningStrategyREL (dihedralGenSet n) 0 := by
  have hn8 : 8 ≤ n := by omega
  obtain ⟨q, _hq1, rfl⟩ : ∃ q : ℕ, 1 ≤ q ∧ n = 6 * q + 2 := ⟨n / 6, by omega, by omega⟩
  set st1 := (initialState (DihedralGroup (6 * q + 2))).step (DihedralGroup.sr 0)
  have h1s : (DihedralGroup.sr 0 : DihedralGroup (6 * q + 2)) ≠ 1 := by
    rw [DihedralGroup.one_def]; intro h; cases h
  have hno1 : st1.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr
    ⟨by simp [RelatorState.isRelatorMove_def, h1s], RelatorState.isNoRepeat_initial⟩
  have ⟨hinv2, _⟩ := ladderInv_st2_init (by omega : 4 ≤ 6 * q + 2)
  have ⟨hinv3, hturn3, hsr0_3, _⟩ := ladderInv_st3_init (by omega : 6 ≤ 6 * q + 2)
  set st2 := st1.step (DihedralGroup.r (-1))
  set st3 := st2.step (DihedralGroup.r (-1))
  have hreach := ladder_reach (by omega : 4 ≤ 6 * q + 2) 0 (2 * q - 1) 2 true (by omega)
    (by omega) (by rw [hturn3]; decide) hinv3
  have hxor : xor true (decide ((2 * q - 1) % 2 = 1)) = false := by
    have : (2 * q - 1) % 2 = 1 := by omega
    simp [this]
  rw [hxor] at hreach
  have hforce : CanForceREL (dihedralGenSet (6 * q + 2)) 0 (fun _ ↦ False) st3 :=
    canForceREL_trans hreach fun st' ⟨hinv', hturn', hsub'⟩ ↦
      canForceREL_endgame (by omega) 0 false hturn' hinv' (by
        simp only [ladderVertex_def, Bool.not_false, ↓reduceIte, ZMod.natCast_self, neg_zero]
        exact hsub' _ hsr0_3)
  have hc3 := canForceREL_to_currentWinsREL hforce
  simp only [hturn3, show 3 % 2 ≠ (0 : Fin 2).val by decide, ↓reduceIte] at hc3
  have hleg2 : st2.IsLegalMove (dihedralGenSet (6 * q + 2)) (DihedralGroup.r (-1)) := by
    rw [dihedral_legal_of_last_r_neg_one (by omega) rfl]; exact Or.inl rfl
  have hwin_neg : currentWinsREL (dihedralGenSet (6 * q + 2)) st2 :=
    (currentWinsREL_iff hinv2.1).mpr ⟨DihedralGroup.r (-1), hleg2, Or.inr hc3⟩
  have hwin_pos : currentWinsREL (dihedralGenSet (6 * q + 2)) (st1.step (DihedralGroup.r 1)) := by
    have hm : mapState (flipRot (6 * q + 2)) st2 = st1.step (DihedralGroup.r 1) := by
      dsimp only [st2, st1]
      rw [mapState_step, mapState_step, flipRot_sr, flipRot_r, neg_zero, neg_neg]
      have h0 : mapState (flipRot (6 * q + 2)) (initialState (DihedralGroup (6 * q + 2))) =
          initialState (DihedralGroup (6 * q + 2)) := by
        ext; simp [mapState_moves]
      rw [h0]
    rw [← hm, currentWinsREL_mapState_iff (flipRot (6 * q + 2)) flipRot_mem_symmGenSet st2 hinv2.1]
    exact hwin_neg
  have hnot1 : ¬ currentWinsREL (dihedralGenSet (6 * q + 2)) st1 := by
    rw [currentWinsREL_iff hno1]
    rintro ⟨s1, hs1_leg, hs1_win⟩
    rw [dihedral_legal_of_last_sr_zero rfl] at hs1_leg
    rcases hs1_leg with rfl | rfl
    · have hnotrel : ¬ st1.IsRelatorMove (DihedralGroup.r 1) := by
        dsimp only [st1]
        simp only [RelatorState.isRelatorMove_def, RelatorState.word_step,
          RelatorState.word_initial,
          one_mul, RelatorState.visited_step, RelatorState.visited_initial, List.mem_cons,
          List.mem_nil_iff, or_false]
        rintro (h | h)
        · rw [DihedralGroup.sr_mul_r, zero_add, DihedralGroup.sr.injEq] at h
          have heq : ((1 : ℕ) : ZMod (6 * q + 2)) = ((0 : ℕ) : ZMod (6 * q + 2)) := by
            simpa using h
          rw [natCast_zmod_injOn (by omega) (by omega)] at heq; omega
        · rw [DihedralGroup.one_def] at h; cases h
      exact hs1_win.resolve_left hnotrel hwin_pos
    · have hnotrel : ¬ st1.IsRelatorMove (DihedralGroup.r (-1)) := by
        dsimp only [st1]
        simp only [RelatorState.isRelatorMove_def, RelatorState.word_step,
          RelatorState.word_initial,
          one_mul, RelatorState.visited_step, RelatorState.visited_initial, List.mem_cons,
          List.mem_nil_iff, or_false]
        rintro (h | h)
        · rw [DihedralGroup.sr_mul_r, zero_add, DihedralGroup.sr.injEq, neg_eq_zero] at h
          have heq : ((1 : ℕ) : ZMod (6 * q + 2)) = ((0 : ℕ) : ZMod (6 * q + 2)) := by
            simpa using h
          rw [natCast_zmod_injOn (by omega) (by omega)] at heq; omega
        · rw [DihedralGroup.one_def] at h; cases h
      exact hs1_win.resolve_left hnotrel hwin_neg
  rw [hasWinningStrategyREL_p1_iff, currentWinsREL_iff RelatorState.isNoRepeat_initial]
  exact ⟨DihedralGroup.sr 0, by simp [RelatorState.isLegalMove_initial_iff], Or.inr hnot1⟩

private lemma hasWinningStrategyREL_dihedral_of_mod_six_eq_zero {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (_hmod : n % 6 = 0) : HasWinningStrategyREL (dihedralGenSet n) 1 := by
  have hn6 : 6 ≤ n := by omega
  obtain ⟨q, _hq1, rfl⟩ : ∃ q : ℕ, 1 ≤ q ∧ n = 6 * q := ⟨n / 6, by omega, by omega⟩
  rw [hasWinningStrategyREL_p2_iff, currentWinsREL_iff RelatorState.isNoRepeat_initial]
  rintro ⟨s0, hs0_leg, hs0_win⟩
  rw [RelatorState.isLegalMove_initial_iff, mem_symmGenSet_dihedralGenSet] at hs0_leg
  rcases hs0_leg with rfl | rfl | rfl
  · have hnotrel : ¬ (initialState (DihedralGroup (6 * q))).IsRelatorMove (DihedralGroup.r 1) := by
      simp only [RelatorState.isRelatorMove_def, RelatorState.word_initial, one_mul,
        RelatorState.visited_initial, List.mem_singleton]
      intro h
      have heq : ((1 : ℕ) : ZMod (6 * q)) = ((0 : ℕ) : ZMod (6 * q)) := by
        simpa [DihedralGroup.one_def] using DihedralGroup.r.inj h
      rw [natCast_zmod_injOn (by omega) (by omega)] at heq; omega
    exact hs0_win.resolve_left hnotrel
      (not_currentWinsREL_even_of_r_one (by omega) ⟨3 * q, by omega⟩)
  · have hnotrel :
        ¬ (initialState (DihedralGroup (6 * q))).IsRelatorMove (DihedralGroup.r (-1)) := by
      simp only [RelatorState.isRelatorMove_def, RelatorState.word_initial, one_mul,
        RelatorState.visited_initial, List.mem_singleton]
      intro h
      have h1 : (DihedralGroup.r 1 : DihedralGroup (6 * q)) = 1 := by
        simpa using congrArg (·⁻¹) h
      have heq : ((1 : ℕ) : ZMod (6 * q)) = ((0 : ℕ) : ZMod (6 * q)) := by
        simpa [DihedralGroup.one_def] using DihedralGroup.r.inj h1
      rw [natCast_zmod_injOn (by omega) (by omega)] at heq; omega
    exact hs0_win.resolve_left hnotrel
      (not_currentWinsREL_even_of_r_neg_one (by omega) ⟨3 * q, by omega⟩)
  · have hnotrel0 :
        ¬ (initialState (DihedralGroup (6 * q))).IsRelatorMove (DihedralGroup.sr 0) := by
      simp only [RelatorState.isRelatorMove_def, RelatorState.word_initial, one_mul,
        RelatorState.visited_initial, List.mem_singleton]
      rw [DihedralGroup.one_def]; intro h; cases h
    set st1 := (initialState (DihedralGroup (6 * q))).step (DihedralGroup.sr 0)
    have hno1 : st1.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr
      ⟨hnotrel0, RelatorState.isNoRepeat_initial⟩
    have ⟨hinv2, hturn2⟩ := ladderInv_st2_init (by omega : 4 ≤ 6 * q)
    have ⟨hinv3, hturn3, _, _⟩ := ladderInv_st3_init (by omega : 6 ≤ 6 * q)
    have ⟨hinv4, hturn4⟩ := ladderInv_st4_init (by omega : 6 ≤ 6 * q)
    set st2 := st1.step (DihedralGroup.r (-1))
    set st3 := st2.step (DihedralGroup.r (-1))
    set st4 := st3.step (DihedralGroup.r (-1))
    have hforce2 : CanForceREL (dihedralGenSet (6 * q)) 1 (fun _ ↦ False) st2 := by
      refine canForceREL_step_opp hinv2.1 (by rw [hturn2]; decide) fun s2 hs2 ↦ ?_
      rw [dihedral_legal_of_last_r_neg_one (by omega) rfl] at hs2
      rcases hs2 with rfl | rfl
      · have hnotrel2 : ¬ st2.IsRelatorMove (DihedralGroup.r (-1)) := by
          intro hrel
          have hno3 := RelatorState.isNoRepeat_step_iff.mp hinv3.1
          exact hno3.1 hrel
        have hleg3 : st3.IsLegalMove (dihedralGenSet (6 * q)) (DihedralGroup.r (-1)) := by
          rw [dihedral_legal_of_last_r_neg_one (by omega) rfl]; exact Or.inl rfl
        have hreach := ladder_reach (by omega : 4 ≤ 6 * q) 1 (2 * q - 2) 3 true (by omega)
          (by omega) (by rw [hturn4]; decide) hinv4
        have hxor : xor true (decide ((2 * q - 2) % 2 = 1)) = true := by
          have : (2 * q - 2) % 2 = 0 := by omega
          simp [this]
        rw [hxor] at hreach
        have hforce4 : CanForceREL (dihedralGenSet (6 * q)) 1 (fun _ ↦ False) st4 :=
          canForceREL_trans hreach fun st' ⟨hinv', hturn', _⟩ ↦
            canForceREL_endgame (by omega) 1 true hturn' hinv' (by
              simp only [ladderVertex_def, Bool.not_true, ZMod.natCast_self]
              rw [← DihedralGroup.one_def]
              exact RelatorState.one_mem_visited st')
        exact ⟨hnotrel2, canForceREL_step_player hinv3.1 (by rw [hturn3]; decide) hleg3
          (Or.inr hforce4)⟩
      · have hnotrel2 : ¬ st2.IsRelatorMove (DihedralGroup.sr 0) := by
          dsimp only [st2, st1]
          simp only [RelatorState.isRelatorMove_def, RelatorState.word_step,
            RelatorState.word_initial,
            one_mul, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr, sub_neg_eq_add, zero_add,
            RelatorState.visited_step, RelatorState.visited_initial, List.mem_cons,
            List.mem_nil_iff, or_false]
          rintro (h | h | h)
          · cases h
          · cases h
          · rw [DihedralGroup.one_def, DihedralGroup.r.injEq] at h
            have heq : ((1 : ℕ) : ZMod (6 * q)) = ((0 : ℕ) : ZMod (6 * q)) := by simpa using h
            rw [natCast_zmod_injOn (by omega) (by omega)] at heq; omega
        set st3' := st2.step (DihedralGroup.sr 0)
        have hno3' : st3'.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel2, hinv2.1⟩
        have hleg3' : st3'.IsLegalMove (dihedralGenSet (6 * q)) (DihedralGroup.r (-1)) := by
          rw [dihedral_legal_of_last_sr_zero rfl]; exact Or.inr rfl
        refine ⟨hnotrel2, canForceREL_step_player hno3'
          (by dsimp only [st3']; simp only [RelatorState.turn_step, hturn2]; decide)
          hleg3' (Or.inl ?_)⟩
        dsimp only [st3', st2, st1]
        simp only [RelatorState.isRelatorMove_def, RelatorState.word_step,
          RelatorState.word_initial,
          one_mul, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr, sub_neg_eq_add,
          zero_add, DihedralGroup.r_mul_r, add_neg_cancel]
        rw [← DihedralGroup.one_def]
        exact RelatorState.one_mem_visited _
    have hc2 := canForceREL_to_currentWinsREL hforce2
    simp only [hturn2, show 2 % 2 ≠ (1 : Fin 2).val by decide, ↓reduceIte] at hc2
    have hleg1 : st1.IsLegalMove (dihedralGenSet (6 * q)) (DihedralGroup.r (-1)) := by
      rw [dihedral_legal_of_last_sr_zero rfl]; exact Or.inr rfl
    have hwin1 : currentWinsREL (dihedralGenSet (6 * q)) st1 :=
      (currentWinsREL_iff hno1).mpr ⟨DihedralGroup.r (-1), hleg1, Or.inr hc2⟩
    exact hs0_win.resolve_left hnotrel0 hwin1

private lemma hasWinningStrategyREL_dihedral_of_mod_six_eq_four {n : ℕ} [NeZero n] (_hn : 3 ≤ n)
    (_hmod : n % 6 = 4) : HasWinningStrategyREL (dihedralGenSet n) 1 := by
  have hn4 : 4 ≤ n := by omega
  obtain ⟨q, _hq⟩ : ∃ q : ℕ, n = 6 * q + 4 := ⟨n / 6, by omega⟩
  rw [hasWinningStrategyREL_p2_iff, currentWinsREL_iff RelatorState.isNoRepeat_initial]
  rintro ⟨s0, hs0_leg, hs0_win⟩
  rw [RelatorState.isLegalMove_initial_iff, mem_symmGenSet_dihedralGenSet] at hs0_leg
  rcases hs0_leg with rfl | rfl | rfl
  · have hnotrel : ¬ (initialState (DihedralGroup n)).IsRelatorMove (DihedralGroup.r 1) := by
      simp only [RelatorState.isRelatorMove_def, RelatorState.word_initial, one_mul,
        RelatorState.visited_initial, List.mem_singleton]
      intro h
      have heq : ((1 : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by
        simpa [DihedralGroup.one_def] using DihedralGroup.r.inj h
      rw [natCast_zmod_injOn (by omega) (by omega)] at heq; omega
    exact hs0_win.resolve_left hnotrel
      (not_currentWinsREL_even_of_r_one hn4 ⟨3 * q + 2, by omega⟩)
  · have hnotrel : ¬ (initialState (DihedralGroup n)).IsRelatorMove (DihedralGroup.r (-1)) := by
      simp only [RelatorState.isRelatorMove_def, RelatorState.word_initial, one_mul,
        RelatorState.visited_initial, List.mem_singleton]
      intro h
      have h1 : (DihedralGroup.r 1 : DihedralGroup n) = 1 := by
        simpa using congrArg (·⁻¹) h
      have heq : ((1 : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by
        simpa [DihedralGroup.one_def] using DihedralGroup.r.inj h1
      rw [natCast_zmod_injOn (by omega) (by omega)] at heq; omega
    exact hs0_win.resolve_left hnotrel
      (not_currentWinsREL_even_of_r_neg_one hn4 ⟨3 * q + 2, by omega⟩)
  · have hnotrel0 : ¬ (initialState (DihedralGroup n)).IsRelatorMove (DihedralGroup.sr 0) := by
      simp only [RelatorState.isRelatorMove_def, RelatorState.word_initial, one_mul,
        RelatorState.visited_initial, List.mem_singleton]
      rw [DihedralGroup.one_def]; intro h; cases h
    set st1 := (initialState (DihedralGroup n)).step (DihedralGroup.sr 0)
    have hno1 : st1.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr
      ⟨hnotrel0, RelatorState.isNoRepeat_initial⟩
    have ⟨hinv2, hturn2⟩ := ladderInv_st2_init hn4
    set st2 := st1.step (DihedralGroup.r (-1))
    have hreach := ladder_reach hn4 1 (2 * q) 1 true le_rfl (by omega)
      (by rw [hturn2]; decide) hinv2
    have hxor : xor true (decide ((2 * q) % 2 = 1)) = true := by
      have : (2 * q) % 2 = 0 := by omega
      simp [this]
    rw [hxor] at hreach
    have hforce : CanForceREL (dihedralGenSet n) 1 (fun _ ↦ False) st2 :=
      canForceREL_trans hreach fun st' ⟨hinv', hturn', _⟩ ↦
        canForceREL_endgame hn4 1 true hturn' hinv' (by
          simp only [ladderVertex_def, Bool.not_true, ZMod.natCast_self]
          rw [← DihedralGroup.one_def]
          exact RelatorState.one_mem_visited st')
    have hc2 := canForceREL_to_currentWinsREL hforce
    simp only [hturn2, show 2 % 2 ≠ (1 : Fin 2).val by decide, ↓reduceIte] at hc2
    have hleg1 : st1.IsLegalMove (dihedralGenSet n) (DihedralGroup.r (-1)) := by
      rw [dihedral_legal_of_last_sr_zero rfl]; exact Or.inr rfl
    have hwin1 : currentWinsREL (dihedralGenSet n) st1 :=
      (currentWinsREL_iff hno1).mpr ⟨DihedralGroup.r (-1), hleg1, Or.inr hc2⟩
    exact hs0_win.resolve_left hnotrel0 hwin1

/-- Theorem 3.2: for `n ≥ 3`, Player 1 has a winning strategy in
`REL(DihedralGroup n, {r, s})` if and only if `n` is odd or `n ≡ 2 (mod 6)`. -/
theorem hasWinningStrategyREL_dihedral_p1_iff {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    HasWinningStrategyREL (dihedralGenSet n) 0 ↔ Odd n ∨ n % 6 = 2 := by
  constructor
  · intro hp1
    by_contra hnot
    rw [not_or, Nat.not_odd_iff_even] at hnot
    rcases hnot with ⟨heven, hmod2⟩
    have hmod6 : n % 6 = 0 ∨ n % 6 = 4 := by
      rcases heven with ⟨k, rfl⟩
      omega
    have hp2 : HasWinningStrategyREL (dihedralGenSet n) 1 := by
      rcases hmod6 with h0 | h4
      · exact hasWinningStrategyREL_dihedral_of_mod_six_eq_zero hn h0
      · exact hasWinningStrategyREL_dihedral_of_mod_six_eq_four hn h4
    exact (not_hasWinningStrategyREL_p1_iff.mpr hp2) hp1
  · rintro (hodd | hmod2)
    · exact hasWinningStrategyREL_dihedral_of_odd hn hodd
    · exact hasWinningStrategyREL_dihedral_of_mod_six_eq_two hn hmod2

/-- Theorem 3.2 (Player 2 form): for `n ≥ 3`, Player 2 has a winning
strategy in `REL(DihedralGroup n, {r, s})` if and only if `n` is even and `n ≢ 2 (mod 6)`. -/
theorem hasWinningStrategyREL_dihedral_p2_iff {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    HasWinningStrategyREL (dihedralGenSet n) 1 ↔ Even n ∧ n % 6 ≠ 2 := by
  rw [← not_hasWinningStrategyREL_p1_iff, hasWinningStrategyREL_dihedral_p1_iff hn,
    not_or, Nat.not_odd_iff_even]

end ClassificationREL

/-! ### 5. Reverse-Avoidance Game `RAV(D_n, {r, s})` -/

section ReverseAvoidance

/-- Player 1's alternating strategy `alwaysS`: always play the reflection `sr 0`. -/
def alwaysS (n : ℕ) : RelatorStrategy (DihedralGroup n) :=
  fun _ ↦ DihedralGroup.sr 0

private def AlternatingSInv (n : ℕ) (st : RelatorState (DihedralGroup n)) : Prop :=
  st.IsNoRepeat ∧
    if st.turn % 2 = 0 then
      st.lastMove ≠ some (DihedralGroup.sr 0) ∧
        ∀ u ∈ st.visited.tail, u * DihedralGroup.sr 0 ∈ st.visited.tail
    else
      st.lastMove = some (DihedralGroup.sr 0) ∧
        ∀ u ∈ st.visited, u * DihedralGroup.sr 0 ∈ st.visited

private lemma word_not_mem_visited_tail {G : Type*} [Group G] {st : RelatorState G}
    (hst : st.IsNoRepeat) : st.word ∉ st.visited.tail := by
  rcases st with ⟨_ | ⟨s, ms⟩⟩
  · simp
  · change ((⟨ms⟩ : RelatorState G).step s).IsNoRepeat at hst
    rw [RelatorState.isNoRepeat_step_iff, RelatorState.isRelatorMove_def] at hst
    simpa [RelatorState.visited_mk_cons, List.tail_cons, RelatorState.word_mk_cons] using hst.1

/-- Theorem 3.8: for `n ≥ 3` (in fact all `n ≥ 1`), Player 1 has a
winning strategy in `RAV(DihedralGroup n, {r, s})`, realized by `alwaysS n`. -/
theorem hasWinningStrategyRAV_dihedral {n : ℕ} [NeZero n] (_hn : 3 ≤ n) :
    HasWinningStrategyRAV (dihedralGenSet n) 0 := by
  refine hasWinningStrategyRAV_of_invariant (alwaysS n) (AlternatingSInv n) ?_ (fun _ h ↦ h.1) ?_ ?_
  · refine ⟨RelatorState.isNoRepeat_initial, ?_⟩
    simp [RelatorState.turn_initial, RelatorState.lastMove_initial]
  · intro st ⟨hno, hinv⟩ hturn
    split_ifs at hinv with h
    · have hleg : st.IsLegalMove (dihedralGenSet n) (DihedralGroup.sr 0) := by
        rw [RelatorState.isLegalMove_iff, mem_symmGenSet_dihedralGenSet]
        refine ⟨Or.inr (Or.inr rfl), fun prev hprev heq ↦ ?_⟩
        have hprev' : prev = DihedralGroup.sr 0 := by
          rw [← inv_inv prev, ← heq]; simp
        rw [hprev'] at hprev
        exact hinv.1 hprev
      have hnotrel : ¬ st.IsRelatorMove (DihedralGroup.sr 0) := by
        rw [RelatorState.isRelatorMove_def]
        intro hmem
        have hhead : st.visited = st.word :: st.visited.tail := by
          rcases st with ⟨_ | ⟨s, ms⟩⟩
          · simp
          · simp [RelatorState.visited_mk_cons, RelatorState.word_mk_cons]
        rw [hhead, List.mem_cons] at hmem
        rcases hmem with heq | htail
        · have hs1 : (DihedralGroup.sr 0 : DihedralGroup n) = 1 := by
            simpa using congrArg (st.word⁻¹ * ·) heq
          rw [DihedralGroup.one_def] at hs1
          cases hs1
        · have hback := hinv.2 _ htail
          rw [mul_assoc,
            show (DihedralGroup.sr 0 : DihedralGroup n) * DihedralGroup.sr 0 = 1 by simp,
            mul_one] at hback
          exact word_not_mem_visited_tail hno hback
      refine ⟨hleg, hnotrel, RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel, hno⟩, ?_⟩
      have hturn' : (st.step (alwaysS n st)).turn % 2 ≠ 0 := by
        simp only [RelatorState.turn_step]; omega
      split_ifs with h'
      · exact absurd h' hturn'
      · refine ⟨by simp [alwaysS], fun u hu ↦ ?_⟩
        rw [RelatorState.visited_step, List.mem_cons] at hu
        rcases hu with rfl | hu_st
        · rw [alwaysS, mul_assoc,
            show (DihedralGroup.sr 0 : DihedralGroup n) * DihedralGroup.sr 0 = 1 by simp,
            mul_one, RelatorState.visited_step, List.mem_cons]
          exact Or.inr (RelatorState.word_mem_visited st)
        · have hhead : st.visited = st.word :: st.visited.tail := by
            rcases st with ⟨_ | ⟨s, ms⟩⟩
            · simp
            · simp [RelatorState.visited_mk_cons, RelatorState.word_mk_cons]
          rw [hhead, List.mem_cons] at hu_st
          rcases hu_st with rfl | htail
          · rw [RelatorState.visited_step, List.mem_cons]
            exact Or.inl rfl
          · rw [RelatorState.visited_step, List.mem_cons]
            right
            rw [hhead, List.mem_cons]
            exact Or.inr (hinv.2 u htail)
    · exact absurd hturn h
  · intro st ⟨hno, hinv⟩ hturn s hs_leg hnotrel
    split_ifs at hinv with h
    · exact absurd h hturn
    · refine ⟨RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel, hno⟩, ?_⟩
      have hturn' : (st.step s).turn % 2 = 0 := by
        simp only [RelatorState.turn_step]; omega
      split_ifs
      refine ⟨?_, ?_⟩
      · intro hs_eq
        rw [RelatorState.lastMove_step, Option.some.injEq] at hs_eq
        subst hs_eq
        have hcontra := hs_leg.2 (DihedralGroup.sr 0) (by simp [hinv.1])
        simp at hcontra
      · intro u hu
        rw [RelatorState.visited_step, List.tail_cons] at hu ⊢
        exact hinv.2 u hu

end ReverseAvoidance

end Papers.arxiv_2011_08915
