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

public import Papers.arxiv_2011_08915.CyclicProducts
public import Papers.arxiv_2011_08915.Dihedral

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Three-Player Dihedral $\mathrm{REL}_3$ and $\mathbb{Z}_n \times \mathbb{Z}_2$ Corollaries

Formalizes the three-player relator achievement game $\mathrm{REL}_3(D_n, \{r, s\})$ from
Section 6 of Zachary Gates and Robert Kelvey, *Relator Games on Groups* (`arXiv:2011.08915v2`),
together with the $\mathbb{Z}_n \times \mathbb{Z}_2$ two-player classification remark from
Section 5.

For $n \ge 5$, opponents in $\mathrm{REL}_3(D_n, \{r, s\})$ can intentionally trigger an early
relator to alter which opponent wins, so preference-optimal backward induction (`relOutcome`)
captures the paper's preference-based winning notion (`playerRank`).

## Main declarations

* `Papers.arxiv_2011_08915.hasWinningStrategyREL_cyclicProd_two_p1_iff`,
  `Papers.arxiv_2011_08915.hasWinningStrategyREL_cyclicProd_two_p2_iff`: classification of
  $\mathrm{REL}(\mathbb{Z}_n \times \mathbb{Z}_2, \{(1, 0), (0, 1)\})$ for $n \ge 3$ deduced via
  Cayley graph isomorphism with $(D_n, \{r, s\})$.
* `Papers.arxiv_2011_08915.relOutcome_dihedral_three_odd`,
  `Papers.arxiv_2011_08915.relOutcome_dihedral_three_even`,
  `Papers.arxiv_2011_08915.relOutcome_dihedral_three`: Player 1 wins
  $\mathrm{REL}_3(D_n, \{r, s\})$ when $n \ge 3$ is odd, and Player 3 wins when $n \ge 3$ is even.

## Source correspondence

* Remark 5.2 (`RelatorGames.tex:1248-1251`).
* Remark 6.1, Theorem 6.2 (`RelatorGames.tex:1286-1330`).
-/

@[expose] public section

namespace Papers.arxiv_2011_08915

/-! ### 1. Classification of `REL(ℤ_n × ℤ_2, {(1, 0), (0, 1)})` (Remark 5.2) -/

section CyclicProdTwo

/-- Remark 5.2: for `n ≥ 3`, Player 1 has a winning strategy in
`REL(ℤ_n × ℤ_2, {(1, 0), (0, 1)})` iff `n` is odd or `n ≡ 2 (mod 6)`. -/
theorem hasWinningStrategyREL_cyclicProd_two_p1_iff {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    HasWinningStrategyREL (cyclicProdGenSet n 2) 0 ↔ Odd n ∨ n % 6 = 2 := by
  rw [← hasWinningStrategyREL_dihedral_iff_cyclicProd (by omega) 0, ← dihedralGenSet_def]
  exact hasWinningStrategyREL_dihedral_p1_iff hn

/-- Remark 5.2: for `n ≥ 3`, Player 2 has a winning strategy in
`REL(ℤ_n × ℤ_2, {(1, 0), (0, 1)})` iff `n` is even and `n ≢ 2 (mod 6)`. -/
theorem hasWinningStrategyREL_cyclicProd_two_p2_iff {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    HasWinningStrategyREL (cyclicProdGenSet n 2) 1 ↔ Even n ∧ n % 6 ≠ 2 := by
  rw [← hasWinningStrategyREL_dihedral_iff_cyclicProd (by omega) 1, ← dihedralGenSet_def]
  exact hasWinningStrategyREL_dihedral_p2_iff hn

end CyclicProdTwo

/-! ### 2. Preference Ranks, Two-Move Reductions, and Oriented Dihedral Coordinates -/

section Helpers

private lemma playerRank_three_next_fin (p : Fin 3) :
    playerRank p ⟨(p.val + 1) % 3, Nat.mod_lt _ (by decide)⟩ = 2 := by
  fin_cases p <;> decide

private lemma playerRank_three_next_eq_two (t : ℕ) :
    playerRank ⟨t % 3, Nat.mod_lt t (by decide)⟩
      ⟨(t + 1) % 3, Nat.mod_lt (t + 1) (by decide)⟩ = 2 := by
  have h := playerRank_three_next_fin ⟨t % 3, Nat.mod_lt t (by decide)⟩
  simpa [show (t % 3 + 1) % 3 = (t + 1) % 3 by omega] using h

private lemma playerRank_three_le_next (t : ℕ) (w : Fin 3) :
    playerRank ⟨t % 3, Nat.mod_lt t (by decide)⟩ w ≤
      playerRank ⟨t % 3, Nat.mod_lt t (by decide)⟩
        ⟨(t + 1) % 3, Nat.mod_lt (t + 1) (by decide)⟩ := by
  rw [playerRank_three_next_eq_two]
  exact Nat.le_of_lt_succ (playerRank_lt _ w)

private lemma relOutcome_three_of_two_legal {G : Type*} [Group G] [Finite G] {S : Set G}
    {st : RelatorState G} (hst : st.IsNoRepeat) {s₁ s₂ : G}
    (hleg : ∀ s, st.IsLegalMove S s ↔ s = s₁ ∨ s = s₂)
    (hnot₁ : ¬ st.IsRelatorMove s₁) (hnot₂ : ¬ st.IsRelatorMove s₂)
    (hpref : playerRank ⟨st.turn % 3, Nat.mod_lt _ (by decide)⟩ (relOutcome S 3 (st.step s₁)) ≤
      playerRank ⟨st.turn % 3, Nat.mod_lt _ (by decide)⟩ (relOutcome S 3 (st.step s₂))) :
    relOutcome S 3 st = relOutcome S 3 (st.step s₁) := by
  refine relOutcome_eq_of_optimal hst ⟨s₁, (hleg s₁).mpr (Or.inl rfl)⟩
    ⟨s₁, (hleg s₁).mpr (Or.inl rfl), Or.inr ⟨hnot₁, rfl⟩⟩ ?_
  intro s hs
  rcases (hleg s).mp hs with rfl | rfl
  · exact ⟨fun hrel ↦ False.elim (hnot₁ hrel), fun _ ↦ le_rfl⟩
  · exact ⟨fun hrel ↦ False.elim (hnot₂ hrel), fun _ ↦ hpref⟩

private lemma relOutcome_three_avoid_next {G : Type*} [Group G] [Finite G] {S : Set G}
    {st : RelatorState G} (hst : st.IsNoRepeat) {s₁ s₂ : G}
    (hleg : ∀ s, st.IsLegalMove S s ↔ s = s₁ ∨ s = s₂)
    (hnot₁ : ¬ st.IsRelatorMove s₁) (hnot₂ : ¬ st.IsRelatorMove s₂)
    (hbad : relOutcome S 3 (st.step s₂) =
      ⟨(st.turn + 1) % 3, Nat.mod_lt _ (by decide)⟩) :
    relOutcome S 3 st = relOutcome S 3 (st.step s₁) := by
  refine relOutcome_three_of_two_legal hst hleg hnot₁ hnot₂ ?_
  rw [hbad]
  exact playerRank_three_le_next st.turn _

private lemma relOutcome_three_of_both_eq {G : Type*} [Group G] [Finite G] {S : Set G}
    {st : RelatorState G} (hst : st.IsNoRepeat) {s₁ s₂ : G} {w : Fin 3}
    (hleg : ∀ s, st.IsLegalMove S s ↔ s = s₁ ∨ s = s₂)
    (hnot₁ : ¬ st.IsRelatorMove s₁) (hnot₂ : ¬ st.IsRelatorMove s₂)
    (h₁ : relOutcome S 3 (st.step s₁) = w) (h₂ : relOutcome S 3 (st.step s₂) = w) :
    relOutcome S 3 st = w := by
  rw [relOutcome_three_of_two_legal hst hleg hnot₁ hnot₂ (by rw [h₁, h₂]), h₁]

private def orient (n : ℕ) (rev : Bool) : DihedralGroup n ≃* DihedralGroup n :=
  if rev then flipRot n else MulEquiv.refl (DihedralGroup n)

private lemma orient_sr_zero (n : ℕ) (rev : Bool) :
    orient n rev (DihedralGroup.sr 0) = DihedralGroup.sr 0 := by
  cases rev <;> simp [orient, flipRot_sr]

private lemma orient_step_eq (n : ℕ) (rev side : Bool) :
    orient n rev (ladderStep n side) = ladderStep n (xor rev side) := by
  cases rev <;> cases side <;> simp [orient, ladderStep_def, flipRot_r]

private def ov (n : ℕ) (rev : Bool) (m : ℕ) (side : Bool) : DihedralGroup n :=
  orient n rev (ladderVertex n m side)

private def ostep (n : ℕ) (rev side : Bool) : DihedralGroup n :=
  orient n rev (ladderStep n side)

private lemma ov_mul_ostep (n : ℕ) (rev : Bool) (m : ℕ) (side : Bool) :
    ov n rev m side * ostep n rev side = ov n rev (m + 1) side := by
  rw [ov, ostep, ← map_mul, ladderVertex_mul_step]; rfl

private lemma ov_mul_ostep_opp {n : ℕ} (rev : Bool) {m : ℕ} (hm : 1 ≤ m) (side : Bool) :
    ov n rev m side * ostep n rev (!side) = ov n rev (m - 1) side := by
  rw [ov, ostep, ← map_mul, ladderVertex_mul_step_opp hm]; rfl

private lemma ov_mul_ostep_opp' {n : ℕ} (rev : Bool) {m : ℕ} (hm : 1 ≤ m) (side : Bool) :
    ov n rev m (!side) * ostep n rev side = ov n rev (m - 1) (!side) := by
  simpa using ov_mul_ostep_opp rev hm (!side)

private lemma ov_mul_sr_zero (n : ℕ) (rev : Bool) (m : ℕ) (side : Bool) :
    ov n rev m side * DihedralGroup.sr 0 = ov n rev m (!side) := by
  rw [ov, ov, ← orient_sr_zero n rev, ← map_mul, ladderVertex_mul_sr_zero]

private lemma ov_mul_sr_zero' (n : ℕ) (rev : Bool) (m : ℕ) (side : Bool) :
    ov n rev m (!side) * DihedralGroup.sr 0 = ov n rev m side := by
  simpa using ov_mul_sr_zero n rev m (!side)

private lemma ov_zero_false (n : ℕ) (rev : Bool) : ov n rev 0 false = 1 := by
  rw [ov, ladderVertex_def]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, ← DihedralGroup.one_def, map_one]

private lemma ov_zero_true (n : ℕ) (rev : Bool) : ov n rev 0 true = DihedralGroup.sr 0 := by
  rw [ov, ladderVertex_def]
  simp only [↓reduceIte, Nat.cast_zero, neg_zero, orient_sr_zero]

private lemma ov_n_eq_zero (n : ℕ) (rev side : Bool) : ov n rev n side = ov n rev 0 side := by
  rw [ov, ov, ladderVertex_def, ladderVertex_def]
  cases side <;> simp

private lemma ov_inj_eq {n : ℕ} {rev : Bool} {a b : ℕ} {side : Bool}
    (h : ov n rev a side = ov n rev b side) (ha : a < n) (hb : b < n) : a = b :=
  ladderVertex_inj_eq ((orient n rev).injective h) ha hb

private lemma ov_ne_opp (n : ℕ) (rev : Bool) (a b : ℕ) (side : Bool) :
    ov n rev a side ≠ ov n rev b (!side) :=
  fun h ↦ ladderVertex_ne_opp n a b side ((orient n rev).injective h)

private lemma ov_eq_iff {n : ℕ} {rev : Bool} {a b : ℕ} {s₁ s₂ : Bool}
    (ha : a < n) (hb : b < n) :
    ov n rev a s₁ = ov n rev b s₂ ↔ a = b ∧ s₁ = s₂ := by
  constructor
  · intro h
    by_cases hs : s₁ = s₂
    · subst hs
      exact ⟨ov_inj_eq h ha hb, rfl⟩
    · have hs' : s₂ = !s₁ := by cases s₁ <;> cases s₂ <;> simp_all
      subst hs'
      exact False.elim (ov_ne_opp n rev a b s₁ h)
  · rintro ⟨rfl, rfl⟩
    rfl

private lemma dihedral_legal_of_last_ostep {n : ℕ} (hn : 3 ≤ n) (rev side : Bool)
    {st : RelatorState (DihedralGroup n)} (hlast : st.lastMove = some (ostep n rev side))
    {s : DihedralGroup n} :
    st.IsLegalMove (dihedralGenSet n) s ↔ s = ostep n rev side ∨ s = DihedralGroup.sr 0 := by
  rw [ostep, orient_step_eq] at hlast ⊢
  exact dihedral_legal_of_last_ladderStep hn (xor rev side) hlast

private lemma dihedral_legal_of_last_sr_zero_ostep {n : ℕ} (rev side : Bool)
    {st : RelatorState (DihedralGroup n)} (hlast : st.lastMove = some (DihedralGroup.sr 0))
    {s : DihedralGroup n} :
    st.IsLegalMove (dihedralGenSet n) s ↔
      s = ostep n rev side ∨ s = ostep n rev (!side) := by
  rw [ostep, ostep, orient_step_eq, orient_step_eq]
  have hxor : xor rev (!side) = !(xor rev side) := by cases rev <;> cases side <;> rfl
  rw [hxor]
  exact dihedral_legal_of_last_sr_zero_ladder (xor rev side) hlast

private lemma ov_not_mem_visited_of_bound {n : ℕ} {rev : Bool} {m a : ℕ}
    {v_list : List (DihedralGroup n)} (hm : m < a) (ha : a < n) (side : Bool)
    (hvis : ∀ v ∈ v_list, ∃ i ≤ m, ∃ b : Bool, v = ov n rev i b) :
    ov n rev a side ∉ v_list := by
  intro hmem
  obtain ⟨i, hi, b, heq⟩ := hvis _ hmem
  have ha' := (ov_eq_iff ha (by omega)).mp heq
  omega

private def Ladder3Inv (n : ℕ) (rev : Bool) (m : ℕ) (side hasZeroS : Bool)
    (st : RelatorState (DihedralGroup n)) : Prop :=
  st.IsNoRepeat ∧
    1 ≤ m ∧ m < n ∧
    st.word = ov n rev m side ∧
    st.lastMove = some (ostep n rev side) ∧
    (∀ v ∈ st.visited, ∃ i ≤ m, ∃ b : Bool, v = ov n rev i b) ∧
    ov n rev 0 false ∈ st.visited ∧
    (hasZeroS = true → ov n rev 0 true ∈ st.visited) ∧
    (hasZeroS = false → ov n rev 0 true ∉ st.visited) ∧
    ov n rev m (!side) ∉ st.visited ∧
    ov n rev (m - 1) side ∈ st.visited ∧
    (2 ≤ m → ov n rev (m - 1) (!side) ∉ st.visited)

private lemma ladder3Inv_prev_opp_not_mem {n : ℕ} {rev : Bool} {m : ℕ} {side hasZeroS : Bool}
    {st : RelatorState (DihedralGroup n)} (hinv : Ladder3Inv n rev m side hasZeroS st)
    (hm2 : 2 ≤ m ∨ (side = false ∧ hasZeroS = false)) :
    ov n rev (m - 1) (!side) ∉ st.visited := by
  rcases hinv with ⟨_, hm1, _, _, _, _, _, _, hno0s, _, _, hm2_not⟩
  rcases hm2 with hm2 | ⟨rfl, rfl⟩
  · exact hm2_not hm2
  · by_cases hm2' : 2 ≤ m
    · exact hm2_not hm2'
    · have hm_eq : m = 1 := by omega
      subst hm_eq
      simpa using hno0s rfl

private lemma ladder3Inv_step_fwd {n : ℕ} {rev : Bool} {m : ℕ} {side hasZeroS : Bool}
    {st : RelatorState (DihedralGroup n)} (hinv : Ladder3Inv n rev m side hasZeroS st)
    (hm1 : m + 1 < n) :
    ¬ st.IsRelatorMove (ostep n rev side) ∧
      Ladder3Inv n rev (m + 1) side hasZeroS (st.step (ostep n rev side)) := by
  rcases hinv with ⟨hno, hm_pos, hmn, hword, _, hvis, h0f, h0t, hno0t, hunvis, _, _⟩
  have hnotrel : ¬ st.IsRelatorMove (ostep n rev side) := by
    rw [RelatorState.isRelatorMove_def, hword, ov_mul_ostep]
    exact ov_not_mem_visited_of_bound (by omega) hm1 side hvis
  refine ⟨hnotrel, RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel, hno⟩, by omega, hm1, ?_,
    rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [RelatorState.word_step, hword, ov_mul_ostep]
  · intro v hv
    rw [RelatorState.visited_step, hword, ov_mul_ostep, List.mem_cons] at hv
    rcases hv with rfl | hvst
    · exact ⟨m + 1, le_rfl, side, rfl⟩
    · obtain ⟨i, hi, b, heq⟩ := hvis v hvst
      exact ⟨i, by omega, b, heq⟩
  · rw [RelatorState.visited_step, List.mem_cons]
    exact Or.inr h0f
  · intro ht
    rw [RelatorState.visited_step, List.mem_cons]
    exact Or.inr (h0t ht)
  · intro hf
    rw [RelatorState.visited_step, hword, ov_mul_ostep, List.mem_cons, not_or]
    refine ⟨?_, hno0t hf⟩
    intro heq
    have h0 := (ov_eq_iff (by omega) hm1).mp heq
    omega
  · rw [RelatorState.visited_step, hword, ov_mul_ostep, List.mem_cons, not_or]
    refine ⟨fun h ↦ ov_ne_opp n rev (m + 1) (m + 1) side h.symm, ?_⟩
    exact ov_not_mem_visited_of_bound (by omega) hm1 (!side) hvis
  · rw [RelatorState.visited_step, List.mem_cons, Nat.add_sub_cancel, ← hword]
    exact Or.inr (RelatorState.word_mem_visited st)
  · intro _
    rw [RelatorState.visited_step, hword, ov_mul_ostep, Nat.add_sub_cancel, List.mem_cons, not_or]
    exact ⟨fun h ↦ ov_ne_opp n rev m (m + 1) (!side) (by simpa using h), hunvis⟩

end Helpers

/-! ### 3. Local Forcing and Endgame Gadgets -/

section Gadgets

private lemma ladder3Inv_sr_zero_forced_step {n : ℕ} [NeZero n] (hn : 4 ≤ n) (rev : Bool)
    {m : ℕ} {side hasZeroS : Bool} {st : RelatorState (DihedralGroup n)}
    (hinv : Ladder3Inv n rev m side hasZeroS st)
    (hm2 : 2 ≤ m ∨ (side = false ∧ hasZeroS = false)) (hm1 : m + 1 < n) :
    let st1 := st.step (DihedralGroup.sr 0)
    let st2 := st1.step (ostep n rev (!side))
    ¬ st.IsRelatorMove (DihedralGroup.sr 0) ∧
      st2.IsNoRepeat ∧
      st2.word = ov n rev (m + 1) (!side) ∧
      st2.visited = ov n rev (m + 1) (!side) :: ov n rev m (!side) :: st.visited ∧
      st2.turn = st.turn + 2 ∧
      relOutcome (dihedralGenSet n) 3 st1 = relOutcome (dihedralGenSet n) 3 st2 := by
  intro st1 st2
  have hn3 : 3 ≤ n := by omega
  have hprev_opp := ladder3Inv_prev_opp_not_mem hinv hm2
  rcases hinv with ⟨hno, hmp, hmn, hword, _, hvis, _, _, _, hunvis, hprev, _⟩
  have hnotrel0 : ¬ st.IsRelatorMove (DihedralGroup.sr 0) := by
    rw [RelatorState.isRelatorMove_def, hword, ov_mul_sr_zero]
    exact hunvis
  have hno1 : st1.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel0, hno⟩
  have hword1 : st1.word = ov n rev m (!side) := by
    dsimp only [st1]
    rw [RelatorState.word_step, hword, ov_mul_sr_zero]
  have hleg1 : ∀ s, st1.IsLegalMove (dihedralGenSet n) s ↔
      s = ostep n rev (!side) ∨ s = ostep n rev side := by
    intro s
    simpa using dihedral_legal_of_last_sr_zero_ostep rev (!side)
      (st := st1) (RelatorState.lastMove_step _ _)
  have hnotrel1_fwd : ¬ st1.IsRelatorMove (ostep n rev (!side)) := by
    rw [RelatorState.isRelatorMove_def, hword1, ov_mul_ostep]
    dsimp only [st1]
    rw [RelatorState.visited_step, hword, ov_mul_sr_zero, List.mem_cons]
    rintro (h | h)
    · have := (ov_eq_iff hm1 hmn).mp h; omega
    · exact ov_not_mem_visited_of_bound (by omega) hm1 (!side) hvis h
  have hnotrel1_bad : ¬ st1.IsRelatorMove (ostep n rev side) := by
    rw [RelatorState.isRelatorMove_def, hword1, ov_mul_ostep_opp' rev hmp side]
    dsimp only [st1]
    rw [RelatorState.visited_step, hword, ov_mul_sr_zero, List.mem_cons]
    rintro (h | h)
    · have := (ov_eq_iff (by omega) hmn).mp h; omega
    · exact hprev_opp h
  have hbad1 : relOutcome (dihedralGenSet n) 3 (st1.step (ostep n rev side)) =
      ⟨(st1.turn + 1) % 3, Nat.mod_lt _ (by decide)⟩ := by
    have hno1b : (st1.step (ostep n rev side)).IsNoRepeat :=
      RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel1_bad, hno1⟩
    refine relOutcome_eq_turn_of_exists_relatorMove hno1b ⟨DihedralGroup.sr 0, ?_, ?_⟩
    · exact (dihedral_legal_of_last_ostep hn3 rev side (RelatorState.lastMove_step _ _)).mpr
        (Or.inr rfl)
    · rw [RelatorState.isRelatorMove_def, RelatorState.word_step, hword1,
        ov_mul_ostep_opp' rev hmp side, ov_mul_sr_zero']
      rw [RelatorState.visited_step, List.mem_cons]; right
      dsimp only [st1]
      rw [RelatorState.visited_step, List.mem_cons]
      exact Or.inr hprev
  have heq1 : relOutcome (dihedralGenSet n) 3 st1 = relOutcome (dihedralGenSet n) 3 st2 :=
    relOutcome_three_avoid_next hno1 hleg1 hnotrel1_fwd hnotrel1_bad hbad1
  have hno2 : st2.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel1_fwd, hno1⟩
  have hword2 : st2.word = ov n rev (m + 1) (!side) := by
    dsimp only [st2]
    rw [RelatorState.word_step, hword1, ov_mul_ostep]
  have hvis2 : st2.visited = ov n rev (m + 1) (!side) :: ov n rev m (!side) :: st.visited := by
    dsimp only [st2, st1]
    rw [RelatorState.visited_step, RelatorState.word_step, hword, ov_mul_sr_zero, ov_mul_ostep,
      RelatorState.visited_step, hword, ov_mul_sr_zero]
  have hturn2 : st2.turn = st.turn + 2 := by
    dsimp only [st2, st1]
    simp only [RelatorState.turn_step]
  exact ⟨hnotrel0, hno2, hword2, hvis2, hturn2, heq1⟩

private lemma step2_forcing {n : ℕ} [NeZero n] (hn : 4 ≤ n) (rev : Bool) {m : ℕ}
    {side hasZeroS : Bool} {st : RelatorState (DihedralGroup n)}
    (hinv : Ladder3Inv n rev m side hasZeroS st)
    (hm2 : 2 ≤ m ∨ (side = false ∧ hasZeroS = false)) (hm_bound : m + 2 < n) :
    let st1 := st.step (DihedralGroup.sr 0)
    let st2 := st1.step (ostep n rev (!side))
    let st3 := st2.step (ostep n rev (!side))
    ¬ st.IsRelatorMove (DihedralGroup.sr 0) ∧
      Ladder3Inv n rev (m + 2) (!side) hasZeroS st3 ∧
      st3.turn = st.turn + 3 ∧
      relOutcome (dihedralGenSet n) 3 (st.step (DihedralGroup.sr 0)) =
        relOutcome (dihedralGenSet n) 3 st3 := by
  intro st1 st2 st3
  have hn3 : 3 ≤ n := by omega
  obtain ⟨hnotrel0, hno2, hword2, hvis2, hturn2, heq1⟩ :=
    ladder3Inv_sr_zero_forced_step hn rev hinv hm2 (by omega)
  rcases hinv with ⟨_, hm1, hmn, hword, _, hvis, h0f, h0t, hno0t, _, _, _⟩
  have hleg2 : ∀ s, st2.IsLegalMove (dihedralGenSet n) s ↔
      s = ostep n rev (!side) ∨ s = DihedralGroup.sr 0 :=
    fun s ↦ dihedral_legal_of_last_ostep hn3 rev (!side) (RelatorState.lastMove_step _ _)
  have hnotrel2_fwd : ¬ st2.IsRelatorMove (ostep n rev (!side)) := by
    rw [RelatorState.isRelatorMove_def, hword2, ov_mul_ostep, hvis2]
    simp only [List.mem_cons]
    rintro (h | h | h)
    · have := (ov_eq_iff hm_bound (by omega)).mp h; omega
    · have := (ov_eq_iff hm_bound hmn).mp h; omega
    · exact ov_not_mem_visited_of_bound (by omega) hm_bound (!side) hvis h
  have hnotrel2_bad : ¬ st2.IsRelatorMove (DihedralGroup.sr 0) := by
    rw [RelatorState.isRelatorMove_def, hword2, ov_mul_sr_zero', hvis2]
    simp only [List.mem_cons]
    rintro (h | h | h)
    · exact ov_ne_opp n rev (m + 1) (m + 1) side h
    · exact ov_ne_opp n rev (m + 1) m side h
    · exact ov_not_mem_visited_of_bound (by omega) (by omega) side hvis h
  have hbad2 : relOutcome (dihedralGenSet n) 3 (st2.step (DihedralGroup.sr 0)) =
      ⟨(st2.turn + 1) % 3, Nat.mod_lt _ (by decide)⟩ := by
    have hno2b : (st2.step (DihedralGroup.sr 0)).IsNoRepeat :=
      RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel2_bad, hno2⟩
    refine relOutcome_eq_turn_of_exists_relatorMove hno2b ⟨ostep n rev (!side), ?_, ?_⟩
    · exact (dihedral_legal_of_last_sr_zero_ostep rev (!side)
        (RelatorState.lastMove_step _ _)).mpr (Or.inl rfl)
    · rw [RelatorState.isRelatorMove_def, RelatorState.word_step, hword2, ov_mul_sr_zero',
        ov_mul_ostep_opp rev (by omega) side, show m + 1 - 1 = m by omega, ← hword]
      rw [RelatorState.visited_step, List.mem_cons]; right
      rw [hvis2, List.mem_cons]; right
      rw [List.mem_cons]; right
      exact RelatorState.word_mem_visited st
  have heq2 : relOutcome (dihedralGenSet n) 3 st2 = relOutcome (dihedralGenSet n) 3 st3 :=
    relOutcome_three_avoid_next hno2 hleg2 hnotrel2_fwd hnotrel2_bad hbad2
  have hword3 : st3.word = ov n rev (m + 2) (!side) := by
    dsimp only [st3]
    rw [RelatorState.word_step, hword2, ov_mul_ostep]
  have hvis3_eq : st3.visited = ov n rev (m + 2) (!side) :: ov n rev (m + 1) (!side) ::
      ov n rev m (!side) :: st.visited := by
    dsimp only [st3]
    rw [RelatorState.visited_step, hword2, ov_mul_ostep, hvis2]
  refine ⟨hnotrel0, ⟨RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel2_fwd, hno2⟩, by omega,
    hm_bound, hword3, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, heq1.trans heq2⟩
  · intro v hv
    rw [hvis3_eq] at hv
    simp only [List.mem_cons] at hv
    rcases hv with rfl | rfl | rfl | hvst
    · exact ⟨m + 2, le_rfl, !side, rfl⟩
    · exact ⟨m + 1, by omega, !side, rfl⟩
    · exact ⟨m, by omega, !side, rfl⟩
    · obtain ⟨i, hi, b, heq⟩ := hvis v hvst
      exact ⟨i, by omega, b, heq⟩
  · rw [hvis3_eq]
    simp only [List.mem_cons]
    exact Or.inr (Or.inr (Or.inr h0f))
  · intro ht
    rw [hvis3_eq]
    simp only [List.mem_cons]
    exact Or.inr (Or.inr (Or.inr (h0t ht)))
  · intro hf
    rw [hvis3_eq]
    simp only [List.mem_cons, not_or]
    refine ⟨?_, ?_, ?_, hno0t hf⟩
    · intro heq; have := (ov_eq_iff (by omega) hm_bound).mp heq; omega
    · intro heq; have := (ov_eq_iff (by omega) (by omega)).mp heq; omega
    · intro heq; have := (ov_eq_iff (by omega) hmn).mp heq; omega
  · rw [hvis3_eq, Bool.not_not]
    simp only [List.mem_cons, not_or]
    refine ⟨ov_ne_opp n rev (m + 2) (m + 2) side, ov_ne_opp n rev (m + 2) (m + 1) side,
      ov_ne_opp n rev (m + 2) m side,
      ov_not_mem_visited_of_bound (by omega) hm_bound side hvis⟩
  · rw [hvis3_eq, show m + 2 - 1 = m + 1 by omega]
    simp
  · intro _
    rw [hvis3_eq, show m + 2 - 1 = m + 1 by omega, Bool.not_not]
    simp only [List.mem_cons, not_or]
    refine ⟨ov_ne_opp n rev (m + 1) (m + 2) side, ov_ne_opp n rev (m + 1) (m + 1) side,
      ov_ne_opp n rev (m + 1) m side,
      ov_not_mem_visited_of_bound (by omega) (by omega) side hvis⟩
  · dsimp only [st3]
    rw [RelatorState.turn_step, hturn2]

private lemma end_n_minus_3 {n : ℕ} [NeZero n] (hn : 5 ≤ n) (rev : Bool) {side hasZeroS : Bool}
    {st : RelatorState (DihedralGroup n)}
    (hinv : Ladder3Inv n rev (n - 3) side hasZeroS st)
    (htarget : ov n rev 0 (!side) ∈ st.visited) :
    ¬ st.IsRelatorMove (DihedralGroup.sr 0) ∧
      relOutcome (dihedralGenSet n) 3 (st.step (DihedralGroup.sr 0)) =
        ⟨st.turn % 3, Nat.mod_lt _ (by decide)⟩ := by
  have hn3 : 3 ≤ n := by omega
  obtain ⟨hnotrel0, hno2, hword2, hvis2, hturn2, heq1⟩ :=
    ladder3Inv_sr_zero_forced_step (by omega) rev hinv (Or.inl (by omega)) (by omega)
  rw [show n - 3 + 1 = n - 2 by omega] at hword2 hvis2
  rcases hinv with ⟨_, _, _, hword, _, hvis, _, _, _, _, _, _⟩
  set st2 := (st.step (DihedralGroup.sr 0)).step (ostep n rev (!side))
  have hleg2 : ∀ s, st2.IsLegalMove (dihedralGenSet n) s ↔
      s = ostep n rev (!side) ∨ s = DihedralGroup.sr 0 :=
    fun s ↦ dihedral_legal_of_last_ostep hn3 rev (!side) (RelatorState.lastMove_step _ _)
  have hnotrel2_fwd : ¬ st2.IsRelatorMove (ostep n rev (!side)) := by
    rw [RelatorState.isRelatorMove_def, hword2, ov_mul_ostep, show n - 2 + 1 = n - 1 by omega,
      hvis2]
    simp only [List.mem_cons]
    rintro (h | h | h)
    · have := (ov_eq_iff (by omega) (by omega)).mp h; omega
    · have := (ov_eq_iff (by omega) (by omega)).mp h; omega
    · exact ov_not_mem_visited_of_bound (by omega) (by omega) (!side) hvis h
  have hnotrel2_s : ¬ st2.IsRelatorMove (DihedralGroup.sr 0) := by
    rw [RelatorState.isRelatorMove_def, hword2, ov_mul_sr_zero', hvis2]
    simp only [List.mem_cons]
    rintro (h | h | h)
    · exact ov_ne_opp n rev (n - 2) (n - 2) side h
    · exact ov_ne_opp n rev (n - 2) (n - 3) side h
    · exact ov_not_mem_visited_of_bound (by omega) (by omega) side hvis h
  have hturn2_next : (⟨(st2.turn + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) =
      ⟨st.turn % 3, Nat.mod_lt _ (by decide)⟩ := by
    refine Fin.ext ?_
    dsimp only
    rw [hturn2]
    omega
  have hwin2_fwd : relOutcome (dihedralGenSet n) 3 (st2.step (ostep n rev (!side))) =
      ⟨st.turn % 3, Nat.mod_lt _ (by decide)⟩ := by
    have hno2f : (st2.step (ostep n rev (!side))).IsNoRepeat :=
      RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel2_fwd, hno2⟩
    rw [← hturn2_next]
    refine relOutcome_eq_turn_of_exists_relatorMove hno2f ⟨ostep n rev (!side), ?_, ?_⟩
    · exact (dihedral_legal_of_last_ostep hn3 rev (!side) (RelatorState.lastMove_step _ _)).mpr
        (Or.inl rfl)
    · rw [RelatorState.isRelatorMove_def, RelatorState.word_step, hword2, ov_mul_ostep,
        show n - 2 + 1 = n - 1 by omega, ov_mul_ostep, show n - 1 + 1 = n by omega,
        ov_n_eq_zero, RelatorState.visited_step, List.mem_cons]
      right
      rw [hvis2, List.mem_cons]; right
      rw [List.mem_cons]; right
      exact htarget
  have hwin2_s : relOutcome (dihedralGenSet n) 3 (st2.step (DihedralGroup.sr 0)) =
      ⟨st.turn % 3, Nat.mod_lt _ (by decide)⟩ := by
    have hno2s : (st2.step (DihedralGroup.sr 0)).IsNoRepeat :=
      RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel2_s, hno2⟩
    rw [← hturn2_next]
    refine relOutcome_eq_turn_of_exists_relatorMove hno2s ⟨ostep n rev (!side), ?_, ?_⟩
    · exact (dihedral_legal_of_last_sr_zero_ostep rev (!side)
        (RelatorState.lastMove_step _ _)).mpr (Or.inl rfl)
    · rw [RelatorState.isRelatorMove_def, RelatorState.word_step, hword2, ov_mul_sr_zero',
        ov_mul_ostep_opp rev (by omega) side, show n - 2 - 1 = n - 3 by omega, ← hword]
      rw [RelatorState.visited_step, List.mem_cons]; right
      rw [hvis2, List.mem_cons]; right
      rw [List.mem_cons]; right
      exact RelatorState.word_mem_visited st
  exact ⟨hnotrel0, heq1.trans (relOutcome_three_of_both_eq hno2 hleg2 hnotrel2_fwd hnotrel2_s
    hwin2_fwd hwin2_s)⟩

private lemma end_n_minus_2_true {n : ℕ} [NeZero n] (hn : 4 ≤ n) (rev : Bool)
    {side hasZeroS : Bool} {st : RelatorState (DihedralGroup n)}
    (hinv : Ladder3Inv n rev (n - 2) side hasZeroS st)
    (htarget : ov n rev 0 (!side) ∈ st.visited) :
    ¬ st.IsRelatorMove (DihedralGroup.sr 0) ∧
      relOutcome (dihedralGenSet n) 3 (st.step (DihedralGroup.sr 0)) =
        ⟨(st.turn + 2) % 3, Nat.mod_lt _ (by decide)⟩ := by
  have hn3 : 3 ≤ n := by omega
  obtain ⟨hnotrel0, hno2, hword2, hvis2, hturn2, heq1⟩ :=
    ladder3Inv_sr_zero_forced_step hn rev hinv (Or.inl (by omega)) (by omega)
  rw [show n - 2 + 1 = n - 1 by omega] at hword2 hvis2
  set st2 := (st.step (DihedralGroup.sr 0)).step (ostep n rev (!side))
  have hwin2 : relOutcome (dihedralGenSet n) 3 st2 =
      ⟨(st.turn + 2) % 3, Nat.mod_lt _ (by decide)⟩ := by
    rw [← hturn2]
    refine relOutcome_eq_turn_of_exists_relatorMove hno2 ⟨ostep n rev (!side), ?_, ?_⟩
    · exact (dihedral_legal_of_last_ostep hn3 rev (!side) (RelatorState.lastMove_step _ _)).mpr
        (Or.inl rfl)
    · rw [RelatorState.isRelatorMove_def, hword2, ov_mul_ostep,
        show n - 1 + 1 = n by omega, ov_n_eq_zero, hvis2]
      right; right; exact htarget
  exact ⟨hnotrel0, heq1.trans hwin2⟩

private lemma end_n_minus_2_false {n : ℕ} [NeZero n] (hn : 4 ≤ n) (rev : Bool)
    {st : RelatorState (DihedralGroup n)}
    (hinv : Ladder3Inv n rev (n - 2) false false st) :
    ¬ st.IsRelatorMove (DihedralGroup.sr 0) ∧
      relOutcome (dihedralGenSet n) 3 (st.step (DihedralGroup.sr 0)) =
        ⟨st.turn % 3, Nat.mod_lt _ (by decide)⟩ := by
  have hn3 : 3 ≤ n := by omega
  obtain ⟨hnotrel0, hno2, hword2, hvis2, hturn2, heq1⟩ :=
    ladder3Inv_sr_zero_forced_step hn rev hinv (Or.inl (by omega)) (by omega)
  simp only [Bool.not_false] at hword2 hvis2
  rw [show n - 2 + 1 = n - 1 by omega] at hword2 hvis2
  rcases hinv with ⟨_, _, _, _, _, hvis, h0f, _, hno0t, _, _, _⟩
  have h0t_not : ov n rev 0 true ∉ st.visited := hno0t rfl
  set st2 := (st.step (DihedralGroup.sr 0)).step (ostep n rev true)
  have hleg2 : ∀ s, st2.IsLegalMove (dihedralGenSet n) s ↔
      s = ostep n rev true ∨ s = DihedralGroup.sr 0 :=
    fun s ↦ dihedral_legal_of_last_ostep hn3 rev true (RelatorState.lastMove_step _ _)
  have hnotrel2_fwd : ¬ st2.IsRelatorMove (ostep n rev true) := by
    rw [RelatorState.isRelatorMove_def, hword2, ov_mul_ostep,
      show n - 1 + 1 = n by omega, ov_n_eq_zero, hvis2]
    simp only [List.mem_cons]
    rintro (h | h | h)
    · have := (ov_eq_iff (by omega) (by omega)).mp h; omega
    · have := (ov_eq_iff (by omega) (by omega)).mp h; omega
    · exact h0t_not h
  have hnotrel2_s : ¬ st2.IsRelatorMove (DihedralGroup.sr 0) := by
    rw [RelatorState.isRelatorMove_def, hword2, ov_mul_sr_zero]
    simp only [Bool.not_true, hvis2, List.mem_cons]
    rintro (h | h | h)
    · exact ov_ne_opp n rev (n - 1) (n - 1) false h
    · exact ov_ne_opp n rev (n - 1) (n - 2) false h
    · exact ov_not_mem_visited_of_bound (by omega) (by omega) false hvis h
  have hturn2_next : (⟨(st2.turn + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) =
      ⟨st.turn % 3, Nat.mod_lt _ (by decide)⟩ := by
    refine Fin.ext ?_
    dsimp only [st2]
    rw [show ostep n rev true = ostep n rev (!false) by rfl, hturn2]
    omega
  have hwin2_fwd : relOutcome (dihedralGenSet n) 3 (st2.step (ostep n rev true)) =
      ⟨st.turn % 3, Nat.mod_lt _ (by decide)⟩ := by
    have hno2f : (st2.step (ostep n rev true)).IsNoRepeat :=
      RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel2_fwd, hno2⟩
    rw [← hturn2_next]
    refine relOutcome_eq_turn_of_exists_relatorMove hno2f ⟨DihedralGroup.sr 0, ?_, ?_⟩
    · exact (dihedral_legal_of_last_ostep hn3 rev true (RelatorState.lastMove_step _ _)).mpr
        (Or.inr rfl)
    · rw [RelatorState.isRelatorMove_def, RelatorState.word_step, hword2, ov_mul_ostep,
        show n - 1 + 1 = n by omega, ov_n_eq_zero, ov_mul_sr_zero]
      simp only [Bool.not_true]
      rw [RelatorState.visited_step, List.mem_cons]; right
      rw [hvis2, List.mem_cons]; right
      rw [List.mem_cons]; right
      exact h0f
  have hwin2_s : relOutcome (dihedralGenSet n) 3 (st2.step (DihedralGroup.sr 0)) =
      ⟨st.turn % 3, Nat.mod_lt _ (by decide)⟩ := by
    have hno2s : (st2.step (DihedralGroup.sr 0)).IsNoRepeat :=
      RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel2_s, hno2⟩
    rw [← hturn2_next]
    refine relOutcome_eq_turn_of_exists_relatorMove hno2s ⟨ostep n rev false, ?_, ?_⟩
    · exact (dihedral_legal_of_last_sr_zero_ostep rev false
        (RelatorState.lastMove_step _ _)).mpr (Or.inl rfl)
    · rw [RelatorState.isRelatorMove_def, RelatorState.word_step, hword2, ov_mul_sr_zero]
      simp only [Bool.not_true]
      rw [ov_mul_ostep, show n - 1 + 1 = n by omega, ov_n_eq_zero]
      rw [RelatorState.visited_step, List.mem_cons]; right
      rw [hvis2, List.mem_cons]; right
      rw [List.mem_cons]; right
      exact h0f
  exact ⟨hnotrel0, heq1.trans (relOutcome_three_of_both_eq hno2 hleg2 hnotrel2_fwd hnotrel2_s
    hwin2_fwd hwin2_s)⟩

private lemma end_n_minus_1 {n : ℕ} [NeZero n] (hn : 3 ≤ n) (rev : Bool)
    {st : RelatorState (DihedralGroup n)}
    (hinv : Ladder3Inv n rev (n - 1) true false st) :
    relOutcome (dihedralGenSet n) 3 st =
      ⟨(st.turn + 1) % 3, Nat.mod_lt _ (by decide)⟩ := by
  rcases hinv with ⟨hno, _, _, hword, hlast, _, h0f, _, hno0t, hunvis, _, _⟩
  have h0t_not : ov n rev 0 true ∉ st.visited := hno0t rfl
  have hleg : ∀ s, st.IsLegalMove (dihedralGenSet n) s ↔
      s = ostep n rev true ∨ s = DihedralGroup.sr 0 :=
    fun s ↦ dihedral_legal_of_last_ostep hn rev true hlast
  have hnotrel_fwd : ¬ st.IsRelatorMove (ostep n rev true) := by
    rw [RelatorState.isRelatorMove_def, hword, ov_mul_ostep,
      show n - 1 + 1 = n by omega, ov_n_eq_zero]
    exact h0t_not
  have hnotrel_s : ¬ st.IsRelatorMove (DihedralGroup.sr 0) := by
    rw [RelatorState.isRelatorMove_def, hword, ov_mul_sr_zero]
    exact hunvis
  have hwin_fwd : relOutcome (dihedralGenSet n) 3 (st.step (ostep n rev true)) =
      ⟨(st.turn + 1) % 3, Nat.mod_lt _ (by decide)⟩ := by
    have hnof : (st.step (ostep n rev true)).IsNoRepeat :=
      RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel_fwd, hno⟩
    refine relOutcome_eq_turn_of_exists_relatorMove hnof ⟨DihedralGroup.sr 0, ?_, ?_⟩
    · exact (dihedral_legal_of_last_ostep hn rev true (RelatorState.lastMove_step _ _)).mpr
        (Or.inr rfl)
    · rw [RelatorState.isRelatorMove_def, RelatorState.word_step, hword, ov_mul_ostep,
        show n - 1 + 1 = n by omega, ov_n_eq_zero, ov_mul_sr_zero]
      simp only [Bool.not_true]
      rw [RelatorState.visited_step, List.mem_cons]
      exact Or.inr h0f
  have hwin_s : relOutcome (dihedralGenSet n) 3 (st.step (DihedralGroup.sr 0)) =
      ⟨(st.turn + 1) % 3, Nat.mod_lt _ (by decide)⟩ := by
    have hnos : (st.step (DihedralGroup.sr 0)).IsNoRepeat :=
      RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel_s, hno⟩
    refine relOutcome_eq_turn_of_exists_relatorMove hnos ⟨ostep n rev false, ?_, ?_⟩
    · exact (dihedral_legal_of_last_sr_zero_ostep rev false
        (RelatorState.lastMove_step _ _)).mpr (Or.inl rfl)
    · rw [RelatorState.isRelatorMove_def, RelatorState.word_step, hword, ov_mul_sr_zero]
      simp only [Bool.not_true]
      rw [ov_mul_ostep, show n - 1 + 1 = n by omega, ov_n_eq_zero]
      rw [RelatorState.visited_step, List.mem_cons]
      exact Or.inr h0f
  exact relOutcome_three_of_both_eq hno hleg hnotrel_fwd hnotrel_s hwin_fwd hwin_s

end Gadgets

/-! ### 4. Ladder Inductions and Initial Position Reductions -/

section Ladders

private lemma relOutcome_ladder_win_n_minus_3 {n : ℕ} [NeZero n] (hn : 5 ≤ n) (rev : Bool)
    (d m : ℕ) (side hasZeroS : Bool) (st : RelatorState (DihedralGroup n))
    (hinv : Ladder3Inv n rev m side hasZeroS st)
    (hm2 : 2 ≤ m ∨ (side = false ∧ hasZeroS = false))
    (hdiff : m + 2 * d = n - 3)
    (hside : hasZeroS = true ∨ xor side (decide (d % 2 = 1)) = true) :
    relOutcome (dihedralGenSet n) 3 st = ⟨st.turn % 3, Nat.mod_lt _ (by decide)⟩ := by
  induction d generalizing m side st with
  | zero =>
    have hmeq : m = n - 3 := by omega
    subst hmeq
    have hinv' : Ladder3Inv n rev (n - 3) side hasZeroS st := hinv
    have htarget : ov n rev 0 (!side) ∈ st.visited := by
      rcases hinv with ⟨_, _, _, _, _, _, h0f, h0t, _, _, _, _⟩
      rcases hside with rfl | hs
      · cases side
        · exact h0t rfl
        · exact h0f
      · have hst : side = true := by simpa using hs
        subst hst
        exact h0f
    obtain ⟨hnotrel, hwin⟩ := end_n_minus_3 hn rev hinv' htarget
    have hleg : st.IsLegalMove (dihedralGenSet n) (DihedralGroup.sr 0) :=
      (dihedral_legal_of_last_ostep (by omega) rev side hinv'.2.2.2.2.1).mpr (Or.inr rfl)
    have hle := relOutcome_step_le (n := 3) hinv'.1 hleg hnotrel
    rw [hwin, playerRank_self] at hle
    exact playerRank_inj ⟨st.turn % 3, Nat.mod_lt _ (by decide)⟩
      (by rw [playerRank_self]; exact Nat.eq_zero_of_le_zero hle)
  | succ k ih =>
    have hstep := step2_forcing (by omega) rev hinv hm2 (by omega)
    rcases hstep with ⟨hnotrel, hinv3, hturn3, heq3⟩
    have hpar_flip : (k + 1) % 2 = 1 ↔ k % 2 ≠ 1 := by omega
    have hxor : xor (!side) (decide (k % 2 = 1)) = xor side (decide ((k + 1) % 2 = 1)) := by
      cases side <;> by_cases hk : k % 2 = 1 <;> simp [hk, hpar_flip]
    have hside' : hasZeroS = true ∨ xor (!side) (decide (k % 2 = 1)) = true := by
      rw [hxor]; exact hside
    have hih := ih (m + 2) (!side) _ hinv3 (Or.inl (by omega)) (by omega) hside'
    have hturn_eq : (⟨(((st.step (DihedralGroup.sr 0)).step (ostep n rev (!side))).step
        (ostep n rev (!side))).turn % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) =
        ⟨st.turn % 3, Nat.mod_lt _ (by decide)⟩ := by
      refine Fin.ext ?_
      dsimp only
      rw [hturn3]
      simp
    rw [hturn_eq] at hih
    have hwin_s : relOutcome (dihedralGenSet n) 3 (st.step (DihedralGroup.sr 0)) =
        ⟨st.turn % 3, Nat.mod_lt _ (by decide)⟩ := heq3.trans hih
    have hleg : st.IsLegalMove (dihedralGenSet n) (DihedralGroup.sr 0) :=
      (dihedral_legal_of_last_ostep (by omega) rev side hinv.2.2.2.2.1).mpr (Or.inr rfl)
    have hle := relOutcome_step_le (n := 3) hinv.1 hleg hnotrel
    rw [hwin_s, playerRank_self] at hle
    exact playerRank_inj ⟨st.turn % 3, Nat.mod_lt _ (by decide)⟩
      (by rw [playerRank_self]; exact Nat.eq_zero_of_le_zero hle)

private lemma relOutcome_ladder_win_n_minus_2_false {n : ℕ} [NeZero n] (hn : 4 ≤ n) (rev : Bool)
    (d m : ℕ) (side : Bool) (st : RelatorState (DihedralGroup n))
    (hinv : Ladder3Inv n rev m side false st) (hm2 : 2 ≤ m)
    (hdiff : m + 2 * d = n - 2) (hside : xor side (decide (d % 2 = 1)) = false) :
    relOutcome (dihedralGenSet n) 3 st = ⟨st.turn % 3, Nat.mod_lt _ (by decide)⟩ := by
  induction d generalizing m side st with
  | zero =>
    have hmeq : m = n - 2 := by omega
    have hs : side = false := by simpa using hside
    subst hmeq hs
    obtain ⟨hnotrel, hwin⟩ := end_n_minus_2_false hn rev hinv
    have hleg : st.IsLegalMove (dihedralGenSet n) (DihedralGroup.sr 0) :=
      (dihedral_legal_of_last_ostep (by omega) rev false hinv.2.2.2.2.1).mpr (Or.inr rfl)
    have hle := relOutcome_step_le (n := 3) hinv.1 hleg hnotrel
    rw [hwin, playerRank_self] at hle
    exact playerRank_inj ⟨st.turn % 3, Nat.mod_lt _ (by decide)⟩
      (by rw [playerRank_self]; exact Nat.eq_zero_of_le_zero hle)
  | succ k ih =>
    have hstep := step2_forcing hn rev hinv (Or.inl hm2) (by omega)
    rcases hstep with ⟨hnotrel, hinv3, hturn3, heq3⟩
    have hpar_flip : (k + 1) % 2 = 1 ↔ k % 2 ≠ 1 := by omega
    have hxor : xor (!side) (decide (k % 2 = 1)) = xor side (decide ((k + 1) % 2 = 1)) := by
      cases side <;> by_cases hk : k % 2 = 1 <;> simp [hk, hpar_flip]
    have hih := ih (m + 2) (!side) _ hinv3 (by omega) (by omega) (by rw [hxor]; exact hside)
    have hturn_eq : (⟨(((st.step (DihedralGroup.sr 0)).step (ostep n rev (!side))).step
        (ostep n rev (!side))).turn % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) =
        ⟨st.turn % 3, Nat.mod_lt _ (by decide)⟩ := by
      refine Fin.ext ?_
      dsimp only
      rw [hturn3]
      simp
    rw [hturn_eq] at hih
    have hleg : st.IsLegalMove (dihedralGenSet n) (DihedralGroup.sr 0) :=
      (dihedral_legal_of_last_ostep (by omega) rev side hinv.2.2.2.2.1).mpr (Or.inr rfl)
    have hle := relOutcome_step_le (n := 3) hinv.1 hleg hnotrel
    rw [heq3.trans hih, playerRank_self] at hle
    exact playerRank_inj ⟨st.turn % 3, Nat.mod_lt _ (by decide)⟩
      (by rw [playerRank_self]; exact Nat.eq_zero_of_le_zero hle)

private lemma relOutcome_ladder_4k_p2_loses {n : ℕ} [NeZero n] (hn : 4 ≤ n) (rev : Bool)
    (d m : ℕ) (side : Bool) (st : RelatorState (DihedralGroup n))
    (hinv : Ladder3Inv n rev m side false st) (hm2 : 2 ≤ m ∨ side = false)
    (hdiff : m + 2 * d = n - 1) (hside : xor side (decide (d % 2 = 1)) = true) :
    relOutcome (dihedralGenSet n) 3 st =
      ⟨(st.turn + 1) % 3, Nat.mod_lt _ (by decide)⟩ := by
  induction d generalizing m side st with
  | zero =>
    have hmeq : m = n - 1 := by omega
    have hs : side = true := by simpa using hside
    subst hmeq hs
    exact end_n_minus_1 (by omega) rev hinv
  | succ k ih =>
    have hm1 : 1 ≤ m := hinv.2.1
    have hstep := step2_forcing hn rev hinv
      (hm2.imp_right fun hs ↦ ⟨hs, rfl⟩) (by omega)
    rcases hstep with ⟨hnotrel_s, hinv3, hturn3, heq3⟩
    have hpar_flip : (k + 1) % 2 = 1 ↔ k % 2 ≠ 1 := by omega
    have hxor : xor (!side) (decide (k % 2 = 1)) = xor side (decide ((k + 1) % 2 = 1)) := by
      cases side <;> by_cases hk : k % 2 = 1 <;> simp [hk, hpar_flip]
    have hih := ih (m + 2) (!side) _ hinv3 (Or.inl (by omega)) (by omega)
      (by rw [hxor]; exact hside)
    have hturn_eq3 : (⟨((((st.step (DihedralGroup.sr 0)).step (ostep n rev (!side))).step
        (ostep n rev (!side))).turn + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) =
        ⟨(st.turn + 1) % 3, Nat.mod_lt _ (by decide)⟩ := by
      refine Fin.ext ?_
      dsimp only
      rw [hturn3]
      simp [Nat.add_mod]
    rw [hturn_eq3] at hih
    have hwin_s : relOutcome (dihedralGenSet n) 3 (st.step (DihedralGroup.sr 0)) =
        ⟨(st.turn + 1) % 3, Nat.mod_lt _ (by decide)⟩ := heq3.trans hih
    obtain ⟨hnotrel_f, hinv_f⟩ := ladder3Inv_step_fwd hinv (by omega)
    have hside_f : xor side (decide (k % 2 = 1)) = false := by
      cases side <;> by_cases hk : k % 2 = 1 <;> simp_all
    have hwin_f := relOutcome_ladder_win_n_minus_2_false hn rev k (m + 1) side
      (st.step (ostep n rev side)) hinv_f (by omega) (by omega) hside_f
    simp only [RelatorState.turn_step] at hwin_f
    have hleg : ∀ s, st.IsLegalMove (dihedralGenSet n) s ↔
        s = ostep n rev side ∨ s = DihedralGroup.sr 0 :=
      fun s ↦ dihedral_legal_of_last_ostep (by omega) rev side hinv.2.2.2.2.1
    exact relOutcome_three_of_both_eq hinv.1 hleg hnotrel_f hnotrel_s hwin_f
      hwin_s

private lemma relOutcome_ladder_even_sr0 {n : ℕ} [NeZero n] (hn : 4 ≤ n) (rev : Bool)
    (d m : ℕ) (side : Bool) (st : RelatorState (DihedralGroup n))
    (hinv : Ladder3Inv n rev m side true st) (hm2 : 2 ≤ m)
    (hdiff : m + 2 * d = n - 2) (hturn : st.turn % 3 = 0) :
    relOutcome (dihedralGenSet n) 3 st = 2 := by
  induction d generalizing m side st with
  | zero =>
    have hmeq : m = n - 2 := by omega
    subst hmeq
    have htarget : ov n rev 0 (!side) ∈ st.visited := by
      rcases hinv with ⟨_, _, _, _, _, _, h0f, h0t, _, _, _, _⟩
      cases side
      · exact h0t rfl
      · exact h0f
    obtain ⟨hnotrel_s, hwin_s⟩ := end_n_minus_2_true hn rev hinv htarget
    have hwin_s' : relOutcome (dihedralGenSet n) 3 (st.step (DihedralGroup.sr 0)) = 2 := by
      rw [hwin_s]
      refine Fin.ext ?_
      change (st.turn + 2) % 3 = 2
      omega
    rcases hinv with ⟨hno, _, _, hword, hlast, hvis, h0f, h0t, _, _, _, _⟩
    have hleg : ∀ s, st.IsLegalMove (dihedralGenSet n) s ↔
        s = ostep n rev side ∨ s = DihedralGroup.sr 0 :=
      fun s ↦ dihedral_legal_of_last_ostep (by omega) rev side hlast
    have hnotrel_f : ¬ st.IsRelatorMove (ostep n rev side) := by
      rw [RelatorState.isRelatorMove_def, hword, ov_mul_ostep, show n - 2 + 1 = n - 1 by omega]
      exact ov_not_mem_visited_of_bound (by omega) (by omega) side hvis
    have hwin_f : relOutcome (dihedralGenSet n) 3 (st.step (ostep n rev side)) = 1 := by
      have hnof : (st.step (ostep n rev side)).IsNoRepeat :=
        RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel_f, hno⟩
      have hturn_f : (⟨(st.step (ostep n rev side)).turn % 3, Nat.mod_lt _ (by decide)⟩ :
          Fin 3) = 1 := by
        refine Fin.ext ?_
        simp only [RelatorState.turn_step]
        omega
      rw [← hturn_f]
      refine relOutcome_eq_turn_of_exists_relatorMove hnof ⟨ostep n rev side, ?_, ?_⟩
      · exact (dihedral_legal_of_last_ostep (by omega) rev side
          (RelatorState.lastMove_step _ _)).mpr (Or.inl rfl)
      · rw [RelatorState.isRelatorMove_def, RelatorState.word_step, hword, ov_mul_ostep,
          show n - 2 + 1 = n - 1 by omega, ov_mul_ostep, show n - 1 + 1 = n by omega,
          ov_n_eq_zero, RelatorState.visited_step, List.mem_cons]
        right
        cases side
        · exact h0f
        · exact h0t rfl
    refine (relOutcome_three_of_two_legal hno (fun s ↦ (hleg s).trans or_comm)
      hnotrel_s hnotrel_f ?_).trans hwin_s'
    rw [hwin_s', hwin_f]
    have h0 : (⟨st.turn % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 0 := Fin.ext (by simp [hturn])
    rw [h0]
    decide
  | succ k ih =>
    have hn5 : 5 ≤ n := by omega
    have hstep := step2_forcing hn rev hinv (Or.inl hm2) (by omega)
    rcases hstep with ⟨hnotrel_s, hinv3, hturn3, heq3⟩
    have hih := ih (m + 2) (!side) _ hinv3 (by omega) (by omega) (by rw [hturn3]; omega)
    have hwin_s : relOutcome (dihedralGenSet n) 3 (st.step (DihedralGroup.sr 0)) = 2 :=
      heq3.trans hih
    obtain ⟨hnotrel_f, hinv_f⟩ := ladder3Inv_step_fwd hinv (by omega)
    have hwin_f_raw := relOutcome_ladder_win_n_minus_3 hn5 rev k (m + 1) side true
      (st.step (ostep n rev side)) hinv_f (Or.inl (by omega)) (by omega) (Or.inl rfl)
    have hwin_f : relOutcome (dihedralGenSet n) 3 (st.step (ostep n rev side)) = 1 := by
      rw [hwin_f_raw]
      refine Fin.ext ?_
      simp only [RelatorState.turn_step]
      omega
    have hleg : ∀ s, st.IsLegalMove (dihedralGenSet n) s ↔
        s = ostep n rev side ∨ s = DihedralGroup.sr 0 :=
      fun s ↦ dihedral_legal_of_last_ostep (by omega) rev side hinv.2.2.2.2.1
    refine (relOutcome_three_of_two_legal hinv.1 (fun s ↦ (hleg s).trans or_comm)
      hnotrel_s hnotrel_f ?_).trans hwin_s
    rw [hwin_s, hwin_f]
    have h0 : (⟨st.turn % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 0 := Fin.ext (by simp [hturn])
    rw [h0]
    decide

private lemma init_sr_zero_isNoRepeat (n : ℕ) :
    ((initialState (DihedralGroup n)).step (DihedralGroup.sr 0)).IsNoRepeat := by
  rw [RelatorState.isNoRepeat_step_iff]
  refine ⟨?_, RelatorState.isNoRepeat_initial⟩
  simp only [RelatorState.isRelatorMove_def, RelatorState.word_initial, one_mul,
    RelatorState.visited_initial, List.mem_singleton]
  rw [DihedralGroup.one_def]
  intro h
  cases h

private lemma init_sr_zero_step_two {n : ℕ} [NeZero n] (hn : 3 ≤ n) (rev : Bool) :
    let st1 := (initialState (DihedralGroup n)).step (DihedralGroup.sr 0)
    let st2 := st1.step (ostep n rev true)
    ¬ st1.IsRelatorMove (ostep n rev true) ∧
      st2.IsNoRepeat ∧
      st2.word = ov n rev 1 true ∧
      st2.turn = 2 ∧
      ¬ st2.IsRelatorMove (DihedralGroup.sr 0) ∧
      relOutcome (dihedralGenSet n) 3 (st2.step (DihedralGroup.sr 0)) = 0 := by
  intro st1 st2
  have hno1 := init_sr_zero_isNoRepeat n
  have hword1 : st1.word = ov n rev 0 true := by
    dsimp only [st1]
    rw [RelatorState.word_step, RelatorState.word_initial, one_mul, ov_zero_true]
  have hnotrel1 : ¬ st1.IsRelatorMove (ostep n rev true) := by
    rw [RelatorState.isRelatorMove_def, hword1, ov_mul_ostep, zero_add]
    dsimp only [st1]
    rw [RelatorState.visited_step, RelatorState.visited_initial, RelatorState.word_initial,
      one_mul, ← ov_zero_true n rev, ← ov_zero_false n rev]
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    rintro (h | h)
    · have := (ov_eq_iff (by omega) (by omega)).mp h; omega
    · exact ov_ne_opp n rev 1 0 true h
  have hno2 : st2.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel1, hno1⟩
  have hword2 : st2.word = ov n rev 1 true := by
    dsimp only [st2]
    rw [RelatorState.word_step, hword1, ov_mul_ostep, zero_add]
  have hvis2 : st2.visited = [ov n rev 1 true, ov n rev 0 true, ov n rev 0 false] := by
    dsimp only [st2]
    rw [RelatorState.visited_step, hword1, ov_mul_ostep, zero_add]
    dsimp only [st1]
    rw [RelatorState.visited_step, RelatorState.word_initial, one_mul,
      RelatorState.visited_initial, ov_zero_true, ov_zero_false]
  have hnotrel2_s : ¬ st2.IsRelatorMove (DihedralGroup.sr 0) := by
    rw [RelatorState.isRelatorMove_def, hword2, ov_mul_sr_zero, hvis2]
    simp only [Bool.not_true, List.mem_cons, List.mem_nil_iff, or_false]
    rintro (h | h | h)
    · exact ov_ne_opp n rev 1 1 false h
    · exact ov_ne_opp n rev 1 0 false h
    · have := (ov_eq_iff (by omega) (by omega)).mp h; omega
  have hwin2_s : relOutcome (dihedralGenSet n) 3 (st2.step (DihedralGroup.sr 0)) = 0 := by
    have hnos : (st2.step (DihedralGroup.sr 0)).IsNoRepeat :=
      RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel2_s, hno2⟩
    have ht0 : (⟨(st2.step (DihedralGroup.sr 0)).turn % 3, Nat.mod_lt _ (by decide)⟩ :
        Fin 3) = 0 := by
      refine Fin.ext ?_
      dsimp only [st2, st1]
      simp [RelatorState.turn_step]
    rw [← ht0]
    refine relOutcome_eq_turn_of_exists_relatorMove hnos ⟨ostep n rev true, ?_, ?_⟩
    · exact (dihedral_legal_of_last_sr_zero_ostep rev true
        (RelatorState.lastMove_step _ _)).mpr (Or.inl rfl)
    · rw [RelatorState.isRelatorMove_def, RelatorState.word_step, hword2, ov_mul_sr_zero]
      simp only [Bool.not_true]
      rw [show ostep n rev true = ostep n rev (!false) by rfl,
        ov_mul_ostep_opp rev le_rfl false, Nat.sub_self,
        RelatorState.visited_step, List.mem_cons, hvis2]
      right; simp
  exact ⟨hnotrel1, hno2, hword2, rfl, hnotrel2_s, hwin2_s⟩

private lemma init_sr_zero_three (rev : Bool) :
    let st1 := (initialState (DihedralGroup 3)).step (DihedralGroup.sr 0)
    let st2 := st1.step (ostep 3 rev true)
    relOutcome (dihedralGenSet 3) 3 st2 = 0 := by
  intro st1 st2
  obtain ⟨_, hno2, hword2, hturn2, hnotrel2_s, hwin2_s⟩ :=
    init_sr_zero_step_two (n := 3) le_rfl rev
  have hvis2 : st2.visited = [ov 3 rev 1 true, ov 3 rev 0 true, ov 3 rev 0 false] := by
    dsimp only [st2, st1]
    simp only [RelatorState.visited_step, RelatorState.visited_initial, RelatorState.word_step,
      RelatorState.word_initial, one_mul, ov_zero_true, ov_zero_false]
    rw [← ov_zero_true 3 rev, ov_mul_ostep, zero_add]
  have hnotrel2_f : ¬ st2.IsRelatorMove (ostep 3 rev true) := by
    rw [RelatorState.isRelatorMove_def, hword2, ov_mul_ostep, hvis2]
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    rintro (h | h | h)
    · have := (ov_eq_iff (n := 3) (by omega) (by omega)).mp h; omega
    · have := (ov_eq_iff (n := 3) (by omega) (by omega)).mp h; omega
    · exact ov_ne_opp 3 rev 2 0 true h
  have hwin2_f : relOutcome (dihedralGenSet 3) 3 (st2.step (ostep 3 rev true)) = 0 := by
    have hnof : (st2.step (ostep 3 rev true)).IsNoRepeat :=
      RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel2_f, hno2⟩
    have ht0 : (⟨(st2.step (ostep 3 rev true)).turn % 3, Nat.mod_lt _ (by decide)⟩ :
        Fin 3) = 0 := by
      refine Fin.ext ?_
      dsimp only [st2, st1]
      simp only [RelatorState.turn_step, RelatorState.turn_initial]
      decide
    rw [← ht0]
    refine relOutcome_eq_turn_of_exists_relatorMove hnof ⟨ostep 3 rev true, ?_, ?_⟩
    · exact (dihedral_legal_of_last_ostep le_rfl rev true
        (RelatorState.lastMove_step _ _)).mpr (Or.inl rfl)
    · rw [RelatorState.isRelatorMove_def, RelatorState.word_step, hword2, ov_mul_ostep,
        ov_mul_ostep, show 1 + 1 + 1 = 3 by rfl, ov_n_eq_zero,
        RelatorState.visited_step, List.mem_cons, hvis2]
      right; simp
  have hleg2 : ∀ s, st2.IsLegalMove (dihedralGenSet 3) s ↔
      s = ostep 3 rev true ∨ s = DihedralGroup.sr 0 :=
    fun s ↦ dihedral_legal_of_last_ostep le_rfl rev true (RelatorState.lastMove_step _ _)
  exact relOutcome_three_of_both_eq hno2 hleg2 hnotrel2_f hnotrel2_s hwin2_f hwin2_s

private lemma init_sr_zero_step_three {n : ℕ} [NeZero n] (hn : 4 ≤ n) (rev : Bool) :
    let st1 := (initialState (DihedralGroup n)).step (DihedralGroup.sr 0)
    let st2 := st1.step (ostep n rev true)
    let st3 := st2.step (ostep n rev true)
    ¬ st1.IsRelatorMove (ostep n rev true) ∧
      relOutcome (dihedralGenSet n) 3 st2 = relOutcome (dihedralGenSet n) 3 st3 ∧
      Ladder3Inv n rev 2 true true st3 ∧
      st3.turn = 3 := by
  intro st1 st2 st3
  obtain ⟨hnotrel1, hno2, hword2, hturn2, hnotrel2_s, hwin2_s⟩ :=
    init_sr_zero_step_two (n := n) (by omega) rev
  have hvis2 : st2.visited = [ov n rev 1 true, ov n rev 0 true, ov n rev 0 false] := by
    dsimp only [st2, st1]
    simp only [RelatorState.visited_step, RelatorState.visited_initial, RelatorState.word_step,
      RelatorState.word_initial, one_mul, ov_zero_true, ov_zero_false]
    rw [← ov_zero_true n rev, ov_mul_ostep, zero_add]
  have hnotrel2_f : ¬ st2.IsRelatorMove (ostep n rev true) := by
    rw [RelatorState.isRelatorMove_def, hword2, ov_mul_ostep, hvis2]
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    rintro (h | h | h)
    · have := (ov_eq_iff (by omega) (by omega)).mp h; omega
    · have := (ov_eq_iff (by omega) (by omega)).mp h; omega
    · exact ov_ne_opp n rev 2 0 true h
  have hleg2 : ∀ s, st2.IsLegalMove (dihedralGenSet n) s ↔
      s = ostep n rev true ∨ s = DihedralGroup.sr 0 :=
    fun s ↦ dihedral_legal_of_last_ostep (by omega) rev true (RelatorState.lastMove_step _ _)
  have hbad2 : relOutcome (dihedralGenSet n) 3 (st2.step (DihedralGroup.sr 0)) =
      ⟨(st2.turn + 1) % 3, Nat.mod_lt _ (by decide)⟩ := by
    rw [hwin2_s]
    refine Fin.ext ?_
    dsimp only [st2, st1]
    simp only [RelatorState.turn_step, RelatorState.turn_initial]
    decide
  have heq2 : relOutcome (dihedralGenSet n) 3 st2 = relOutcome (dihedralGenSet n) 3 st3 :=
    relOutcome_three_avoid_next hno2 hleg2 hnotrel2_f hnotrel2_s hbad2
  have hno3 : st3.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel2_f, hno2⟩
  have hword3 : st3.word = ov n rev 2 true := by
    dsimp only [st3]
    rw [RelatorState.word_step, hword2, ov_mul_ostep]
  have hvis3 : st3.visited =
      [ov n rev 2 true, ov n rev 1 true, ov n rev 0 true, ov n rev 0 false] := by
    dsimp only [st3]
    rw [RelatorState.visited_step, hword2, ov_mul_ostep, hvis2]
  refine ⟨hnotrel1, heq2, ⟨hno3, by omega, by omega, hword3, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_⟩
  · intro v hv
    rw [hvis3] at hv
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨2, le_rfl, true, rfl⟩
    · exact ⟨1, by omega, true, rfl⟩
    · exact ⟨0, by omega, true, rfl⟩
    · exact ⟨0, by omega, false, rfl⟩
  · rw [hvis3]; simp
  · intro _; rw [hvis3]; simp
  · intro h; cases h
  · rw [hvis3, Bool.not_true]
    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
    exact ⟨ov_ne_opp n rev 2 2 false, ov_ne_opp n rev 2 1 false, ov_ne_opp n rev 2 0 false,
      fun h ↦ by have := (ov_eq_iff (by omega) (by omega)).mp h; omega⟩
  · rw [hvis3]; simp
  · intro _
    rw [hvis3, Bool.not_true]
    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
    exact ⟨ov_ne_opp n rev 1 2 false, ov_ne_opp n rev 1 1 false, ov_ne_opp n rev 1 0 false,
      fun h ↦ by have := (ov_eq_iff (by omega) (by omega)).mp h; omega⟩
  · dsimp only [st3]
    rw [RelatorState.turn_step, hturn2]

private lemma ostep_false_eq_ov_one (n : ℕ) (rev : Bool) :
    ostep n rev false = ov n rev 1 false := by
  rw [← one_mul (ostep n rev false), ← ov_zero_false n rev, ov_mul_ostep, zero_add]

private lemma init_r_to_one {n : ℕ} (hn : 3 ≤ n) (rev : Bool) :
    let st1 := (initialState (DihedralGroup n)).step (ostep n rev false)
    ¬ (initialState (DihedralGroup n)).IsRelatorMove (ostep n rev false) ∧
      Ladder3Inv n rev 1 false false st1 ∧
      st1.turn = 1 := by
  intro st1
  have hnotrel0 : ¬ (initialState (DihedralGroup n)).IsRelatorMove (ostep n rev false) := by
    rw [RelatorState.isRelatorMove_def, RelatorState.word_initial, one_mul,
      ostep_false_eq_ov_one, RelatorState.visited_initial, ← ov_zero_false n rev,
      List.mem_singleton]
    intro h
    have := (ov_eq_iff (by omega) (by omega)).mp h
    omega
  have hno1 : st1.IsNoRepeat :=
    RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel0, RelatorState.isNoRepeat_initial⟩
  have hword1 : st1.word = ov n rev 1 false := by
    dsimp only [st1]
    rw [RelatorState.word_step, RelatorState.word_initial, one_mul, ostep_false_eq_ov_one]
  have hvis1 : st1.visited = [ov n rev 1 false, ov n rev 0 false] := by
    dsimp only [st1]
    rw [RelatorState.visited_step, RelatorState.word_initial, one_mul, ostep_false_eq_ov_one,
      RelatorState.visited_initial, ov_zero_false]
  refine ⟨hnotrel0, ⟨hno1, le_rfl, by omega, hword1, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · intro v hv
    rw [hvis1] at hv
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
    rcases hv with rfl | rfl
    · exact ⟨1, le_rfl, false, rfl⟩
    · exact ⟨0, by omega, false, rfl⟩
  · rw [hvis1]; simp
  · intro h; cases h
  · intro _
    rw [hvis1, List.mem_cons, List.mem_singleton, not_or]
    exact ⟨(ov_ne_opp n rev 1 0 false).symm, (ov_ne_opp n rev 0 0 false).symm⟩
  · rw [hvis1, Bool.not_false, List.mem_cons, List.mem_singleton, not_or]
    exact ⟨(ov_ne_opp n rev 1 1 false).symm, (ov_ne_opp n rev 0 1 false).symm⟩
  · rw [hvis1]; simp
  · intro h; omega

end Ladders

/-! ### 5. Main Theorem for `REL_3(D_n, {r, s})` (Theorem 6.2) -/

section MainThreePlayer

private lemma init_legal_iff (n : ℕ) (s : DihedralGroup n) :
    (initialState (DihedralGroup n)).IsLegalMove (dihedralGenSet n) s ↔
      s = DihedralGroup.r 1 ∨ s = DihedralGroup.r (-1) ∨ s = DihedralGroup.sr 0 := by
  rw [RelatorState.isLegalMove_initial_iff, mem_symmGenSet_dihedralGenSet]

private lemma ostep_false_false (n : ℕ) : ostep n false false = DihedralGroup.r 1 := by
  rw [ostep, orient_step_eq]; rfl

private lemma ostep_true_false (n : ℕ) : ostep n true false = DihedralGroup.r (-1) := by
  rw [ostep, orient_step_eq]; rfl

private lemma ostep_false_true (n : ℕ) : ostep n false true = DihedralGroup.r (-1) := by
  rw [ostep, orient_step_eq]; rfl

private lemma ostep_true_true (n : ℕ) : ostep n true true = DihedralGroup.r 1 := by
  rw [ostep, orient_step_eq]; rfl

/-- Theorem 6.2 (odd case): for `n ≥ 3` odd, Player 1 wins
`REL_3(DihedralGroup n, {r, s})` (`relOutcome = 0`). -/
theorem relOutcome_dihedral_three_odd {n : ℕ} [NeZero n] (hn : 3 ≤ n) (hodd : Odd n) :
    relOutcome (dihedralGenSet n) 3 (initialState (DihedralGroup n)) = 0 := by
  have hnotrel0 : ¬ (initialState (DihedralGroup n)).IsRelatorMove (DihedralGroup.sr 0) := by
    simp only [RelatorState.isRelatorMove_def, RelatorState.word_initial, one_mul,
      RelatorState.visited_initial, List.mem_singleton]
    rw [DihedralGroup.one_def]
    intro h
    cases h
  have hleg0 : (initialState (DihedralGroup n)).IsLegalMove (dihedralGenSet n)
      (DihedralGroup.sr 0) :=
    (init_legal_iff n _).mpr (Or.inr (Or.inr rfl))
  set st1 := (initialState (DihedralGroup n)).step (DihedralGroup.sr 0)
  have hno1 : st1.IsNoRepeat := init_sr_zero_isNoRepeat n
  have hleg1 : ∀ s, st1.IsLegalMove (dihedralGenSet n) s ↔
      s = DihedralGroup.r 1 ∨ s = DihedralGroup.r (-1) :=
    fun s ↦ dihedral_legal_of_last_sr_zero (RelatorState.lastMove_step _ _)
  have hwin1 : relOutcome (dihedralGenSet n) 3 st1 = 0 := by
    rcases eq_or_lt_of_le hn with rfl | hn4
    · have hnot_pos : ¬ st1.IsRelatorMove (DihedralGroup.r 1) := by
        rw [← ostep_true_true 3]
        exact (init_sr_zero_step_two (n := 3) le_rfl true).1
      have hnot_neg : ¬ st1.IsRelatorMove (DihedralGroup.r (-1)) := by
        rw [← ostep_false_true 3]
        exact (init_sr_zero_step_two (n := 3) le_rfl false).1
      have hwin_pos : relOutcome (dihedralGenSet 3) 3 (st1.step (DihedralGroup.r 1)) = 0 := by
        rw [← ostep_true_true 3]
        exact init_sr_zero_three true
      have hwin_neg : relOutcome (dihedralGenSet 3) 3 (st1.step (DihedralGroup.r (-1))) = 0 := by
        rw [← ostep_false_true 3]
        exact init_sr_zero_three false
      exact relOutcome_three_of_both_eq hno1 hleg1 hnot_pos hnot_neg hwin_pos hwin_neg
    · have hn5 : 5 ≤ n := by
        rcases hodd with ⟨k, rfl⟩
        omega
      have hbranch : ∀ rev : Bool, ¬ st1.IsRelatorMove (ostep n rev true) ∧
          relOutcome (dihedralGenSet n) 3 (st1.step (ostep n rev true)) = 0 := by
        intro rev
        obtain ⟨hnotrel1, heq2, hinv3, hturn3⟩ := init_sr_zero_step_three hn4 rev
        refine ⟨hnotrel1, heq2.trans ?_⟩
        obtain ⟨k, rfl⟩ := hodd
        have hpar : (2 * k + 1 - 3 - 2) % 2 = 0 := by omega
        have hwin3 := relOutcome_ladder_win_n_minus_3 hn5 rev ((2 * k + 1 - 3 - 2) / 2) 2
          true true _ hinv3 (Or.inl le_rfl) (by omega) (Or.inl rfl)
        rw [hwin3]
        refine Fin.ext ?_
        simp [hturn3]
      obtain ⟨hnot_pos, hwin_pos⟩ := by
        simpa [ostep_true_true] using hbranch true
      obtain ⟨hnot_neg, hwin_neg⟩ := by
        simpa [ostep_false_true] using hbranch false
      exact relOutcome_three_of_both_eq hno1 hleg1 hnot_pos hnot_neg hwin_pos hwin_neg
  have hle := relOutcome_step_le (n := 3) RelatorState.isNoRepeat_initial hleg0 hnotrel0
  rw [hwin1, show (⟨(initialState (DihedralGroup n)).turn % 3,
    Nat.mod_lt _ (by decide)⟩ : Fin 3) = 0 by simp, playerRank_self] at hle
  exact playerRank_inj 0 (by simpa using hle)

/-- Theorem 6.2 (even case): for `n ≥ 3` even, Player 3 wins
`REL_3(DihedralGroup n, {r, s})` (`relOutcome = 2`). -/
theorem relOutcome_dihedral_three_even {n : ℕ} [NeZero n] (hn : 3 ≤ n) (heven : Even n) :
    relOutcome (dihedralGenSet n) 3 (initialState (DihedralGroup n)) = 2 := by
  have hn4 : 4 ≤ n := by
    rcases heven with ⟨k, rfl⟩
    omega
  have hnotrel_s0 : ¬ (initialState (DihedralGroup n)).IsRelatorMove (DihedralGroup.sr 0) := by
    simp only [RelatorState.isRelatorMove_def, RelatorState.word_initial, one_mul,
      RelatorState.visited_initial, List.mem_singleton]
    rw [DihedralGroup.one_def]
    intro h
    cases h
  have hwin_s0 : relOutcome (dihedralGenSet n) 3
      ((initialState (DihedralGroup n)).step (DihedralGroup.sr 0)) = 2 := by
    set st1 := (initialState (DihedralGroup n)).step (DihedralGroup.sr 0)
    have hno1 : st1.IsNoRepeat := init_sr_zero_isNoRepeat n
    have hleg1 : ∀ s, st1.IsLegalMove (dihedralGenSet n) s ↔
        s = DihedralGroup.r 1 ∨ s = DihedralGroup.r (-1) :=
      fun s ↦ dihedral_legal_of_last_sr_zero (RelatorState.lastMove_step _ _)
    have hbranch : ∀ rev : Bool, ¬ st1.IsRelatorMove (ostep n rev true) ∧
        relOutcome (dihedralGenSet n) 3 (st1.step (ostep n rev true)) = 2 := by
      intro rev
      obtain ⟨hnotrel1, heq2, hinv3, hturn3⟩ := init_sr_zero_step_three hn4 rev
      refine ⟨hnotrel1, heq2.trans ?_⟩
      obtain ⟨k, rfl⟩ := heven
      exact relOutcome_ladder_even_sr0 hn4 rev ((k + k - 2 - 2) / 2) 2 true _ hinv3 le_rfl
        (by omega) (by simp [hturn3])
    obtain ⟨hnot_pos, hwin_pos⟩ := by
      simpa [ostep_true_true] using hbranch true
    obtain ⟨hnot_neg, hwin_neg⟩ := by
      simpa [ostep_false_true] using hbranch false
    exact relOutcome_three_of_both_eq hno1 hleg1 hnot_pos hnot_neg hwin_pos hwin_neg
  have hr_branch : ∀ rev : Bool,
      ¬ (initialState (DihedralGroup n)).IsRelatorMove (ostep n rev false) ∧
      (relOutcome (dihedralGenSet n) 3
          ((initialState (DihedralGroup n)).step (ostep n rev false)) = 1 ∨
        relOutcome (dihedralGenSet n) 3
          ((initialState (DihedralGroup n)).step (ostep n rev false)) = 2) := by
    intro rev
    obtain ⟨hnotrel0, hinv1, hturn1⟩ := init_r_to_one hn rev
    refine ⟨hnotrel0, ?_⟩
    set st1 := (initialState (DihedralGroup n)).step (ostep n rev false)
    have h2 : n % 2 = 0 := Nat.even_iff.mp heven
    rcases (by omega : n % 4 = 2 ∨ n % 4 = 0) with hmod2 | hmod0
    · left
      have hn6 : 6 ≤ n := by omega
      have hstep := step2_forcing hn4 rev hinv1 (Or.inr ⟨rfl, rfl⟩) (by omega)
      rcases hstep with ⟨hnotrel_s, hinv3, hturn3, heq3⟩
      set q := n / 4
      have hq_pos : 1 ≤ q := Nat.div_pos (by omega) (by decide)
      have hnq : n = 4 * q + 2 := by omega
      have hd_par : ((n - 3 - 3) / 2) % 2 = 0 := by
        rw [hnq, show 4 * q + 2 - 3 - 3 = 2 * (2 * (q - 1)) by omega,
          Nat.mul_div_right _ (by decide)]
        omega
      have hside3 : xor true (decide (((n - 3 - 3) / 2) % 2 = 1)) = true := by
        simp [hd_par]
      have hwin3 := relOutcome_ladder_win_n_minus_3 (by omega) rev ((n - 3 - 3) / 2) 3
        true false _ hinv3 (Or.inl (by omega)) (by omega) (Or.inr hside3)
      have hturn3_eq : (⟨(((st1.step (DihedralGroup.sr 0)).step (ostep n rev (!false))).step
          (ostep n rev (!false))).turn % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 1 := by
        refine Fin.ext ?_
        dsimp only
        rw [hturn3, hturn1]
        decide
      rw [hturn3_eq] at hwin3
      have hleg1 : st1.IsLegalMove (dihedralGenSet n) (DihedralGroup.sr 0) :=
        (dihedral_legal_of_last_ostep hn rev false hinv1.2.2.2.2.1).mpr (Or.inr rfl)
      have hle := relOutcome_step_le (n := 3) hinv1.1 hleg1 hnotrel_s
      have ht1 : (⟨st1.turn % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 1 := by
        refine Fin.ext ?_; simp [hturn1]
      rw [heq3.trans hwin3, ht1, playerRank_self] at hle
      exact playerRank_inj 1 (by rw [playerRank_self]; exact Nat.eq_zero_of_le_zero hle)
    · right
      set q := n / 4
      have hq_pos : 1 ≤ q := Nat.div_pos (by omega) (by decide)
      have hnq : n = 4 * q := by omega
      have hd_par : ((n - 1 - 1) / 2) % 2 = 1 := by
        rw [hnq, show 4 * q - 1 - 1 = 2 * (2 * (q - 1) + 1) by omega,
          Nat.mul_div_right _ (by decide)]
        omega
      have hside1 : xor false (decide (((n - 1 - 1) / 2) % 2 = 1)) = true := by
        simp [hd_par]
      have hwin1 := relOutcome_ladder_4k_p2_loses hn4 rev ((n - 1 - 1) / 2) 1 false st1 hinv1
        (Or.inr rfl) (by omega) hside1
      rw [hwin1]
      refine Fin.ext ?_
      simp [hturn1]
  have hpos := hr_branch false
  rw [ostep_false_false] at hpos
  obtain ⟨hnot_pos, hwin_pos⟩ := hpos
  have hneg := hr_branch true
  rw [ostep_true_false] at hneg
  obtain ⟨hnot_neg, hwin_neg⟩ := hneg
  have h0 : (⟨(initialState (DihedralGroup n)).turn % 3,
      Nat.mod_lt _ (by decide)⟩ : Fin 3) = 0 := by simp
  refine relOutcome_eq_of_optimal RelatorState.isNoRepeat_initial
    ⟨DihedralGroup.sr 0, (init_legal_iff n _).mpr (Or.inr (Or.inr rfl))⟩
    ⟨DihedralGroup.sr 0, (init_legal_iff n _).mpr (Or.inr (Or.inr rfl)),
      Or.inr ⟨hnotrel_s0, hwin_s0⟩⟩ ?_
  intro s hs
  rw [init_legal_iff] at hs
  rcases hs with rfl | rfl | rfl
  · refine ⟨fun hrel ↦ False.elim (hnot_pos hrel), fun _ ↦ ?_⟩
    rw [h0]
    rcases hwin_pos with h | h
    · rw [h]; decide
    · rw [h]
  · refine ⟨fun hrel ↦ False.elim (hnot_neg hrel), fun _ ↦ ?_⟩
    rw [h0]
    rcases hwin_neg with h | h
    · rw [h]; decide
    · rw [h]
  · exact ⟨fun hrel ↦ False.elim (hnotrel_s0 hrel), fun _ ↦ by rw [hwin_s0]⟩

/-- Theorem 6.2: for `n ≥ 3`, Player 1 wins `REL_3(DihedralGroup n, {r, s})`
when `n` is odd (`relOutcome = 0`), and Player 3 wins when `n` is even (`relOutcome = 2`). -/
theorem relOutcome_dihedral_three {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    (Odd n → relOutcome (dihedralGenSet n) 3 (initialState (DihedralGroup n)) = 0) ∧
      (Even n → relOutcome (dihedralGenSet n) 3 (initialState (DihedralGroup n)) = 2) :=
  ⟨relOutcome_dihedral_three_odd hn, relOutcome_dihedral_three_even hn⟩

end MainThreePlayer

end Papers.arxiv_2011_08915
