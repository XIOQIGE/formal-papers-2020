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

public import Papers.arxiv_2011_08915.Games
public import Papers.arxiv_2011_08915.DicyclicRAV

/-!
# Odd-Index Two-Generator Relator Achievement Game on Dicyclic Groups

Formalizes the winning strategy for Player 1 in $\mathrm{REL}(\mathrm{Dic}_n, \{a, x\})$ when
$n \geq 3$ is odd, from Section 4.2 of Zachary Gates and Robert Kelvey, *Relator Games on Groups*
(`arXiv:2011.08915v2`).

## Main declarations

* `Papers.arxiv_2011_08915.hasWinningStrategyREL_twoGenSet_odd`,
  `Papers.arxiv_2011_08915.hasWinningStrategyREL_dicyclic_twoGen_odd`: Player 1 has a winning
  strategy in $\mathrm{REL}(\mathrm{Dic}_n, \{a, x\})$ for odd $n \geq 3$.

## Source correspondence

* Theorem 4.3 (`RelatorGames.tex:937-1011`).
-/

@[expose] public section

namespace Papers.arxiv_2011_08915

/-! ### 1. Normal-Form Points and Multiplication Rules -/

section NormalForm

private def oPt (n k : ℕ) : QuaternionGroup n :=
  QuaternionGroup.a (k : ZMod (2 * n))

private def iPt (n k : ℕ) : QuaternionGroup n :=
  QuaternionGroup.a (k : ZMod (2 * n)) * xGen n

private lemma oPt_zero (n : ℕ) : oPt n 0 = 1 := by simp [oPt]
private lemma oPt_two_mul (n : ℕ) : oPt n (2 * n) = 1 := by simp [oPt]
private lemma oPt_two_mul_add (n r : ℕ) : oPt n (2 * n + r) = oPt n r := by
  simp [oPt, Nat.cast_add]
private lemma iPt_two_mul_add (n r : ℕ) : iPt n (2 * n + r) = iPt n r := by
  simp [iPt, Nat.cast_add]

private lemma zmod_two_mul_natCast_eq_iff {n a b : ℕ} (hn : 0 < n) :
    (a : ZMod (2 * n)) = (b : ZMod (2 * n)) ↔ a % (2 * n) = b % (2 * n) := by
  have : NeZero (2 * n) := ⟨by omega⟩
  rw [ZMod.natCast_eq_natCast_iff]
  rfl

private lemma oPt_eq_oPt_iff {n a b : ℕ} (hn : 0 < n) :
    oPt n a = oPt n b ↔ a % (2 * n) = b % (2 * n) := by
  constructor
  · intro h; rw [oPt, oPt] at h; injection h with hz
    exact (zmod_two_mul_natCast_eq_iff hn).mp hz
  · intro h; rw [oPt, oPt, (zmod_two_mul_natCast_eq_iff hn).mpr h]

private lemma iPt_eq_iPt_iff {n a b : ℕ} (hn : 0 < n) :
    iPt n a = iPt n b ↔ a % (2 * n) = b % (2 * n) := by
  simp only [iPt, a_mul_xGen]
  constructor
  · intro h; injection h with hz
    exact (zmod_two_mul_natCast_eq_iff hn).mp (neg_inj.mp hz)
  · intro h; congr 2; rw [(zmod_two_mul_natCast_eq_iff hn).mpr h]

private lemma oPt_ne_of_lt {n a b : ℕ} (ha : a < 2 * n) (hb : b < 2 * n) (hab : a ≠ b) :
    oPt n a ≠ oPt n b := by
  intro h
  rw [oPt_eq_oPt_iff (by omega), Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  exact hab h

private lemma iPt_ne_of_lt {n a b : ℕ} (ha : a < 2 * n) (hb : b < 2 * n) (hab : a ≠ b) :
    iPt n a ≠ iPt n b := by
  intro h
  rw [iPt_eq_iPt_iff (by omega), Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  exact hab h

private lemma oPt_ne_iPt (n a b : ℕ) : oPt n a ≠ iPt n b := by simp [oPt, iPt, a_mul_xGen]
private lemma iPt_ne_oPt (n a b : ℕ) : iPt n a ≠ oPt n b := (oPt_ne_iPt n b a).symm

private lemma block_lt {n b k : ℕ} (hb : b ≤ 1) (hk : k < n) : b * n + k < 2 * n := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;> omega

private lemma block_ne_low {n b k r : ℕ} (hb : b ≤ 1) (_hk : k < n) (hr : r < n)
    (hne : b ≠ 0 ∨ k ≠ r) : b * n + k ≠ r := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;> omega

private lemma block_ne_high {n b k r : ℕ} (hb : b ≤ 1) (hk : k < n) (_hr : r < n)
    (hne : b ≠ 1 ∨ k ≠ r) : b * n + k ≠ n + r := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;> omega

private lemma visited_step_eq {G : Type*} [Group G] (st : RelatorState G) (s : G) :
    (st.step s).visited = (st.step s).word :: st.visited := by
  rw [RelatorState.visited_step, RelatorState.word_step]

private lemma visited_step2_eq {G : Type*} [Group G] (st : RelatorState G) (s₁ s₂ : G) :
    ((st.step s₁).step s₂).visited =
      ((st.step s₁).step s₂).word :: (st.step s₁).word :: st.visited := by
  rw [visited_step_eq, visited_step_eq]

private lemma oPt_mul_aGen (n k : ℕ) : oPt n k * aGen n = oPt n (k + 1) := by
  simp [oPt, aGen_def, Nat.cast_add]

private lemma oPt_mul_aGen_inv {n k : ℕ} (hk : 1 ≤ k) :
    oPt n k * (aGen n)⁻¹ = oPt n (k - 1) := by
  simp [oPt, aGen_inv, Nat.cast_sub hk, sub_eq_add_neg]

private lemma oPt_mul_xGen (n k : ℕ) : oPt n k * xGen n = iPt n k := rfl

private lemma oPt_mul_xGen_inv (n k : ℕ) : oPt n k * (xGen n)⁻¹ = iPt n (n + k) := by
  simp only [oPt, iPt, xGen_inv, a_mul_bGen, a_mul_xGen, Nat.cast_add]
  congr 1
  have h2 : ((n : ZMod (2 * n)) + n) = 0 := by
    have h : ((n : ZMod (2 * n)) + n) = ((2 * n : ℕ) : ZMod (2 * n)) := by
      rw [two_mul, Nat.cast_add]
    rw [h, ZMod.natCast_self]
  calc
    (n : ZMod (2 * n)) - k = -((n : ZMod (2 * n)) + k) + ((n : ZMod (2 * n)) + n) := by ring
    _ = -((n : ZMod (2 * n)) + k) := by rw [h2, add_zero]

private lemma iPt_mul_aGen {n k : ℕ} (hk : 1 ≤ k) : iPt n k * aGen n = iPt n (k - 1) := by
  simp [iPt, aGen_def, a_mul_xGen_mul_a, Nat.cast_sub hk]

private lemma iPt_mul_aGen_inv (n k : ℕ) : iPt n k * (aGen n)⁻¹ = iPt n (k + 1) := by
  simp [iPt, aGen_inv, a_mul_xGen_mul_a, Nat.cast_add, sub_neg_eq_add]

private lemma iPt_mul_xGen (n k : ℕ) : iPt n k * xGen n = oPt n (n + k) := by
  rw [iPt, oPt, mul_assoc, ← sq, xGen_sq, QuaternionGroup.a_mul_a, Nat.cast_add]
  congr 1; ring

private lemma iPt_mul_xGen_inv (n k : ℕ) : iPt n k * (xGen n)⁻¹ = oPt n k := by
  rw [iPt, oPt, mul_inv_cancel_right]

end NormalForm

/-! ### 2. `REL(Dic_n, {a, x})` for Odd `n ≥ 3` (Theorem 4.3) -/

section DicyclicOddTwoGenREL

private lemma twoGen_p1_win_now {n : ℕ} [NeZero n] {st : RelatorState (QuaternionGroup n)}
    (hst : st.IsNoRepeat) {s : QuaternionGroup n} (hleg : st.IsLegalMove (twoGenSet n) s)
    (hvis : st.word * s ∈ st.visited) : currentWinsREL (twoGenSet n) st :=
  (currentWinsREL_iff hst).mpr ⟨s, hleg, Or.inl hvis⟩

private lemma twoGen_a_legal {n : ℕ} {st : RelatorState (QuaternionGroup n)}
    (hn : 2 ≤ n) (hlast : st.lastMove = some (aGen n) ∨ st.lastMove = some (xGen n) ∨
      st.lastMove = some (xGen n)⁻¹) :
    st.IsLegalMove (twoGenSet n) (aGen n) := by
  refine RelatorState.isLegalMove_iff.mpr ⟨Or.inl (by simp [twoGenSet_def]), ?_⟩
  intro prev hp hbad
  have hne : aGen n ≠ (aGen n)⁻¹ :=
    inv_ne_self_of_mem_symmGenSet_twoGen hn (Or.inl (by simp [twoGenSet_def]))
  rcases hlast with h | h | h <;> rw [h] at hp <;> injection hp with hp' <;> subst hp'
  · exact hne hbad
  · rw [xGen_inv, bGen_def, aGen_def] at hbad; cases hbad
  · rw [inv_inv, xGen_def, aGen_def] at hbad; cases hbad

private lemma twoGen_ainv_legal {n : ℕ} {st : RelatorState (QuaternionGroup n)}
    (hn : 2 ≤ n) (hlast : st.lastMove = some (aGen n)⁻¹ ∨ st.lastMove = some (xGen n) ∨
      st.lastMove = some (xGen n)⁻¹) :
    st.IsLegalMove (twoGenSet n) (aGen n)⁻¹ := by
  refine RelatorState.isLegalMove_iff.mpr ⟨Or.inr (by simp [twoGenSet_def]), ?_⟩
  intro prev hp hbad
  have hne : (aGen n)⁻¹ ≠ aGen n :=
    (inv_ne_self_of_mem_symmGenSet_twoGen hn (Or.inl (by simp [twoGenSet_def]))).symm
  rcases hlast with h | h | h <;> rw [h] at hp <;> injection hp with hp' <;> subst hp'
  · rw [inv_inv] at hbad; exact hne hbad
  · rw [xGen_inv, bGen_def, aGen_inv] at hbad; cases hbad
  · rw [inv_inv, xGen_def, aGen_inv] at hbad; cases hbad

private lemma twoGen_x_legal {n : ℕ} {st : RelatorState (QuaternionGroup n)}
    (hn : 2 ≤ n) (hlast : st.lastMove = some (aGen n) ∨ st.lastMove = some (aGen n)⁻¹ ∨
      st.lastMove = some (xGen n)) :
    st.IsLegalMove (twoGenSet n) (xGen n) := by
  refine RelatorState.isLegalMove_iff.mpr ⟨Or.inl (by simp [twoGenSet_def]), ?_⟩
  intro prev hp hbad
  have hne : xGen n ≠ (xGen n)⁻¹ :=
    inv_ne_self_of_mem_symmGenSet_twoGen hn (Or.inl (by simp [twoGenSet_def]))
  rcases hlast with h | h | h <;> rw [h] at hp <;> injection hp with hp' <;> subst hp'
  · rw [aGen_inv, xGen_def] at hbad; cases hbad
  · rw [inv_inv, aGen_def, xGen_def] at hbad; cases hbad
  · exact hne hbad

private lemma twoGen_xinv_legal {n : ℕ} {st : RelatorState (QuaternionGroup n)}
    (hn : 2 ≤ n) (hlast : st.lastMove = some (aGen n) ∨ st.lastMove = some (aGen n)⁻¹ ∨
      st.lastMove = some (xGen n)⁻¹) :
    st.IsLegalMove (twoGenSet n) (xGen n)⁻¹ := by
  refine RelatorState.isLegalMove_iff.mpr ⟨Or.inr (by simp [twoGenSet_def]), ?_⟩
  intro prev hp hbad
  have hne : (xGen n)⁻¹ ≠ xGen n :=
    (inv_ne_self_of_mem_symmGenSet_twoGen hn (Or.inl (by simp [twoGenSet_def]))).symm
  rcases hlast with h | h | h <;> rw [h] at hp <;> injection hp with hp' <;> subst hp'
  · rw [aGen_inv, xGen_inv, bGen_def] at hbad; cases hbad
  · rw [inv_inv, aGen_def, xGen_inv, bGen_def] at hbad; cases hbad
  · rw [inv_inv] at hbad; exact hne hbad

private lemma rel_twoGen_phase2 {n l0 : ℕ} [NeZero n] (hn : 3 ≤ n)
    (hl0_odd : Odd l0) (hl0_lt : l0 < n) :
    ∀ k : ℕ, ∀ st : RelatorState (QuaternionGroup n),
      st.IsNoRepeat → Even k → k < l0 → st.word = oPt n (n + k) →
      st.lastMove = some (aGen n) →
      (iPt n l0 ∈ st.visited ∨ iPt n (n + l0) ∈ st.visited) →
      (∀ r ≤ l0, oPt n r ∈ st.visited) →
      (∀ r < l0, iPt n r ∉ st.visited ∧ iPt n (n + r) ∉ st.visited) →
      (∀ r, k < r → r ≤ l0 → oPt n (n + r) ∉ st.visited) →
      ¬ currentWinsREL (twoGenSet n) st := by
  intro k st
  induction hn_fuel : st.fuel using Nat.strong_induction_on generalizing k st with
  | ind f ih =>
    intro hno hk_even hk_lt hword hlast hIl0 hO_vis hI_nmem hOn_nmem
    have hn2 : 2 ≤ n := by omega
    rw [currentWinsREL_iff hno]
    rintro ⟨s, hs_leg, hs_win⟩
    rcases symmGenSet_twoGenSet n ▸ hs_leg.1 with rfl | rfl | rfl | rfl
    · have hnotrel : ¬ st.IsRelatorMove (aGen n) := by
        rw [RelatorState.isRelatorMove_def, hword, oPt_mul_aGen,
          show n + k + 1 = n + (k + 1) by omega]
        exact hOn_nmem (k + 1) (by omega) (by omega)
      have hnext := hs_win.resolve_left hnotrel
      set st1 := st.step (aGen n)
      have hno1 : st1.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel, hno⟩
      have hword1 : st1.word = oPt n (n + (k + 1)) := by
        rw [RelatorState.word_step, hword, oPt_mul_aGen, add_assoc]
      by_cases hhit : k + 1 = l0
      · apply hnext
        rcases hIl0 with hIl | hInl
        · refine twoGen_p1_win_now hno1 (twoGen_xinv_legal hn2 (Or.inl rfl)) ?_
          rw [hword1, hhit, oPt_mul_xGen_inv, show n + (n + l0) = 2 * n + l0 by omega,
            iPt_two_mul_add, visited_step_eq, List.mem_cons]
          exact Or.inr hIl
        · refine twoGen_p1_win_now hno1 (twoGen_x_legal hn2 (Or.inl rfl)) ?_
          rw [hword1, hhit, oPt_mul_xGen, visited_step_eq, List.mem_cons]
          exact Or.inr hInl
      · have hk2_lt : k + 2 < l0 := by
          obtain ⟨a, rfl⟩ := hk_even; obtain ⟨b, rfl⟩ := hl0_odd; omega
        have hOn2 : oPt n (n + (k + 2)) ∉ st1.visited := by
          rw [visited_step_eq, List.mem_cons, not_or, hword1]
          exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega),
            hOn_nmem (k + 2) (by omega) (by omega)⟩
        have hnot1 : ¬ st1.IsRelatorMove (aGen n) := by
          rw [RelatorState.isRelatorMove_def, hword1, oPt_mul_aGen,
            show n + (k + 1) + 1 = n + (k + 2) by omega]
          exact hOn2
        apply hnext
        refine (currentWinsREL_iff hno1).mpr
          ⟨aGen n, twoGen_a_legal hn2 (Or.inl rfl), Or.inr ?_⟩
        have hlt1 : (st1.step (aGen n)).fuel < f := hn_fuel ▸
          lt_trans (RelatorState.fuel_step_lt hno1 hnot1) (RelatorState.fuel_step_lt hno hnotrel)
        have hno2 : (st1.step (aGen n)).IsNoRepeat :=
          RelatorState.isNoRepeat_step_iff.mpr ⟨hnot1, hno1⟩
        have hmem_step : ∀ {x}, x ∈ st.visited → x ∈ (st1.step (aGen n)).visited := fun hx ↦ by
          simp [st1, hx]
        have hword2 : (st1.step (aGen n)).word = oPt n (n + (k + 2)) := by
          rw [RelatorState.word_step, hword1, oPt_mul_aGen, add_assoc]
        refine ih _ hlt1 (k + 2) (st1.step (aGen n)) rfl hno2 (hk_even.add (by decide)) hk2_lt
          hword2 rfl (hIl0.imp hmem_step hmem_step) (fun r hr ↦ hmem_step (hO_vis r hr)) ?_ ?_
        · intro r hr
          rw [visited_step2_eq, List.mem_cons, List.mem_cons, not_or, not_or,
            List.mem_cons, List.mem_cons, not_or, not_or, hword2, hword1]
          exact ⟨⟨iPt_ne_oPt _ _ _, iPt_ne_oPt _ _ _, (hI_nmem r hr).1⟩,
            ⟨iPt_ne_oPt _ _ _, iPt_ne_oPt _ _ _, (hI_nmem r hr).2⟩⟩
        · intro r hr1 hr2
          rw [visited_step2_eq, List.mem_cons, List.mem_cons, not_or, not_or, hword2, hword1]
          exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega),
            oPt_ne_of_lt (by omega) (by omega) (by omega), hOn_nmem r (by omega) hr2⟩
    · exact absurd rfl (hs_leg.2 (aGen n) (by simp [hlast]))
    · have hnotrel : ¬ st.IsRelatorMove (xGen n) := by
        rw [RelatorState.isRelatorMove_def, hword, oPt_mul_xGen]
        exact (hI_nmem k hk_lt).2
      have hnext := hs_win.resolve_left hnotrel
      set st1 := st.step (xGen n)
      apply hnext
      refine twoGen_p1_win_now (RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel, hno⟩)
        (twoGen_x_legal hn2 (Or.inr (Or.inr rfl))) ?_
      rw [RelatorState.word_step, hword, oPt_mul_xGen, iPt_mul_xGen,
        show n + (n + k) = 2 * n + k by omega, oPt_two_mul_add]
      simp [st1, hO_vis k (by omega)]
    · have hnotrel : ¬ st.IsRelatorMove (xGen n)⁻¹ := by
        rw [RelatorState.isRelatorMove_def, hword, oPt_mul_xGen_inv,
          show n + (n + k) = 2 * n + k by omega, iPt_two_mul_add]
        exact (hI_nmem k hk_lt).1
      have hnext := hs_win.resolve_left hnotrel
      set st1 := st.step (xGen n)⁻¹
      apply hnext
      refine twoGen_p1_win_now (RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel, hno⟩)
        (twoGen_xinv_legal hn2 (Or.inr (Or.inr rfl))) ?_
      rw [RelatorState.word_step, hword, oPt_mul_xGen_inv, iPt_mul_xGen_inv,
        show n + (n + k) = 2 * n + k by omega, oPt_two_mul_add]
      simp [st1, hO_vis k (by omega)]

private lemma rel_twoGen_phase1A {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {st : RelatorState (QuaternionGroup n)} (hno : st.IsNoRepeat)
    (hword : st.word = iPt n (n - 1)) (hlast : st.lastMove = some (xGen n))
    (hO0 : oPt n 0 ∈ st.visited) (hOn2 : oPt n (n - 2) ∈ st.visited)
    (hIn2 : iPt n (n - 2) ∉ st.visited) (hIn : iPt n n ∉ st.visited)
    (hO2n1 : oPt n (2 * n - 1) ∉ st.visited) :
    ¬ currentWinsREL (twoGenSet n) st := by
  have hn2 : 2 ≤ n := by omega
  rw [currentWinsREL_iff hno]
  rintro ⟨s, hs_leg, hs_win⟩
  rcases symmGenSet_twoGenSet n ▸ hs_leg.1 with rfl | rfl | rfl | rfl
  · have hnotrel : ¬ st.IsRelatorMove (aGen n) := by
      rw [RelatorState.isRelatorMove_def, hword, iPt_mul_aGen (by omega),
        show n - 1 - 1 = n - 2 by omega]
      exact hIn2
    have hnext := hs_win.resolve_left hnotrel
    set st1 := st.step (aGen n)
    apply hnext
    refine twoGen_p1_win_now (RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel, hno⟩)
      (twoGen_xinv_legal hn2 (Or.inl rfl)) ?_
    rw [RelatorState.word_step, hword, iPt_mul_aGen (by omega), iPt_mul_xGen_inv,
      show n - 1 - 1 = n - 2 by omega]
    simp [st1, hOn2]
  · have hnotrel : ¬ st.IsRelatorMove (aGen n)⁻¹ := by
      rw [RelatorState.isRelatorMove_def, hword, iPt_mul_aGen_inv, show n - 1 + 1 = n by omega]
      exact hIn
    have hnext := hs_win.resolve_left hnotrel
    set st1 := st.step (aGen n)⁻¹
    apply hnext
    refine twoGen_p1_win_now (RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel, hno⟩)
      (twoGen_x_legal hn2 (Or.inr (Or.inl rfl))) ?_
    rw [RelatorState.word_step, hword, iPt_mul_aGen_inv, iPt_mul_xGen,
      show n - 1 + 1 = n by omega, show n + n = 2 * n by omega, oPt_two_mul, ← oPt_zero]
    simp [st1, hO0]
  · have hnotrel : ¬ st.IsRelatorMove (xGen n) := by
      rw [RelatorState.isRelatorMove_def, hword, iPt_mul_xGen,
        show n + (n - 1) = 2 * n - 1 by omega]
      exact hO2n1
    have hnext := hs_win.resolve_left hnotrel
    set st1 := st.step (xGen n)
    apply hnext
    refine twoGen_p1_win_now (RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel, hno⟩)
      (twoGen_a_legal hn2 (Or.inr (Or.inl rfl))) ?_
    rw [RelatorState.word_step, hword, iPt_mul_xGen, oPt_mul_aGen,
      show n + (n - 1) + 1 = 2 * n by omega, oPt_two_mul, ← oPt_zero]
    simp [st1, hO0]
  · exact absurd rfl (hs_leg.2 (xGen n) (by simp [hlast]))

private def Phase1Prefix (n j : ℕ) (st : RelatorState (QuaternionGroup n)) : Prop :=
  ((∀ r ≤ j, oPt n r ∈ st.visited) ∧
      ∀ r < j, iPt n r ∉ st.visited ∧ iPt n (n + r) ∉ st.visited ∧ oPt n (n + r) ∉ st.visited) ∨
    (∃ l0 : ℕ, Odd l0 ∧ l0 ≤ j ∧ (iPt n l0 ∈ st.visited ∨ iPt n (n + l0) ∈ st.visited) ∧
      (∀ r ≤ l0, oPt n r ∈ st.visited) ∧
      (∀ r < l0, iPt n r ∉ st.visited ∧ iPt n (n + r) ∉ st.visited ∧ oPt n (n + r) ∉ st.visited) ∧
      oPt n (n + l0) ∉ st.visited)

private def Phase1Inv (n j : ℕ) (st : RelatorState (QuaternionGroup n)) : Prop :=
  st.IsNoRepeat ∧ 1 ≤ j ∧ j ≤ n - 1 ∧ oPt n 0 ∈ st.visited ∧
  (∀ r : ℕ, j < r → r < n →
    oPt n r ∉ st.visited ∧ iPt n r ∉ st.visited ∧
      oPt n (n + r) ∉ st.visited ∧ iPt n (n + r) ∉ st.visited) ∧
  ((∃ a : ℕ, a ≤ 1 ∧ st.word = oPt n (a * n + j) ∧ Odd j ∧ j ≤ n - 2 ∧
      st.lastMove = some (aGen n) ∧
      (a = 0 → oPt n (j - 1) ∈ st.visited ∧ oPt n (n + j) ∉ st.visited) ∧
      (a = 1 → 3 ≤ j ∧ oPt n (n + j - 1) ∈ st.visited ∧ oPt n j ∉ st.visited) ∧
      iPt n j ∉ st.visited ∧ iPt n (n + j) ∉ st.visited) ∨
    (∃ b : ℕ, b ≤ 1 ∧ st.word = iPt n (b * n + j) ∧ Even j ∧ 2 ≤ j ∧
      st.lastMove = some (aGen n)⁻¹ ∧
      oPt n j ∉ st.visited ∧ oPt n (n + j) ∉ st.visited ∧
      (b = 0 → iPt n (n + j) ∉ st.visited) ∧
      (b = 1 → iPt n j ∉ st.visited))) ∧
  Phase1Prefix n j st

private lemma phase1Inv_in_nmem {n j : ℕ} {st : RelatorState (QuaternionGroup n)}
    (hj1 : 1 ≤ j) (hpref : Phase1Prefix n j st) : iPt n n ∉ st.visited := by
  rcases hpref with ⟨_, hno⟩ | ⟨l0, hl0, _, _, _, hno, _⟩
  · simpa using (hno 0 (by omega)).2.1
  · obtain ⟨k, rfl⟩ := hl0
    simpa using (hno 0 (by omega)).2.1

private lemma phase1Prefix_step_jump {n j' l0 : ℕ}
    {st st2 : RelatorState (QuaternionGroup n)} {v1 v2 : QuaternionGroup n}
    (hvis : st2.visited = v1 :: v2 :: st.visited)
    (hl0 : Odd l0) (hle : l0 ≤ j')
    (hIl : iPt n l0 ∈ st2.visited ∨ iPt n (n + l0) ∈ st2.visited)
    (hO : ∀ r ≤ l0, oPt n r ∈ st.visited)
    (hno : ∀ r < l0, iPt n r ∉ st.visited ∧ iPt n (n + r) ∉ st.visited ∧
      oPt n (n + r) ∉ st.visited)
    (hOnl : oPt n (n + l0) ∉ st.visited)
    (havoid : (∀ r < l0, v1 ≠ iPt n r ∧ v2 ≠ iPt n r ∧
      v1 ≠ iPt n (n + r) ∧ v2 ≠ iPt n (n + r) ∧ v1 ≠ oPt n (n + r) ∧ v2 ≠ oPt n (n + r)) ∧
      v1 ≠ oPt n (n + l0) ∧ v2 ≠ oPt n (n + l0)) :
    Phase1Prefix n j' st2 := by
  right
  refine ⟨l0, hl0, hle, hIl, fun r hr ↦ ?_, fun r hr ↦ ?_, ?_⟩
  · rw [hvis]; simp [hO r hr]
  · have h1 := havoid.1 r hr
    have h2 := hno r hr
    rw [hvis]
    simp only [List.mem_cons, not_or]
    exact ⟨⟨h1.1.symm, h1.2.1.symm, h2.1⟩, ⟨h1.2.2.1.symm, h1.2.2.2.1.symm, h2.2.1⟩,
      ⟨h1.2.2.2.2.1.symm, h1.2.2.2.2.2.symm, h2.2.2⟩⟩
  · rw [hvis]
    simp only [List.mem_cons, not_or]
    exact ⟨havoid.2.1.symm, havoid.2.2.symm, hOnl⟩

private lemma phase1_upper_step {n j j' : ℕ} {st st2 : RelatorState (QuaternionGroup n)}
    {v1 v2 : QuaternionGroup n} (hvis : st2.visited = v1 :: v2 :: st.visited)
    (hj : j ≤ j')
    (hupper : ∀ r : ℕ, j < r → r < n →
      oPt n r ∉ st.visited ∧ iPt n r ∉ st.visited ∧
        oPt n (n + r) ∉ st.visited ∧ iPt n (n + r) ∉ st.visited)
    (hv : ∀ r : ℕ, j' < r → r < n →
      v1 ≠ oPt n r ∧ v2 ≠ oPt n r ∧ v1 ≠ iPt n r ∧ v2 ≠ iPt n r ∧
      v1 ≠ oPt n (n + r) ∧ v2 ≠ oPt n (n + r) ∧ v1 ≠ iPt n (n + r) ∧ v2 ≠ iPt n (n + r)) :
    ∀ r : ℕ, j' < r → r < n →
      oPt n r ∉ st2.visited ∧ iPt n r ∉ st2.visited ∧
        oPt n (n + r) ∉ st2.visited ∧ iPt n (n + r) ∉ st2.visited := by
  intro r hr1 hr2
  have hu := hupper r (by omega) hr2
  have h1 := hv r hr1 hr2
  rw [hvis]
  simp only [List.mem_cons, not_or]
  exact ⟨⟨h1.1.symm, h1.2.1.symm, hu.1⟩, ⟨h1.2.2.1.symm, h1.2.2.2.1.symm, hu.2.1⟩,
    ⟨h1.2.2.2.2.1.symm, h1.2.2.2.2.2.1.symm, hu.2.2.1⟩,
    ⟨h1.2.2.2.2.2.2.1.symm, h1.2.2.2.2.2.2.2.symm, hu.2.2.2⟩⟩

private lemma phase1_step_to_O {n j a k : ℕ} (hn : 3 ≤ n) (ha : a ≤ 1)
    (hk : k = 1 ∨ k = 2) (hj1 : 1 ≤ j) (hkn : j + k ≤ n - 2) (hodd' : Odd (j + k))
    (ha1 : a = 1 → 3 ≤ j + k)
    {st : RelatorState (QuaternionGroup n)} (hno : st.IsNoRepeat) (hO0 : oPt n 0 ∈ st.visited)
    (hupper : ∀ r : ℕ, j < r → r < n →
      oPt n r ∉ st.visited ∧ iPt n r ∉ st.visited ∧
        oPt n (n + r) ∉ st.visited ∧ iPt n (n + r) ∉ st.visited)
    {s1 : QuaternionGroup n} (hnotrel : ¬ st.IsRelatorMove s1)
    (hword1 : (st.step s1).word = oPt n (a * n + (j + k - 1)))
    (hnot1 : ¬ (st.step s1).IsRelatorMove (aGen n))
    (hpref' : Phase1Prefix n (j + k) ((st.step s1).step (aGen n))) :
    Phase1Inv n (j + k) ((st.step s1).step (aGen n)) := by
  set st1 := st.step s1
  set st2 := st1.step (aGen n)
  have hno1 : st1.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel, hno⟩
  have hno2 : st2.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnot1, hno1⟩
  have hword2 : st2.word = oPt n (a * n + (j + k)) := by
    rw [RelatorState.word_step, hword1, oPt_mul_aGen,
      show a * n + (j + k - 1) + 1 = a * n + (j + k) by omega]
  have hvis2 : st2.visited = st2.word :: st1.word :: st.visited := visited_step2_eq st _ _
  have hjkm_lt : j + k - 1 < n := by rcases hk with rfl | rfl <;> omega
  have hjk_lt : j + k < n := by omega
  have hmem2 : ∀ {x}, x ∈ st.visited → x ∈ st2.visited := fun hx ↦ by simp [st2, st1, hx]
  have hv_upper : ∀ r : ℕ, j + k < r → r < n →
      st2.word ≠ oPt n r ∧ st1.word ≠ oPt n r ∧
      st2.word ≠ iPt n r ∧ st1.word ≠ iPt n r ∧
      st2.word ≠ oPt n (n + r) ∧ st1.word ≠ oPt n (n + r) ∧
      st2.word ≠ iPt n (n + r) ∧ st1.word ≠ iPt n (n + r) := by
    intro r hr1 hr2
    rw [hword2, hword1]
    refine ⟨oPt_ne_of_lt (block_lt ha hjk_lt) (by omega)
        (block_ne_low ha hjk_lt hr2 (Or.inr (by omega))),
      oPt_ne_of_lt (block_lt ha hjkm_lt) (by omega)
        (block_ne_low ha hjkm_lt hr2 (Or.inr (by omega))),
      oPt_ne_iPt _ _ _, oPt_ne_iPt _ _ _,
      oPt_ne_of_lt (block_lt ha hjk_lt) (by omega)
        (block_ne_high ha hjk_lt hr2 (Or.inr (by omega))),
      oPt_ne_of_lt (block_lt ha hjkm_lt) (by omega)
        (block_ne_high ha hjkm_lt hr2 (Or.inr (by omega))),
      oPt_ne_iPt _ _ _, oPt_ne_iPt _ _ _⟩
  refine ⟨hno2, by omega, by omega, hmem2 hO0,
    phase1_upper_step hvis2 (by omega) hupper hv_upper, ?_, hpref'⟩
  left
  have hu := hupper (j + k) (by omega) hjk_lt
  refine ⟨a, ha, hword2, hodd', hkn, rfl, ?_, ?_, ?_, ?_⟩
  · intro ha0; subst ha0
    refine ⟨?_, ?_⟩
    · rw [hvis2, List.mem_cons]; right; rw [List.mem_cons]; left
      simpa using hword1.symm
    · rw [hvis2, List.mem_cons, List.mem_cons, not_or, not_or, hword2, hword1, zero_mul,
        zero_add]
      exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega),
        oPt_ne_of_lt (by omega) (by omega) (by omega), hu.2.2.1⟩
  · intro ha1'; subst ha1'
    refine ⟨ha1 rfl, ?_, ?_⟩
    · rw [hvis2, List.mem_cons]; right; rw [List.mem_cons]; left
      have hw := hword1.symm
      rw [one_mul, show n + (j + k - 1) = n + (j + k) - 1 by omega] at hw
      exact hw
    · rw [hvis2, List.mem_cons, List.mem_cons, not_or, not_or, hword2, hword1, one_mul]
      exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega),
        oPt_ne_of_lt (by omega) (by omega) (by omega), hu.1⟩
  · rw [hvis2, List.mem_cons, List.mem_cons, not_or, not_or, hword2, hword1]
    exact ⟨iPt_ne_oPt _ _ _, iPt_ne_oPt _ _ _, hu.2.1⟩
  · rw [hvis2, List.mem_cons, List.mem_cons, not_or, not_or, hword2, hword1]
    exact ⟨iPt_ne_oPt _ _ _, iPt_ne_oPt _ _ _, hu.2.2.2⟩

private lemma phase1_step_to_I {n j a b : ℕ} (hn : 3 ≤ n) (ha : a ≤ 1) (hb : b ≤ 1)
    (hj1 : 1 ≤ j) (hjn2 : j ≤ n - 2) (hj_odd : Odd j)
    {st : RelatorState (QuaternionGroup n)} (hno : st.IsNoRepeat) (hO0 : oPt n 0 ∈ st.visited)
    (hupper : ∀ r : ℕ, j < r → r < n →
      oPt n r ∉ st.visited ∧ iPt n r ∉ st.visited ∧
        oPt n (n + r) ∉ st.visited ∧ iPt n (n + r) ∉ st.visited)
    (hpref : Phase1Prefix n j st)
    (hword : st.word = oPt n (a * n + j))
    (ha0_nmem : a = 0 → oPt n (n + j) ∉ st.visited)
    (ha1_mem : a = 1 → oPt n (n + j - 1) ∈ st.visited)
    {s1 : QuaternionGroup n} (hword1 : (st.step s1).word = iPt n (b * n + j))
    (hnotrel : ¬ st.IsRelatorMove s1) :
    ¬ (st.step s1).IsRelatorMove (aGen n)⁻¹ ∧
      Phase1Inv n (j + 1) ((st.step s1).step (aGen n)⁻¹) := by
  set st1 := st.step s1
  have hu := hupper (j + 1) (by omega) (by omega)
  have hIbj1_nmem : iPt n (b * n + (j + 1)) ∉ st1.visited := by
    rw [RelatorState.visited_step, List.mem_cons, not_or, ← RelatorState.word_step, hword1]
    refine ⟨iPt_ne_of_lt (block_lt hb (by omega)) (block_lt hb (by omega)) (by omega), ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
    · simpa using hu.2.1
    · simpa [one_mul] using hu.2.2.2
  have hnot1 : ¬ st1.IsRelatorMove (aGen n)⁻¹ := by
    rw [RelatorState.isRelatorMove_def, hword1, iPt_mul_aGen_inv,
      show b * n + j + 1 = b * n + (j + 1) by omega]
    exact hIbj1_nmem
  refine ⟨hnot1, ?_⟩
  set st2 := st1.step (aGen n)⁻¹
  have hno1 : st1.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel, hno⟩
  have hno2 : st2.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnot1, hno1⟩
  have hword2 : st2.word = iPt n (b * n + (j + 1)) := by
    rw [RelatorState.word_step, hword1, iPt_mul_aGen_inv,
      show b * n + j + 1 = b * n + (j + 1) by omega]
  have hvis2 : st2.visited = st2.word :: st1.word :: st.visited := visited_step2_eq st _ _
  have hmem2 : ∀ {x}, x ∈ st.visited → x ∈ st2.visited := fun hx ↦ by simp [st2, st1, hx]
  have hv_upper : ∀ r : ℕ, j + 1 < r → r < n →
      st2.word ≠ oPt n r ∧ st1.word ≠ oPt n r ∧
      st2.word ≠ iPt n r ∧ st1.word ≠ iPt n r ∧
      st2.word ≠ oPt n (n + r) ∧ st1.word ≠ oPt n (n + r) ∧
      st2.word ≠ iPt n (n + r) ∧ st1.word ≠ iPt n (n + r) := by
    intro r hr1 hr2
    rw [hword2, hword1]
    refine ⟨iPt_ne_oPt _ _ _, iPt_ne_oPt _ _ _,
      iPt_ne_of_lt (block_lt hb (by omega)) (by omega)
        (block_ne_low hb (by omega) hr2 (Or.inr (by omega))),
      iPt_ne_of_lt (block_lt hb (by omega)) (by omega)
        (block_ne_low hb (by omega) hr2 (Or.inr (by omega))),
      iPt_ne_oPt _ _ _, iPt_ne_oPt _ _ _,
      iPt_ne_of_lt (block_lt hb (by omega)) (by omega)
        (block_ne_high hb (by omega) hr2 (Or.inr (by omega))),
      iPt_ne_of_lt (block_lt hb (by omega)) (by omega)
        (block_ne_high hb (by omega) hr2 (Or.inr (by omega)))⟩
  refine ⟨hno2, by omega, by omega, hmem2 hO0,
    phase1_upper_step hvis2 (by omega) hupper hv_upper, ?_, ?_⟩
  · right
    refine ⟨b, hb, hword2, hj_odd.add_one, by omega, rfl, ?_, ?_, ?_, ?_⟩
    · rw [hvis2, List.mem_cons, List.mem_cons, not_or, not_or, hword2, hword1]
      exact ⟨oPt_ne_iPt _ _ _, oPt_ne_iPt _ _ _, hu.1⟩
    · rw [hvis2, List.mem_cons, List.mem_cons, not_or, not_or, hword2, hword1]
      exact ⟨oPt_ne_iPt _ _ _, oPt_ne_iPt _ _ _, hu.2.2.1⟩
    · intro hb0; subst hb0
      rw [hvis2, List.mem_cons, List.mem_cons, not_or, not_or, hword2, hword1, zero_mul, zero_add]
      exact ⟨iPt_ne_of_lt (by omega) (by omega) (by omega),
        iPt_ne_of_lt (by omega) (by omega) (by omega), hu.2.2.2⟩
    · intro hb1; subst hb1
      rw [hvis2, List.mem_cons, List.mem_cons, not_or, not_or, hword2, hword1, one_mul]
      exact ⟨iPt_ne_of_lt (by omega) (by omega) (by omega),
        iPt_ne_of_lt (by omega) (by omega) (by omega), hu.2.1⟩
  · have havoid_l0 : ∀ {l0 : ℕ}, l0 ≤ j →
        (∀ r < l0, st2.word ≠ iPt n r ∧ st1.word ≠ iPt n r ∧
          st2.word ≠ iPt n (n + r) ∧ st1.word ≠ iPt n (n + r) ∧
          st2.word ≠ oPt n (n + r) ∧ st1.word ≠ oPt n (n + r)) ∧
        st2.word ≠ oPt n (n + l0) ∧ st1.word ≠ oPt n (n + l0) := by
      intro l0 hl0
      rw [hword2, hword1]
      refine ⟨fun r hr ↦ ⟨iPt_ne_of_lt (block_lt hb (by omega)) (by omega)
          (block_ne_low hb (by omega) (by omega) (Or.inr (by omega))),
        iPt_ne_of_lt (block_lt hb (by omega)) (by omega)
          (block_ne_low hb (by omega) (by omega) (Or.inr (by omega))),
        iPt_ne_of_lt (block_lt hb (by omega)) (by omega)
          (block_ne_high hb (by omega) (by omega) (Or.inr (by omega))),
        iPt_ne_of_lt (block_lt hb (by omega)) (by omega)
          (block_ne_high hb (by omega) (by omega) (Or.inr (by omega))),
        iPt_ne_oPt _ _ _, iPt_ne_oPt _ _ _⟩, iPt_ne_oPt _ _ _, iPt_ne_oPt _ _ _⟩
    rcases hpref with ⟨hO, hno_pre⟩ | ⟨l0, hl0, hle, hIl, hO, hno_pre, hOnl⟩
    · have ha0 : a = 0 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl
        · rfl
        · exact absurd (by simpa [show n + (j - 1) = n + j - 1 by omega] using ha1_mem rfl)
            (hno_pre (j - 1) (by omega)).2.2
      have hIb_mem : iPt n j ∈ st2.visited ∨ iPt n (n + j) ∈ st2.visited := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
        · left; rw [hvis2, List.mem_cons]; right; rw [List.mem_cons]; left
          simpa using hword1.symm
        · right; rw [hvis2, List.mem_cons]; right; rw [List.mem_cons]; left
          simpa using hword1.symm
      exact phase1Prefix_step_jump hvis2 hj_odd (by omega) hIb_mem hO hno_pre (ha0_nmem ha0)
        (havoid_l0 (le_refl j))
    · exact phase1Prefix_step_jump hvis2 hl0 (by omega) (hIl.imp hmem2 hmem2) hO hno_pre hOnl
        (havoid_l0 hle)

private lemma phase1_step_I_climb {n j b : ℕ} (hodd : Odd n) (hn : 3 ≤ n) (hb : b ≤ 1)
    (hj_even : Even j) (hj2 : 2 ≤ j) (hjn1 : j < n - 1)
    {st : RelatorState (QuaternionGroup n)} (hno : st.IsNoRepeat) (hO0 : oPt n 0 ∈ st.visited)
    (hupper : ∀ r : ℕ, j < r → r < n →
      oPt n r ∉ st.visited ∧ iPt n r ∉ st.visited ∧
        oPt n (n + r) ∉ st.visited ∧ iPt n (n + r) ∉ st.visited)
    (hpref : Phase1Prefix n j st) (hOj : oPt n j ∉ st.visited)
    (hword : st.word = iPt n (b * n + j)) :
    ¬ st.IsRelatorMove (aGen n)⁻¹ ∧
      ¬ (st.step (aGen n)⁻¹).IsRelatorMove (aGen n)⁻¹ ∧
      Phase1Inv n (j + 2) (((st.step (aGen n)⁻¹).step (aGen n)⁻¹)) := by
  have hnotrel : ¬ st.IsRelatorMove (aGen n)⁻¹ := by
    rw [RelatorState.isRelatorMove_def, hword, iPt_mul_aGen_inv,
      show b * n + j + 1 = b * n + (j + 1) by omega]
    have hu := hupper (j + 1) (by omega) (by omega)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
    · simpa using hu.2.1
    · simpa [one_mul] using hu.2.2.2
  set st1 := st.step (aGen n)⁻¹
  have hword1 : st1.word = iPt n (b * n + (j + 1)) := by
    rw [RelatorState.word_step, hword, iPt_mul_aGen_inv,
      show b * n + j + 1 = b * n + (j + 1) by omega]
  have hj2_le : j + 2 ≤ n - 1 := by
    obtain ⟨a, rfl⟩ := hodd; obtain ⟨c, rfl⟩ := hj_even; omega
  have hu2 := hupper (j + 2) (by omega) (by omega)
  have hnot1 : ¬ st1.IsRelatorMove (aGen n)⁻¹ := by
    rw [RelatorState.isRelatorMove_def, hword1, iPt_mul_aGen_inv,
      show b * n + (j + 1) + 1 = b * n + (j + 2) by omega]
    rw [visited_step_eq, List.mem_cons, not_or, hword1]
    refine ⟨iPt_ne_of_lt (block_lt hb (by omega)) (block_lt hb (by omega)) (by omega), ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
    · simpa using hu2.2.1
    · simpa [one_mul] using hu2.2.2.2
  set st2 := st1.step (aGen n)⁻¹
  have hno1 : st1.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel, hno⟩
  have hno2 : st2.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnot1, hno1⟩
  have hword2 : st2.word = iPt n (b * n + (j + 2)) := by
    rw [RelatorState.word_step, hword1, iPt_mul_aGen_inv,
      show b * n + (j + 1) + 1 = b * n + (j + 2) by omega]
  have hvis2 : st2.visited = st2.word :: st1.word :: st.visited := visited_step2_eq st _ _
  have hmem2 : ∀ {x}, x ∈ st.visited → x ∈ st2.visited := fun hx ↦ by simp [st2, st1, hx]
  refine ⟨hnotrel, hnot1, hno2, by omega, by omega, hmem2 hO0,
    phase1_upper_step hvis2 (by omega) hupper (fun r hr1 hr2 ↦ by
      rw [hword2, hword1]
      exact ⟨iPt_ne_oPt _ _ _, iPt_ne_oPt _ _ _,
        iPt_ne_of_lt (block_lt hb (by omega)) (by omega)
          (block_ne_low hb (by omega) hr2 (Or.inr (by omega))),
        iPt_ne_of_lt (block_lt hb (by omega)) (by omega)
          (block_ne_low hb (by omega) hr2 (Or.inr (by omega))),
        iPt_ne_oPt _ _ _, iPt_ne_oPt _ _ _,
        iPt_ne_of_lt (block_lt hb (by omega)) (by omega)
          (block_ne_high hb (by omega) hr2 (Or.inr (by omega))),
        iPt_ne_of_lt (block_lt hb (by omega)) (by omega)
          (block_ne_high hb (by omega) hr2 (Or.inr (by omega)))⟩), ?_, ?_⟩
  · right
    refine ⟨b, hb, hword2, hj_even.add (by decide), by omega, rfl, ?_, ?_, ?_, ?_⟩
    · rw [hvis2, List.mem_cons, List.mem_cons, not_or, not_or, hword2, hword1]
      exact ⟨oPt_ne_iPt _ _ _, oPt_ne_iPt _ _ _, hu2.1⟩
    · rw [hvis2, List.mem_cons, List.mem_cons, not_or, not_or, hword2, hword1]
      exact ⟨oPt_ne_iPt _ _ _, oPt_ne_iPt _ _ _, hu2.2.2.1⟩
    · intro hb0; subst hb0
      rw [hvis2, List.mem_cons, List.mem_cons, not_or, not_or, hword2, hword1, zero_mul, zero_add]
      exact ⟨iPt_ne_of_lt (by omega) (by omega) (by omega),
        iPt_ne_of_lt (by omega) (by omega) (by omega), hu2.2.2.2⟩
    · intro hb1; subst hb1
      rw [hvis2, List.mem_cons, List.mem_cons, not_or, not_or, hword2, hword1, one_mul]
      exact ⟨iPt_ne_of_lt (by omega) (by omega) (by omega),
        iPt_ne_of_lt (by omega) (by omega) (by omega), hu2.2.1⟩
  · rcases hpref with ⟨hO, _⟩ | ⟨l0, hl0, hle, hIl, hO, hno_pre, hOnl⟩
    · exact absurd (hO j (le_refl j)) hOj
    · refine phase1Prefix_step_jump hvis2 hl0 (by omega) (hIl.imp hmem2 hmem2) hO hno_pre hOnl
        ⟨fun r hr ↦ by
          rw [hword2, hword1]
          exact ⟨iPt_ne_of_lt (block_lt hb (by omega)) (by omega)
              (block_ne_low hb (by omega) (by omega) (Or.inr (by omega))),
            iPt_ne_of_lt (block_lt hb (by omega)) (by omega)
              (block_ne_low hb (by omega) (by omega) (Or.inr (by omega))),
            iPt_ne_of_lt (block_lt hb (by omega)) (by omega)
              (block_ne_high hb (by omega) (by omega) (Or.inr (by omega))),
            iPt_ne_of_lt (block_lt hb (by omega)) (by omega)
              (block_ne_high hb (by omega) (by omega) (Or.inr (by omega))),
            iPt_ne_oPt _ _ _, iPt_ne_oPt _ _ _⟩,
          by rw [hword2]; exact iPt_ne_oPt _ _ _, by rw [hword1]; exact iPt_ne_oPt _ _ _⟩

private lemma phase1_I_to_O {n j a f : ℕ} [NeZero n] (hodd : Odd n) (hn : 3 ≤ n)
    (ha : a ≤ 1) (hj_even : Even j) (hj2 : 2 ≤ j) (hjn1 : j ≤ n - 1)
    {st : RelatorState (QuaternionGroup n)} (hn_fuel : st.fuel = f)
    (hno : st.IsNoRepeat) (hO0 : oPt n 0 ∈ st.visited)
    (hupper : ∀ r : ℕ, j < r → r < n →
      oPt n r ∉ st.visited ∧ iPt n r ∉ st.visited ∧
        oPt n (n + r) ∉ st.visited ∧ iPt n (n + r) ∉ st.visited)
    {l0 : ℕ} (hl0 : Odd l0) (hl0_le : l0 ≤ j - 1)
    (hIl : iPt n l0 ∈ st.visited ∨ iPt n (n + l0) ∈ st.visited)
    (hO : ∀ r ≤ l0, oPt n r ∈ st.visited)
    (hno_pre : ∀ r < l0, iPt n r ∉ st.visited ∧ iPt n (n + r) ∉ st.visited ∧
      oPt n (n + r) ∉ st.visited)
    (hOnl : oPt n (n + l0) ∉ st.visited)
    {s1 : QuaternionGroup n} (hnotrel : ¬ st.IsRelatorMove s1)
    (hword1 : (st.step s1).word = oPt n (a * n + j))
    (hleg_a : (st.step s1).IsLegalMove (twoGenSet n) (aGen n))
    (hleg_ainv : (st.step s1).IsLegalMove (twoGenSet n) (aGen n)⁻¹)
    (ih : ∀ m < f, ∀ j' : ℕ, ∀ st' : RelatorState (QuaternionGroup n),
      st'.fuel = m → Phase1Inv n j' st' → ¬ currentWinsREL (twoGenSet n) st') :
    currentWinsREL (twoGenSet n) (st.step s1) := by
  have hn2 : 2 ≤ n := by omega
  have hl0_pos : 1 ≤ l0 := by obtain ⟨d, rfl⟩ := hl0; omega
  set st1 := st.step s1
  have hno1 : st1.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel, hno⟩
  have hmem1 : ∀ {x}, x ∈ st.visited → x ∈ st1.visited := fun hx ↦ by simp [st1, hx]
  have hmem2 : ∀ {x b}, x ∈ st.visited → x ∈ (st1.step b).visited := fun hx ↦ by simp [st1, hx]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl
  · by_cases hOj1_mem : oPt n (j - 1) ∈ st.visited
    · refine twoGen_p1_win_now hno1 hleg_ainv ?_
      rw [hword1, zero_mul, zero_add, oPt_mul_aGen_inv (by omega)]
      exact hmem1 hOj1_mem
    · by_cases hjn1' : j = n - 1
      · have hOn_nmem : oPt n n ∉ st1.visited := by
          rw [visited_step_eq, List.mem_cons, not_or, hword1, hjn1', zero_mul, zero_add]
          refine ⟨oPt_ne_of_lt (by omega) (by omega) (by omega), ?_⟩
          simpa using (hno_pre 0 (by omega)).2.2
        have hnot1 : ¬ st1.IsRelatorMove (aGen n) := by
          rw [RelatorState.isRelatorMove_def, hword1, hjn1', zero_mul, zero_add, oPt_mul_aGen,
            show n - 1 + 1 = n by omega]
          exact hOn_nmem
        refine (currentWinsREL_iff hno1).mpr ⟨aGen n, hleg_a, Or.inr ?_⟩
        set st2 := st1.step (aGen n)
        have hvis2 : st2.visited = st2.word :: st1.word :: st.visited := visited_step2_eq st _ _
        have hword2 : st2.word = oPt n (n + 0) := by
          rw [RelatorState.word_step, hword1, hjn1', zero_mul, zero_add, oPt_mul_aGen,
            show n - 1 + 1 = n + 0 by omega]
        refine rel_twoGen_phase2 hn hl0 (by omega) 0 st2
          (RelatorState.isNoRepeat_step_iff.mpr ⟨hnot1, hno1⟩) (by decide) (by omega) hword2 rfl
          (hIl.imp hmem2 hmem2) (fun r hr ↦ hmem2 (hO r hr)) ?_ ?_
        · intro r hr
          have h2 := hno_pre r hr
          rw [hvis2, List.mem_cons, List.mem_cons, not_or, not_or, List.mem_cons, List.mem_cons,
            not_or, not_or, hword2, hword1, hjn1']
          exact ⟨⟨iPt_ne_oPt _ _ _, iPt_ne_oPt _ _ _, h2.1⟩,
            ⟨iPt_ne_oPt _ _ _, iPt_ne_oPt _ _ _, h2.2.1⟩⟩
        · intro r hr1 hr2
          rw [hvis2, List.mem_cons, List.mem_cons, not_or, not_or, hword2, hword1, hjn1']
          refine ⟨oPt_ne_of_lt (by omega) (by omega) (by omega),
            oPt_ne_of_lt (by omega) (by omega) (by omega), ?_⟩
          by_cases hrl : r = l0
          · subst hrl; exact hOnl
          · exact (hno_pre r (by omega)).2.2
      · have hj1_le : j + 1 ≤ n - 2 := by
          obtain ⟨c, rfl⟩ := hodd; obtain ⟨d, rfl⟩ := hj_even; omega
        have hnot1 : ¬ st1.IsRelatorMove (aGen n) := by
          rw [RelatorState.isRelatorMove_def, hword1, oPt_mul_aGen,
            show 0 * n + j + 1 = j + 1 by omega]
          rw [visited_step_eq, List.mem_cons, not_or, hword1, zero_mul, zero_add]
          exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega),
            (hupper (j + 1) (by omega) (by omega)).1⟩
        refine (currentWinsREL_iff hno1).mpr ⟨aGen n, hleg_a, Or.inr ?_⟩
        set st2 := st1.step (aGen n)
        have hlt2 : st2.fuel < f := hn_fuel ▸ lt_trans (RelatorState.fuel_step_lt hno1 hnot1)
          (RelatorState.fuel_step_lt hno hnotrel)
        have hword2 : st2.word = oPt n (j + 1) := by
          rw [RelatorState.word_step, hword1, oPt_mul_aGen, zero_mul, zero_add]
        have hvis2 : st2.visited = st2.word :: st1.word :: st.visited := visited_step2_eq st _ _
        have hpref' : Phase1Prefix n (j + 1) st2 :=
          phase1Prefix_step_jump hvis2 hl0 (by omega) (hIl.imp hmem2 hmem2) hO hno_pre hOnl
            ⟨fun r hr ↦ by
              rw [hword2, hword1]
              exact ⟨oPt_ne_iPt _ _ _, oPt_ne_iPt _ _ _, oPt_ne_iPt _ _ _, oPt_ne_iPt _ _ _,
                oPt_ne_of_lt (by omega) (by omega) (by omega),
                oPt_ne_of_lt (by omega) (by omega) (by omega)⟩,
              by rw [hword2]; exact oPt_ne_of_lt (by omega) (by omega) (by omega),
              by rw [hword1]; exact oPt_ne_of_lt (by omega) (by omega) (by omega)⟩
        exact ih _ hlt2 (j + 1) st2 rfl (phase1_step_to_O hn (a := 0) (by omega) (Or.inl rfl)
          (by omega) hj1_le (hj_even.add_one) (fun h ↦ by omega) hno hO0 hupper hnotrel
          (by rw [hword1, show j + 1 - 1 = j by omega]) hnot1 hpref')
  · by_cases hjn1' : j = n - 1
    · refine twoGen_p1_win_now hno1 hleg_a ?_
      rw [hword1, hjn1', oPt_mul_aGen, show 1 * n + (n - 1) + 1 = 2 * n by omega,
        oPt_two_mul, ← oPt_zero]
      exact hmem1 hO0
    · have hj1_le : j + 1 ≤ n - 2 := by
        obtain ⟨c, rfl⟩ := hodd; obtain ⟨d, rfl⟩ := hj_even; omega
      have hnot1 : ¬ st1.IsRelatorMove (aGen n) := by
        rw [RelatorState.isRelatorMove_def, hword1, oPt_mul_aGen,
          show 1 * n + j + 1 = n + (j + 1) by omega]
        rw [visited_step_eq, List.mem_cons, not_or, hword1, one_mul]
        exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega),
          (hupper (j + 1) (by omega) (by omega)).2.2.1⟩
      refine (currentWinsREL_iff hno1).mpr ⟨aGen n, hleg_a, Or.inr ?_⟩
      set st2 := st1.step (aGen n)
      have hlt2 : st2.fuel < f := hn_fuel ▸ lt_trans (RelatorState.fuel_step_lt hno1 hnot1)
        (RelatorState.fuel_step_lt hno hnotrel)
      have hword2 : st2.word = oPt n (n + j + 1) := by
        rw [RelatorState.word_step, hword1, oPt_mul_aGen, one_mul, add_assoc]
      have hvis2 : st2.visited = st2.word :: st1.word :: st.visited := visited_step2_eq st _ _
      have hpref' : Phase1Prefix n (j + 1) st2 :=
        phase1Prefix_step_jump hvis2 hl0 (by omega) (hIl.imp hmem2 hmem2) hO hno_pre hOnl
          ⟨fun r hr ↦ by
            rw [hword2, hword1]
            exact ⟨oPt_ne_iPt _ _ _, oPt_ne_iPt _ _ _, oPt_ne_iPt _ _ _, oPt_ne_iPt _ _ _,
              oPt_ne_of_lt (by omega) (by omega) (by omega),
              oPt_ne_of_lt (by omega) (by omega) (by omega)⟩,
            by rw [hword2]; exact oPt_ne_of_lt (by omega) (by omega) (by omega),
            by rw [hword1]; exact oPt_ne_of_lt (by omega) (by omega) (by omega)⟩
      exact ih _ hlt2 (j + 1) st2 rfl (phase1_step_to_O hn (a := 1) (by decide) (Or.inl rfl)
        (by omega) hj1_le (hj_even.add_one) (fun _ ↦ by omega) hno hO0 hupper hnotrel
        (by rw [hword1, show j + 1 - 1 = j by omega]) hnot1 hpref')

private lemma rel_twoGen_phase1 {n : ℕ} [NeZero n] (hodd : Odd n) (hn : 3 ≤ n) :
    ∀ j : ℕ, ∀ st : RelatorState (QuaternionGroup n),
      Phase1Inv n j st → ¬ currentWinsREL (twoGenSet n) st := by
  intro j st
  induction hn_fuel : st.fuel using Nat.strong_induction_on generalizing j st with
  | ind f ih =>
    intro hinv
    have hn2 : 2 ≤ n := by omega
    obtain ⟨hno, hj1, hj_le, hO0, hupper, hcase, hpref⟩ := hinv
    have hmem_step : ∀ {a b x : QuaternionGroup n},
        x ∈ st.visited → x ∈ ((st.step a).step b).visited := fun hx ↦ by simp [hx]
    rw [currentWinsREL_iff hno]
    rintro ⟨s, hs_leg, hs_win⟩
    rcases hcase with
      ⟨a, ha, hword, hj_odd, hj_n2, hlast, ha0, ha1, hIj, hInj⟩ |
      ⟨b, hb, hword, hj_even, hj2, hlast, hOj, hOnj, hb0, hb1⟩
    · have ha0_nmem : a = 0 → oPt n (n + j) ∉ st.visited := fun h ↦ (ha0 h).2
      have ha1_mem : a = 1 → oPt n (n + j - 1) ∈ st.visited := fun h ↦ (ha1 h).2.1
      rcases symmGenSet_twoGenSet n ▸ hs_leg.1 with rfl | rfl | rfl | rfl
      · have hj1_lt : j + 1 < n := by omega
        have hnotrel : ¬ st.IsRelatorMove (aGen n) := by
          rw [RelatorState.isRelatorMove_def, hword, oPt_mul_aGen,
            show a * n + j + 1 = a * n + (j + 1) by omega]
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl
          · simpa using (hupper (j + 1) (by omega) hj1_lt).1
          · simpa [one_mul] using (hupper (j + 1) (by omega) hj1_lt).2.2.1
        have hnext := hs_win.resolve_left hnotrel
        set st1 := st.step (aGen n)
        have hno1 : st1.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel, hno⟩
        have hword1 : st1.word = oPt n (a * n + (j + 1)) := by
          rw [RelatorState.word_step, hword, oPt_mul_aGen, add_assoc]
        by_cases hjn2 : j = n - 2
        · apply hnext
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl
          · have hnot1 : ¬ st1.IsRelatorMove (xGen n) := by
              rw [RelatorState.isRelatorMove_def, hword1, hjn2, zero_mul, zero_add,
                show n - 2 + 1 = n - 1 by omega, oPt_mul_xGen]
              rw [visited_step_eq, List.mem_cons, not_or, hword1, zero_mul, zero_add]
              exact ⟨iPt_ne_oPt _ _ _, (hupper (n - 1) (by omega) (by omega)).2.1⟩
            refine (currentWinsREL_iff hno1).mpr
              ⟨xGen n, twoGen_x_legal hn2 (Or.inl rfl), Or.inr ?_⟩
            set st2 := st1.step (xGen n)
            have hword2 : st2.word = iPt n (n - 1) := by
              rw [RelatorState.word_step, hword1, hjn2, zero_mul, zero_add,
                show n - 2 + 1 = n - 1 by omega, oPt_mul_xGen]
            have hvis2 : st2.visited = st2.word :: st1.word :: st.visited :=
              visited_step2_eq st _ _
            refine rel_twoGen_phase1A hn (RelatorState.isNoRepeat_step_iff.mpr ⟨hnot1, hno1⟩)
              hword2 rfl (hmem_step hO0) ?_ ?_ ?_ ?_
            · rw [hvis2, List.mem_cons]; right; rw [List.mem_cons]; right
              rw [← hjn2, ← zero_add j, ← zero_mul n, ← hword]
              exact RelatorState.word_mem_visited st
            · rw [hvis2, List.mem_cons, List.mem_cons, not_or, not_or, hword2, hword1, zero_mul,
                zero_add]
              exact ⟨iPt_ne_of_lt (by omega) (by omega) (by omega), iPt_ne_oPt _ _ _,
                hjn2 ▸ hIj⟩
            · rw [hvis2, List.mem_cons, List.mem_cons, not_or, not_or, hword2, hword1, zero_mul,
                zero_add]
              exact ⟨iPt_ne_of_lt (by omega) (by omega) (by omega), iPt_ne_oPt _ _ _,
                phase1Inv_in_nmem hj1 hpref⟩
            · rw [hvis2, List.mem_cons, List.mem_cons, not_or, not_or, hword2, hword1, zero_mul,
                zero_add]
              exact ⟨oPt_ne_iPt _ _ _, oPt_ne_of_lt (by omega) (by omega) (by omega),
                by rw [show 2 * n - 1 = n + (n - 1) by omega]
                   exact (hupper (n - 1) (by omega) (by omega)).2.2.1⟩
          · refine twoGen_p1_win_now hno1 (twoGen_a_legal hn2 (Or.inl rfl)) ?_
            rw [hword1, hjn2, oPt_mul_aGen, show 1 * n + (n - 2 + 1) + 1 = 2 * n by omega,
              oPt_two_mul, ← oPt_zero, visited_step_eq, List.mem_cons]
            exact Or.inr hO0
        · have hj2_le : j + 2 ≤ n - 2 := by
            obtain ⟨c, rfl⟩ := hodd; obtain ⟨d, rfl⟩ := hj_odd; omega
          have hnot1 : ¬ st1.IsRelatorMove (aGen n) := by
            rw [RelatorState.isRelatorMove_def, hword1, oPt_mul_aGen,
              show a * n + (j + 1) + 1 = a * n + (j + 2) by omega]
            rw [visited_step_eq, List.mem_cons, not_or, hword1]
            refine ⟨oPt_ne_of_lt (block_lt ha (by omega)) (block_lt ha (by omega)) (by omega), ?_⟩
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl
            · simpa using (hupper (j + 2) (by omega) (by omega)).1
            · simpa [one_mul] using (hupper (j + 2) (by omega) (by omega)).2.2.1
          apply hnext
          refine (currentWinsREL_iff hno1).mpr
            ⟨aGen n, twoGen_a_legal hn2 (Or.inl rfl), Or.inr ?_⟩
          set st2 := st1.step (aGen n)
          have hlt2 : st2.fuel < f := hn_fuel ▸ lt_trans (RelatorState.fuel_step_lt hno1 hnot1)
            (RelatorState.fuel_step_lt hno hnotrel)
          have hword2 : st2.word = oPt n (a * n + (j + 2)) := by
            rw [RelatorState.word_step, hword1, oPt_mul_aGen,
              show a * n + (j + 1) + 1 = a * n + (j + 2) by omega]
          have hvis2 : st2.visited = st2.word :: st1.word :: st.visited :=
            visited_step2_eq st _ _
          have hpref' : Phase1Prefix n (j + 2) st2 := by
            rcases hpref with ⟨hO, hno_pre⟩ | ⟨l0, hl0, hle, hIl, hO, hno_pre, hOnl⟩
            · have ha0' : a = 0 := by
                rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl
                · rfl
                · have hm := (ha1 rfl).2.1
                  rw [show n + j - 1 = n + (j - 1) by omega] at hm
                  exact absurd hm (hno_pre (j - 1) (by omega)).2.2
              subst ha0'
              left
              refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
              · by_cases hrj : r ≤ j
                · exact hmem_step (hO r hrj)
                · rcases (by omega : r = j + 1 ∨ r = j + 2) with rfl | rfl
                  · rw [hvis2, List.mem_cons]; right; rw [List.mem_cons]; left
                    simpa using hword1.symm
                  · rw [hvis2, List.mem_cons]; left; simpa using hword2.symm
              · have ho1 : st2.word ≠ oPt n (n + r) := by
                  rw [hword2, zero_mul, zero_add]
                  exact oPt_ne_of_lt (by omega) (by omega) (by omega)
                have ho2 : st1.word ≠ oPt n (n + r) := by
                  rw [hword1, zero_mul, zero_add]
                  exact oPt_ne_of_lt (by omega) (by omega) (by omega)
                have h2_mem : ∀ {x}, x ≠ st2.word → x ≠ st1.word → x ∉ st.visited →
                    x ∉ st2.visited := by
                  intro x h1 h2 h3; rw [hvis2, List.mem_cons, List.mem_cons, not_or, not_or]
                  exact ⟨h1, h2, h3⟩
                by_cases hrj : r < j
                · have h2 := hno_pre r hrj
                  exact ⟨h2_mem (by rw [hword2]; exact iPt_ne_oPt _ _ _)
                      (by rw [hword1]; exact iPt_ne_oPt _ _ _) h2.1,
                    h2_mem (by rw [hword2]; exact iPt_ne_oPt _ _ _)
                      (by rw [hword1]; exact iPt_ne_oPt _ _ _) h2.2.1,
                    h2_mem ho1.symm ho2.symm h2.2.2⟩
                · rcases (by omega : r = j ∨ r = j + 1) with rfl | rfl
                  · exact ⟨h2_mem (by rw [hword2]; exact iPt_ne_oPt _ _ _)
                        (by rw [hword1]; exact iPt_ne_oPt _ _ _) hIj,
                      h2_mem (by rw [hword2]; exact iPt_ne_oPt _ _ _)
                        (by rw [hword1]; exact iPt_ne_oPt _ _ _) hInj,
                      h2_mem ho1.symm ho2.symm (ha0 rfl).2⟩
                  · have hu := hupper (j + 1) (by omega) (by omega)
                    exact ⟨h2_mem (by rw [hword2]; exact iPt_ne_oPt _ _ _)
                        (by rw [hword1]; exact iPt_ne_oPt _ _ _) hu.2.1,
                      h2_mem (by rw [hword2]; exact iPt_ne_oPt _ _ _)
                        (by rw [hword1]; exact iPt_ne_oPt _ _ _) hu.2.2.2,
                      h2_mem ho1.symm ho2.symm hu.2.2.1⟩
            · have hlt_or : l0 < j ∨ (a = 0 ∧ l0 = j) := by
                rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl
                · by_cases hlj : l0 = j
                  · exact Or.inr ⟨rfl, hlj⟩
                  · exact Or.inl (by omega)
                · left; by_contra hge; have hlj : l0 = j := by omega
                  subst hlj
                  exact hOnl (by simpa [one_mul, hword] using RelatorState.word_mem_visited st)
              refine phase1Prefix_step_jump hvis2 hl0 (by omega) (hIl.imp hmem_step hmem_step)
                hO hno_pre hOnl ⟨fun r hr ↦ ?_, ?_, ?_⟩
              · have hrj : r < j := by omega
                rw [hword2, hword1]
                exact ⟨oPt_ne_iPt _ _ _, oPt_ne_iPt _ _ _, oPt_ne_iPt _ _ _, oPt_ne_iPt _ _ _,
                  oPt_ne_of_lt (block_lt ha (by omega)) (by omega)
                    (block_ne_high ha (by omega) (by omega) (Or.inr (by omega))),
                  oPt_ne_of_lt (block_lt ha (by omega)) (by omega)
                    (block_ne_high ha (by omega) (by omega) (Or.inr (by omega)))⟩
              · rw [hword2]
                refine oPt_ne_of_lt (block_lt ha (by omega)) (by omega)
                  (block_ne_high ha (by omega) (by omega) ?_)
                rcases hlt_or with h | ⟨rfl, rfl⟩ <;> [right; left] <;> omega
              · rw [hword1]
                refine oPt_ne_of_lt (block_lt ha (by omega)) (by omega)
                  (block_ne_high ha (by omega) (by omega) ?_)
                rcases hlt_or with h | ⟨rfl, rfl⟩ <;> [right; left] <;> omega
          have hj2_odd : Odd (j + 2) := by
            obtain ⟨c, rfl⟩ := hj_odd
            exact ⟨c + 1, by omega⟩
          exact ih _ hlt2 (j + 2) st2 rfl (phase1_step_to_O hn ha (Or.inr rfl) hj1 hj2_le
            hj2_odd (fun ha1' ↦ by have := (ha1 ha1').1; omega) hno hO0 hupper
            hnotrel (by rw [hword1, show j + 2 - 1 = j + 1 by omega]) hnot1 hpref')
      · exact absurd rfl (hs_leg.2 (aGen n) (by simp [hlast]))
      · have hnotrel : ¬ st.IsRelatorMove (xGen n) := by
          rw [RelatorState.isRelatorMove_def, hword, oPt_mul_xGen]
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl
          · simpa using hIj
          · simpa [one_mul] using hInj
        have hnext := hs_win.resolve_left hnotrel
        have hword1 : (st.step (xGen n)).word = iPt n (a * n + j) := by
          simp [hword, oPt_mul_xGen]
        have hstep := phase1_step_to_I hn ha ha hj1 hj_n2 hj_odd hno hO0 hupper hpref hword
          ha0_nmem ha1_mem hword1 hnotrel
        apply hnext
        refine (currentWinsREL_iff (RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel, hno⟩)).mpr
          ⟨(aGen n)⁻¹, twoGen_ainv_legal hn2 (Or.inr (Or.inl rfl)), Or.inr ?_⟩
        exact ih _ (hn_fuel ▸ lt_trans (RelatorState.fuel_step_lt
          (RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel, hno⟩) hstep.1)
          (RelatorState.fuel_step_lt hno hnotrel)) (j + 1) _ rfl hstep.2
      · have hnotrel : ¬ st.IsRelatorMove (xGen n)⁻¹ := by
          rw [RelatorState.isRelatorMove_def, hword, oPt_mul_xGen_inv]
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl
          · simpa using hInj
          · rw [one_mul, show n + (n + j) = 2 * n + j by omega, iPt_two_mul_add]; exact hIj
        have hnext := hs_win.resolve_left hnotrel
        have hword1 : (st.step (xGen n)⁻¹).word = iPt n ((1 - a) * n + j) := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl
          · rw [RelatorState.word_step, hword, zero_mul, zero_add, oPt_mul_xGen_inv,
              show 1 - 0 = 1 by omega, one_mul]
          · rw [RelatorState.word_step, hword, one_mul, oPt_mul_xGen_inv,
              show n + (n + j) = 2 * n + j by omega, iPt_two_mul_add,
              show 1 - 1 = 0 by omega, zero_mul, zero_add]
        have hstep := phase1_step_to_I hn ha (by omega : 1 - a ≤ 1) hj1 hj_n2 hj_odd hno hO0
          hupper hpref hword ha0_nmem ha1_mem hword1 hnotrel
        apply hnext
        refine (currentWinsREL_iff (RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel, hno⟩)).mpr
          ⟨(aGen n)⁻¹, twoGen_ainv_legal hn2 (Or.inr (Or.inr rfl)), Or.inr ?_⟩
        exact ih _ (hn_fuel ▸ lt_trans (RelatorState.fuel_step_lt
          (RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel, hno⟩) hstep.1)
          (RelatorState.fuel_step_lt hno hnotrel)) (j + 1) _ rfl hstep.2
    · have hex_jump : ∃ l0 : ℕ, Odd l0 ∧ l0 ≤ j - 1 ∧
          (iPt n l0 ∈ st.visited ∨ iPt n (n + l0) ∈ st.visited) ∧
          (∀ r ≤ l0, oPt n r ∈ st.visited) ∧
          (∀ r < l0, iPt n r ∉ st.visited ∧ iPt n (n + r) ∉ st.visited ∧
            oPt n (n + r) ∉ st.visited) ∧
          oPt n (n + l0) ∉ st.visited := by
        rcases hpref with ⟨hO, _⟩ | ⟨l0, hl0, hle, hIl, hO, hno_pre, hOnl⟩
        · exact absurd (hO j (le_refl j)) hOj
        · have hl0_ne : l0 ≠ j := by
            intro heq
            obtain ⟨c, hc⟩ := hj_even
            obtain ⟨d, hd⟩ := hl0
            omega
          exact ⟨l0, hl0, by omega, hIl, hO, hno_pre, hOnl⟩
      rcases hex_jump with ⟨l0, hl0, hl0_le, hIl, hO, hno_pre, hOnl⟩
      have hl0_pos : 1 ≤ l0 := by obtain ⟨d, rfl⟩ := hl0; omega
      rcases symmGenSet_twoGenSet n ▸ hs_leg.1 with rfl | rfl | rfl | rfl
      · exact absurd (inv_inv (aGen n)).symm (hs_leg.2 (aGen n)⁻¹ (by simp [hlast]))
      · by_cases hjn1 : j = n - 1
        · have hnotrel : ¬ st.IsRelatorMove (aGen n)⁻¹ := by
            rw [RelatorState.isRelatorMove_def, hword, hjn1, iPt_mul_aGen_inv]
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
            · rw [zero_mul, zero_add, show n - 1 + 1 = n by omega]
              exact phase1Inv_in_nmem hj1 hpref
            · rw [one_mul, show n + (n - 1) + 1 = 2 * n by omega, show 2 * n = 2 * n + 0 by omega,
                iPt_two_mul_add]
              simpa using (hno_pre 0 (by omega)).1
          have hnext := hs_win.resolve_left hnotrel
          set st1 := st.step (aGen n)⁻¹
          have hno1 : st1.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnotrel, hno⟩
          apply hnext
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
          · refine twoGen_p1_win_now hno1 (twoGen_x_legal hn2 (Or.inr (Or.inl rfl))) ?_
            rw [RelatorState.word_step, hword, hjn1, zero_mul, zero_add, iPt_mul_aGen_inv,
              iPt_mul_xGen, show n - 1 + 1 = n by omega, show n + n = 2 * n by omega,
              oPt_two_mul, ← oPt_zero, visited_step_eq, List.mem_cons]
            exact Or.inr hO0
          · refine twoGen_p1_win_now hno1 (twoGen_xinv_legal hn2 (Or.inr (Or.inl rfl))) ?_
            rw [RelatorState.word_step, hword, hjn1, one_mul, iPt_mul_aGen_inv,
              iPt_mul_xGen_inv, show n + (n - 1) + 1 = 2 * n by omega, oPt_two_mul, ← oPt_zero,
              visited_step_eq, List.mem_cons]
            exact Or.inr hO0
        · have hstep := phase1_step_I_climb hodd hn hb hj_even hj2 (by omega) hno hO0 hupper
            hpref hOj hword
          have hnext := hs_win.resolve_left hstep.1
          apply hnext
          refine (currentWinsREL_iff (RelatorState.isNoRepeat_step_iff.mpr ⟨hstep.1, hno⟩)).mpr
            ⟨(aGen n)⁻¹, twoGen_ainv_legal hn2 (Or.inl rfl), Or.inr ?_⟩
          exact ih _ (hn_fuel ▸ lt_trans (RelatorState.fuel_step_lt
            (RelatorState.isNoRepeat_step_iff.mpr ⟨hstep.1, hno⟩) hstep.2.1)
            (RelatorState.fuel_step_lt hno hstep.1)) (j + 2) _ rfl hstep.2.2
      · have hnotrel : ¬ st.IsRelatorMove (xGen n) := by
          rw [RelatorState.isRelatorMove_def, hword, iPt_mul_xGen]
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
          · simpa using hOnj
          · rw [one_mul, show n + (n + j) = 2 * n + j by omega, oPt_two_mul_add]; exact hOj
        have hword1 : (st.step (xGen n)).word = oPt n ((1 - b) * n + j) := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
          · rw [RelatorState.word_step, hword, zero_mul, zero_add, iPt_mul_xGen,
              show 1 - 0 = 1 by omega, one_mul]
          · rw [RelatorState.word_step, hword, one_mul, iPt_mul_xGen,
              show n + (n + j) = 2 * n + j by omega, oPt_two_mul_add,
              show 1 - 1 = 0 by omega, zero_mul, zero_add]
        exact hs_win.resolve_left hnotrel (phase1_I_to_O hodd hn (by omega : 1 - b ≤ 1) hj_even
          hj2 hj_le hn_fuel hno hO0 hupper hl0 hl0_le hIl hO hno_pre hOnl hnotrel hword1
          (twoGen_a_legal hn2 (Or.inr (Or.inl rfl)))
          (twoGen_ainv_legal hn2 (Or.inr (Or.inl rfl))) ih)
      · have hnotrel : ¬ st.IsRelatorMove (xGen n)⁻¹ := by
          rw [RelatorState.isRelatorMove_def, hword, iPt_mul_xGen_inv]
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
          · simpa using hOj
          · simpa [one_mul] using hOnj
        have hword1 : (st.step (xGen n)⁻¹).word = oPt n (b * n + j) := by
          rw [RelatorState.word_step, hword, iPt_mul_xGen_inv]
        exact hs_win.resolve_left hnotrel (phase1_I_to_O hodd hn hb hj_even hj2 hj_le hn_fuel hno
          hO0 hupper hl0 hl0_le hIl hO hno_pre hOnl hnotrel hword1
          (twoGen_a_legal hn2 (Or.inr (Or.inr rfl)))
          (twoGen_ainv_legal hn2 (Or.inr (Or.inr rfl))) ih)

/-- Player 1 has a winning strategy for `REL(Dic_n, twoGenSet n)` when `n ≥ 3` is odd. -/
theorem hasWinningStrategyREL_twoGenSet_odd {n : ℕ} [NeZero n] (hodd : Odd n) (hn : 3 ≤ n) :
    HasWinningStrategyREL (twoGenSet n) 0 := by
  rw [hasWinningStrategyREL_p1_iff, currentWinsREL_iff RelatorState.isNoRepeat_initial]
  refine ⟨aGen n, RelatorState.isLegalMove_initial_iff.mpr (Or.inl (by simp [twoGenSet_def])),
    Or.inr ?_⟩
  set st1 := (initialState (QuaternionGroup n)).step (aGen n)
  have hnot0 : ¬ (initialState (QuaternionGroup n)).IsRelatorMove (aGen n) := by
    rw [RelatorState.isRelatorMove_def, RelatorState.word_initial, one_mul,
      RelatorState.visited_initial, List.mem_singleton]
    exact aGen_ne_one
  have hno1 : st1.IsNoRepeat :=
    RelatorState.isNoRepeat_step_iff.mpr ⟨hnot0, RelatorState.isNoRepeat_initial⟩
  have hvis1 : st1.visited = [oPt n 1, oPt n 0] := by
    simp [st1, oPt, aGen_def]
  have hvis1_mem : ∀ x, x ∉ st1.visited ↔ x ≠ oPt n 1 ∧ x ≠ oPt n 0 := fun x ↦ by
    simp [hvis1]
  refine rel_twoGen_phase1 hodd hn 1 st1 ⟨hno1, le_refl 1, by omega, by simp [hvis1], ?_, ?_, ?_⟩
  · intro r hr1 hr2
    simp only [hvis1_mem]
    exact ⟨⟨oPt_ne_of_lt (by omega) (by omega) (by omega),
        oPt_ne_of_lt (by omega) (by omega) (by omega)⟩,
      ⟨iPt_ne_oPt _ _ _, iPt_ne_oPt _ _ _⟩,
      ⟨oPt_ne_of_lt (by omega) (by omega) (by omega),
        oPt_ne_of_lt (by omega) (by omega) (by omega)⟩,
      ⟨iPt_ne_oPt _ _ _, iPt_ne_oPt _ _ _⟩⟩
  · left
    refine ⟨0, by decide, by simp [st1, oPt, aGen_def], by decide, by omega, rfl, ?_, ?_, ?_, ?_⟩
    · intro _
      refine ⟨by simp [hvis1], ?_⟩
      rw [hvis1_mem]
      exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega),
        oPt_ne_of_lt (by omega) (by omega) (by omega)⟩
    · intro h; omega
    · rw [hvis1_mem]; exact ⟨iPt_ne_oPt _ _ _, iPt_ne_oPt _ _ _⟩
    · rw [hvis1_mem]; exact ⟨iPt_ne_oPt _ _ _, iPt_ne_oPt _ _ _⟩
  · left
    refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> simp [hvis1]
    · have hr0 : r = 0 := by omega
      subst hr0
      simp only [hvis1_mem]
      exact ⟨⟨iPt_ne_oPt _ _ _, iPt_ne_oPt _ _ _⟩, ⟨iPt_ne_oPt _ _ _, iPt_ne_oPt _ _ _⟩,
        oPt_ne_of_lt (by omega) (by omega) (by omega),
        oPt_ne_of_lt (by omega) (by omega) (by omega)⟩

/-- Player 1 has a winning strategy for `REL(Dic_n, {a, x})` when `n ≥ 3` is odd. -/
theorem hasWinningStrategyREL_dicyclic_twoGen_odd {n : ℕ} [NeZero n] (hodd : Odd n) (hn : 3 ≤ n) :
    HasWinningStrategyREL
      ({QuaternionGroup.a 1, QuaternionGroup.xa 0} : Set (QuaternionGroup n)) 0 :=
  hasWinningStrategyREL_twoGenSet_odd hodd hn

end DicyclicOddTwoGenREL

end Papers.arxiv_2011_08915
