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
public import Papers.arxiv_2011_08915.DicyclicRELOddTwoGen

import Papers.arxiv_2011_08915.DicyclicRELOddThreeGenB

/-!
# Odd-Index Relator Achievement Games on Dicyclic Groups

Formalizes the winning strategy for Player 2 in $\mathrm{REL}(\mathrm{Dic}_n, \{a, b, c\})$ when
$n \geq 3$ is odd, from Section 4.2 of Zachary Gates and Robert Kelvey, *Relator Games on Groups*
(`arXiv:2011.08915v2`), and publicly re-exports the odd two-generator result from
`DicyclicRELOddTwoGen`.

## Main declarations

* `Papers.arxiv_2011_08915.hasWinningStrategyREL_threeGenSet_odd`,
  `Papers.arxiv_2011_08915.hasWinningStrategyREL_dicyclic_threeGen_odd`: Player 2 has a winning
  strategy in $\mathrm{REL}(\mathrm{Dic}_n, \{a, b, c\})$ for odd $n \geq 3$.

## Source correspondence

* Theorem 4.3 (`RelatorGames.tex:937-1011`), re-exported from `DicyclicRELOddTwoGen`.
* Theorem 4.7 (`RelatorGames.tex:1110-1141`). The standing condition $n \geq 2$ stated at
  `RelatorGames.tex:1108` together with odd $n$ yields `3 ≤ n`. Note that at $a^{\ell + 2}$
  (`RelatorGames.tex:1133`), Player 2 plays $b^{-1}$ when Player 1 bridged from $a^{\ell}$ via $c$
  and plays $b$ when Player 1 bridged via $c^{-1}$ (avoiding $a^{n+\ell+1}b$ in either branch).
-/

public section

namespace Papers.arxiv_2011_08915

/-! ### 1. Normal-Form Coordinates for `Dic_n` -/

section NormalForm

private def oPt (n k : ℕ) : QuaternionGroup n :=
  QuaternionGroup.a (k : ZMod (2 * n))

private def bPt (n k : ℕ) : QuaternionGroup n :=
  QuaternionGroup.a (k : ZMod (2 * n)) * bGen n

private lemma oPt_zero (n : ℕ) : oPt n 0 = 1 := by simp [oPt]
private lemma oPt_two_mul (n : ℕ) : oPt n (2 * n) = 1 := by simp [oPt]

private lemma oPt_two_mul_add (n r : ℕ) : oPt n (2 * n + r) = oPt n r := by
  simp [oPt, Nat.cast_add]

private lemma bPt_two_mul_add (n r : ℕ) : bPt n (2 * n + r) = bPt n r := by
  simp [bPt, Nat.cast_add]

private lemma zmod_two_mul_natCast_eq_iff {n a b : ℕ} (hn : 0 < n) :
    (a : ZMod (2 * n)) = (b : ZMod (2 * n)) ↔ a % (2 * n) = b % (2 * n) := by
  have : NeZero (2 * n) := ⟨by omega⟩
  rw [ZMod.natCast_eq_natCast_iff]
  rfl

private lemma visited_step_eq {G : Type*} [Group G] (st : RelatorState G) (s : G) :
    (st.step s).visited = (st.step s).word :: st.visited := by
  rw [RelatorState.visited_step, RelatorState.word_step]

private lemma visited_step2_eq {G : Type*} [Group G] (st : RelatorState G) (s1 s2 : G) :
    ((st.step s1).step s2).visited = ((st.step s1).step s2).word :: (st.step s1).word ::
      st.visited := by
  rw [visited_step_eq, visited_step_eq]

private lemma oPt_eq_oPt_iff {n : ℕ} [NeZero n] {j k : ℕ} :
    oPt n j = oPt n k ↔ j % (2 * n) = k % (2 * n) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  constructor
  · intro h; rw [oPt, oPt] at h; injection h with hz
    exact (zmod_two_mul_natCast_eq_iff hn).mp hz
  · intro h; rw [oPt, oPt, (zmod_two_mul_natCast_eq_iff hn).mpr h]

private lemma bPt_eq_bPt_iff {n : ℕ} [NeZero n] {j k : ℕ} :
    bPt n j = bPt n k ↔ j % (2 * n) = k % (2 * n) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  simp only [bPt, a_mul_bGen]
  constructor
  · intro h; injection h with hz
    exact (zmod_two_mul_natCast_eq_iff hn).mp (sub_right_inj.mp hz)
  · intro h; congr 2; rw [(zmod_two_mul_natCast_eq_iff hn).mpr h]

private lemma oPt_ne_bPt (n a b : ℕ) : oPt n a ≠ bPt n b := by simp [oPt, bPt, a_mul_bGen]
private lemma bPt_ne_oPt (n a b : ℕ) : bPt n a ≠ oPt n b := (oPt_ne_bPt n b a).symm

private lemma oPt_ne_of_lt {n a b : ℕ} [NeZero n] (ha : a < 2 * n) (hb : b < 2 * n) (hne : a ≠ b) :
    oPt n a ≠ oPt n b := by
  intro h
  rw [oPt_eq_oPt_iff, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  exact hne h

private lemma bPt_ne_of_lt {n a b : ℕ} [NeZero n] (ha : a < 2 * n) (hb : b < 2 * n) (hne : a ≠ b) :
    bPt n a ≠ bPt n b := by
  intro h
  rw [bPt_eq_bPt_iff, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  exact hne h

private lemma oPt_mul_aGen (n k : ℕ) : oPt n k * aGen n = oPt n (k + 1) := by
  simp [oPt, aGen_def, Nat.cast_add]

private lemma oPt_mul_aGen_inv {n k : ℕ} (hk : 1 ≤ k) :
    oPt n k * (aGen n)⁻¹ = oPt n (k - 1) := by
  simp [oPt, aGen_inv, Nat.cast_sub hk, sub_eq_add_neg]

private lemma oPt_mul_bGen (n k : ℕ) : oPt n k * bGen n = bPt n k := rfl

private lemma oPt_mul_bGen_inv (n k : ℕ) : oPt n k * (bGen n)⁻¹ = bPt n (n + k) := by
  simp only [oPt, bPt, bGen_inv, xGen_def, a_mul_bGen, QuaternionGroup.a_mul_xa, Nat.cast_add]
  congr 1; ring

private lemma oPt_mul_cGen (n k : ℕ) : oPt n k * cGen n = bPt n (k + 1) := by
  rw [← aGen_mul_bGen, ← mul_assoc, oPt_mul_aGen, oPt_mul_bGen]

private lemma oPt_mul_cGen_inv (n k : ℕ) : oPt n k * (cGen n)⁻¹ = bPt n (n + k + 1) := by
  simp only [oPt, bPt, cGen_inv, a_mul_bGen, QuaternionGroup.a_mul_xa, Nat.cast_add, Nat.cast_one]
  congr 1; ring

private lemma bPt_mul_aGen {n k : ℕ} (hk : 1 ≤ k) : bPt n k * aGen n = bPt n (k - 1) := by
  simp [bPt, aGen_def, a_mul_bGen_mul_a, Nat.cast_sub hk]

private lemma bPt_mul_aGen_inv (n k : ℕ) : bPt n k * (aGen n)⁻¹ = bPt n (k + 1) := by
  simp [bPt, aGen_inv, a_mul_bGen_mul_a, Nat.cast_add, sub_neg_eq_add]

private lemma bPt_mul_bGen (n k : ℕ) : bPt n k * bGen n = oPt n (n + k) := by
  rw [bPt, oPt, mul_assoc, ← sq, bGen_sq, QuaternionGroup.a_mul_a, Nat.cast_add]
  congr 1; ring

private lemma bPt_mul_bGen_inv (n k : ℕ) : bPt n k * (bGen n)⁻¹ = oPt n k := by
  rw [bPt, oPt, mul_inv_cancel_right]

private lemma bPt_mul_cGen {n k : ℕ} (hk : 1 ≤ n + k) :
    bPt n k * cGen n = oPt n (n + k - 1) := by
  simp only [bPt, oPt, a_mul_bGen, cGen_def, QuaternionGroup.xa_mul_xa, Nat.cast_sub hk,
    Nat.cast_add, Nat.cast_one]
  congr 1; ring

private lemma bPt_mul_cGen_inv {n k : ℕ} (hk : 1 ≤ k) :
    bPt n k * (cGen n)⁻¹ = oPt n (k - 1) := by
  simp only [bPt, oPt, a_mul_bGen, cGen_inv, QuaternionGroup.xa_mul_xa, Nat.cast_sub hk,
    Nat.cast_one]
  congr 1
  have h2 : ((n : ZMod (2 * n)) + n) = 0 := by
    have h : ((n : ZMod (2 * n)) + n) = ((2 * n : ℕ) : ZMod (2 * n)) := by
      rw [two_mul, Nat.cast_add]
    rw [h, ZMod.natCast_self]
  calc
    (n : ZMod (2 * n)) + -1 - (n - k)
        = (k : ZMod (2 * n)) - 1 + ((n : ZMod (2 * n)) + n - (n + n)) := by ring
    _ = (k : ZMod (2 * n)) - 1 := by rw [h2]; ring

end NormalForm

/-! ### 2. Case A and Theorem 4.7 -/

section DicyclicOddThreeGenRELCaseA

private lemma threeGen_A_topLoop {n : ℕ} [NeZero n] (hodd : Odd n) (hn : 3 ≤ n) :
    ∀ t : ℕ, ∀ st0 : RelatorState (QuaternionGroup n), ∀ prev : QuaternionGroup n,
      (st0.step prev).IsNoRepeat → Odd t → 1 ≤ t → t ≤ n - 2 →
      (st0.step prev).word = oPt n (n + t) → prev = aGen n →
      (∀ r, t ≤ r → r ≤ n - 2 → oPt n r ∈ (st0.step prev).visited) →
      (∀ r, t < r → r ≤ n - 1 → oPt n (n + r) ∉ (st0.step prev).visited) →
      (∀ r, t ≤ r → r ≤ n - 1 →
        bPt n r ∉ (st0.step prev).visited ∧ bPt n (n + r) ∉ (st0.step prev).visited) →
      ¬ currentWinsREL (threeGenSet n) (st0.step prev) := by
  intro t st0 prev
  induction hn_fuel : (st0.step prev).fuel using Nat.strong_induction_on
      generalizing t st0 prev with
  | ind f ih =>
    intro hno ht_odd ht1 ht_le hword hprev hO_vis hOn_nmem hB_nmem
    subst hprev
    set st := st0.step (aGen n)
    rw [currentWinsREL_iff hno]
    rintro ⟨s, hs_leg, hs_win⟩
    rcases symmGenSet_threeGenSet n ▸ hs_leg.1 with rfl | rfl | rfl | rfl | rfl | rfl
    · have hnot : ¬ st.IsRelatorMove (aGen n) := by
        rw [RelatorState.isRelatorMove_def, hword, oPt_mul_aGen, add_assoc]
        exact hOn_nmem (t + 1) (by omega) (by omega)
      have hnext := hs_win.resolve_left hnot
      set st1 := st.step (aGen n)
      have hno1 : st1.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnot, hno⟩
      have hword1 : st1.word = oPt n (n + (t + 1)) := by
        rw [RelatorState.word_step, hword, oPt_mul_aGen, add_assoc]
      have hleg_a : st1.IsLegalMove (threeGenSet n) (aGen n) :=
        threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl (threeGen_a_ne_other hn (by simp))
      have ⟨c_n, hc_n⟩ := hodd
      have ⟨c_t, hc_t⟩ := ht_odd
      by_cases htn2 : t = n - 2
      · apply hnext
        refine threeGen_p2_win_now hno1 hleg_a ?_
        rw [hword1, htn2, oPt_mul_aGen, show n + (n - 2 + 1) + 1 = 2 * n by omega,
          oPt_two_mul]
        exact RelatorState.one_mem_visited _
      · have ht2_le : t + 2 ≤ n - 2 := by omega
        have hvis1 : st1.visited = oPt n (n + (t + 1)) :: st.visited := by
          rw [visited_step_eq, hword1]
        have hnot1 : ¬ st1.IsRelatorMove (aGen n) := by
          rw [RelatorState.isRelatorMove_def, hword1, oPt_mul_aGen,
            show n + (t + 1) + 1 = n + (t + 2) by omega, hvis1, List.mem_cons, not_or]
          exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega),
            hOn_nmem (t + 2) (by omega) (by omega)⟩
        apply hnext
        refine (currentWinsREL_iff hno1).mpr ⟨aGen n, hleg_a, Or.inr ?_⟩
        set st2 := st1.step (aGen n)
        have hlt2 : st2.fuel < f := hn_fuel ▸ lt_trans (RelatorState.fuel_step_lt hno1 hnot1)
          (RelatorState.fuel_step_lt hno hnot)
        have hno2 : st2.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnot1, hno1⟩
        have hword2 : st2.word = oPt n (n + (t + 2)) := by
          rw [RelatorState.word_step, hword1, oPt_mul_aGen, add_assoc]
        have hvis2 : st2.visited = oPt n (n + (t + 2)) :: oPt n (n + (t + 1)) :: st.visited := by
          rw [visited_step2_eq, hword2, hword1]
        have hmem2 : ∀ {x}, x ∈ st.visited → x ∈ st2.visited := fun hx ↦ by simp [st2, st1, hx]
        have ht2_odd : Odd (t + 2) := ⟨c_t + 1, by omega⟩
        refine ih _ hlt2 (t + 2) st1 (aGen n) rfl hno2 ht2_odd (by omega) ht2_le hword2 rfl
          (fun r hr1 hr2 ↦ hmem2 (hO_vis r (by omega) hr2)) ?_ ?_
        · intro r hr1 hr2
          rw [hvis2, List.mem_cons, List.mem_cons, not_or, not_or]
          exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega),
            oPt_ne_of_lt (by omega) (by omega) (by omega), hOn_nmem r (by omega) hr2⟩
        · intro r hr1 hr2
          have hb := hB_nmem r (by omega) hr2
          refine ⟨?_, ?_⟩
          · rw [hvis2, List.mem_cons, List.mem_cons, not_or, not_or]
            exact ⟨bPt_ne_oPt _ _ _, bPt_ne_oPt _ _ _, hb.1⟩
          · rw [hvis2, List.mem_cons, List.mem_cons, not_or, not_or]
            exact ⟨bPt_ne_oPt _ _ _, bPt_ne_oPt _ _ _, hb.2⟩
    · exact absurd rfl (hs_leg.2 (aGen n) (by simp [st]))
    · have hnot : ¬ st.IsRelatorMove (bGen n) := by
        rw [RelatorState.isRelatorMove_def, hword, oPt_mul_bGen]
        exact (hB_nmem t (le_refl t) (by omega)).2
      exact hs_win.resolve_left hnot (threeGen_triangle_of_prod hno
        (by simp [symmGenSet_threeGenSet]) (threeGen_cinv_ne_other hn (by simp))
        (tri_a_b_cinv n) hnot)
    · have hnot : ¬ st.IsRelatorMove (bGen n)⁻¹ := by
        rw [RelatorState.isRelatorMove_def, hword, oPt_mul_bGen_inv,
          show n + (n + t) = 2 * n + t by omega, bPt_two_mul_add]
        exact (hB_nmem t (le_refl t) (by omega)).1
      exact hs_win.resolve_left hnot (threeGen_triangle_of_prod hno
        (by simp [symmGenSet_threeGenSet]) (threeGen_c_ne_other hn (by simp))
        (tri_a_binv_c n) hnot)
    · have hnot : ¬ st.IsRelatorMove (cGen n) := by
        rw [RelatorState.isRelatorMove_def, hword, oPt_mul_cGen, add_assoc]
        exact (hB_nmem (t + 1) (by omega) (by omega)).2
      apply hs_win.resolve_left hnot
      refine threeGen_p2_win_now (RelatorState.isNoRepeat_step_iff.mpr ⟨hnot, hno⟩)
        (threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl
          (threeGen_c_ne_other hn (by simp))) ?_
      rw [RelatorState.word_step, hword, oPt_mul_cGen, bPt_mul_cGen (by omega),
        show n + (n + t + 1) - 1 = 2 * n + t by omega, oPt_two_mul_add, visited_step_eq,
        List.mem_cons]
      exact Or.inr (hO_vis t (le_refl t) ht_le)
    · have hnot : ¬ st.IsRelatorMove (cGen n)⁻¹ := by
        rw [RelatorState.isRelatorMove_def, hword, oPt_mul_cGen_inv,
          show n + (n + t) + 1 = 2 * n + (t + 1) by omega, bPt_two_mul_add]
        exact (hB_nmem (t + 1) (by omega) (by omega)).1
      apply hs_win.resolve_left hnot
      refine threeGen_p2_win_now (RelatorState.isNoRepeat_step_iff.mpr ⟨hnot, hno⟩)
        (threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl
          (threeGen_cinv_ne_other hn (by simp))) ?_
      rw [RelatorState.word_step, hword, oPt_mul_cGen_inv,
        show n + (n + t) + 1 = 2 * n + (t + 1) by omega, bPt_two_mul_add,
        bPt_mul_cGen_inv (by omega), show t + 1 - 1 = t by omega, visited_step_eq, List.mem_cons]
      exact Or.inr (hO_vis t (le_refl t) ht_le)

private lemma threeGen_A_jump {n l : ℕ} [NeZero n] (hodd : Odd n) (hn : 5 ≤ n)
    (hl_even : Even l) (hl2 : 2 ≤ l) (hl_le : l ≤ n - 3)
    {st0 : RelatorState (QuaternionGroup n)} {B_mid : QuaternionGroup n}
    (hB_mid : B_mid = bPt n (l + 1) ∨ B_mid = bPt n (n + l + 1))
    (hno : (st0.step (aGen n)⁻¹).IsNoRepeat)
    (hword : (st0.step (aGen n)⁻¹).word = oPt n (l + 2))
    (hO_hi : ∀ r, l + 2 ≤ r → r ≤ n + l → oPt n r ∈ (st0.step (aGen n)⁻¹).visited)
    (hOn_l1 : oPt n (l + 1) ∉ (st0.step (aGen n)⁻¹).visited)
    (hO_top : ∀ r, n + l < r → r < 2 * n → oPt n r ∉ (st0.step (aGen n)⁻¹).visited)
    (hB_nmem : ∀ r, r < 2 * n → bPt n r ∈ (st0.step (aGen n)⁻¹).visited → bPt n r = B_mid) :
    currentWinsREL (threeGenSet n) (st0.step (aGen n)⁻¹) := by
  have hn3 : 3 ≤ n := by omega
  set st := st0.step (aGen n)⁻¹
  have hmem_other : ∀ r, r < 2 * n → r ≠ l + 1 → r ≠ n + l + 1 → bPt n r ∉ st.visited := by
    intro r hr h1 h2 hm
    have hEq := hB_nmem r hr hm
    rcases hB_mid with rfl | rfl
    · exact h1 (by have h := bPt_eq_bPt_iff.mp hEq
                   rw [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt (by omega)] at h; exact h)
    · exact h2 (by have h := bPt_eq_bPt_iff.mp hEq
                   rw [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt (by omega)] at h; exact h)
  have hB_l2 : bPt n (l + 2) ∉ st.visited := hmem_other (l + 2) (by omega) (by omega) (by omega)
  have hB_nl2 : bPt n (n + l + 2) ∉ st.visited :=
    hmem_other (n + l + 2) (by omega) (by omega) (by omega)
  have hmem1 : ∀ {x y}, x ∈ st.visited → x ∈ (st.step y).visited := fun hx ↦ by simp [hx]
  have ⟨c_n, hc_n⟩ := hodd
  have ⟨c_l, hc_l⟩ := hl_even
  rcases hB_mid with rfl | rfl
  · have hmem_l : ∀ r, r < 2 * n → r ≠ l + 1 → bPt n r ∉ st.visited := by
      intro r hr h1 hm
      have h := bPt_eq_bPt_iff.mp (hB_nmem r hr hm)
      rw [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt (by omega)] at h
      exact h1 h
    have hnot0 : ¬ st.IsRelatorMove (bGen n)⁻¹ := by
      rw [RelatorState.isRelatorMove_def, hword, oPt_mul_bGen_inv,
        show n + (l + 2) = n + l + 2 by omega]
      exact hB_nl2
    refine (currentWinsREL_iff hno).mpr ⟨(bGen n)⁻¹,
      threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl
        (threeGen_binv_ne_other hn3 (by simp)), Or.inr ?_⟩
    set st1 := st.step (bGen n)⁻¹
    have hno1 : st1.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnot0, hno⟩
    have hword1 : st1.word = bPt n (n + l + 2) := by
      rw [RelatorState.word_step, hword, oPt_mul_bGen_inv, show n + (l + 2) = n + l + 2 by omega]
    have hvis1 : st1.visited = bPt n (n + l + 2) :: st.visited := by rw [visited_step_eq, hword1]
    rw [currentWinsREL_iff hno1]
    rintro ⟨s, hs_leg, hs_win⟩
    rcases symmGenSet_threeGenSet n ▸ hs_leg.1 with rfl | rfl | rfl | rfl | rfl | rfl
    · have hnot1 : ¬ st1.IsRelatorMove (aGen n) := by
        rw [RelatorState.isRelatorMove_def, hword1, bPt_mul_aGen (by omega),
          show n + l + 2 - 1 = n + l + 1 by omega, hvis1, List.mem_cons, not_or]
        exact ⟨bPt_ne_of_lt (by omega) (by omega) (by omega),
          hmem_l (n + l + 1) (by omega) (by omega)⟩
      apply hs_win.resolve_left hnot1
      refine threeGen_p2_win_now (RelatorState.isNoRepeat_step_iff.mpr ⟨hnot1, hno1⟩)
        (threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl
          (threeGen_cinv_ne_other hn3 (by simp))) ?_
      rw [RelatorState.word_step, hword1, bPt_mul_aGen (by omega), bPt_mul_cGen_inv (by omega),
        show n + l + 2 - 1 - 1 = n + l by omega, visited_step_eq, List.mem_cons]
      exact Or.inr (hmem1 (hO_hi (n + l) (by omega) (le_refl _)))
    · have hnot1 : ¬ st1.IsRelatorMove (aGen n)⁻¹ := by
        rw [RelatorState.isRelatorMove_def, hword1, bPt_mul_aGen_inv, hvis1, List.mem_cons, not_or]
        by_cases hln3 : l = n - 3
        · rw [hln3, show n + (n - 3) + 2 + 1 = 2 * n by omega, show 2 * n = 2 * n + 0 by omega,
            bPt_two_mul_add]
          exact ⟨bPt_ne_of_lt (by omega) (by omega) (by omega),
            hmem_l 0 (by omega) (by omega)⟩
        · exact ⟨bPt_ne_of_lt (by omega) (by omega) (by omega),
            hmem_l (n + l + 3) (by omega) (by omega)⟩
      exact hs_win.resolve_left hnot1 (threeGen_triangle_of_prod hno1
        (by simp [symmGenSet_threeGenSet]) (threeGen_c_ne_other hn3 (by simp))
        (tri_binv_ainv_c n) hnot1)
    · exact absurd (inv_inv (bGen n)).symm (hs_leg.2 (bGen n)⁻¹ (by simp [st1]))
    · have hnot1 : ¬ st1.IsRelatorMove (bGen n)⁻¹ := by
        rw [RelatorState.isRelatorMove_def, hword1, bPt_mul_bGen_inv, hvis1, List.mem_cons, not_or]
        exact ⟨oPt_ne_bPt _ _ _, hO_top (n + l + 2) (by omega) (by omega)⟩
      have hnext := hs_win.resolve_left hnot1
      set st2 := st1.step (bGen n)⁻¹
      have hno2 : st2.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnot1, hno1⟩
      have hword2 : st2.word = oPt n (n + l + 2) := by
        rw [RelatorState.word_step, hword1, bPt_mul_bGen_inv]
      have hleg_a : st2.IsLegalMove (threeGenSet n) (aGen n) :=
        threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl (threeGen_a_ne_other hn3 (by simp))
      by_cases hln3 : l = n - 3
      · apply hnext
        refine threeGen_p2_win_now hno2 hleg_a ?_
        rw [hword2, hln3, oPt_mul_aGen, show n + (n - 3) + 2 + 1 = 2 * n by omega,
          oPt_two_mul]
        exact RelatorState.one_mem_visited _
      · have hOn3 : oPt n (n + (l + 3)) ∉ st2.visited := by
          rw [visited_step_eq, List.mem_cons, not_or, hword2, hvis1, List.mem_cons, not_or]
          exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega), oPt_ne_bPt _ _ _,
            hO_top (n + (l + 3)) (by omega) (by omega)⟩
        have hnot2 : ¬ st2.IsRelatorMove (aGen n) := by
          rw [RelatorState.isRelatorMove_def, hword2, oPt_mul_aGen,
            show n + l + 2 + 1 = n + (l + 3) by omega]
          exact hOn3
        apply hnext
        refine (currentWinsREL_iff hno2).mpr ⟨aGen n, hleg_a, Or.inr ?_⟩
        set st3 := st2.step (aGen n)
        have hno3 : st3.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnot2, hno2⟩
        have hword3 : st3.word = oPt n (n + (l + 3)) := by
          rw [RelatorState.word_step, hword2, oPt_mul_aGen,
            show n + l + 2 + 1 = n + (l + 3) by omega]
        have hvis3 : st3.visited =
            oPt n (n + (l + 3)) :: oPt n (n + l + 2) :: bPt n (n + l + 2) :: st.visited := by
          rw [visited_step2_eq, hvis1, hword3, hword2]
        have hl3_odd : Odd (l + 3) := ⟨c_l + 1, by omega⟩
        have hl3_le : l + 3 ≤ n - 2 := by omega
        have hmem3 : ∀ {x}, x ∈ st.visited → x ∈ st3.visited := fun hx ↦ by
          simp [st3, st2, st1, hx]
        refine threeGen_A_topLoop hodd hn3 (l + 3) st2 (aGen n) hno3 hl3_odd (by omega) hl3_le
          hword3 rfl (fun r hr1 hr2 ↦ hmem3 (hO_hi r (by omega) (by omega))) ?_ ?_
        · intro r hr1 hr2
          rw [hvis3, List.mem_cons, List.mem_cons, List.mem_cons, not_or, not_or, not_or]
          exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega),
            oPt_ne_of_lt (by omega) (by omega) (by omega), oPt_ne_bPt _ _ _,
            hO_top (n + r) (by omega) (by omega)⟩
        · intro r hr1 hr2
          refine ⟨?_, ?_⟩
          · rw [hvis3, List.mem_cons, List.mem_cons, List.mem_cons, not_or, not_or, not_or]
            exact ⟨bPt_ne_oPt _ _ _, bPt_ne_oPt _ _ _,
              bPt_ne_of_lt (by omega) (by omega) (by omega), hmem_l r (by omega) (by omega)⟩
          · rw [hvis3, List.mem_cons, List.mem_cons, List.mem_cons, not_or, not_or, not_or]
            exact ⟨bPt_ne_oPt _ _ _, bPt_ne_oPt _ _ _,
              bPt_ne_of_lt (by omega) (by omega) (by omega), hmem_l (n + r) (by omega) (by omega)⟩
    · have hnot1 : ¬ st1.IsRelatorMove (cGen n) := by
        rw [RelatorState.isRelatorMove_def, hword1, bPt_mul_cGen (by omega),
          show n + (n + l + 2) - 1 = 2 * n + (l + 1) by omega, oPt_two_mul_add, hvis1,
          List.mem_cons, not_or]
        exact ⟨oPt_ne_bPt _ _ _, hOn_l1⟩
      exact hs_win.resolve_left hnot1 (threeGen_triangle_of_prod hno1
        (by simp [symmGenSet_threeGenSet]) (threeGen_a_ne_other hn3 (by simp))
        (tri_binv_c_a n) hnot1)
    · have hnot1 : ¬ st1.IsRelatorMove (cGen n)⁻¹ := by
        rw [RelatorState.isRelatorMove_def, hword1, bPt_mul_cGen_inv (by omega),
          show n + l + 2 - 1 = n + l + 1 by omega, hvis1, List.mem_cons, not_or]
        exact ⟨oPt_ne_bPt _ _ _, hO_top (n + l + 1) (by omega) (by omega)⟩
      apply hs_win.resolve_left hnot1
      refine threeGen_p2_win_now (RelatorState.isNoRepeat_step_iff.mpr ⟨hnot1, hno1⟩)
        (threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl
          (threeGen_ainv_ne_other hn3 (by simp))) ?_
      rw [RelatorState.word_step, hword1, bPt_mul_cGen_inv (by omega), oPt_mul_aGen_inv (by omega),
        show n + l + 2 - 1 - 1 = n + l by omega, visited_step_eq, List.mem_cons]
      exact Or.inr (hmem1 (hO_hi (n + l) (by omega) (le_refl _)))
  · have hmem_nl : ∀ r, r < 2 * n → r ≠ n + l + 1 → bPt n r ∉ st.visited := by
      intro r hr h2 hm
      have h := bPt_eq_bPt_iff.mp (hB_nmem r hr hm)
      rw [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt (by omega)] at h
      exact h2 h
    have hnot0 : ¬ st.IsRelatorMove (bGen n) := by
      rw [RelatorState.isRelatorMove_def, hword, oPt_mul_bGen]; exact hB_l2
    refine (currentWinsREL_iff hno).mpr ⟨bGen n,
      threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl (threeGen_b_ne_other hn3 (by simp)),
      Or.inr ?_⟩
    set st1 := st.step (bGen n)
    have hno1 : st1.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnot0, hno⟩
    have hword1 : st1.word = bPt n (l + 2) := by
      rw [RelatorState.word_step, hword, oPt_mul_bGen]
    have hvis1 : st1.visited = bPt n (l + 2) :: st.visited := by rw [visited_step_eq, hword1]
    rw [currentWinsREL_iff hno1]
    rintro ⟨s, hs_leg, hs_win⟩
    rcases symmGenSet_threeGenSet n ▸ hs_leg.1 with rfl | rfl | rfl | rfl | rfl | rfl
    · have hnot1 : ¬ st1.IsRelatorMove (aGen n) := by
        rw [RelatorState.isRelatorMove_def, hword1, bPt_mul_aGen (by omega),
          show l + 2 - 1 = l + 1 by omega, hvis1, List.mem_cons, not_or]
        exact ⟨bPt_ne_of_lt (by omega) (by omega) (by omega),
          hmem_nl (l + 1) (by omega) (by omega)⟩
      apply hs_win.resolve_left hnot1
      refine threeGen_p2_win_now (RelatorState.isNoRepeat_step_iff.mpr ⟨hnot1, hno1⟩)
        (threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl
          (threeGen_c_ne_other hn3 (by simp))) ?_
      rw [RelatorState.word_step, hword1, bPt_mul_aGen (by omega), bPt_mul_cGen (by omega),
        show n + (l + 2 - 1) - 1 = n + l by omega, visited_step_eq, List.mem_cons]
      exact Or.inr (hmem1 (hO_hi (n + l) (by omega) (le_refl _)))
    · have hnot1 : ¬ st1.IsRelatorMove (aGen n)⁻¹ := by
        rw [RelatorState.isRelatorMove_def, hword1, bPt_mul_aGen_inv, hvis1, List.mem_cons, not_or]
        exact ⟨bPt_ne_of_lt (by omega) (by omega) (by omega),
          hmem_nl (l + 3) (by omega) (by omega)⟩
      exact hs_win.resolve_left hnot1 (threeGen_triangle_of_prod hno1
        (by simp [symmGenSet_threeGenSet]) (threeGen_cinv_ne_other hn3 (by simp))
        (tri_b_ainv_cinv n) hnot1)
    · have hnot1 : ¬ st1.IsRelatorMove (bGen n) := by
        rw [RelatorState.isRelatorMove_def, hword1, bPt_mul_bGen, hvis1, List.mem_cons, not_or]
        exact ⟨oPt_ne_bPt _ _ _, hO_top (n + l + 2) (by omega) (by omega)⟩
      have hnext := hs_win.resolve_left hnot1
      set st2 := st1.step (bGen n)
      have hno2 : st2.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnot1, hno1⟩
      have hword2 : st2.word = oPt n (n + l + 2) := by
        rw [RelatorState.word_step, hword1, bPt_mul_bGen, show n + (l + 2) = n + l + 2 by omega]
      have hleg_a : st2.IsLegalMove (threeGenSet n) (aGen n) :=
        threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl (threeGen_a_ne_other hn3 (by simp))
      by_cases hln3 : l = n - 3
      · apply hnext
        refine threeGen_p2_win_now hno2 hleg_a ?_
        rw [hword2, hln3, oPt_mul_aGen, show n + (n - 3) + 2 + 1 = 2 * n by omega,
          oPt_two_mul]
        exact RelatorState.one_mem_visited _
      · have hOn3 : oPt n (n + (l + 3)) ∉ st2.visited := by
          rw [visited_step_eq, List.mem_cons, not_or, hword2, hvis1, List.mem_cons, not_or]
          exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega), oPt_ne_bPt _ _ _,
            hO_top (n + (l + 3)) (by omega) (by omega)⟩
        have hnot2 : ¬ st2.IsRelatorMove (aGen n) := by
          rw [RelatorState.isRelatorMove_def, hword2, oPt_mul_aGen,
            show n + l + 2 + 1 = n + (l + 3) by omega]
          exact hOn3
        apply hnext
        refine (currentWinsREL_iff hno2).mpr ⟨aGen n, hleg_a, Or.inr ?_⟩
        set st3 := st2.step (aGen n)
        have hno3 : st3.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnot2, hno2⟩
        have hword3 : st3.word = oPt n (n + (l + 3)) := by
          rw [RelatorState.word_step, hword2, oPt_mul_aGen,
            show n + l + 2 + 1 = n + (l + 3) by omega]
        have hvis3 : st3.visited =
            oPt n (n + (l + 3)) :: oPt n (n + l + 2) :: bPt n (l + 2) :: st.visited := by
          rw [visited_step2_eq, hvis1, hword3, hword2]
        have hl3_odd : Odd (l + 3) := ⟨c_l + 1, by omega⟩
        have hl3_le : l + 3 ≤ n - 2 := by omega
        have hmem3 : ∀ {x}, x ∈ st.visited → x ∈ st3.visited := fun hx ↦ by
          simp [st3, st2, st1, hx]
        refine threeGen_A_topLoop hodd hn3 (l + 3) st2 (aGen n) hno3 hl3_odd (by omega) hl3_le
          hword3 rfl (fun r hr1 hr2 ↦ hmem3 (hO_hi r (by omega) (by omega))) ?_ ?_
        · intro r hr1 hr2
          rw [hvis3, List.mem_cons, List.mem_cons, List.mem_cons, not_or, not_or, not_or]
          exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega),
            oPt_ne_of_lt (by omega) (by omega) (by omega), oPt_ne_bPt _ _ _,
            hO_top (n + r) (by omega) (by omega)⟩
        · intro r hr1 hr2
          refine ⟨?_, ?_⟩
          · rw [hvis3, List.mem_cons, List.mem_cons, List.mem_cons, not_or, not_or, not_or]
            exact ⟨bPt_ne_oPt _ _ _, bPt_ne_oPt _ _ _,
              bPt_ne_of_lt (by omega) (by omega) (by omega), hmem_nl r (by omega) (by omega)⟩
          · rw [hvis3, List.mem_cons, List.mem_cons, List.mem_cons, not_or, not_or, not_or]
            exact ⟨bPt_ne_oPt _ _ _, bPt_ne_oPt _ _ _,
              bPt_ne_of_lt (by omega) (by omega) (by omega),
              hmem_nl (n + r) (by omega) (by omega)⟩
    · exact absurd rfl (hs_leg.2 (bGen n) (by simp [st1]))
    · have hnot1 : ¬ st1.IsRelatorMove (cGen n) := by
        rw [RelatorState.isRelatorMove_def, hword1, bPt_mul_cGen (by omega),
          show n + (l + 2) - 1 = n + l + 1 by omega, hvis1, List.mem_cons, not_or]
        exact ⟨oPt_ne_bPt _ _ _, hO_top (n + l + 1) (by omega) (by omega)⟩
      apply hs_win.resolve_left hnot1
      refine threeGen_p2_win_now (RelatorState.isNoRepeat_step_iff.mpr ⟨hnot1, hno1⟩)
        (threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl
          (threeGen_ainv_ne_other hn3 (by simp))) ?_
      rw [RelatorState.word_step, hword1, bPt_mul_cGen (by omega), oPt_mul_aGen_inv (by omega),
        show n + (l + 2) - 1 - 1 = n + l by omega, visited_step_eq, List.mem_cons]
      exact Or.inr (hmem1 (hO_hi (n + l) (by omega) (le_refl _)))
    · have hnot1 : ¬ st1.IsRelatorMove (cGen n)⁻¹ := by
        rw [RelatorState.isRelatorMove_def, hword1, bPt_mul_cGen_inv (by omega),
          show l + 2 - 1 = l + 1 by omega, hvis1, List.mem_cons, not_or]
        exact ⟨oPt_ne_bPt _ _ _, hOn_l1⟩
      exact hs_win.resolve_left hnot1 (threeGen_triangle_of_prod hno1
        (by simp [symmGenSet_threeGenSet]) (threeGen_a_ne_other hn3 (by simp))
        (tri_b_cinv_a n) hnot1)

private lemma threeGen_A_postB {n l s : ℕ} [NeZero n] (hodd : Odd n) (hn : 5 ≤ n)
    (hs_odd : Odd s) (hs_lo : l + 3 ≤ s) (hs_hi : s ≤ n - 2)
    {st0 : RelatorState (QuaternionGroup n)} {b : QuaternionGroup n}
    (hb_case : (b = bGen n ∧ (st0.step b).word = bPt n s) ∨
      (b = (bGen n)⁻¹ ∧ (st0.step b).word = bPt n (n + s)))
    (hno1 : (st0.step b).IsNoRepeat)
    (hs2_leg : (st0.step b).IsLegalMove (threeGenSet n) b)
    (hword2 : ((st0.step b).step b).word = oPt n (n + s))
    (hOs_vis : ∀ r, s ≤ r → r ≤ n - 2 → oPt n r ∈ (st0.step b).visited)
    (hO_top : ∀ r, n + s - 1 ≤ r → r < 2 * n → oPt n r ∉ (st0.step b).visited)
    (hB_nmem : ∀ r, s ≤ r → r ≤ n - 1 →
      (b = (bGen n)⁻¹ ∨ r ≠ s → bPt n r ∉ (st0.step b).visited) ∧
      (b = bGen n ∨ r ≠ s → bPt n (n + r) ∉ (st0.step b).visited)) :
    currentWinsREL (threeGenSet n) (st0.step b) := by
  have hn3 : 3 ≤ n := by omega
  have hs3 : 3 ≤ s := by omega
  set st1 := st0.step b
  have hnot1 : ¬ st1.IsRelatorMove b := by
    have hw2 : st1.word * b = oPt n (n + s) := by
      rw [← RelatorState.word_step]; exact hword2
    rw [RelatorState.isRelatorMove_def, hw2]
    exact hO_top (n + s) (by omega) (by omega)
  refine (currentWinsREL_iff hno1).mpr ⟨b, hs2_leg, Or.inr ?_⟩
  set st2 := st1.step b
  have hno2 : st2.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnot1, hno1⟩
  have hvis2 : st2.visited = oPt n (n + s) :: st1.visited := by rw [visited_step_eq, hword2]
  have hmem2 : ∀ {x}, x ∈ st1.visited → x ∈ st2.visited := fun hx ↦ by simp [st2, hx]
  have ⟨c_n, hc_n⟩ := hodd
  have ⟨c_s, hc_s⟩ := hs_odd
  rw [currentWinsREL_iff hno2]
  rintro ⟨m, hm_leg, hm_win⟩
  rcases symmGenSet_threeGenSet n ▸ hm_leg.1 with rfl | rfl | rfl | rfl | rfl | rfl
  · have hnot2 : ¬ st2.IsRelatorMove (aGen n) := by
      rw [RelatorState.isRelatorMove_def, hword2, oPt_mul_aGen, hvis2, List.mem_cons, not_or]
      exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega),
        hO_top (n + s + 1) (by omega) (by omega)⟩
    have hnext := hm_win.resolve_left hnot2
    set st3 := st2.step (aGen n)
    have hno3 : st3.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnot2, hno2⟩
    have hword3 : st3.word = oPt n (n + s + 1) := by
      rw [RelatorState.word_step, hword2, oPt_mul_aGen]
    have hleg_a : st3.IsLegalMove (threeGenSet n) (aGen n) :=
      threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl (threeGen_a_ne_other hn3 (by simp))
    by_cases hsn2 : s = n - 2
    · apply hnext
      refine threeGen_p2_win_now hno3 hleg_a ?_
      rw [hword3, hsn2, oPt_mul_aGen, show n + (n - 2) + 1 + 1 = 2 * n by omega, oPt_two_mul]
      exact RelatorState.one_mem_visited _
    · have hvis3 : st3.visited = oPt n (n + s + 1) :: oPt n (n + s) :: st1.visited := by
        rw [visited_step_eq, hword3, hvis2]
      have hnot3 : ¬ st3.IsRelatorMove (aGen n) := by
        rw [RelatorState.isRelatorMove_def, hword3, oPt_mul_aGen,
          show n + s + 1 + 1 = n + (s + 2) by omega, hvis3, List.mem_cons, List.mem_cons,
          not_or, not_or]
        exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega),
          oPt_ne_of_lt (by omega) (by omega) (by omega), hO_top (n + (s + 2)) (by omega) (by omega)⟩
      apply hnext
      refine (currentWinsREL_iff hno3).mpr ⟨aGen n, hleg_a, Or.inr ?_⟩
      set st4 := st3.step (aGen n)
      have hno4 : st4.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnot3, hno3⟩
      have hword4 : st4.word = oPt n (n + (s + 2)) := by
        rw [RelatorState.word_step, hword3, oPt_mul_aGen,
          show n + s + 1 + 1 = n + (s + 2) by omega]
      have hvis4 : st4.visited =
          oPt n (n + (s + 2)) :: oPt n (n + s + 1) :: oPt n (n + s) :: st1.visited := by
        rw [visited_step_eq, hword4, hvis3]
      have hs2_odd : Odd (s + 2) := ⟨c_s + 1, by omega⟩
      have hmem4 : ∀ {x}, x ∈ st1.visited → x ∈ st4.visited := fun hx ↦ by
        simp [st4, st3, st2, hx]
      refine threeGen_A_topLoop hodd hn3 (s + 2) st3 (aGen n) hno4 hs2_odd (by omega) (by omega)
        hword4 rfl (fun r hr1 hr2 ↦ hmem4 (hOs_vis r (by omega) hr2)) ?_ ?_
      · intro r hr1 hr2
        rw [hvis4, List.mem_cons, List.mem_cons, List.mem_cons, not_or, not_or, not_or]
        exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega),
          oPt_ne_of_lt (by omega) (by omega) (by omega),
          oPt_ne_of_lt (by omega) (by omega) (by omega),
          hO_top (n + r) (by omega) (by omega)⟩
      · intro r hr1 hr2
        have hb := hB_nmem r (by omega) hr2
        refine ⟨?_, ?_⟩
        · rw [hvis4, List.mem_cons, List.mem_cons, List.mem_cons, not_or, not_or, not_or]
          exact ⟨bPt_ne_oPt _ _ _, bPt_ne_oPt _ _ _, bPt_ne_oPt _ _ _, hb.1 (Or.inr (by omega))⟩
        · rw [hvis4, List.mem_cons, List.mem_cons, List.mem_cons, not_or, not_or, not_or]
          exact ⟨bPt_ne_oPt _ _ _, bPt_ne_oPt _ _ _, bPt_ne_oPt _ _ _, hb.2 (Or.inr (by omega))⟩
  · have hnot2 : ¬ st2.IsRelatorMove (aGen n)⁻¹ := by
      rw [RelatorState.isRelatorMove_def, hword2, oPt_mul_aGen_inv (by omega), hvis2, List.mem_cons,
        not_or]
      exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega),
        hO_top (n + s - 1) (le_refl _) (by omega)⟩
    rcases hb_case with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hm_win.resolve_left hnot2 (threeGen_triangle_of_prod hno2
        (by simp [symmGenSet_threeGenSet]) (threeGen_cinv_ne_other hn3 (by simp))
        (tri_b_ainv_cinv n) hnot2)
    · exact hm_win.resolve_left hnot2 (threeGen_triangle_of_prod hno2
        (by simp [symmGenSet_threeGenSet]) (threeGen_c_ne_other hn3 (by simp))
        (tri_binv_ainv_c n) hnot2)
  · rcases hb_case with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · have hnot2 : ¬ st2.IsRelatorMove (bGen n) := by
        rw [RelatorState.isRelatorMove_def, hword2, oPt_mul_bGen, hvis2, List.mem_cons, not_or]
        exact ⟨bPt_ne_oPt _ _ _, (hB_nmem s (le_refl s) (by omega)).2 (Or.inl rfl)⟩
      apply hm_win.resolve_left hnot2
      refine threeGen_p2_win_now (RelatorState.isNoRepeat_step_iff.mpr ⟨hnot2, hno2⟩)
        (threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl
          (threeGen_b_ne_other hn3 (by simp))) ?_
      rw [RelatorState.word_step, hword2, oPt_mul_bGen, bPt_mul_bGen,
        show n + (n + s) = 2 * n + s by omega, oPt_two_mul_add, visited_step_eq, List.mem_cons]
      exact Or.inr (hmem2 (hOs_vis s (le_refl s) hs_hi))
    · exact absurd (inv_inv (bGen n)).symm (hm_leg.2 (bGen n)⁻¹ (by simp [st2]))
  · rcases hb_case with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact absurd rfl (hm_leg.2 (bGen n) (by simp [st2]))
    · have hnot2 : ¬ st2.IsRelatorMove (bGen n)⁻¹ := by
        rw [RelatorState.isRelatorMove_def, hword2, oPt_mul_bGen_inv,
          show n + (n + s) = 2 * n + s by omega, bPt_two_mul_add, hvis2, List.mem_cons, not_or]
        exact ⟨bPt_ne_oPt _ _ _, (hB_nmem s (le_refl s) (by omega)).1 (Or.inl rfl)⟩
      apply hm_win.resolve_left hnot2
      refine threeGen_p2_win_now (RelatorState.isNoRepeat_step_iff.mpr ⟨hnot2, hno2⟩)
        (threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl
          (threeGen_binv_ne_other hn3 (by simp))) ?_
      rw [RelatorState.word_step, hword2, oPt_mul_bGen_inv,
        show n + (n + s) = 2 * n + s by omega, bPt_two_mul_add, bPt_mul_bGen_inv,
        visited_step_eq, List.mem_cons]
      exact Or.inr (hmem2 (hOs_vis s (le_refl s) hs_hi))
  · have hnot2 : ¬ st2.IsRelatorMove (cGen n) := by
      rw [RelatorState.isRelatorMove_def, hword2, oPt_mul_cGen, add_assoc, hvis2, List.mem_cons,
        not_or]
      exact ⟨bPt_ne_oPt _ _ _, (hB_nmem (s + 1) (by omega) (by omega)).2 (Or.inr (by omega))⟩
    rcases hb_case with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · apply hm_win.resolve_left hnot2
      refine threeGen_p2_win_now (RelatorState.isNoRepeat_step_iff.mpr ⟨hnot2, hno2⟩)
        (threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl
          (threeGen_c_ne_other hn3 (by simp))) ?_
      rw [RelatorState.word_step, hword2, oPt_mul_cGen, bPt_mul_cGen (by omega),
        show n + (n + s + 1) - 1 = 2 * n + s by omega, oPt_two_mul_add, visited_step_eq,
        List.mem_cons]
      exact Or.inr (hmem2 (hOs_vis s (le_refl s) hs_hi))
    · exact hm_win.resolve_left hnot2 (threeGen_triangle_of_prod hno2
        (by simp [symmGenSet_threeGenSet]) (threeGen_a_ne_other hn3 (by simp))
        (tri_binv_c_a n) hnot2)
  · have hnot2 : ¬ st2.IsRelatorMove (cGen n)⁻¹ := by
      rw [RelatorState.isRelatorMove_def, hword2, oPt_mul_cGen_inv,
        show n + (n + s) + 1 = 2 * n + (s + 1) by omega, bPt_two_mul_add, hvis2, List.mem_cons,
        not_or]
      exact ⟨bPt_ne_oPt _ _ _, (hB_nmem (s + 1) (by omega) (by omega)).1 (Or.inr (by omega))⟩
    rcases hb_case with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hm_win.resolve_left hnot2 (threeGen_triangle_of_prod hno2
        (by simp [symmGenSet_threeGenSet]) (threeGen_a_ne_other hn3 (by simp))
        (tri_b_cinv_a n) hnot2)
    · apply hm_win.resolve_left hnot2
      refine threeGen_p2_win_now (RelatorState.isNoRepeat_step_iff.mpr ⟨hnot2, hno2⟩)
        (threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl
          (threeGen_cinv_ne_other hn3 (by simp))) ?_
      rw [RelatorState.word_step, hword2, oPt_mul_cGen_inv,
        show n + (n + s) + 1 = 2 * n + (s + 1) by omega, bPt_two_mul_add,
        bPt_mul_cGen_inv (by omega), show s + 1 - 1 = s by omega, visited_step_eq, List.mem_cons]
      exact Or.inr (hmem2 (hOs_vis s (le_refl s) hs_hi))

private lemma threeGen_A_walkDown {n l : ℕ} [NeZero n] (hodd : Odd n) (hn : 5 ≤ n)
    (hl_even : Even l) (hl2 : 2 ≤ l) (hl_le : l ≤ n - 3)
    {B_mid : QuaternionGroup n} (hB_mid : B_mid = bPt n (l + 1) ∨ B_mid = bPt n (n + l + 1)) :
    ∀ s : ℕ, ∀ st0 : RelatorState (QuaternionGroup n), ∀ prev : QuaternionGroup n,
      (st0.step prev).IsNoRepeat → Odd s → l + 3 ≤ s → s ≤ n + l - 2 →
      (st0.step prev).word = oPt n s → prev = (aGen n)⁻¹ →
      (∀ r, r ≤ l → oPt n r ∈ (st0.step prev).visited) →
      (∀ r, s ≤ r → r ≤ n + l → oPt n r ∈ (st0.step prev).visited) →
      (∀ r, l < r → r < s → oPt n r ∉ (st0.step prev).visited) →
      (∀ r, n + l < r → r < 2 * n → oPt n r ∉ (st0.step prev).visited) →
      (∀ r, r < 2 * n → bPt n r ∈ (st0.step prev).visited → bPt n r = B_mid) →
      ¬ currentWinsREL (threeGenSet n) (st0.step prev) := by
  have hn3 : 3 ≤ n := by omega
  intro s st0 prev
  induction hn_fuel : (st0.step prev).fuel using Nat.strong_induction_on
      generalizing s st0 prev with
  | ind f ih =>
    intro hno hs_odd hs_lo hs_hi hword hprev hO_lo hO_hi hO_mid hO_top hB_nmem
    subst hprev
    set st := st0.step (aGen n)⁻¹
    have hmem_other : ∀ r, r < 2 * n → r ≠ l + 1 → r ≠ n + l + 1 → bPt n r ∉ st.visited := by
      intro r hr h1 h2 hm
      have hEq := hB_nmem r hr hm
      rcases hB_mid with rfl | rfl
      · exact h1 (by have h := bPt_eq_bPt_iff.mp hEq
                     rw [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt (by omega)] at h; exact h)
      · exact h2 (by have h := bPt_eq_bPt_iff.mp hEq
                     rw [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt (by omega)] at h; exact h)
    have ⟨c_n, hc_n⟩ := hodd
    have ⟨c_l, hc_l⟩ := hl_even
    have ⟨c_s, hc_s⟩ := hs_odd
    rw [currentWinsREL_iff hno]
    rintro ⟨m, hm_leg, hm_win⟩
    rcases symmGenSet_threeGenSet n ▸ hm_leg.1 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (inv_inv (aGen n)).symm (hm_leg.2 (aGen n)⁻¹ (by simp [st]))
    · have hnot : ¬ st.IsRelatorMove (aGen n)⁻¹ := by
        rw [RelatorState.isRelatorMove_def, hword, oPt_mul_aGen_inv (by omega)]
        exact hO_mid (s - 1) (by omega) (by omega)
      have hnext := hm_win.resolve_left hnot
      set st1 := st.step (aGen n)⁻¹
      have hno1 : st1.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnot, hno⟩
      have hword1 : st1.word = oPt n (s - 1) := by
        rw [RelatorState.word_step, hword, oPt_mul_aGen_inv (by omega)]
      have hvis1 : st1.visited = oPt n (s - 1) :: st.visited := by rw [visited_step_eq, hword1]
      have hmem1 : ∀ {x}, x ∈ st.visited → x ∈ st1.visited := fun hx ↦ by simp [st1, hx]
      by_cases hsl3 : s = l + 3
      · apply hnext
        refine threeGen_A_jump hodd hn hl_even hl2 hl_le hB_mid hno1
          (by rw [hword1, hsl3, show l + 3 - 1 = l + 2 by omega])
          (fun r hr1 hr2 ↦ ?_) ?_ ?_ ?_
        · by_cases hrl : r = l + 2
          · rw [hrl, hvis1, hsl3, show l + 3 - 1 = l + 2 by omega]; exact List.mem_cons_self
          · exact hmem1 (hO_hi r (by omega) hr2)
        · rw [hvis1, List.mem_cons, not_or]
          exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega),
            hO_mid (l + 1) (by omega) (by omega)⟩
        · intro r hr1 hr2
          rw [hvis1, List.mem_cons, not_or]
          exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega), hO_top r hr1 hr2⟩
        · intro r hr hm
          rw [hvis1, List.mem_cons] at hm
          rcases hm with hbad | hm'
          · exact absurd hbad (bPt_ne_oPt _ _ _)
          · exact hB_nmem r hr hm'
      · have hs5 : l + 5 ≤ s := by omega
        have hO2_nmem : oPt n (s - 2) ∉ st1.visited := by
          rw [hvis1, List.mem_cons, not_or]
          exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega),
            hO_mid (s - 2) (by omega) (by omega)⟩
        have hnot1 : ¬ st1.IsRelatorMove (aGen n)⁻¹ := by
          rw [RelatorState.isRelatorMove_def, hword1, oPt_mul_aGen_inv (by omega),
            show s - 1 - 1 = s - 2 by omega]
          exact hO2_nmem
        apply hnext
        refine (currentWinsREL_iff hno1).mpr ⟨(aGen n)⁻¹,
          threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl
            (threeGen_ainv_ne_other hn3 (by simp)), Or.inr ?_⟩
        set st2 := st1.step (aGen n)⁻¹
        have hlt2 : st2.fuel < f := hn_fuel ▸ lt_trans (RelatorState.fuel_step_lt hno1 hnot1)
          (RelatorState.fuel_step_lt hno hnot)
        have hno2 : st2.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnot1, hno1⟩
        have hword2 : st2.word = oPt n (s - 2) := by
          rw [RelatorState.word_step, hword1, oPt_mul_aGen_inv (by omega),
            show s - 1 - 1 = s - 2 by omega]
        have hvis2 : st2.visited = oPt n (s - 2) :: oPt n (s - 1) :: st.visited := by
          rw [visited_step2_eq, hword2, hword1]
        have hmem2 : ∀ {x}, x ∈ st.visited → x ∈ st2.visited := fun hx ↦ by simp [st2, st1, hx]
        have hs2_odd : Odd (s - 2) := ⟨c_s - 1, by omega⟩
        refine ih _ hlt2 (s - 2) st1 (aGen n)⁻¹ rfl hno2 hs2_odd (by omega) (by omega) hword2 rfl
          (fun r hr ↦ hmem2 (hO_lo r hr)) (fun r hr1 hr2 ↦ ?_) ?_ ?_ ?_
        · by_cases hrs : s ≤ r
          · exact hmem2 (hO_hi r hrs hr2)
          · rw [hvis2, List.mem_cons, List.mem_cons]
            rcases (by omega : r = s - 2 ∨ r = s - 1) with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
        · intro r hr1 hr2
          rw [hvis2, List.mem_cons, List.mem_cons, not_or, not_or]
          exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega),
            oPt_ne_of_lt (by omega) (by omega) (by omega), hO_mid r hr1 (by omega)⟩
        · intro r hr1 hr2
          rw [hvis2, List.mem_cons, List.mem_cons, not_or, not_or]
          exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega),
            oPt_ne_of_lt (by omega) (by omega) (by omega), hO_top r hr1 hr2⟩
        · intro r hr hm
          rw [hvis2, List.mem_cons, List.mem_cons] at hm
          rcases hm with hbad | hbad | hm'
          · exact absurd hbad (bPt_ne_oPt _ _ _)
          · exact absurd hbad (bPt_ne_oPt _ _ _)
          · exact hB_nmem r hr hm'
    · have hs_split : s ≤ n - 2 ∨ n ≤ s := by omega
      rcases hs_split with hs_n2 | hns
      · have hnot : ¬ st.IsRelatorMove (bGen n) := by
          rw [RelatorState.isRelatorMove_def, hword, oPt_mul_bGen]
          exact hmem_other s (by omega) (by omega) (by omega)
        apply hm_win.resolve_left hnot
        set st1 := st.step (bGen n)
        have hno1 : st1.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnot, hno⟩
        have hword1 : st1.word = bPt n s := by rw [RelatorState.word_step, hword, oPt_mul_bGen]
        have hvis1 : st1.visited = bPt n s :: st.visited := by rw [visited_step_eq, hword1]
        have hmem1 : ∀ {x}, x ∈ st.visited → x ∈ st1.visited := fun hx ↦ by simp [st1, hx]
        refine threeGen_A_postB hodd hn hs_odd hs_lo hs_n2 (Or.inl ⟨rfl, hword1⟩) hno1
          (threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl
            (threeGen_b_ne_other hn3 (by simp)))
          (by rw [RelatorState.word_step, hword1, bPt_mul_bGen])
          (fun r hr1 hr2 ↦ hmem1 (hO_hi r hr1 (by omega))) ?_ ?_
        · intro r hr1 hr2
          rw [hvis1, List.mem_cons, not_or]
          exact ⟨oPt_ne_bPt _ _ _, hO_top r (by omega) hr2⟩
        · intro r hr1 hr2
          refine ⟨fun hne ↦ ?_, fun _ ↦ ?_⟩
          · rcases hne with hbad | hne'
            · exact absurd hbad (inv_ne_self_of_mem_symmGenSet_threeGen (by omega)
                (by simp [symmGenSet_threeGenSet]))
            · rw [hvis1, List.mem_cons, not_or]
              exact ⟨bPt_ne_of_lt (by omega) (by omega) hne',
                hmem_other r (by omega) (by omega) (by omega)⟩
          · rw [hvis1, List.mem_cons, not_or]
            exact ⟨bPt_ne_of_lt (by omega) (by omega) (by omega),
              hmem_other (n + r) (by omega) (by omega) (by omega)⟩
      · have hnot : ¬ st.IsRelatorMove (bGen n) := by
          rw [RelatorState.isRelatorMove_def, hword, oPt_mul_bGen]
          exact hmem_other s (by omega) (by omega) (by omega)
        apply hm_win.resolve_left hnot
        refine threeGen_p2_win_now (RelatorState.isNoRepeat_step_iff.mpr ⟨hnot, hno⟩)
          (threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl
            (threeGen_b_ne_other hn3 (by simp))) ?_
        rw [RelatorState.word_step, hword, oPt_mul_bGen, bPt_mul_bGen,
          show n + s = 2 * n + (s - n) by omega, oPt_two_mul_add, visited_step_eq, List.mem_cons]
        exact Or.inr (hO_lo (s - n) (by omega))
    · have hs_split : s ≤ n - 2 ∨ n ≤ s := by omega
      rcases hs_split with hs_n2 | hns
      · have hnot : ¬ st.IsRelatorMove (bGen n)⁻¹ := by
          rw [RelatorState.isRelatorMove_def, hword, oPt_mul_bGen_inv]
          exact hmem_other (n + s) (by omega) (by omega) (by omega)
        apply hm_win.resolve_left hnot
        set st1 := st.step (bGen n)⁻¹
        have hno1 : st1.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnot, hno⟩
        have hword1 : st1.word = bPt n (n + s) := by
          rw [RelatorState.word_step, hword, oPt_mul_bGen_inv]
        have hvis1 : st1.visited = bPt n (n + s) :: st.visited := by rw [visited_step_eq, hword1]
        have hmem1 : ∀ {x}, x ∈ st.visited → x ∈ st1.visited := fun hx ↦ by simp [st1, hx]
        refine threeGen_A_postB hodd hn hs_odd hs_lo hs_n2 (Or.inr ⟨rfl, hword1⟩) hno1
          (threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl
            (threeGen_binv_ne_other hn3 (by simp)))
          (by rw [RelatorState.word_step, hword1, bPt_mul_bGen_inv])
          (fun r hr1 hr2 ↦ hmem1 (hO_hi r hr1 (by omega))) ?_ ?_
        · intro r hr1 hr2
          rw [hvis1, List.mem_cons, not_or]
          exact ⟨oPt_ne_bPt _ _ _, hO_top r (by omega) hr2⟩
        · intro r hr1 hr2
          refine ⟨fun _ ↦ ?_, fun hne ↦ ?_⟩
          · rw [hvis1, List.mem_cons, not_or]
            exact ⟨bPt_ne_of_lt (by omega) (by omega) (by omega),
              hmem_other r (by omega) (by omega) (by omega)⟩
          · rcases hne with hbad | hne'
            · exact absurd hbad.symm (inv_ne_self_of_mem_symmGenSet_threeGen (by omega)
                (by simp [symmGenSet_threeGenSet]))
            · rw [hvis1, List.mem_cons, not_or]
              exact ⟨bPt_ne_of_lt (by omega) (by omega) (fun h ↦ hne' (by omega)),
                hmem_other (n + r) (by omega) (by omega) (by omega)⟩
      · have hnot : ¬ st.IsRelatorMove (bGen n)⁻¹ := by
          rw [RelatorState.isRelatorMove_def, hword, oPt_mul_bGen_inv,
            show n + s = 2 * n + (s - n) by omega, bPt_two_mul_add]
          exact hmem_other (s - n) (by omega) (by omega) (by omega)
        apply hm_win.resolve_left hnot
        refine threeGen_p2_win_now (RelatorState.isNoRepeat_step_iff.mpr ⟨hnot, hno⟩)
          (threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl
            (threeGen_binv_ne_other hn3 (by simp))) ?_
        rw [RelatorState.word_step, hword, oPt_mul_bGen_inv,
          show n + s = 2 * n + (s - n) by omega, bPt_two_mul_add, bPt_mul_bGen_inv,
          visited_step_eq, List.mem_cons]
        exact Or.inr (hO_lo (s - n) (by omega))
    · have hnot : ¬ st.IsRelatorMove (cGen n) := by
        rw [RelatorState.isRelatorMove_def, hword, oPt_mul_cGen]
        exact hmem_other (s + 1) (by omega) (by omega) (by omega)
      exact hm_win.resolve_left hnot (threeGen_triangle_of_prod hno
        (by simp [symmGenSet_threeGenSet]) (threeGen_binv_ne_other hn3 (by simp))
        (tri_ainv_c_binv n) hnot)
    · have hnot : ¬ st.IsRelatorMove (cGen n)⁻¹ := by
        rw [RelatorState.isRelatorMove_def, hword, oPt_mul_cGen_inv]
        by_cases hlt : n + s + 1 < 2 * n
        · exact hmem_other (n + s + 1) hlt (by omega) (by omega)
        · rw [show n + s + 1 = 2 * n + (s - n + 1) by omega, bPt_two_mul_add]
          exact hmem_other (s - n + 1) (by omega) (by omega) (by omega)
      exact hm_win.resolve_left hnot (threeGen_triangle_of_prod hno
        (by simp [symmGenSet_threeGenSet]) (threeGen_b_ne_other hn3 (by simp))
        (tri_ainv_cinv_b n) hnot)

private lemma threeGen_A_enterWalk {n l : ℕ} [NeZero n] (hodd : Odd n) (hn : 5 ≤ n)
    (hl_even : Even l) (hl2 : 2 ≤ l) (hl_le : l ≤ n - 3)
    {st : RelatorState (QuaternionGroup n)} {c B_mid : QuaternionGroup n}
    (hc_case : (c = cGen n ∧ B_mid = bPt n (l + 1)) ∨
      (c = (cGen n)⁻¹ ∧ B_mid = bPt n (n + l + 1)))
    (hno1 : (st.step c).IsNoRepeat) (hword1 : (st.step c).word = B_mid)
    (hc2_leg : (st.step c).IsLegalMove (threeGenSet n) c)
    (hword2 : ((st.step c).step c).word = oPt n (n + l))
    (hO_vis : ∀ r, r ≤ l → oPt n r ∈ st.visited)
    (hO_nmem : ∀ r, l < r → r < 2 * n → oPt n r ∉ st.visited)
    (hB_nmem : ∀ r, r < 2 * n → bPt n r ∉ st.visited) :
    currentWinsREL (threeGenSet n) (st.step c) := by
  have hn3 : 3 ≤ n := by omega
  set st1 := st.step c
  have hB_mid : B_mid = bPt n (l + 1) ∨ B_mid = bPt n (n + l + 1) :=
    hc_case.elim (fun h ↦ Or.inl h.2) (fun h ↦ Or.inr h.2)
  have hOB : ∀ a, oPt n a ≠ B_mid := fun a ↦ by
    rcases hB_mid with rfl | rfl <;> exact oPt_ne_bPt _ _ _
  have hvis1 : st1.visited = B_mid :: st.visited := by rw [visited_step_eq, hword1]
  have hnot1 : ¬ st1.IsRelatorMove c := by
    have hw2 : st1.word * c = oPt n (n + l) := by rw [← RelatorState.word_step]; exact hword2
    rw [RelatorState.isRelatorMove_def, hw2, hvis1, List.mem_cons, not_or]
    exact ⟨hOB _, hO_nmem (n + l) (by omega) (by omega)⟩
  refine (currentWinsREL_iff hno1).mpr ⟨c, hc2_leg, Or.inr ?_⟩
  set st2 := st1.step c
  have hno2 : st2.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnot1, hno1⟩
  have hvis2 : st2.visited = oPt n (n + l) :: B_mid :: st.visited := by
    rw [visited_step_eq, hword2, hvis1]
  have hmem2 : ∀ {x}, x ∈ st.visited → x ∈ st2.visited := fun hx ↦ by simp [st2, st1, hx]
  have hB2_other : ∀ r, r < 2 * n → bPt n r ≠ B_mid → bPt n r ∉ st2.visited := by
    intro r hr hne hm
    rw [hvis2, List.mem_cons, List.mem_cons] at hm
    rcases hm with hbad | hEq | hm'
    · exact bPt_ne_oPt _ _ _ hbad
    · exact hne hEq
    · exact hB_nmem r hr hm'
  have ⟨c_n, hc_n⟩ := hodd
  have ⟨c_l, hc_l⟩ := hl_even
  rw [currentWinsREL_iff hno2]
  rintro ⟨m, hm_leg, hm_win⟩
  rcases symmGenSet_threeGenSet n ▸ hm_leg.1 with rfl | rfl | rfl | rfl | rfl | rfl
  · have hnot2 : ¬ st2.IsRelatorMove (aGen n) := by
      rw [RelatorState.isRelatorMove_def, hword2, oPt_mul_aGen, add_assoc, hvis2, List.mem_cons,
        List.mem_cons, not_or, not_or]
      exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega), hOB _,
        hO_nmem (n + (l + 1)) (by omega) (by omega)⟩
    rcases hc_case with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hm_win.resolve_left hnot2 (threeGen_triangle_of_prod hno2
        (by simp [symmGenSet_threeGenSet]) (threeGen_binv_ne_other hn3 (by simp))
        (tri_c_a_binv n) hnot2)
    · exact hm_win.resolve_left hnot2 (threeGen_triangle_of_prod hno2
        (by simp [symmGenSet_threeGenSet]) (threeGen_b_ne_other hn3 (by simp))
        (tri_cinv_a_b n) hnot2)
  · have hnot2 : ¬ st2.IsRelatorMove (aGen n)⁻¹ := by
      rw [RelatorState.isRelatorMove_def, hword2, oPt_mul_aGen_inv (by omega), hvis2, List.mem_cons,
        List.mem_cons, not_or, not_or]
      exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega), hOB _,
        hO_nmem (n + l - 1) (by omega) (by omega)⟩
    have hnext := hm_win.resolve_left hnot2
    set st3 := st2.step (aGen n)⁻¹
    have hno3 : st3.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnot2, hno2⟩
    have hword3 : st3.word = oPt n (n + l - 1) := by
      rw [RelatorState.word_step, hword2, oPt_mul_aGen_inv (by omega)]
    have hvis3 : st3.visited = oPt n (n + l - 1) :: oPt n (n + l) :: B_mid :: st.visited := by
      rw [visited_step_eq, hword3, hvis2]
    have hOnl2_nmem : oPt n (n + l - 2) ∉ st3.visited := by
      rw [hvis3, List.mem_cons, List.mem_cons, List.mem_cons, not_or, not_or, not_or]
      exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega),
        oPt_ne_of_lt (by omega) (by omega) (by omega), hOB _,
        hO_nmem (n + l - 2) (by omega) (by omega)⟩
    have hnot3 : ¬ st3.IsRelatorMove (aGen n)⁻¹ := by
      rw [RelatorState.isRelatorMove_def, hword3, oPt_mul_aGen_inv (by omega),
        show n + l - 1 - 1 = n + l - 2 by omega]
      exact hOnl2_nmem
    apply hnext
    refine (currentWinsREL_iff hno3).mpr ⟨(aGen n)⁻¹,
      threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl
        (threeGen_ainv_ne_other hn3 (by simp)), Or.inr ?_⟩
    set st4 := st3.step (aGen n)⁻¹
    have hno4 : st4.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnot3, hno3⟩
    have hword4 : st4.word = oPt n (n + l - 2) := by
      rw [RelatorState.word_step, hword3, oPt_mul_aGen_inv (by omega),
        show n + l - 1 - 1 = n + l - 2 by omega]
    have hvis4 : st4.visited =
        oPt n (n + l - 2) :: oPt n (n + l - 1) :: oPt n (n + l) :: B_mid :: st.visited := by
      rw [visited_step2_eq, hword4, hword3, hvis2]
    have hs_odd : Odd (n + l - 2) := ⟨c_n + c_l - 1, by omega⟩
    have hmem4 : ∀ {x}, x ∈ st.visited → x ∈ st4.visited := fun hx ↦ by
      simp [st4, st3, st2, st1, hx]
    refine threeGen_A_walkDown hodd hn hl_even hl2 hl_le hB_mid (n + l - 2) st3 (aGen n)⁻¹
      hno4 hs_odd (by omega) (le_refl _) hword4 rfl (fun r hr ↦ hmem4 (hO_vis r hr))
      (fun r hr1 hr2 ↦ ?_) ?_ ?_ ?_
    · rw [hvis4, List.mem_cons, List.mem_cons, List.mem_cons]
      rcases (by omega : r = n + l - 2 ∨ r = n + l - 1 ∨ r = n + l) with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · intro r hr1 hr2
      rw [hvis4, List.mem_cons, List.mem_cons, List.mem_cons, List.mem_cons,
        not_or, not_or, not_or, not_or]
      exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega),
        oPt_ne_of_lt (by omega) (by omega) (by omega),
        oPt_ne_of_lt (by omega) (by omega) (by omega), hOB _,
        hO_nmem r hr1 (by omega)⟩
    · intro r hr1 hr2
      rw [hvis4, List.mem_cons, List.mem_cons, List.mem_cons, List.mem_cons,
        not_or, not_or, not_or, not_or]
      exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega),
        oPt_ne_of_lt (by omega) (by omega) (by omega),
        oPt_ne_of_lt (by omega) (by omega) (by omega), hOB _,
        hO_nmem r (by omega) hr2⟩
    · intro r hr hm
      rw [hvis4, List.mem_cons, List.mem_cons, List.mem_cons, List.mem_cons] at hm
      rcases hm with hbad | hbad | hbad | hEq | hm'
      · exact absurd hbad (bPt_ne_oPt _ _ _)
      · exact absurd hbad (bPt_ne_oPt _ _ _)
      · exact absurd hbad (bPt_ne_oPt _ _ _)
      · exact hEq
      · exact absurd hm' (hB_nmem r hr)
  · rcases hc_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hnot2 : ¬ st2.IsRelatorMove (bGen n) := by
        rw [RelatorState.isRelatorMove_def, hword2, oPt_mul_bGen]
        exact hB2_other (n + l) (by omega) (bPt_ne_of_lt (by omega) (by omega) (by omega))
      apply hm_win.resolve_left hnot2
      refine threeGen_p2_win_now (RelatorState.isNoRepeat_step_iff.mpr ⟨hnot2, hno2⟩)
        (threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl
          (threeGen_b_ne_other hn3 (by simp))) ?_
      rw [RelatorState.word_step, hword2, oPt_mul_bGen, bPt_mul_bGen,
        show n + (n + l) = 2 * n + l by omega, oPt_two_mul_add, visited_step_eq, List.mem_cons]
      exact Or.inr (hmem2 (hO_vis l (le_refl l)))
    · have hnot2 : ¬ st2.IsRelatorMove (bGen n) := by
        rw [RelatorState.isRelatorMove_def, hword2, oPt_mul_bGen]
        exact hB2_other (n + l) (by omega) (bPt_ne_of_lt (by omega) (by omega) (by omega))
      exact hm_win.resolve_left hnot2 (threeGen_triangle_of_prod hno2
        (by simp [symmGenSet_threeGenSet]) (threeGen_ainv_ne_other hn3 (by simp))
        (tri_cinv_b_ainv n) hnot2)
  · rcases hc_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hnot2 : ¬ st2.IsRelatorMove (bGen n)⁻¹ := by
        rw [RelatorState.isRelatorMove_def, hword2, oPt_mul_bGen_inv,
          show n + (n + l) = 2 * n + l by omega, bPt_two_mul_add]
        exact hB2_other l (by omega) (bPt_ne_of_lt (by omega) (by omega) (by omega))
      exact hm_win.resolve_left hnot2 (threeGen_triangle_of_prod hno2
        (by simp [symmGenSet_threeGenSet]) (threeGen_ainv_ne_other hn3 (by simp))
        (tri_c_binv_ainv n) hnot2)
    · have hnot2 : ¬ st2.IsRelatorMove (bGen n)⁻¹ := by
        rw [RelatorState.isRelatorMove_def, hword2, oPt_mul_bGen_inv,
          show n + (n + l) = 2 * n + l by omega, bPt_two_mul_add]
        exact hB2_other l (by omega) (bPt_ne_of_lt (by omega) (by omega) (by omega))
      apply hm_win.resolve_left hnot2
      refine threeGen_p2_win_now (RelatorState.isNoRepeat_step_iff.mpr ⟨hnot2, hno2⟩)
        (threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl
          (threeGen_binv_ne_other hn3 (by simp))) ?_
      rw [RelatorState.word_step, hword2, oPt_mul_bGen_inv,
        show n + (n + l) = 2 * n + l by omega, bPt_two_mul_add, bPt_mul_bGen_inv,
        visited_step_eq, List.mem_cons]
      exact Or.inr (hmem2 (hO_vis l (le_refl l)))
  · rcases hc_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hnot2 : ¬ st2.IsRelatorMove (cGen n) := by
        rw [RelatorState.isRelatorMove_def, hword2, oPt_mul_cGen, add_assoc]
        exact hB2_other (n + l + 1) (by omega) (bPt_ne_of_lt (by omega) (by omega) (by omega))
      apply hm_win.resolve_left hnot2
      refine threeGen_p2_win_now (RelatorState.isNoRepeat_step_iff.mpr ⟨hnot2, hno2⟩)
        (threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl
          (threeGen_c_ne_other hn3 (by simp))) ?_
      rw [RelatorState.word_step, hword2, oPt_mul_cGen, bPt_mul_cGen (by omega),
        show n + (n + l + 1) - 1 = 2 * n + l by omega, oPt_two_mul_add, visited_step_eq,
        List.mem_cons]
      exact Or.inr (hmem2 (hO_vis l (le_refl l)))
    · exact absurd (inv_inv (cGen n)).symm (hm_leg.2 (cGen n)⁻¹ (by simp [st2]))
  · rcases hc_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl (hm_leg.2 (cGen n) (by simp [st2]))
    · have hnot2 : ¬ st2.IsRelatorMove (cGen n)⁻¹ := by
        rw [RelatorState.isRelatorMove_def, hword2, oPt_mul_cGen_inv,
          show n + (n + l) + 1 = 2 * n + (l + 1) by omega, bPt_two_mul_add]
        exact hB2_other (l + 1) (by omega) (bPt_ne_of_lt (by omega) (by omega) (by omega))
      apply hm_win.resolve_left hnot2
      refine threeGen_p2_win_now (RelatorState.isNoRepeat_step_iff.mpr ⟨hnot2, hno2⟩)
        (threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl
          (threeGen_cinv_ne_other hn3 (by simp))) ?_
      rw [RelatorState.word_step, hword2, oPt_mul_cGen_inv,
        show n + (n + l) + 1 = 2 * n + (l + 1) by omega, bPt_two_mul_add,
        bPt_mul_cGen_inv (by omega), show l + 1 - 1 = l by omega, visited_step_eq, List.mem_cons]
      exact Or.inr (hmem2 (hO_vis l (le_refl l)))

private lemma threeGen_A_loop {n : ℕ} [NeZero n] (hodd : Odd n) (hn : 3 ≤ n) :
    ∀ l : ℕ, ∀ st0 : RelatorState (QuaternionGroup n), ∀ prev : QuaternionGroup n,
      (st0.step prev).IsNoRepeat → Even l → 2 ≤ l → l ≤ n - 1 →
      (st0.step prev).word = oPt n l → prev = aGen n →
      (∀ r, r ≤ l → oPt n r ∈ (st0.step prev).visited) →
      (∀ r, l < r → r < 2 * n → oPt n r ∉ (st0.step prev).visited) →
      (∀ r, r < 2 * n → bPt n r ∉ (st0.step prev).visited) →
      ¬ currentWinsREL (threeGenSet n) (st0.step prev) := by
  intro l st0 prev
  induction hn_fuel : (st0.step prev).fuel using Nat.strong_induction_on
      generalizing l st0 prev with
  | ind f ih =>
    intro hno hl_even hl2 hl_le hword hprev hO_vis hO_nmem hB_nmem
    subst hprev
    set st := st0.step (aGen n)
    have ⟨c_n, hc_n⟩ := hodd
    have ⟨c_l, hc_l⟩ := hl_even
    rw [currentWinsREL_iff hno]
    rintro ⟨s, hs_leg, hs_win⟩
    rcases symmGenSet_threeGenSet n ▸ hs_leg.1 with rfl | rfl | rfl | rfl | rfl | rfl
    · have hnot : ¬ st.IsRelatorMove (aGen n) := by
        rw [RelatorState.isRelatorMove_def, hword, oPt_mul_aGen]
        exact hO_nmem (l + 1) (by omega) (by omega)
      have hnext := hs_win.resolve_left hnot
      set st1 := st.step (aGen n)
      have hno1 : st1.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnot, hno⟩
      have hword1 : st1.word = oPt n (l + 1) := by
        rw [RelatorState.word_step, hword, oPt_mul_aGen]
      have hvis1 : st1.visited = oPt n (l + 1) :: st.visited := by rw [visited_step_eq, hword1]
      have hnot1 : ¬ st1.IsRelatorMove (aGen n) := by
        rw [RelatorState.isRelatorMove_def, hword1, oPt_mul_aGen, hvis1, List.mem_cons, not_or]
        exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega), hO_nmem (l + 2) (by omega) (by omega)⟩
      apply hnext
      refine (currentWinsREL_iff hno1).mpr ⟨aGen n,
        threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl (threeGen_a_ne_other hn (by simp)),
        Or.inr ?_⟩
      set st2 := st1.step (aGen n)
      have hlt2 : st2.fuel < f := hn_fuel ▸ lt_trans (RelatorState.fuel_step_lt hno1 hnot1)
        (RelatorState.fuel_step_lt hno hnot)
      have hno2 : st2.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnot1, hno1⟩
      have hword2 : st2.word = oPt n (l + 2) := by
        rw [RelatorState.word_step, hword1, oPt_mul_aGen, add_assoc]
      have hvis2 : st2.visited = oPt n (l + 2) :: oPt n (l + 1) :: st.visited := by
        rw [visited_step2_eq, hword2, hword1]
      have hmem2 : ∀ {x}, x ∈ st.visited → x ∈ st2.visited := fun hx ↦ by simp [st2, st1, hx]
      by_cases hln1 : l = n - 1
      · refine threeGen_A_topLoop hodd hn 1 st1 (aGen n) hno2 (by decide) (le_refl 1) (by omega)
          (by rw [hword2, hln1]; congr 1; omega) rfl
          (fun r hr1 hr2 ↦ hmem2 (hO_vis r (by omega))) ?_ ?_
        · intro r hr1 hr2
          rw [hvis2, List.mem_cons, List.mem_cons, not_or, not_or]
          exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega),
            oPt_ne_of_lt (by omega) (by omega) (by omega), hO_nmem (n + r) (by omega) (by omega)⟩
        · intro r hr1 hr2
          refine ⟨?_, ?_⟩
          · rw [hvis2, List.mem_cons, List.mem_cons, not_or, not_or]
            exact ⟨bPt_ne_oPt _ _ _, bPt_ne_oPt _ _ _, hB_nmem r (by omega)⟩
          · rw [hvis2, List.mem_cons, List.mem_cons, not_or, not_or]
            exact ⟨bPt_ne_oPt _ _ _, bPt_ne_oPt _ _ _, hB_nmem (n + r) (by omega)⟩
      · have hl2_even : Even (l + 2) := ⟨c_l + 1, by omega⟩
        refine ih _ hlt2 (l + 2) st1 (aGen n) rfl hno2 hl2_even (by omega) (by omega) hword2 rfl
          (fun r hr ↦ ?_) ?_ ?_
        · by_cases hrl : r ≤ l
          · exact hmem2 (hO_vis r hrl)
          · rw [hvis2, List.mem_cons, List.mem_cons]
            rcases (by omega : r = l + 1 ∨ r = l + 2) with rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
        · intro r hr1 hr2
          rw [hvis2, List.mem_cons, List.mem_cons, not_or, not_or]
          exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega),
            oPt_ne_of_lt (by omega) (by omega) (by omega), hO_nmem r (by omega) hr2⟩
        · intro r hr
          rw [hvis2, List.mem_cons, List.mem_cons, not_or, not_or]
          exact ⟨bPt_ne_oPt _ _ _, bPt_ne_oPt _ _ _, hB_nmem r hr⟩
    · exact absurd rfl (hs_leg.2 (aGen n) (by simp [st]))
    · have hnot : ¬ st.IsRelatorMove (bGen n) := by
        rw [RelatorState.isRelatorMove_def, hword, oPt_mul_bGen]; exact hB_nmem l (by omega)
      exact hs_win.resolve_left hnot (threeGen_triangle_of_prod hno
        (by simp [symmGenSet_threeGenSet]) (threeGen_cinv_ne_other hn (by simp))
        (tri_a_b_cinv n) hnot)
    · have hnot : ¬ st.IsRelatorMove (bGen n)⁻¹ := by
        rw [RelatorState.isRelatorMove_def, hword, oPt_mul_bGen_inv]
        exact hB_nmem (n + l) (by omega)
      exact hs_win.resolve_left hnot (threeGen_triangle_of_prod hno
        (by simp [symmGenSet_threeGenSet]) (threeGen_c_ne_other hn (by simp))
        (tri_a_binv_c n) hnot)
    · have hnot : ¬ st.IsRelatorMove (cGen n) := by
        rw [RelatorState.isRelatorMove_def, hword, oPt_mul_cGen]; exact hB_nmem (l + 1) (by omega)
      have hnext := hs_win.resolve_left hnot
      set st1 := st.step (cGen n)
      have hno1 : st1.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnot, hno⟩
      have hword1 : st1.word = bPt n (l + 1) := by rw [RelatorState.word_step, hword, oPt_mul_cGen]
      by_cases hln1 : l = n - 1
      · apply hnext
        refine threeGen_p2_win_now hno1
          (threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl
            (threeGen_b_ne_other hn (by simp))) ?_
        rw [hword1, hln1, show n - 1 + 1 = n by omega, bPt_mul_bGen,
          show n + n = 2 * n by omega, oPt_two_mul]
        exact RelatorState.one_mem_visited _
      · have hn5 : 5 ≤ n := by omega
        exact hnext (threeGen_A_enterWalk hodd hn5 hl_even hl2 (by omega) (Or.inl ⟨rfl, rfl⟩)
          hno1 hword1
          (threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl
            (threeGen_c_ne_other hn (by simp)))
          (by rw [RelatorState.word_step, hword1, bPt_mul_cGen (by omega),
            show n + (l + 1) - 1 = n + l by omega])
          hO_vis hO_nmem hB_nmem)
    · have hnot : ¬ st.IsRelatorMove (cGen n)⁻¹ := by
        rw [RelatorState.isRelatorMove_def, hword, oPt_mul_cGen_inv]
        by_cases hlt : n + l + 1 < 2 * n
        · exact hB_nmem (n + l + 1) hlt
        · rw [show n + l + 1 = 2 * n by omega, show 2 * n = 2 * n + 0 by omega, bPt_two_mul_add]
          exact hB_nmem 0 (by omega)
      have hnext := hs_win.resolve_left hnot
      set st1 := st.step (cGen n)⁻¹
      have hno1 : st1.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnot, hno⟩
      have hword1 : st1.word = bPt n (n + l + 1) := by
        rw [RelatorState.word_step, hword, oPt_mul_cGen_inv]
      by_cases hln1 : l = n - 1
      · apply hnext
        refine threeGen_p2_win_now hno1
          (threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl
            (threeGen_binv_ne_other hn (by simp))) ?_
        rw [hword1, hln1, show n + (n - 1) + 1 = 2 * n by omega,
          show 2 * n = 2 * n + 0 by omega, bPt_two_mul_add, bPt_mul_bGen_inv, oPt_zero]
        exact RelatorState.one_mem_visited _
      · have hn5 : 5 ≤ n := by omega
        exact hnext (threeGen_A_enterWalk hodd hn5 hl_even hl2 (by omega) (Or.inr ⟨rfl, rfl⟩)
          hno1 hword1
          (threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl
            (threeGen_cinv_ne_other hn (by simp)))
          (by rw [RelatorState.word_step, hword1, bPt_mul_cGen_inv (by omega),
            show n + l + 1 - 1 = n + l by omega])
          hO_vis hO_nmem hB_nmem)

private lemma threeGen_A_start {n : ℕ} [NeZero n] (hodd : Odd n) (hn : 3 ≤ n) :
    currentWinsREL (threeGenSet n) ((initialState (QuaternionGroup n)).step (aGen n)) := by
  set st0 := initialState (QuaternionGroup n)
  set st1 := st0.step (aGen n)
  have hnot0 : ¬ st0.IsRelatorMove (aGen n) := by
    rw [RelatorState.isRelatorMove_def, RelatorState.word_initial, one_mul,
      RelatorState.visited_initial, List.mem_singleton]
    exact aGen_ne_one
  have hno1 : st1.IsNoRepeat :=
    RelatorState.isNoRepeat_step_iff.mpr ⟨hnot0, RelatorState.isNoRepeat_initial⟩
  have hword1 : st1.word = oPt n 1 := by simp [st1, st0, oPt, aGen_def]
  have hvis1 : st1.visited = [oPt n 1, oPt n 0] := by simp [st1, st0, oPt, aGen_def]
  have hnot1 : ¬ st1.IsRelatorMove (aGen n) := by
    rw [RelatorState.isRelatorMove_def, hword1, oPt_mul_aGen, hvis1, List.mem_cons,
      List.mem_singleton, not_or]
    exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega),
      oPt_ne_of_lt (by omega) (by omega) (by omega)⟩
  refine (currentWinsREL_iff hno1).mpr ⟨aGen n,
    threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl (threeGen_a_ne_other hn (by simp)),
    Or.inr ?_⟩
  set st2 := st1.step (aGen n)
  have hno2 : st2.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnot1, hno1⟩
  have hword2 : st2.word = oPt n 2 := by rw [RelatorState.word_step, hword1, oPt_mul_aGen]
  have hvis2 : st2.visited = [oPt n 2, oPt n 1, oPt n 0] := by
    rw [visited_step_eq, hword2, hvis1]
  have hvis2_nmem : ∀ x, x ∉ st2.visited ↔ x ≠ oPt n 2 ∧ x ≠ oPt n 1 ∧ x ≠ oPt n 0 := fun x ↦ by
    simp [hvis2]
  refine threeGen_A_loop hodd hn 2 st1 (aGen n) hno2 (by decide) (le_refl 2) (by omega) hword2 rfl
    (fun r hr ↦ by rw [hvis2]; rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;>
      simp)
    (fun r hr1 hr2 ↦ by
      rw [hvis2_nmem]
      exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega),
        oPt_ne_of_lt (by omega) (by omega) (by omega),
        oPt_ne_of_lt (by omega) (by omega) (by omega)⟩)
    (fun r hr ↦ by
      rw [hvis2_nmem]
      exact ⟨bPt_ne_oPt _ _ _, bPt_ne_oPt _ _ _, bPt_ne_oPt _ _ _⟩)

/-- Player 2 has a winning strategy for `REL(Dic_n, threeGenSet n)` when `n ≥ 3` is odd. -/
theorem hasWinningStrategyREL_threeGenSet_odd {n : ℕ} [NeZero n] (hodd : Odd n) (hn : 3 ≤ n) :
    HasWinningStrategyREL (threeGenSet n) 1 := by
  rw [hasWinningStrategyREL_p2_iff, currentWinsREL_iff RelatorState.isNoRepeat_initial]
  rintro ⟨s, hs_leg, hs_win⟩
  have hs_sym : s ∈ symmGenSet (threeGenSet n) :=
    (RelatorState.isLegalMove_initial_iff).mp hs_leg
  have hnot0 : ¬ (initialState (QuaternionGroup n)).IsRelatorMove s := by
    rw [RelatorState.isRelatorMove_def, RelatorState.word_initial, one_mul,
      RelatorState.visited_initial, List.mem_singleton]
    rw [symmGenSet_threeGenSet] at hs_sym
    rcases hs_sym with rfl | rfl | rfl | rfl | rfl | rfl
    · exact aGen_ne_one
    · exact inv_ne_one.mpr aGen_ne_one
    · exact bGen_ne_one n
    · exact inv_ne_one.mpr (bGen_ne_one n)
    · rw [cGen_def]; intro h; cases h
    · rw [cGen_inv]; intro h; cases h
  have hno_step : ¬ currentWinsREL (threeGenSet n) ((initialState (QuaternionGroup n)).step s) :=
    hs_win.resolve_left hnot0
  rw [symmGenSet_threeGenSet] at hs_sym
  rcases hs_sym with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hno_step (threeGen_A_start hodd hn)
  · exact hno_step (threeGen_ainv_start_wins_of_a (threeGen_A_start hodd hn))
  · exact hno_step (threeGen_B_start hodd hn)
  · exact hno_step (threeGen_binv_start_wins hodd hn)
  · exact hno_step (threeGen_c_start_wins hodd hn)
  · exact hno_step (threeGen_cinv_start_wins hodd hn)

/-- Player 2 has a winning strategy for `REL(Dic_n, {a, b, c})` when `n ≥ 3` is odd. -/
theorem hasWinningStrategyREL_dicyclic_threeGen_odd {n : ℕ} [NeZero n] (hodd : Odd n) (hn : 3 ≤ n) :
    HasWinningStrategyREL
      ({QuaternionGroup.a 1, QuaternionGroup.xa n, QuaternionGroup.xa (n - 1)} :
        Set (QuaternionGroup n)) 1 := by
  rw [← threeGenSet_eq]
  exact hasWinningStrategyREL_threeGenSet_odd hodd hn

end DicyclicOddThreeGenRELCaseA

end Papers.arxiv_2011_08915
