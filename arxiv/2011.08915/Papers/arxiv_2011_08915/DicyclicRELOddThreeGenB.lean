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
# Case B and Symmetry Reductions for Odd-Index Three-Generator `REL` on Dicyclic Groups

Proves that Player 2 wins in $\mathrm{REL}(\mathrm{Dic}_n, \{a, b, c\})$ for odd $n \geq 3$ after
any opening move in $\{b, b^{-1}, c, c^{-1}\}$, together with the $a \leftrightarrow a^{-1}$
reduction and shared normal-form triangle helpers, from Section 4.2 of Zachary Gates and Robert
Kelvey, *Relator Games on Groups* (`arXiv:2011.08915v2`).

## Main declarations

* `Papers.arxiv_2011_08915.threeGen_B_start`,
  `Papers.arxiv_2011_08915.threeGen_binv_start_wins`,
  `Papers.arxiv_2011_08915.threeGen_c_start_wins`,
  `Papers.arxiv_2011_08915.threeGen_cinv_start_wins`,
  `Papers.arxiv_2011_08915.threeGen_ainv_start_wins_of_a`: Player 2 winning positions after
  opening moves $b, b^{-1}, c, c^{-1}$ and the automorphism reduction from $a$ to $a^{-1}$.

## Source correspondence

* Case B and automorphism symmetries of Theorem 4.7 (`RelatorGames.tex:1110-1141`). The standing
  condition $n \geq 2$ (`RelatorGames.tex:1108`) is reflected via `3 ≤ n` for odd `n`.
-/

public section

namespace Papers.arxiv_2011_08915

/-! ### 1. Normal-Form Arithmetic and Automorphism Invariance -/

section NormalFormAndSymmetry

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

private lemma oPt_eq_oPt_iff {n a b : ℕ} (hn : 0 < n) :
    oPt n a = oPt n b ↔ a % (2 * n) = b % (2 * n) := by
  constructor
  · intro h; rw [oPt, oPt] at h; injection h with hz
    exact (zmod_two_mul_natCast_eq_iff hn).mp hz
  · intro h; rw [oPt, oPt, (zmod_two_mul_natCast_eq_iff hn).mpr h]

private lemma bPt_eq_bPt_iff {n a b : ℕ} (hn : 0 < n) :
    bPt n a = bPt n b ↔ a % (2 * n) = b % (2 * n) := by
  simp only [bPt, a_mul_bGen]
  constructor
  · intro h; injection h with hz
    exact (zmod_two_mul_natCast_eq_iff hn).mp (sub_right_inj.mp hz)
  · intro h; congr 2; rw [(zmod_two_mul_natCast_eq_iff hn).mpr h]

private lemma oPt_ne_of_lt {n a b : ℕ} (ha : a < 2 * n) (hb : b < 2 * n) (hab : a ≠ b) :
    oPt n a ≠ oPt n b := by
  intro h
  rw [oPt_eq_oPt_iff (by omega), Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  exact hab h

private lemma bPt_ne_of_lt {n a b : ℕ} (ha : a < 2 * n) (hb : b < 2 * n) (hab : a ≠ b) :
    bPt n a ≠ bPt n b := by
  intro h
  rw [bPt_eq_bPt_iff (by omega), Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  exact hab h

private lemma oPt_ne_bPt (n a b : ℕ) : oPt n a ≠ bPt n b := by simp [oPt, bPt, a_mul_bGen]
private lemma bPt_ne_oPt (n a b : ℕ) : bPt n a ≠ oPt n b := (oPt_ne_bPt n b a).symm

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

private def mapState {G H : Type*} [Group G] [Group H] (ψ : G ≃* H) (st : RelatorState G) :
    RelatorState H :=
  ⟨st.moves.map ψ⟩

@[simp]
private lemma mapState_initial {G H : Type*} [Group G] [Group H] (ψ : G ≃* H) :
    mapState ψ (initialState G) = initialState H := rfl

@[simp]
private lemma mapState_step {G H : Type*} [Group G] [Group H] (ψ : G ≃* H) (st : RelatorState G)
    (s : G) : mapState ψ (st.step s) = (mapState ψ st).step (ψ s) := rfl

private lemma mapState_word {G H : Type*} [Group G] [Group H] (ψ : G ≃* H)
    (st : RelatorState G) : (mapState ψ st).word = ψ st.word := by
  rcases st with ⟨ms⟩
  induction ms with
  | nil => simp [mapState, RelatorState.word_mk_nil]
  | cons a ms ih =>
      simp only [mapState, List.map_cons, RelatorState.word_mk_cons, map_mul]
      rw [show (⟨ms.map ψ⟩ : RelatorState H).word = ψ (⟨ms⟩ : RelatorState G).word from ih]

private lemma mapState_visited {G H : Type*} [Group G] [Group H] (ψ : G ≃* H)
    (st : RelatorState G) : (mapState ψ st).visited = st.visited.map ψ := by
  rcases st with ⟨ms⟩
  induction ms with
  | nil => simp [mapState, RelatorState.visited_mk_nil]
  | cons a ms ih =>
      simp only [mapState, List.map_cons, RelatorState.visited_mk_cons]
      have h1 : (⟨ms.map ψ⟩ : RelatorState H).word = ψ (⟨ms⟩ : RelatorState G).word := by
        simpa [mapState] using mapState_word ψ ⟨ms⟩
      rw [h1, ← map_mul]
      exact congrArg _ ih

private lemma mapState_isRelatorMove_iff {G H : Type*} [Group G] [Group H] (ψ : G ≃* H)
    (st : RelatorState G) (s : G) :
    (mapState ψ st).IsRelatorMove (ψ s) ↔ st.IsRelatorMove s := by
  rw [RelatorState.isRelatorMove_def, RelatorState.isRelatorMove_def, mapState_word,
    mapState_visited, ← map_mul]
  exact List.mem_map_of_injective ψ.injective

private lemma mapState_isNoRepeat_iff {G H : Type*} [Group G] [Group H] (ψ : G ≃* H)
    (st : RelatorState G) : (mapState ψ st).IsNoRepeat ↔ st.IsNoRepeat := by
  rcases st with ⟨ms⟩
  induction ms with
  | nil =>
      change (initialState H).IsNoRepeat ↔ (initialState G).IsNoRepeat
      simp only [RelatorState.isNoRepeat_initial]
  | cons a ms ih =>
      have hs : (⟨a :: ms⟩ : RelatorState G) = (⟨ms⟩ : RelatorState G).step a := rfl
      rw [hs, mapState_step, RelatorState.isNoRepeat_step_iff, RelatorState.isNoRepeat_step_iff,
        mapState_isRelatorMove_iff, ih]

private lemma mapState_isLegalMove_iff {G H : Type*} [Group G] [Group H] (ψ : G ≃* H)
    {S : Set G} {T : Set H} (hST : ∀ g : G, ψ g ∈ symmGenSet T ↔ g ∈ symmGenSet S)
    (st : RelatorState G) (s : G) :
    (mapState ψ st).IsLegalMove T (ψ s) ↔ st.IsLegalMove S s := by
  rw [RelatorState.isLegalMove_iff, RelatorState.isLegalMove_iff, hST]
  refine and_congr_right fun _ ↦ ?_
  rcases st with ⟨_ | ⟨a, ms⟩⟩
  · simp [mapState, ← initialState_def, RelatorState.lastMove_initial]
  · simp [mapState, RelatorState.lastMove_mk_cons, ψ.injective.eq_iff, ← map_inv]

private lemma currentWinsREL_map_mulEquiv {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    {S : Set G} {T : Set H} (ψ : G ≃* H)
    (hST : ∀ g : G, ψ g ∈ symmGenSet T ↔ g ∈ symmGenSet S) :
    ∀ (st : RelatorState G), st.IsNoRepeat →
      (currentWinsREL S st ↔ currentWinsREL T (mapState ψ st)) := by
  intro st
  induction hn_fuel : st.fuel using Nat.strong_induction_on generalizing st with
  | ind f ih =>
    intro hno
    have hnoT : (mapState ψ st).IsNoRepeat := (mapState_isNoRepeat_iff ψ st).mpr hno
    rw [currentWinsREL_iff hno, currentWinsREL_iff hnoT]
    constructor
    · rintro ⟨s, hs_leg, hs_win⟩
      refine ⟨ψ s, (mapState_isLegalMove_iff ψ hST st s).mpr hs_leg, ?_⟩
      rcases hs_win with hrel | hnotwin
      · exact Or.inl ((mapState_isRelatorMove_iff ψ st s).mpr hrel)
      · by_cases hrel : st.IsRelatorMove s
        · exact Or.inl ((mapState_isRelatorMove_iff ψ st s).mpr hrel)
        · right
          have hstep : mapState ψ (st.step s) = (mapState ψ st).step (ψ s) := rfl
          rw [← hstep]
          have hno' : (st.step s).IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hrel, hno⟩
          exact fun h ↦ hnotwin
            ((ih _ (hn_fuel ▸ RelatorState.fuel_step_lt hno hrel) _ rfl hno').mpr h)
    · rintro ⟨t, ht_leg, ht_win⟩
      obtain ⟨s, rfl⟩ : ∃ s, ψ s = t := ⟨ψ.symm t, ψ.apply_symm_apply t⟩
      refine ⟨s, (mapState_isLegalMove_iff ψ hST st s).mp ht_leg, ?_⟩
      rcases ht_win with hrelT | hnotwinT
      · exact Or.inl ((mapState_isRelatorMove_iff ψ st s).mp hrelT)
      · by_cases hrel : st.IsRelatorMove s
        · exact Or.inl hrel
        · right
          have hstep : mapState ψ (st.step s) = (mapState ψ st).step (ψ s) := rfl
          have hno' : (st.step s).IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hrel, hno⟩
          have hiff := ih _ (hn_fuel ▸ RelatorState.fuel_step_lt hno hrel) _ rfl hno'
          rw [hstep] at hiff
          exact fun h ↦ hnotwinT (hiff.mp h)

private lemma zmod_two_mul_n_add_n (n : ℕ) : (n : ZMod (2 * n)) + n = 0 := by
  have h : ((n : ZMod (2 * n)) + n) = ((2 * n : ℕ) : ZMod (2 * n)) := by
    rw [two_mul, Nat.cast_add]
  rw [h, ZMod.natCast_self]

private def dicyclicSwapBC (n : ℕ) : QuaternionGroup n ≃* QuaternionGroup n where
  toFun
    | QuaternionGroup.a i => QuaternionGroup.a (-i)
    | QuaternionGroup.xa i => QuaternionGroup.xa (-i - 1)
  invFun
    | QuaternionGroup.a i => QuaternionGroup.a (-i)
    | QuaternionGroup.xa i => QuaternionGroup.xa (-i - 1)
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp
  map_mul' x y := by
    cases x with
    | a i =>
      cases y with
      | a j => simp [QuaternionGroup.a_mul_a]; ring
      | xa j => simp [QuaternionGroup.a_mul_xa]; ring
    | xa i =>
      cases y with
      | a j => simp [QuaternionGroup.xa_mul_a]; ring
      | xa j =>
        simp only [QuaternionGroup.xa_mul_xa]
        congr 1
        rw [show (n : ZMod (2 * n)) + (-j - 1) - (-i - 1) =
          -((n : ZMod (2 * n)) + j - i) + ((n : ZMod (2 * n)) + n) by ring,
          zmod_two_mul_n_add_n, add_zero]

private def dicyclicInvB (n : ℕ) : QuaternionGroup n ≃* QuaternionGroup n where
  toFun
    | QuaternionGroup.a i => QuaternionGroup.a i
    | QuaternionGroup.xa i => QuaternionGroup.xa (i + n)
  invFun
    | QuaternionGroup.a i => QuaternionGroup.a i
    | QuaternionGroup.xa i => QuaternionGroup.xa (i + n)
  left_inv x := by
    cases x with
    | a i => rfl
    | xa i => simp [add_assoc, zmod_two_mul_n_add_n]
  right_inv x := by
    cases x with
    | a i => rfl
    | xa i => simp [add_assoc, zmod_two_mul_n_add_n]
  map_mul' x y := by
    cases x with
    | a i => cases y with
      | a j => rfl
      | xa j => simp [QuaternionGroup.a_mul_xa]; ring
    | xa i => cases y with
      | a j => simp [QuaternionGroup.xa_mul_a]; ring
      | xa j => simp [QuaternionGroup.xa_mul_xa]; ring

private lemma dicyclicSwapBC_aGen (n : ℕ) : dicyclicSwapBC n (aGen n) = (aGen n)⁻¹ := rfl

private lemma dicyclicSwapBC_bGen (n : ℕ) : dicyclicSwapBC n (bGen n) = cGen n := by
  simp only [dicyclicSwapBC, bGen_def, cGen_def, MulEquiv.coe_mk, Equiv.coe_fn_mk]
  congr 1
  rw [show -(n : ZMod (2 * n)) - 1 = (n : ZMod (2 * n)) - 1 - ((n : ZMod (2 * n)) + n) by ring,
    zmod_two_mul_n_add_n, sub_zero]

private lemma dicyclicSwapBC_cGen (n : ℕ) : dicyclicSwapBC n (cGen n) = bGen n := by
  simp only [dicyclicSwapBC, cGen_def, bGen_def, MulEquiv.coe_mk, Equiv.coe_fn_mk]
  congr 1
  rw [show -((n : ZMod (2 * n)) - 1) - 1 = (n : ZMod (2 * n)) - ((n : ZMod (2 * n)) + n) by ring,
    zmod_two_mul_n_add_n, sub_zero]

private lemma dicyclicInvB_aGen (n : ℕ) : dicyclicInvB n (aGen n) = aGen n := rfl

private lemma dicyclicInvB_bGen (n : ℕ) : dicyclicInvB n (bGen n) = (bGen n)⁻¹ := by
  rw [bGen_inv, xGen_def]
  simp only [dicyclicInvB, bGen_def, MulEquiv.coe_mk, Equiv.coe_fn_mk]
  congr 1
  exact zmod_two_mul_n_add_n n

private lemma dicyclicInvB_cGen (n : ℕ) : dicyclicInvB n (cGen n) = (cGen n)⁻¹ := by
  rw [cGen_inv]
  simp only [dicyclicInvB, cGen_def, MulEquiv.coe_mk, Equiv.coe_fn_mk]
  congr 1
  rw [show (n : ZMod (2 * n)) - 1 + n = ((n : ZMod (2 * n)) + n) - 1 by ring,
    zmod_two_mul_n_add_n, zero_sub]

private lemma dicyclicSwapBC_symmGenSet (n : ℕ) :
    ∀ g : QuaternionGroup n,
      dicyclicSwapBC n g ∈ symmGenSet (threeGenSet n) ↔ g ∈ symmGenSet (threeGenSet n) := by
  have hfwd : ∀ x, x ∈ symmGenSet (threeGenSet n) →
      dicyclicSwapBC n x ∈ symmGenSet (threeGenSet n) := by
    intro x hx
    simp only [symmGenSet_threeGenSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [map_inv, dicyclicSwapBC_aGen, dicyclicSwapBC_bGen, dicyclicSwapBC_cGen,
        inv_inv] <;>
      tauto
  intro g
  refine ⟨fun h ↦ ?_, hfwd g⟩
  have h2 := hfwd (dicyclicSwapBC n g) h
  have hid : dicyclicSwapBC n (dicyclicSwapBC n g) = g := by cases g <;> simp [dicyclicSwapBC]
  rwa [hid] at h2

private lemma dicyclicInvB_symmGenSet (n : ℕ) :
    ∀ g : QuaternionGroup n,
      dicyclicInvB n g ∈ symmGenSet (threeGenSet n) ↔ g ∈ symmGenSet (threeGenSet n) := by
  have hfwd : ∀ x, x ∈ symmGenSet (threeGenSet n) →
      dicyclicInvB n x ∈ symmGenSet (threeGenSet n) := by
    intro x hx
    simp only [symmGenSet_threeGenSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [map_inv, dicyclicInvB_aGen, dicyclicInvB_bGen, dicyclicInvB_cGen, inv_inv] <;>
      tauto
  intro g
  refine ⟨fun h ↦ ?_, hfwd g⟩
  have h2 := hfwd (dicyclicInvB n g) h
  have hid : dicyclicInvB n (dicyclicInvB n g) = g := by
    cases g <;> simp [dicyclicInvB, add_assoc, zmod_two_mul_n_add_n]
  rwa [hid] at h2

end NormalFormAndSymmetry

/-! ### 2. `REL(Dic_n, {a, b, c})` for Odd `n ≥ 3` (Theorem 4.7) -/

section DicyclicOddThreeGenREL

lemma threeGen_p2_win_now {n : ℕ} [NeZero n] {st : RelatorState (QuaternionGroup n)}
    (hst : st.IsNoRepeat) {s : QuaternionGroup n} (hleg : st.IsLegalMove (threeGenSet n) s)
    (hvis : st.word * s ∈ st.visited) : currentWinsREL (threeGenSet n) st :=
  (currentWinsREL_iff hst).mpr ⟨s, hleg, Or.inl hvis⟩

lemma threeGen_b_ne_c_inv {n : ℕ} (hn : 3 ≤ n) :
    bGen n ≠ (cGen n)⁻¹ ∧ bGen n ≠ cGen n ∧ (bGen n)⁻¹ ≠ cGen n ∧ (bGen n)⁻¹ ≠ (cGen n)⁻¹ := by
  have : NeZero n := ⟨by omega⟩
  have hinj : ∀ {x y : ℕ}, x < 2 * n → y < 2 * n → x ≠ y →
      (QuaternionGroup.xa (x : ZMod (2 * n)) : QuaternionGroup n) ≠ QuaternionGroup.xa y := by
    intro x y hx hy hxy h
    injection h with hz
    rw [zmod_two_mul_natCast_eq_iff (by omega), Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hz
    exact hxy hz
  have hb : bGen n = QuaternionGroup.xa (n : ZMod (2 * n)) := bGen_def n
  have hbi : (bGen n)⁻¹ = QuaternionGroup.xa ((0 : ℕ) : ZMod (2 * n)) := by
    rw [bGen_inv, xGen_def]; simp
  have hc : cGen n = QuaternionGroup.xa ((n - 1 : ℕ) : ZMod (2 * n)) := cGen_eq_xa_natSub
  have hci : (cGen n)⁻¹ = QuaternionGroup.xa ((2 * n - 1 : ℕ) : ZMod (2 * n)) := by
    rw [cGen_inv, Nat.cast_sub (by omega), Nat.cast_one, ZMod.natCast_self, zero_sub]
  exact ⟨by rw [hb, hci]; exact hinj (by omega) (by omega) (by omega),
    by rw [hb, hc]; exact hinj (by omega) (by omega) (by omega),
    by rw [hbi, hc]; exact hinj (by omega) (by omega) (by omega),
    by rw [hbi, hci]; exact hinj (by omega) (by omega) (by omega)⟩

lemma threeGen_legal {n : ℕ} {st : RelatorState (QuaternionGroup n)}
    {s prev : QuaternionGroup n} (hs : s ∈ symmGenSet (threeGenSet n))
    (hlast : st.lastMove = some prev) (hne : s ≠ prev⁻¹) :
    st.IsLegalMove (threeGenSet n) s := by
  refine RelatorState.isLegalMove_iff.mpr ⟨hs, fun p hp hbad ↦ ?_⟩
  rw [hlast] at hp; injection hp with hp'; subst hp'; exact hne hbad

lemma threeGen_a_ne_other {n : ℕ} (hn : 3 ≤ n) :
    ∀ {p : QuaternionGroup n},
      p ∈ ({aGen n, bGen n, (bGen n)⁻¹, cGen n, (cGen n)⁻¹} : Set (QuaternionGroup n)) →
      aGen n ≠ p⁻¹ := by
  have hn2 : 2 ≤ n := by omega
  intro p hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact inv_ne_self_of_mem_symmGenSet_threeGen hn2 (by simp [symmGenSet_threeGenSet])
  · rw [bGen_inv, xGen_def, aGen_def]; intro h; cases h
  · rw [inv_inv, bGen_def, aGen_def]; intro h; cases h
  · rw [cGen_inv, aGen_def]; intro h; cases h
  · rw [inv_inv, cGen_def, aGen_def]; intro h; cases h

lemma threeGen_ainv_ne_other {n : ℕ} (hn : 3 ≤ n) :
    ∀ {p : QuaternionGroup n},
      p ∈ ({(aGen n)⁻¹, bGen n, (bGen n)⁻¹, cGen n, (cGen n)⁻¹} : Set (QuaternionGroup n)) →
      (aGen n)⁻¹ ≠ p⁻¹ := by
  have hn2 : 2 ≤ n := by omega
  intro p hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · rw [inv_inv]
    exact (inv_ne_self_of_mem_symmGenSet_threeGen hn2 (by simp [symmGenSet_threeGenSet])).symm
  · rw [bGen_inv, xGen_def, aGen_inv]; intro h; cases h
  · rw [inv_inv, bGen_def, aGen_inv]; intro h; cases h
  · rw [cGen_inv, aGen_inv]; intro h; cases h
  · rw [inv_inv, cGen_def, aGen_inv]; intro h; cases h

lemma threeGen_b_ne_other {n : ℕ} (hn : 3 ≤ n) :
    ∀ {p : QuaternionGroup n},
      p ∈ ({aGen n, (aGen n)⁻¹, bGen n, cGen n, (cGen n)⁻¹} : Set (QuaternionGroup n)) →
      bGen n ≠ p⁻¹ := by
  have hn2 : 2 ≤ n := by omega
  have hbc := threeGen_b_ne_c_inv hn
  intro p hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · rw [aGen_inv, bGen_def]; intro h; cases h
  · rw [inv_inv, aGen_def, bGen_def]; intro h; cases h
  · exact inv_ne_self_of_mem_symmGenSet_threeGen hn2 (by simp [symmGenSet_threeGenSet])
  · exact hbc.1
  · rw [inv_inv]; exact hbc.2.1

lemma threeGen_binv_ne_other {n : ℕ} (hn : 3 ≤ n) :
    ∀ {p : QuaternionGroup n},
      p ∈ ({aGen n, (aGen n)⁻¹, (bGen n)⁻¹, cGen n, (cGen n)⁻¹} : Set (QuaternionGroup n)) →
      (bGen n)⁻¹ ≠ p⁻¹ := by
  have hn2 : 2 ≤ n := by omega
  have hbc := threeGen_b_ne_c_inv hn
  intro p hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · rw [aGen_inv, bGen_inv, xGen_def]; intro h; cases h
  · rw [inv_inv, aGen_def, bGen_inv, xGen_def]; intro h; cases h
  · rw [inv_inv]
    exact (inv_ne_self_of_mem_symmGenSet_threeGen hn2 (by simp [symmGenSet_threeGenSet])).symm
  · exact hbc.2.2.2
  · rw [inv_inv]; exact hbc.2.2.1

lemma threeGen_c_ne_other {n : ℕ} (hn : 3 ≤ n) :
    ∀ {p : QuaternionGroup n},
      p ∈ ({aGen n, (aGen n)⁻¹, bGen n, (bGen n)⁻¹, cGen n} : Set (QuaternionGroup n)) →
      cGen n ≠ p⁻¹ := by
  have hn2 : 2 ≤ n := by omega
  have hbc := threeGen_b_ne_c_inv hn
  intro p hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · rw [aGen_inv, cGen_def]; intro h; cases h
  · rw [inv_inv, aGen_def, cGen_def]; intro h; cases h
  · exact hbc.2.2.1.symm
  · rw [inv_inv]; exact hbc.2.1.symm
  · exact inv_ne_self_of_mem_symmGenSet_threeGen hn2 (by simp [symmGenSet_threeGenSet])

lemma threeGen_cinv_ne_other {n : ℕ} (hn : 3 ≤ n) :
    ∀ {p : QuaternionGroup n},
      p ∈ ({aGen n, (aGen n)⁻¹, bGen n, (bGen n)⁻¹, (cGen n)⁻¹} : Set (QuaternionGroup n)) →
      (cGen n)⁻¹ ≠ p⁻¹ := by
  have hn2 : 2 ≤ n := by omega
  have hbc := threeGen_b_ne_c_inv hn
  intro p hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · rw [aGen_inv, cGen_inv]; intro h; cases h
  · rw [inv_inv, aGen_def, cGen_inv]; intro h; cases h
  · exact hbc.2.2.2.symm
  · rw [inv_inv]; exact hbc.1.symm
  · rw [inv_inv]
    exact (inv_ne_self_of_mem_symmGenSet_threeGen hn2 (by simp [symmGenSet_threeGenSet])).symm

lemma threeGen_triangle_of_prod {n : ℕ} [NeZero n]
    {st0 : RelatorState (QuaternionGroup n)} {t1 : QuaternionGroup n}
    (hno1 : (st0.step t1).IsNoRepeat) {t2 t3 : QuaternionGroup n}
    (ht3 : t3 ∈ symmGenSet (threeGenSet n)) (hne3 : t3 ≠ t2⁻¹) (hprod : t1 * t2 * t3 = 1)
    (hnot : ¬ (st0.step t1).IsRelatorMove t2) :
    currentWinsREL (threeGenSet n) ((st0.step t1).step t2) := by
  have hno2 : ((st0.step t1).step t2).IsNoRepeat :=
    RelatorState.isNoRepeat_step_iff.mpr ⟨hnot, hno1⟩
  refine (currentWinsREL_iff hno2).mpr ⟨t3, threeGen_legal ht3 rfl hne3, Or.inl ?_⟩
  rw [RelatorState.isRelatorMove_def, RelatorState.word_step, RelatorState.word_step,
    show st0.word * t1 * t2 * t3 = st0.word * (t1 * t2 * t3) by simp [mul_assoc],
    hprod, mul_one, RelatorState.visited_step, RelatorState.visited_step]
  simp

private lemma tri_prod_step {n : ℕ} {t1 t2 t3 : QuaternionGroup n}
    (h : t1 * t2 * t3 = 1) : t2 * t3 * t1 = 1 := by
  calc t2 * t3 * t1 = t1⁻¹ * (t1 * t2 * t3) * t1 := by simp [← mul_assoc]
    _ = 1 := by rw [h]; simp

private lemma tri_prod_inv {n : ℕ} {t1 t2 t3 : QuaternionGroup n}
    (h : t1 * t2 * t3 = 1) : t3⁻¹ * t2⁻¹ * t1⁻¹ = 1 := by
  calc t3⁻¹ * t2⁻¹ * t1⁻¹ = (t1 * t2 * t3)⁻¹ := by simp [mul_assoc]
    _ = 1 := by rw [h, inv_one]

lemma tri_a_b_cinv (n : ℕ) : aGen n * bGen n * (cGen n)⁻¹ = 1 := by
  rw [aGen_mul_bGen, mul_inv_cancel]

lemma tri_b_cinv_a (n : ℕ) : bGen n * (cGen n)⁻¹ * aGen n = 1 := tri_prod_step (tri_a_b_cinv n)
lemma tri_cinv_a_b (n : ℕ) : (cGen n)⁻¹ * aGen n * bGen n = 1 := tri_prod_step (tri_b_cinv_a n)
lemma tri_c_binv_ainv (n : ℕ) : cGen n * (bGen n)⁻¹ * (aGen n)⁻¹ = 1 := by
  simpa only [inv_inv] using tri_prod_inv (tri_a_b_cinv n)
lemma tri_binv_ainv_c (n : ℕ) : (bGen n)⁻¹ * (aGen n)⁻¹ * cGen n = 1 :=
  tri_prod_step (tri_c_binv_ainv n)
lemma tri_ainv_c_binv (n : ℕ) : (aGen n)⁻¹ * cGen n * (bGen n)⁻¹ = 1 :=
  tri_prod_step (tri_binv_ainv_c n)

lemma tri_a_binv_c (n : ℕ) : aGen n * (bGen n)⁻¹ * cGen n = 1 := by
  rw [aGen_def, bGen_inv, xGen_def, cGen_def, QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_xa]
  have h0 : (n : ZMod (2 * n)) + (n - 1) - (0 - 1) = 0 := by
    calc (n : ZMod (2 * n)) + (n - 1) - (0 - 1) = (n : ZMod (2 * n)) + n := by ring
      _ = 0 := zmod_two_mul_n_add_n n
  rw [h0]; rfl

lemma tri_binv_c_a (n : ℕ) : (bGen n)⁻¹ * cGen n * aGen n = 1 := tri_prod_step (tri_a_binv_c n)
lemma tri_c_a_binv (n : ℕ) : cGen n * aGen n * (bGen n)⁻¹ = 1 := tri_prod_step (tri_binv_c_a n)
lemma tri_cinv_b_ainv (n : ℕ) : (cGen n)⁻¹ * bGen n * (aGen n)⁻¹ = 1 := by
  simpa only [inv_inv] using tri_prod_inv (tri_a_binv_c n)
lemma tri_b_ainv_cinv (n : ℕ) : bGen n * (aGen n)⁻¹ * (cGen n)⁻¹ = 1 :=
  tri_prod_step (tri_cinv_b_ainv n)
lemma tri_ainv_cinv_b (n : ℕ) : (aGen n)⁻¹ * (cGen n)⁻¹ * bGen n = 1 :=
  tri_prod_step (tri_b_ainv_cinv n)

private lemma threeGen_O_walkDown {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    ∀ m : ℕ, ∀ st0 : RelatorState (QuaternionGroup n), ∀ prev : QuaternionGroup n,
      (st0.step prev).IsNoRepeat → Even m → 2 ≤ m → m ≤ n - 3 →
      (st0.step prev).word = oPt n m → prev = (aGen n)⁻¹ →
      oPt n 0 ∈ (st0.step prev).visited →
      (∀ r, 1 ≤ r → r ≤ m → oPt n (n + r) ∈ (st0.step prev).visited) →
      (∀ r, 1 ≤ r → r < m → oPt n r ∉ (st0.step prev).visited) →
      (∀ r, 1 ≤ r → r ≤ m + 1 →
        bPt n r ∉ (st0.step prev).visited ∧ bPt n (n + r) ∉ (st0.step prev).visited) →
      ¬ currentWinsREL (threeGenSet n) (st0.step prev) := by
  intro m st0 prev
  induction hn_fuel : (st0.step prev).fuel using Nat.strong_induction_on
      generalizing m st0 prev with
  | ind f ih =>
    intro hno hm_even hm2 hm_le hword hprev hO0 hOn_vis hO_nmem hB_nmem
    subst hprev
    set st := st0.step (aGen n)⁻¹
    rw [currentWinsREL_iff hno]
    rintro ⟨s, hs_leg, hs_win⟩
    rcases symmGenSet_threeGenSet n ▸ hs_leg.1 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (inv_inv (aGen n)).symm (hs_leg.2 (aGen n)⁻¹ (by simp [st]))
    · have hnot : ¬ st.IsRelatorMove (aGen n)⁻¹ := by
        rw [RelatorState.isRelatorMove_def, hword, oPt_mul_aGen_inv (by omega)]
        exact hO_nmem (m - 1) (by omega) (by omega)
      have hnext := hs_win.resolve_left hnot
      set st1 := st.step (aGen n)⁻¹
      have hno1 : st1.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnot, hno⟩
      have hword1 : st1.word = oPt n (m - 1) := by
        rw [RelatorState.word_step, hword, oPt_mul_aGen_inv (by omega)]
      have hleg_ainv : st1.IsLegalMove (threeGenSet n) (aGen n)⁻¹ :=
        threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl
          (threeGen_ainv_ne_other hn (by simp))
      obtain ⟨c_m, hc_m⟩ := hm_even
      rcases (by omega : m = 2 ∨ 4 ≤ m) with rfl | hm4
      · apply hnext
        refine threeGen_p2_win_now hno1 hleg_ainv ?_
        rw [hword1, oPt_mul_aGen_inv (by omega), show 2 - 1 - 1 = 0 by omega, oPt_zero]
        exact RelatorState.one_mem_visited _
      · have hO2_nmem : oPt n (m - 2) ∉ st1.visited := by
          rw [visited_step_eq, List.mem_cons, not_or, hword1]
          exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega),
            hO_nmem (m - 2) (by omega) (by omega)⟩
        have hnot1 : ¬ st1.IsRelatorMove (aGen n)⁻¹ := by
          rw [RelatorState.isRelatorMove_def, hword1, oPt_mul_aGen_inv (by omega),
            show m - 1 - 1 = m - 2 by omega]
          exact hO2_nmem
        apply hnext
        refine (currentWinsREL_iff hno1).mpr ⟨(aGen n)⁻¹, hleg_ainv, Or.inr ?_⟩
        set st2 := st1.step (aGen n)⁻¹
        have hlt2 : st2.fuel < f := hn_fuel ▸
          lt_trans (RelatorState.fuel_step_lt hno1 hnot1) (RelatorState.fuel_step_lt hno hnot)
        have hno2 : st2.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnot1, hno1⟩
        have hword2 : st2.word = oPt n (m - 2) := by
          rw [RelatorState.word_step, hword1, oPt_mul_aGen_inv (by omega),
            show m - 1 - 1 = m - 2 by omega]
        have hmem2 : ∀ {x}, x ∈ st.visited → x ∈ st2.visited := fun hx ↦ by
          simp [st2, st1, hx]
        have hvis2 : st2.visited = st2.word :: st1.word :: st.visited := visited_step2_eq st _ _
        have hm2_even : Even (m - 2) := ⟨c_m - 1, by omega⟩
        refine ih _ hlt2 (m - 2) st1 (aGen n)⁻¹ rfl hno2 hm2_even (by omega) (by omega) hword2 rfl
          (hmem2 hO0) (fun r hr1 hr2 ↦ hmem2 (hOn_vis r hr1 (by omega))) ?_ ?_
        · intro r hr1 hr2
          rw [hvis2, List.mem_cons, List.mem_cons, not_or, not_or, hword2, hword1]
          exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega),
            oPt_ne_of_lt (by omega) (by omega) (by omega), hO_nmem r hr1 (by omega)⟩
        · intro r hr1 hr2
          have hb := hB_nmem r hr1 (by omega)
          refine ⟨?_, ?_⟩
          · rw [hvis2, List.mem_cons, List.mem_cons, not_or, not_or, hword2, hword1]
            exact ⟨bPt_ne_oPt _ _ _, bPt_ne_oPt _ _ _, hb.1⟩
          · rw [hvis2, List.mem_cons, List.mem_cons, not_or, not_or, hword2, hword1]
            exact ⟨bPt_ne_oPt _ _ _, bPt_ne_oPt _ _ _, hb.2⟩
    · have hnot : ¬ st.IsRelatorMove (bGen n) := by
        rw [RelatorState.isRelatorMove_def, hword, oPt_mul_bGen]
        exact (hB_nmem m (by omega) (by omega)).1
      apply hs_win.resolve_left hnot
      refine threeGen_p2_win_now (RelatorState.isNoRepeat_step_iff.mpr ⟨hnot, hno⟩)
        (threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl
          (threeGen_b_ne_other hn (by simp))) ?_
      rw [RelatorState.word_step, hword, oPt_mul_bGen, bPt_mul_bGen, visited_step_eq, List.mem_cons]
      exact Or.inr (hOn_vis m (by omega) (le_refl m))
    · have hnot : ¬ st.IsRelatorMove (bGen n)⁻¹ := by
        rw [RelatorState.isRelatorMove_def, hword, oPt_mul_bGen_inv]
        exact (hB_nmem m (by omega) (by omega)).2
      apply hs_win.resolve_left hnot
      refine threeGen_p2_win_now (RelatorState.isNoRepeat_step_iff.mpr ⟨hnot, hno⟩)
        (threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl
          (threeGen_binv_ne_other hn (by simp))) ?_
      rw [RelatorState.word_step, hword, oPt_mul_bGen_inv, bPt_mul_bGen_inv, visited_step_eq,
        List.mem_cons]
      exact Or.inr (hOn_vis m (by omega) (le_refl m))
    · have hnot : ¬ st.IsRelatorMove (cGen n) := by
        rw [RelatorState.isRelatorMove_def, hword, oPt_mul_cGen]
        exact (hB_nmem (m + 1) (by omega) (by omega)).1
      exact hs_win.resolve_left hnot (threeGen_triangle_of_prod hno
        (by simp [symmGenSet_threeGenSet]) (threeGen_binv_ne_other hn (by simp))
        (tri_ainv_c_binv n) hnot)
    · have hnot : ¬ st.IsRelatorMove (cGen n)⁻¹ := by
        rw [RelatorState.isRelatorMove_def, hword, oPt_mul_cGen_inv]
        exact (hB_nmem (m + 1) (by omega) (by omega)).2
      exact hs_win.resolve_left hnot (threeGen_triangle_of_prod hno
        (by simp [symmGenSet_threeGenSet]) (threeGen_b_ne_other hn (by simp))
        (tri_ainv_cinv_b n) hnot)

private lemma threeGen_B_end {n : ℕ} [NeZero n] (hodd : Odd n) (hn : 3 ≤ n)
    {st : RelatorState (QuaternionGroup n)} (hno : st.IsNoRepeat)
    (hword : st.word = oPt n (2 * n - 2)) (hlast : st.lastMove = some (aGen n))
    (hO0 : oPt n 0 ∈ st.visited)
    (hOn_vis : ∀ r, r ≤ n - 2 → oPt n (n + r) ∈ st.visited)
    (hO_nmem : ∀ r, 1 ≤ r → r ≤ n - 1 → oPt n r ∉ st.visited)
    (hOn2n1_nmem : oPt n (2 * n - 1) ∉ st.visited)
    (hB_nmem : ∀ r, 1 ≤ r → r ≤ n - 1 → bPt n r ∉ st.visited ∧ bPt n (n + r) ∉ st.visited)
    (hBn_nmem : bPt n n ∉ st.visited) :
    currentWinsREL (threeGenSet n) st := by
  have hcinv_leg : st.IsLegalMove (threeGenSet n) (cGen n)⁻¹ :=
    threeGen_legal (by simp [symmGenSet_threeGenSet]) hlast (threeGen_cinv_ne_other hn (by simp))
  have hB1_nmem : bPt n (n - 1) ∉ st.visited := (hB_nmem (n - 1) (by omega) (by omega)).1
  have hnot0 : ¬ st.IsRelatorMove (cGen n)⁻¹ := by
    rw [RelatorState.isRelatorMove_def, hword, oPt_mul_cGen_inv,
      show n + (2 * n - 2) + 1 = 2 * n + (n - 1) by omega, bPt_two_mul_add]
    exact hB1_nmem
  refine (currentWinsREL_iff hno).mpr ⟨(cGen n)⁻¹, hcinv_leg, Or.inr ?_⟩
  set st1 := st.step (cGen n)⁻¹
  have hno1 : st1.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnot0, hno⟩
  have hword1 : st1.word = bPt n (n - 1) := by
    rw [RelatorState.word_step, hword, oPt_mul_cGen_inv,
      show n + (2 * n - 2) + 1 = 2 * n + (n - 1) by omega, bPt_two_mul_add]
  have hvis1 : st1.visited = bPt n (n - 1) :: st.visited := by rw [visited_step_eq, hword1]
  rw [currentWinsREL_iff hno1]
  rintro ⟨s, hs_leg, hs_win⟩
  rcases symmGenSet_threeGenSet n ▸ hs_leg.1 with rfl | rfl | rfl | rfl | rfl | rfl
  · have hnot : ¬ st1.IsRelatorMove (aGen n) := by
      rw [RelatorState.isRelatorMove_def, hword1, bPt_mul_aGen (by omega), hvis1, List.mem_cons,
        not_or]
      exact ⟨bPt_ne_of_lt (by omega) (by omega) (by omega),
        (hB_nmem (n - 2) (by omega) (by omega)).1⟩
    exact hs_win.resolve_left hnot (threeGen_triangle_of_prod hno1
      (by simp [symmGenSet_threeGenSet]) (threeGen_b_ne_other hn (by simp))
      (tri_cinv_a_b n) hnot)
  · have hnot : ¬ st1.IsRelatorMove (aGen n)⁻¹ := by
      rw [RelatorState.isRelatorMove_def, hword1, bPt_mul_aGen_inv,
        show n - 1 + 1 = n by omega, hvis1, List.mem_cons, not_or]
      exact ⟨bPt_ne_of_lt (by omega) (by omega) (by omega), hBn_nmem⟩
    apply hs_win.resolve_left hnot
    refine threeGen_p2_win_now (RelatorState.isNoRepeat_step_iff.mpr ⟨hnot, hno1⟩)
      (threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl
        (threeGen_b_ne_other hn (by simp))) ?_
    rw [RelatorState.word_step, hword1, bPt_mul_aGen_inv, bPt_mul_bGen,
      show n + (n - 1 + 1) = 2 * n by omega, oPt_two_mul, ← oPt_zero]
    simp [st1, hO0]
  · have hnot : ¬ st1.IsRelatorMove (bGen n) := by
      rw [RelatorState.isRelatorMove_def, hword1, bPt_mul_bGen,
        show n + (n - 1) = 2 * n - 1 by omega, hvis1, List.mem_cons, not_or]
      exact ⟨oPt_ne_bPt _ _ _, hOn2n1_nmem⟩
    exact hs_win.resolve_left hnot (threeGen_triangle_of_prod hno1
      (by simp [symmGenSet_threeGenSet]) (threeGen_ainv_ne_other hn (by simp))
      (tri_cinv_b_ainv n) hnot)
  · have hnot : ¬ st1.IsRelatorMove (bGen n)⁻¹ := by
      rw [RelatorState.isRelatorMove_def, hword1, bPt_mul_bGen_inv, hvis1, List.mem_cons, not_or]
      exact ⟨oPt_ne_bPt _ _ _, hO_nmem (n - 1) (by omega) (le_refl _)⟩
    apply hs_win.resolve_left hnot
    refine threeGen_p2_win_now (RelatorState.isNoRepeat_step_iff.mpr ⟨hnot, hno1⟩)
      (threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl
        (threeGen_a_ne_other hn (by simp))) ?_
    rw [RelatorState.word_step, hword1, bPt_mul_bGen_inv, oPt_mul_aGen,
      show n - 1 + 1 = n by omega]
    have hOn : oPt n n ∈ st.visited := by simpa using hOn_vis 0 (by omega)
    simp [st1, hOn]
  · exact absurd (inv_inv (cGen n)).symm (hs_leg.2 (cGen n)⁻¹ (by simp [st1]))
  · have hnot : ¬ st1.IsRelatorMove (cGen n)⁻¹ := by
      rw [RelatorState.isRelatorMove_def, hword1, bPt_mul_cGen_inv (by omega),
        show n - 1 - 1 = n - 2 by omega, hvis1, List.mem_cons, not_or]
      exact ⟨oPt_ne_bPt _ _ _, hO_nmem (n - 2) (by omega) (by omega)⟩
    have hnext := hs_win.resolve_left hnot
    set st2 := st1.step (cGen n)⁻¹
    have hno2 : st2.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnot, hno1⟩
    have hword2 : st2.word = oPt n (n - 2) := by
      rw [RelatorState.word_step, hword1, bPt_mul_cGen_inv (by omega),
        show n - 1 - 1 = n - 2 by omega]
    have hleg_ainv : st2.IsLegalMove (threeGenSet n) (aGen n)⁻¹ :=
      threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl (threeGen_ainv_ne_other hn (by simp))
    have ⟨c_n, hc_n⟩ := hodd
    rcases (by omega : n = 3 ∨ 5 ≤ n) with hn3_eq | hn5
    · apply hnext
      refine threeGen_p2_win_now hno2 hleg_ainv ?_
      rw [hword2, oPt_mul_aGen_inv (by omega), show n - 2 - 1 = 0 by omega, oPt_zero]
      exact RelatorState.one_mem_visited _
    · have hOn3_nmem : oPt n (n - 3) ∉ st2.visited := by
        rw [visited_step_eq, List.mem_cons, not_or, hword2, hvis1, List.mem_cons, not_or]
        exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega), oPt_ne_bPt _ _ _,
          hO_nmem (n - 3) (by omega) (by omega)⟩
      have hnot2 : ¬ st2.IsRelatorMove (aGen n)⁻¹ := by
        rw [RelatorState.isRelatorMove_def, hword2, oPt_mul_aGen_inv (by omega),
          show n - 2 - 1 = n - 3 by omega]
        exact hOn3_nmem
      apply hnext
      refine (currentWinsREL_iff hno2).mpr ⟨(aGen n)⁻¹, hleg_ainv, Or.inr ?_⟩
      set st3 := st2.step (aGen n)⁻¹
      have hno3 : st3.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnot2, hno2⟩
      have hword3 : st3.word = oPt n (n - 3) := by
        rw [RelatorState.word_step, hword2, oPt_mul_aGen_inv (by omega),
          show n - 2 - 1 = n - 3 by omega]
      have hvis3 : st3.visited = oPt n (n - 3) :: oPt n (n - 2) :: bPt n (n - 1) :: st.visited := by
        rw [visited_step2_eq, hvis1, hword3, hword2]
      have hn3_even : Even (n - 3) := by
        obtain ⟨k, rfl⟩ := hodd; exact ⟨k - 1, by omega⟩
      have hmem3 : ∀ {x}, x ∈ st.visited → x ∈ st3.visited := fun hx ↦ by
        simp [st3, st2, st1, hx]
      refine threeGen_O_walkDown hn (n - 3) st2 (aGen n)⁻¹ hno3 hn3_even (by omega) (le_refl _)
        hword3 rfl (hmem3 hO0) (fun r hr1 hr2 ↦ hmem3 (hOn_vis r (by omega))) ?_ ?_
      · intro r hr1 hr2
        rw [hvis3, List.mem_cons, List.mem_cons, List.mem_cons, not_or, not_or, not_or]
        exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega),
          oPt_ne_of_lt (by omega) (by omega) (by omega), oPt_ne_bPt _ _ _,
          hO_nmem r hr1 (by omega)⟩
      · intro r hr1 hr2
        have hb := hB_nmem r hr1 (by omega)
        refine ⟨?_, ?_⟩
        · rw [hvis3, List.mem_cons, List.mem_cons, List.mem_cons, not_or, not_or, not_or]
          exact ⟨bPt_ne_oPt _ _ _, bPt_ne_oPt _ _ _, bPt_ne_of_lt (by omega) (by omega) (by omega),
            hb.1⟩
        · rw [hvis3, List.mem_cons, List.mem_cons, List.mem_cons, not_or, not_or, not_or]
          exact ⟨bPt_ne_oPt _ _ _, bPt_ne_oPt _ _ _, bPt_ne_of_lt (by omega) (by omega) (by omega),
            hb.2⟩

private lemma threeGen_B_exit {n k : ℕ} [NeZero n] (hn : 3 ≤ n) (hk_even : Even k) (hk2 : 2 ≤ k)
    (hk_le : k ≤ n - 3) {st0 : RelatorState (QuaternionGroup n)} {s1 : QuaternionGroup n}
    (hs1 : s1 = cGen n ∨ s1 = (cGen n)⁻¹) (hno1 : (st0.step s1).IsNoRepeat)
    (hs2_leg : (st0.step s1).IsLegalMove (threeGenSet n) s1)
    (hword2 : ((st0.step s1).step s1).word = oPt n k)
    (hO0 : oPt n 0 ∈ (st0.step s1).visited)
    (hOn_vis : ∀ r, 1 ≤ r → r ≤ k → oPt n (n + r) ∈ (st0.step s1).visited)
    (hO_nmem : ∀ r, 1 ≤ r → r ≤ k + 1 → oPt n r ∉ (st0.step s1).visited)
    (hB_nmem : ∀ r, 1 ≤ r → r ≤ k →
      bPt n r ∉ (st0.step s1).visited ∧ bPt n (n + r) ∉ (st0.step s1).visited)
    (hB_k1 : (s1 = cGen n → bPt n (k + 1) ∉ (st0.step s1).visited) ∧
      (s1 = (cGen n)⁻¹ → bPt n (n + k + 1) ∉ (st0.step s1).visited)) :
    currentWinsREL (threeGenSet n) (st0.step s1) := by
  set st1 := st0.step s1
  have hnot1 : ¬ st1.IsRelatorMove s1 := by
    have hw2 : st1.word * s1 = oPt n k := by
      rw [← RelatorState.word_step]; exact hword2
    rw [RelatorState.isRelatorMove_def, hw2]
    exact hO_nmem k (by omega) (by omega)
  refine (currentWinsREL_iff hno1).mpr ⟨s1, hs2_leg, Or.inr ?_⟩
  set st2 := st1.step s1
  have hno2 : st2.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnot1, hno1⟩
  have hvis2 : st2.visited = oPt n k :: st1.visited := by rw [visited_step_eq, hword2]
  have hmem2 : ∀ {x}, x ∈ st1.visited → x ∈ st2.visited := fun hx ↦ by simp [st2, hx]
  have hB_k_nmem : bPt n k ∉ st2.visited ∧ bPt n (n + k) ∉ st2.visited := by
    have hb := hB_nmem k (by omega) (le_refl k)
    exact ⟨by rw [hvis2, List.mem_cons, not_or]; exact ⟨bPt_ne_oPt _ _ _, hb.1⟩,
      by rw [hvis2, List.mem_cons, not_or]; exact ⟨bPt_ne_oPt _ _ _, hb.2⟩⟩
  have hB_k1_nmem : (s1 = cGen n → bPt n (k + 1) ∉ st2.visited) ∧
      (s1 = (cGen n)⁻¹ → bPt n (n + k + 1) ∉ st2.visited) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [hvis2, List.mem_cons, not_or]; exact ⟨bPt_ne_oPt _ _ _, hB_k1.1 h⟩
    · rw [hvis2, List.mem_cons, not_or]; exact ⟨bPt_ne_oPt _ _ _, hB_k1.2 h⟩
  rw [currentWinsREL_iff hno2]
  rintro ⟨s, hs_leg, hs_win⟩
  rcases symmGenSet_threeGenSet n ▸ hs_leg.1 with rfl | rfl | rfl | rfl | rfl | rfl
  · have hnot : ¬ st2.IsRelatorMove (aGen n) := by
      rw [RelatorState.isRelatorMove_def, hword2, oPt_mul_aGen, hvis2, List.mem_cons, not_or]
      exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega), hO_nmem (k + 1) (by omega) (le_refl _)⟩
    rcases hs1 with rfl | rfl
    · exact hs_win.resolve_left hnot (threeGen_triangle_of_prod hno2
        (by simp [symmGenSet_threeGenSet]) (threeGen_binv_ne_other hn (by simp))
        (tri_c_a_binv n) hnot)
    · exact hs_win.resolve_left hnot (threeGen_triangle_of_prod hno2
        (by simp [symmGenSet_threeGenSet]) (threeGen_b_ne_other hn (by simp))
        (tri_cinv_a_b n) hnot)
  · have hnot : ¬ st2.IsRelatorMove (aGen n)⁻¹ := by
      rw [RelatorState.isRelatorMove_def, hword2, oPt_mul_aGen_inv (by omega), hvis2, List.mem_cons,
        not_or]
      exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega), hO_nmem (k - 1) (by omega) (by omega)⟩
    have hnext := hs_win.resolve_left hnot
    set st3 := st2.step (aGen n)⁻¹
    have hno3 : st3.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnot, hno2⟩
    have hword3 : st3.word = oPt n (k - 1) := by
      rw [RelatorState.word_step, hword2, oPt_mul_aGen_inv (by omega)]
    have hleg_ainv : st3.IsLegalMove (threeGenSet n) (aGen n)⁻¹ :=
      threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl (threeGen_ainv_ne_other hn (by simp))
    have ⟨c_k, hc_k⟩ := hk_even
    rcases (by omega : k = 2 ∨ 4 ≤ k) with rfl | hk4
    · apply hnext
      refine threeGen_p2_win_now hno3 hleg_ainv ?_
      rw [hword3, oPt_mul_aGen_inv (by omega), show 2 - 1 - 1 = 0 by omega, oPt_zero]
      exact RelatorState.one_mem_visited _
    · have hO2_nmem : oPt n (k - 2) ∉ st3.visited := by
        rw [visited_step_eq, List.mem_cons, not_or, hword3, hvis2, List.mem_cons, not_or]
        exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega),
          oPt_ne_of_lt (by omega) (by omega) (by omega), hO_nmem (k - 2) (by omega) (by omega)⟩
      have hnot3 : ¬ st3.IsRelatorMove (aGen n)⁻¹ := by
        rw [RelatorState.isRelatorMove_def, hword3, oPt_mul_aGen_inv (by omega),
          show k - 1 - 1 = k - 2 by omega]
        exact hO2_nmem
      apply hnext
      refine (currentWinsREL_iff hno3).mpr ⟨(aGen n)⁻¹, hleg_ainv, Or.inr ?_⟩
      set st4 := st3.step (aGen n)⁻¹
      have hno4 : st4.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnot3, hno3⟩
      have hword4 : st4.word = oPt n (k - 2) := by
        rw [RelatorState.word_step, hword3, oPt_mul_aGen_inv (by omega),
          show k - 1 - 1 = k - 2 by omega]
      have hvis4 : st4.visited = oPt n (k - 2) :: oPt n (k - 1) :: oPt n k :: st1.visited := by
        rw [visited_step2_eq, hvis2, hword4, hword3]
      have hk2_even : Even (k - 2) := by
        obtain ⟨c, rfl⟩ := hk_even; exact ⟨c - 1, by omega⟩
      have hmem4 : ∀ {x}, x ∈ st1.visited → x ∈ st4.visited := fun hx ↦ by
        simp [st4, st3, st2, hx]
      refine threeGen_O_walkDown hn (k - 2) st3 (aGen n)⁻¹ hno4 hk2_even (by omega) (by omega)
        hword4 rfl (hmem4 hO0) (fun r hr1 hr2 ↦ hmem4 (hOn_vis r hr1 (by omega))) ?_ ?_
      · intro r hr1 hr2
        rw [hvis4, List.mem_cons, List.mem_cons, List.mem_cons, not_or, not_or, not_or]
        exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega),
          oPt_ne_of_lt (by omega) (by omega) (by omega),
          oPt_ne_of_lt (by omega) (by omega) (by omega), hO_nmem r hr1 (by omega)⟩
      · intro r hr1 hr2
        have hb := hB_nmem r hr1 (by omega)
        refine ⟨?_, ?_⟩
        · rw [hvis4, List.mem_cons, List.mem_cons, List.mem_cons, not_or, not_or, not_or]
          exact ⟨bPt_ne_oPt _ _ _, bPt_ne_oPt _ _ _, bPt_ne_oPt _ _ _, hb.1⟩
        · rw [hvis4, List.mem_cons, List.mem_cons, List.mem_cons, not_or, not_or, not_or]
          exact ⟨bPt_ne_oPt _ _ _, bPt_ne_oPt _ _ _, bPt_ne_oPt _ _ _, hb.2⟩
  · have hnot : ¬ st2.IsRelatorMove (bGen n) := by
      rw [RelatorState.isRelatorMove_def, hword2, oPt_mul_bGen]; exact hB_k_nmem.1
    rcases hs1 with rfl | rfl
    · apply hs_win.resolve_left hnot
      refine threeGen_p2_win_now (RelatorState.isNoRepeat_step_iff.mpr ⟨hnot, hno2⟩)
        (threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl
          (threeGen_b_ne_other hn (by simp))) ?_
      rw [RelatorState.word_step, hword2, oPt_mul_bGen, bPt_mul_bGen, visited_step_eq,
        List.mem_cons]
      exact Or.inr (hmem2 (hOn_vis k (by omega) (le_refl k)))
    · exact hs_win.resolve_left hnot (threeGen_triangle_of_prod hno2
        (by simp [symmGenSet_threeGenSet]) (threeGen_ainv_ne_other hn (by simp))
        (tri_cinv_b_ainv n) hnot)
  · have hnot : ¬ st2.IsRelatorMove (bGen n)⁻¹ := by
      rw [RelatorState.isRelatorMove_def, hword2, oPt_mul_bGen_inv]; exact hB_k_nmem.2
    rcases hs1 with rfl | rfl
    · exact hs_win.resolve_left hnot (threeGen_triangle_of_prod hno2
        (by simp [symmGenSet_threeGenSet]) (threeGen_ainv_ne_other hn (by simp))
        (tri_c_binv_ainv n) hnot)
    · apply hs_win.resolve_left hnot
      refine threeGen_p2_win_now (RelatorState.isNoRepeat_step_iff.mpr ⟨hnot, hno2⟩)
        (threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl
          (threeGen_binv_ne_other hn (by simp))) ?_
      rw [RelatorState.word_step, hword2, oPt_mul_bGen_inv, bPt_mul_bGen_inv, visited_step_eq,
        List.mem_cons]
      exact Or.inr (hmem2 (hOn_vis k (by omega) (le_refl k)))
  · rcases hs1 with rfl | rfl
    · have hnot : ¬ st2.IsRelatorMove (cGen n) := by
        rw [RelatorState.isRelatorMove_def, hword2, oPt_mul_cGen]; exact hB_k1_nmem.1 rfl
      apply hs_win.resolve_left hnot
      refine threeGen_p2_win_now (RelatorState.isNoRepeat_step_iff.mpr ⟨hnot, hno2⟩)
        (threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl
          (threeGen_c_ne_other hn (by simp))) ?_
      rw [RelatorState.word_step, hword2, oPt_mul_cGen, bPt_mul_cGen (by omega),
        show n + (k + 1) - 1 = n + k by omega, visited_step_eq, List.mem_cons]
      exact Or.inr (hmem2 (hOn_vis k (by omega) (le_refl k)))
    · exact absurd (inv_inv (cGen n)).symm (hs_leg.2 (cGen n)⁻¹ (by simp [st2]))
  · rcases hs1 with rfl | rfl
    · exact absurd rfl (hs_leg.2 (cGen n) (by simp [st2]))
    · have hnot : ¬ st2.IsRelatorMove (cGen n)⁻¹ := by
        rw [RelatorState.isRelatorMove_def, hword2, oPt_mul_cGen_inv]; exact hB_k1_nmem.2 rfl
      apply hs_win.resolve_left hnot
      refine threeGen_p2_win_now (RelatorState.isNoRepeat_step_iff.mpr ⟨hnot, hno2⟩)
        (threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl
          (threeGen_cinv_ne_other hn (by simp))) ?_
      rw [RelatorState.word_step, hword2, oPt_mul_cGen_inv, bPt_mul_cGen_inv (by omega),
        show n + k + 1 - 1 = n + k by omega, visited_step_eq, List.mem_cons]
      exact Or.inr (hmem2 (hOn_vis k (by omega) (le_refl k)))

private lemma threeGen_B_loop {n : ℕ} [NeZero n] (hodd : Odd n) (hn : 5 ≤ n) :
    ∀ k : ℕ, ∀ st0 : RelatorState (QuaternionGroup n), ∀ prev : QuaternionGroup n,
      (st0.step prev).IsNoRepeat → Even k → 2 ≤ k → k ≤ n - 3 →
      (st0.step prev).word = oPt n (n + k) → prev = aGen n →
      oPt n 0 ∈ (st0.step prev).visited →
      (∀ r, r ≤ k → oPt n (n + r) ∈ (st0.step prev).visited) →
      (∀ r, 1 ≤ r → r ≤ n - 1 → oPt n r ∉ (st0.step prev).visited) →
      (∀ r, k < r → r ≤ n - 1 → oPt n (n + r) ∉ (st0.step prev).visited) →
      (∀ r, 1 ≤ r → r ≤ n - 1 →
        bPt n r ∉ (st0.step prev).visited ∧ bPt n (n + r) ∉ (st0.step prev).visited) →
      bPt n n ∉ (st0.step prev).visited →
      ¬ currentWinsREL (threeGenSet n) (st0.step prev) := by
  intro k st0 prev
  induction hn_fuel : (st0.step prev).fuel using Nat.strong_induction_on
      generalizing k st0 prev with
  | ind f ih =>
    intro hno hk_even hk2 hk_le hword hprev hO0 hOn_vis hO_nmem hOn_nmem hB_nmem hBn_nmem
    have hn3 : 3 ≤ n := by omega
    subst hprev
    set st := st0.step (aGen n)
    rw [currentWinsREL_iff hno]
    rintro ⟨s, hs_leg, hs_win⟩
    rcases symmGenSet_threeGenSet n ▸ hs_leg.1 with rfl | rfl | rfl | rfl | rfl | rfl
    · have hnot : ¬ st.IsRelatorMove (aGen n) := by
        rw [RelatorState.isRelatorMove_def, hword, oPt_mul_aGen, add_assoc]
        exact hOn_nmem (k + 1) (by omega) (by omega)
      have hnext := hs_win.resolve_left hnot
      set st1 := st.step (aGen n)
      have hno1 : st1.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnot, hno⟩
      have hword1 : st1.word = oPt n (n + (k + 1)) := by
        rw [RelatorState.word_step, hword, oPt_mul_aGen, add_assoc]
      have hvis1 : st1.visited = oPt n (n + k + 1) :: st.visited := by
        rw [visited_step_eq, hword1, add_assoc]
      have hmem1 : ∀ {x}, x ∈ st.visited → x ∈ st1.visited := fun hx ↦ by simp [st1, hx]
      by_cases hkn3 : k = n - 3
      · apply hnext
        refine threeGen_B_end hodd hn3 hno1 (by rw [hword1, hkn3]; congr 1; omega) rfl
          (hmem1 hO0) (fun r hr ↦ ?_) ?_ ?_ ?_ ?_
        · by_cases hrk : r ≤ k
          · exact hmem1 (hOn_vis r hrk)
          · have hrk1 : r = n - 2 := by omega
            subst hrk1; rw [hvis1, List.mem_cons]; left; congr 1; omega
        · intro r hr1 hr2
          rw [hvis1, List.mem_cons, not_or]
          exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega), hO_nmem r hr1 hr2⟩
        · rw [hvis1, List.mem_cons, not_or]
          exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega),
            by rw [show 2 * n - 1 = n + (n - 1) by omega]
               exact hOn_nmem (n - 1) (by omega) (le_refl _)⟩
        · intro r hr1 hr2
          rw [hvis1, List.mem_cons, List.mem_cons, not_or, not_or]
          have hb := hB_nmem r hr1 hr2
          exact ⟨⟨bPt_ne_oPt _ _ _, hb.1⟩, ⟨bPt_ne_oPt _ _ _, hb.2⟩⟩
        · rw [hvis1, List.mem_cons, not_or]; exact ⟨bPt_ne_oPt _ _ _, hBn_nmem⟩
      · have hk2_le : k + 2 ≤ n - 3 := by
          obtain ⟨c, rfl⟩ := hodd; obtain ⟨d, rfl⟩ := hk_even; omega
        have hnot1 : ¬ st1.IsRelatorMove (aGen n) := by
          rw [RelatorState.isRelatorMove_def, hword1, oPt_mul_aGen,
            show n + (k + 1) + 1 = n + (k + 2) by omega, hvis1, List.mem_cons, not_or]
          exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega),
            hOn_nmem (k + 2) (by omega) (by omega)⟩
        apply hnext
        refine (currentWinsREL_iff hno1).mpr ⟨aGen n,
          threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl
            (threeGen_a_ne_other hn3 (by simp)), Or.inr ?_⟩
        set st2 := st1.step (aGen n)
        have hlt2 : st2.fuel < f := hn_fuel ▸ lt_trans (RelatorState.fuel_step_lt hno1 hnot1)
          (RelatorState.fuel_step_lt hno hnot)
        have hno2 : st2.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnot1, hno1⟩
        have hword2 : st2.word = oPt n (n + (k + 2)) := by
          rw [RelatorState.word_step, hword1, oPt_mul_aGen, add_assoc]
        have hvis2 : st2.visited = oPt n (n + (k + 2)) :: oPt n (n + (k + 1)) :: st.visited := by
          rw [visited_step2_eq, hword2, hword1]
        have hmem2 : ∀ {x}, x ∈ st.visited → x ∈ st2.visited := fun hx ↦ by simp [st2, st1, hx]
        have hk2_even : Even (k + 2) := by
          obtain ⟨c, rfl⟩ := hk_even; exact ⟨c + 1, by omega⟩
        refine ih _ hlt2 (k + 2) st1 (aGen n) rfl hno2 hk2_even (by omega) hk2_le hword2 rfl
          (hmem2 hO0) (fun r hr ↦ ?_) ?_ ?_ ?_ ?_
        · by_cases hrk : r ≤ k
          · exact hmem2 (hOn_vis r hrk)
          · change oPt n (n + r) ∈ st2.visited
            rw [hvis2]
            rcases (by omega : r = k + 1 ∨ r = k + 2) with rfl | rfl <;> simp
        · intro r hr1 hr2
          rw [hvis2, List.mem_cons, List.mem_cons, not_or, not_or]
          exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega),
            oPt_ne_of_lt (by omega) (by omega) (by omega), hO_nmem r hr1 hr2⟩
        · intro r hr1 hr2
          rw [hvis2, List.mem_cons, List.mem_cons, not_or, not_or]
          exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega),
            oPt_ne_of_lt (by omega) (by omega) (by omega), hOn_nmem r (by omega) hr2⟩
        · intro r hr1 hr2
          have hb := hB_nmem r hr1 hr2
          refine ⟨?_, ?_⟩
          · rw [hvis2, List.mem_cons, List.mem_cons, not_or, not_or]
            exact ⟨bPt_ne_oPt _ _ _, bPt_ne_oPt _ _ _, hb.1⟩
          · rw [hvis2, List.mem_cons, List.mem_cons, not_or, not_or]
            exact ⟨bPt_ne_oPt _ _ _, bPt_ne_oPt _ _ _, hb.2⟩
        · rw [hvis2, List.mem_cons, List.mem_cons, not_or, not_or]
          exact ⟨bPt_ne_oPt _ _ _, bPt_ne_oPt _ _ _, hBn_nmem⟩
    · exact absurd rfl (hs_leg.2 (aGen n) (by simp [st]))
    · have hnot : ¬ st.IsRelatorMove (bGen n) := by
        rw [RelatorState.isRelatorMove_def, hword, oPt_mul_bGen]
        exact (hB_nmem k (by omega) (by omega)).2
      exact hs_win.resolve_left hnot (threeGen_triangle_of_prod hno
        (by simp [symmGenSet_threeGenSet]) (threeGen_cinv_ne_other hn3 (by simp))
        (tri_a_b_cinv n) hnot)
    · have hnot : ¬ st.IsRelatorMove (bGen n)⁻¹ := by
        rw [RelatorState.isRelatorMove_def, hword, oPt_mul_bGen_inv,
          show n + (n + k) = 2 * n + k by omega, bPt_two_mul_add]
        exact (hB_nmem k (by omega) (by omega)).1
      exact hs_win.resolve_left hnot (threeGen_triangle_of_prod hno
        (by simp [symmGenSet_threeGenSet]) (threeGen_c_ne_other hn3 (by simp))
        (tri_a_binv_c n) hnot)
    · have hnot : ¬ st.IsRelatorMove (cGen n) := by
        rw [RelatorState.isRelatorMove_def, hword, oPt_mul_cGen, add_assoc]
        exact (hB_nmem (k + 1) (by omega) (by omega)).2
      have hnot_exit := hs_win.resolve_left hnot
      apply hnot_exit
      set st1 := st.step (cGen n)
      have hno1 : st1.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnot, hno⟩
      have hmem1 : ∀ {x}, x ∈ st.visited → x ∈ st1.visited := fun hx ↦ by simp [st1, hx]
      have hword1 : st1.word = bPt n (n + k + 1) := by
        rw [RelatorState.word_step, hword, oPt_mul_cGen, add_assoc]
      have hvis1 : st1.visited = bPt n (n + k + 1) :: st.visited := by rw [visited_step_eq, hword1]
      refine threeGen_B_exit hn3 hk_even hk2 hk_le (Or.inl rfl) hno1
        (threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl
          (threeGen_c_ne_other hn3 (by simp)))
        (by rw [RelatorState.word_step, hword1, bPt_mul_cGen (by omega),
          show n + (n + k + 1) - 1 = 2 * n + k by omega, oPt_two_mul_add])
        (hmem1 hO0) (fun r hr1 hr2 ↦ hmem1 (hOn_vis r (by omega))) ?_ ?_ ?_
      · intro r hr1 hr2
        rw [hvis1, List.mem_cons, not_or]
        exact ⟨oPt_ne_bPt _ _ _, hO_nmem r hr1 (by omega)⟩
      · intro r hr1 hr2
        have hb := hB_nmem r hr1 (by omega)
        refine ⟨?_, ?_⟩
        · rw [hvis1, List.mem_cons, not_or]
          exact ⟨bPt_ne_of_lt (by omega) (by omega) (by omega), hb.1⟩
        · rw [hvis1, List.mem_cons, not_or]
          exact ⟨bPt_ne_of_lt (by omega) (by omega) (by omega), hb.2⟩
      · refine ⟨fun _ ↦ ?_, fun hbad ↦ absurd hbad ?_⟩
        · rw [hvis1, List.mem_cons, not_or]
          exact ⟨bPt_ne_of_lt (by omega) (by omega) (by omega),
            (hB_nmem (k + 1) (by omega) (by omega)).1⟩
        · exact inv_ne_self_of_mem_symmGenSet_threeGen (by omega) (by simp [symmGenSet_threeGenSet])
    · have hnot : ¬ st.IsRelatorMove (cGen n)⁻¹ := by
        rw [RelatorState.isRelatorMove_def, hword, oPt_mul_cGen_inv,
          show n + (n + k) + 1 = 2 * n + (k + 1) by omega, bPt_two_mul_add]
        exact (hB_nmem (k + 1) (by omega) (by omega)).1
      have hnot_exit := hs_win.resolve_left hnot
      apply hnot_exit
      set st1 := st.step (cGen n)⁻¹
      have hno1 : st1.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnot, hno⟩
      have hmem1 : ∀ {x}, x ∈ st.visited → x ∈ st1.visited := fun hx ↦ by simp [st1, hx]
      have hword1 : st1.word = bPt n (k + 1) := by
        rw [RelatorState.word_step, hword, oPt_mul_cGen_inv,
          show n + (n + k) + 1 = 2 * n + (k + 1) by omega, bPt_two_mul_add]
      have hvis1 : st1.visited = bPt n (k + 1) :: st.visited := by rw [visited_step_eq, hword1]
      refine threeGen_B_exit hn3 hk_even hk2 hk_le (Or.inr rfl) hno1
        (threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl
          (threeGen_cinv_ne_other hn3 (by simp)))
        (by rw [RelatorState.word_step, hword1, bPt_mul_cGen_inv (by omega),
          show k + 1 - 1 = k by omega])
        (hmem1 hO0) (fun r hr1 hr2 ↦ hmem1 (hOn_vis r (by omega))) ?_ ?_ ?_
      · intro r hr1 hr2
        rw [hvis1, List.mem_cons, not_or]
        exact ⟨oPt_ne_bPt _ _ _, hO_nmem r hr1 (by omega)⟩
      · intro r hr1 hr2
        have hb := hB_nmem r hr1 (by omega)
        refine ⟨?_, ?_⟩
        · rw [hvis1, List.mem_cons, not_or]
          exact ⟨bPt_ne_of_lt (by omega) (by omega) (by omega), hb.1⟩
        · rw [hvis1, List.mem_cons, not_or]
          exact ⟨bPt_ne_of_lt (by omega) (by omega) (by omega), hb.2⟩
      · refine ⟨fun hbad ↦ absurd hbad.symm ?_, fun _ ↦ ?_⟩
        · exact inv_ne_self_of_mem_symmGenSet_threeGen (by omega) (by simp [symmGenSet_threeGenSet])
        · rw [hvis1, List.mem_cons, not_or]
          exact ⟨bPt_ne_of_lt (by omega) (by omega) (by omega),
            (hB_nmem (k + 1) (by omega) (by omega)).2⟩

lemma threeGen_B_start {n : ℕ} [NeZero n] (hodd : Odd n) (hn : 3 ≤ n) :
    currentWinsREL (threeGenSet n) ((initialState (QuaternionGroup n)).step (bGen n)) := by
  set st0 := initialState (QuaternionGroup n)
  set st1 := st0.step (bGen n)
  have hnot0 : ¬ st0.IsRelatorMove (bGen n) := by
    rw [RelatorState.isRelatorMove_def, RelatorState.word_initial, one_mul,
      RelatorState.visited_initial, List.mem_singleton]
    exact bGen_ne_one n
  have hno1 : st1.IsNoRepeat :=
    RelatorState.isNoRepeat_step_iff.mpr ⟨hnot0, RelatorState.isNoRepeat_initial⟩
  have hword1 : st1.word = bPt n 0 := by simp [st1, st0, bPt]
  have hvis1 : st1.visited = [bPt n 0, oPt n 0] := by simp [st1, st0, bPt, oPt]
  have hbleg : st1.IsLegalMove (threeGenSet n) (bGen n) :=
    threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl (threeGen_b_ne_other hn (by simp))
  have hnot1 : ¬ st1.IsRelatorMove (bGen n) := by
    rw [RelatorState.isRelatorMove_def, hword1, bPt_mul_bGen, add_zero, hvis1, List.mem_cons,
      List.mem_singleton, not_or]
    exact ⟨oPt_ne_bPt _ _ _, oPt_ne_of_lt (by omega) (by omega) (by omega)⟩
  refine (currentWinsREL_iff hno1).mpr ⟨bGen n, hbleg, Or.inr ?_⟩
  set st2 := st1.step (bGen n)
  have hno2 : st2.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnot1, hno1⟩
  have hword2 : st2.word = oPt n n := by
    rw [RelatorState.word_step, hword1, bPt_mul_bGen, add_zero]
  have hvis2 : st2.visited = [oPt n n, bPt n 0, oPt n 0] := by
    rw [visited_step_eq, hword2, hvis1]
  have hvis2_nmem : ∀ x, x ∉ st2.visited ↔ x ≠ oPt n n ∧ x ≠ bPt n 0 ∧ x ≠ oPt n 0 := fun x ↦ by
    simp [hvis2]
  rw [currentWinsREL_iff hno2]
  rintro ⟨s, hs_leg, hs_win⟩
  rcases symmGenSet_threeGenSet n ▸ hs_leg.1 with rfl | rfl | rfl | rfl | rfl | rfl
  · have hnot2 : ¬ st2.IsRelatorMove (aGen n) := by
      rw [RelatorState.isRelatorMove_def, hword2, oPt_mul_aGen, hvis2_nmem]
      exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega), oPt_ne_bPt _ _ _,
        oPt_ne_of_lt (by omega) (by omega) (by omega)⟩
    have hnext := hs_win.resolve_left hnot2
    set st3 := st2.step (aGen n)
    have hno3 : st3.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnot2, hno2⟩
    have hword3 : st3.word = oPt n (n + 1) := by
      rw [RelatorState.word_step, hword2, oPt_mul_aGen]
    have hvis3 : st3.visited = [oPt n (n + 1), oPt n n, bPt n 0, oPt n 0] := by
      rw [visited_step_eq, hword3, hvis2]
    have hvis3_nmem : ∀ x, x ∉ st3.visited ↔
        x ≠ oPt n (n + 1) ∧ x ≠ oPt n n ∧ x ≠ bPt n 0 ∧ x ≠ oPt n 0 := fun x ↦ by simp [hvis3]
    have ⟨c_n, hc_n⟩ := hodd
    rcases (by omega : n = 3 ∨ 5 ≤ n) with hn3_eq | hn5
    · apply hnext
      refine threeGen_B_end hodd hn hno3 (by rw [hword3, hn3_eq]) rfl
        (by rw [hvis3]; simp)
        (fun r hr ↦ by
          rw [hvis3]
          rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> simp) ?_ ?_ ?_ ?_
      · intro r hr1 hr2
        rw [hvis3_nmem]
        exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega),
          oPt_ne_of_lt (by omega) (by omega) (by omega), oPt_ne_bPt _ _ _,
          oPt_ne_of_lt (by omega) (by omega) (by omega)⟩
      · rw [hvis3_nmem]
        exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega),
          oPt_ne_of_lt (by omega) (by omega) (by omega), oPt_ne_bPt _ _ _,
          oPt_ne_of_lt (by omega) (by omega) (by omega)⟩
      · intro r hr1 hr2
        refine ⟨?_, ?_⟩
        · rw [hvis3_nmem]
          exact ⟨bPt_ne_oPt _ _ _, bPt_ne_oPt _ _ _,
            bPt_ne_of_lt (by omega) (by omega) (by omega), bPt_ne_oPt _ _ _⟩
        · rw [hvis3_nmem]
          exact ⟨bPt_ne_oPt _ _ _, bPt_ne_oPt _ _ _,
            bPt_ne_of_lt (by omega) (by omega) (by omega), bPt_ne_oPt _ _ _⟩
      · rw [hvis3_nmem]
        exact ⟨bPt_ne_oPt _ _ _, bPt_ne_oPt _ _ _, bPt_ne_of_lt (by omega) (by omega) (by omega),
          bPt_ne_oPt _ _ _⟩
    · have hOn2_nmem : oPt n (n + 2) ∉ st3.visited := by
        rw [hvis3_nmem]
        exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega),
          oPt_ne_of_lt (by omega) (by omega) (by omega), oPt_ne_bPt _ _ _,
          oPt_ne_of_lt (by omega) (by omega) (by omega)⟩
      have hnot3 : ¬ st3.IsRelatorMove (aGen n) := by
        rw [RelatorState.isRelatorMove_def, hword3, oPt_mul_aGen, add_assoc]; exact hOn2_nmem
      apply hnext
      refine (currentWinsREL_iff hno3).mpr ⟨aGen n,
        threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl
          (threeGen_a_ne_other hn (by simp)), Or.inr ?_⟩
      set st4 := st3.step (aGen n)
      have hno4 : st4.IsNoRepeat := RelatorState.isNoRepeat_step_iff.mpr ⟨hnot3, hno3⟩
      have hword4 : st4.word = oPt n (n + 2) := by
        rw [RelatorState.word_step, hword3, oPt_mul_aGen, add_assoc]
      have hvis4 : st4.visited = [oPt n (n + 2), oPt n (n + 1), oPt n n, bPt n 0, oPt n 0] := by
        rw [visited_step_eq, hword4, hvis3]
      have hvis4_nmem : ∀ x, x ∉ st4.visited ↔
          x ≠ oPt n (n + 2) ∧ x ≠ oPt n (n + 1) ∧ x ≠ oPt n n ∧ x ≠ bPt n 0 ∧ x ≠ oPt n 0 :=
        fun x ↦ by simp [hvis4]
      refine threeGen_B_loop hodd hn5 2 st3 (aGen n) hno4 (by decide) (le_refl 2) (by omega)
        hword4 rfl (by change oPt n 0 ∈ st4.visited; rw [hvis4]; simp)
        (fun r hr ↦ by
          change oPt n (n + r) ∈ st4.visited
          rw [hvis4]
          rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> simp) ?_ ?_ ?_ ?_
      · intro r hr1 hr2
        change oPt n r ∉ st4.visited
        rw [hvis4_nmem]
        exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega),
          oPt_ne_of_lt (by omega) (by omega) (by omega),
          oPt_ne_of_lt (by omega) (by omega) (by omega), oPt_ne_bPt _ _ _,
          oPt_ne_of_lt (by omega) (by omega) (by omega)⟩
      · intro r hr1 hr2
        change oPt n (n + r) ∉ st4.visited
        rw [hvis4_nmem]
        exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega),
          oPt_ne_of_lt (by omega) (by omega) (by omega),
          oPt_ne_of_lt (by omega) (by omega) (by omega), oPt_ne_bPt _ _ _,
          oPt_ne_of_lt (by omega) (by omega) (by omega)⟩
      · intro r hr1 hr2
        refine ⟨?_, ?_⟩
        · change bPt n r ∉ st4.visited
          rw [hvis4_nmem]
          exact ⟨bPt_ne_oPt _ _ _, bPt_ne_oPt _ _ _, bPt_ne_oPt _ _ _,
            bPt_ne_of_lt (by omega) (by omega) (by omega), bPt_ne_oPt _ _ _⟩
        · change bPt n (n + r) ∉ st4.visited
          rw [hvis4_nmem]
          exact ⟨bPt_ne_oPt _ _ _, bPt_ne_oPt _ _ _, bPt_ne_oPt _ _ _,
            bPt_ne_of_lt (by omega) (by omega) (by omega), bPt_ne_oPt _ _ _⟩
      · change bPt n n ∉ st4.visited
        rw [hvis4_nmem]
        exact ⟨bPt_ne_oPt _ _ _, bPt_ne_oPt _ _ _, bPt_ne_oPt _ _ _,
          bPt_ne_of_lt (by omega) (by omega) (by omega), bPt_ne_oPt _ _ _⟩
  · have hnot2 : ¬ st2.IsRelatorMove (aGen n)⁻¹ := by
      rw [RelatorState.isRelatorMove_def, hword2, oPt_mul_aGen_inv (by omega), hvis2_nmem]
      exact ⟨oPt_ne_of_lt (by omega) (by omega) (by omega), oPt_ne_bPt _ _ _,
        oPt_ne_of_lt (by omega) (by omega) (by omega)⟩
    exact hs_win.resolve_left hnot2 (threeGen_triangle_of_prod hno2
      (by simp [symmGenSet_threeGenSet]) (threeGen_cinv_ne_other hn (by simp))
      (tri_b_ainv_cinv n) hnot2)
  · have hnot2 : ¬ st2.IsRelatorMove (bGen n) := by
      rw [RelatorState.isRelatorMove_def, hword2, oPt_mul_bGen, hvis2_nmem]
      exact ⟨bPt_ne_oPt _ _ _, bPt_ne_of_lt (by omega) (by omega) (by omega), bPt_ne_oPt _ _ _⟩
    apply hs_win.resolve_left hnot2
    refine threeGen_p2_win_now (RelatorState.isNoRepeat_step_iff.mpr ⟨hnot2, hno2⟩)
      (threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl
        (threeGen_b_ne_other hn (by simp))) ?_
    rw [RelatorState.word_step, hword2, oPt_mul_bGen, bPt_mul_bGen,
      show n + n = 2 * n by omega, oPt_two_mul, ← oPt_zero]
    simp [st2, hvis2]
  · exact absurd rfl (hs_leg.2 (bGen n) (by simp [st2]))
  · have hnot2 : ¬ st2.IsRelatorMove (cGen n) := by
      rw [RelatorState.isRelatorMove_def, hword2, oPt_mul_cGen, hvis2_nmem]
      exact ⟨bPt_ne_oPt _ _ _, bPt_ne_of_lt (by omega) (by omega) (by omega), bPt_ne_oPt _ _ _⟩
    apply hs_win.resolve_left hnot2
    refine threeGen_p2_win_now (RelatorState.isNoRepeat_step_iff.mpr ⟨hnot2, hno2⟩)
      (threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl
        (threeGen_c_ne_other hn (by simp))) ?_
    rw [RelatorState.word_step, hword2, oPt_mul_cGen, bPt_mul_cGen (by omega),
      show n + (n + 1) - 1 = 2 * n by omega, oPt_two_mul, ← oPt_zero]
    simp [st2, hvis2]
  · have hnot2 : ¬ st2.IsRelatorMove (cGen n)⁻¹ := by
      rw [RelatorState.isRelatorMove_def, hword2, oPt_mul_cGen_inv,
        show n + n + 1 = 2 * n + 1 by omega, bPt_two_mul_add, hvis2_nmem]
      exact ⟨bPt_ne_oPt _ _ _, bPt_ne_of_lt (by omega) (by omega) (by omega), bPt_ne_oPt _ _ _⟩
    apply hs_win.resolve_left hnot2
    refine threeGen_p2_win_now (RelatorState.isNoRepeat_step_iff.mpr ⟨hnot2, hno2⟩)
      (threeGen_legal (by simp [symmGenSet_threeGenSet]) rfl
        (threeGen_cinv_ne_other hn (by simp))) ?_
    rw [RelatorState.word_step, hword2, oPt_mul_cGen_inv,
      show n + n + 1 = 2 * n + 1 by omega, bPt_two_mul_add, bPt_mul_cGen_inv (by omega),
      show 1 - 1 = 0 by omega, oPt_zero]
    simp [st2, hvis2, oPt_zero]

lemma threeGen_c_start_wins {n : ℕ} [NeZero n] (hodd : Odd n) (hn : 3 ≤ n) :
    currentWinsREL (threeGenSet n) ((initialState (QuaternionGroup n)).step (cGen n)) := by
  have hno : ((initialState (QuaternionGroup n)).step (bGen n)).IsNoRepeat := by
    refine RelatorState.isNoRepeat_step_iff.mpr ⟨?_, RelatorState.isNoRepeat_initial⟩
    rw [RelatorState.isRelatorMove_def, RelatorState.word_initial, one_mul,
      RelatorState.visited_initial, List.mem_singleton]
    exact bGen_ne_one n
  have hB := (currentWinsREL_map_mulEquiv (dicyclicSwapBC n)
    (dicyclicSwapBC_symmGenSet n) _ hno).mp (threeGen_B_start hodd hn)
  simpa [mapState_initial, mapState_step, dicyclicSwapBC_bGen] using hB

lemma threeGen_binv_start_wins {n : ℕ} [NeZero n] (hodd : Odd n) (hn : 3 ≤ n) :
    currentWinsREL (threeGenSet n) ((initialState (QuaternionGroup n)).step (bGen n)⁻¹) := by
  have hno : ((initialState (QuaternionGroup n)).step (bGen n)).IsNoRepeat := by
    refine RelatorState.isNoRepeat_step_iff.mpr ⟨?_, RelatorState.isNoRepeat_initial⟩
    rw [RelatorState.isRelatorMove_def, RelatorState.word_initial, one_mul,
      RelatorState.visited_initial, List.mem_singleton]
    exact bGen_ne_one n
  have hB := (currentWinsREL_map_mulEquiv (dicyclicInvB n)
    (dicyclicInvB_symmGenSet n) _ hno).mp (threeGen_B_start hodd hn)
  simpa [mapState_initial, mapState_step, dicyclicInvB_bGen] using hB

lemma threeGen_cinv_start_wins {n : ℕ} [NeZero n] (hodd : Odd n) (hn : 3 ≤ n) :
    currentWinsREL (threeGenSet n) ((initialState (QuaternionGroup n)).step (cGen n)⁻¹) := by
  have hno : ((initialState (QuaternionGroup n)).step (cGen n)).IsNoRepeat := by
    refine RelatorState.isNoRepeat_step_iff.mpr ⟨?_, RelatorState.isNoRepeat_initial⟩
    rw [RelatorState.isRelatorMove_def, RelatorState.word_initial, one_mul,
      RelatorState.visited_initial, List.mem_singleton]
    rw [cGen_def]; intro h; cases h
  have hC := (currentWinsREL_map_mulEquiv (dicyclicInvB n)
    (dicyclicInvB_symmGenSet n) _ hno).mp (threeGen_c_start_wins hodd hn)
  simpa [mapState_initial, mapState_step, dicyclicInvB_cGen] using hC

lemma threeGen_ainv_start_wins_of_a {n : ℕ} [NeZero n]
    (hA : currentWinsREL (threeGenSet n) ((initialState (QuaternionGroup n)).step (aGen n))) :
    currentWinsREL (threeGenSet n) ((initialState (QuaternionGroup n)).step (aGen n)⁻¹) := by
  have hno : ((initialState (QuaternionGroup n)).step (aGen n)).IsNoRepeat := by
    refine RelatorState.isNoRepeat_step_iff.mpr ⟨?_, RelatorState.isNoRepeat_initial⟩
    rw [RelatorState.isRelatorMove_def, RelatorState.word_initial, one_mul,
      RelatorState.visited_initial, List.mem_singleton]
    exact aGen_ne_one
  have h' := (currentWinsREL_map_mulEquiv (dicyclicSwapBC n)
    (dicyclicSwapBC_symmGenSet n) _ hno).mp hA
  simpa [mapState_initial, mapState_step, dicyclicSwapBC_aGen] using h'

end DicyclicOddThreeGenREL

end Papers.arxiv_2011_08915
