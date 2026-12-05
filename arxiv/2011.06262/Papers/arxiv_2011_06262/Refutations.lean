module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. N. Trahtman, "Reducing the time
   complexity of testing for local threshold testability", arXiv:2011.06262,
   https://arxiv.org/abs/2011.06262. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_06262.MainTheorem

/-!
# Refutations, Counterexamples, and Non-Vacuity Witnesses

This module establishes:

1. **Refutation of Corollary 1 (`main.tex:755-763`) and Section 4 Step 4b
   (`main.tex:834-854`)**:
   We construct a 16-state complete, minimal, trim (co-accessible, sink-free),
   identity-letter-free, `1`-threshold `1`-testable (hence locally threshold testable) DFA
   `subsetDFA` over `Fin 4` accepting `{w | ∀ a : Fin 4, a ∈ w}` and prove:
   * `refutation_corollary16`: explicit pairwise-distinct states `p, q, r, r₁, r₂` (together with
     `q₁, q₂`) satisfying every standing and local hypothesis of Corollary 1 (including
     `p ∈ P(q, r)`, `(q, r) ⪰ (q_i, r_i)` via nonempty words, all pairs cycle states, and both
     `SCC(p, q, r₁)` and `SCC(p, q, r₂)` nonempty), yet `SCC(p, q, r₁) ≠ SCC(p, q, r₂)`.
   * `not_corollary16_universal`: explicit universal negation showing Corollary 1 fails
     even restricted to minimal, trim, complete, identity-letter-free, `1`-threshold `1`-testable
     DFAs.
   * `refutation_section4_step4b`: demonstrates that Section 4 Step 4b's decoupled comparison of
     `SCC(p, q, r₁)` against `SCC(p, r, q₂)` (relying on Corollary 1) yields unequal
     nonempty SCCs on the locally threshold testable DFA `subsetDFA`.

2. **Counterexample to the literal prose of Lemma 5 (`main.tex:389-398`)**:
   `counterexample_lemma7_literal` shows that omitting the diagram/proof hypotheses
   `(p, r_i) ⪰ (q, t_i)` and `IsCycleState₂ (q, t_i)` makes `t₁ ∼ t₂` false even on `subsetDFA`.

3. **Counterexample showing minimality is essential in Lemma 1 and Theorem 2 (`→`)**:
   `counterexample_nonminimal_lemma2` exhibits a 2-state non-minimal DFA accepting `⊤` (locally
   threshold testable) that violates Condition 1 (Lemma 1) and hence Theorem 2 (`→`).

4. **Non-degenerate joint non-vacuity witnesses**:
   * Positive and negative minimal-DFA witnesses (`subsetDFA` and `parityDFA`) for Theorem 2,
     Theorem 1, and `decideTrahtmanConditions`;
   * Non-degenerate (`r₁ ≠ r₂`) joint witness for Lemma 7 (`witness_lemma15_nonvacuous`);
   * Minimal sink-completed partial DFA witness for `theorem14_sinkCompletion`.
-/

public section

namespace Papers.arxiv_2011_06262

open Cslib Cslib.Automata Cslib.Automata.DA

/-! ### The 16-state subset-accumulation DFA `subsetDFA` -/

section SubsetDFA

/-- A 16-state DFA over `Fin 4` whose state records the subset of letters read so far and which
accepts words containing all four letters `0, 1, 2, 3`. -/
@[expose] def subsetDFA : DA.FinAcc (Fin 4 → Bool) (Fin 4) where
  tr S a := Function.update S a true
  start := fun _ => false
  accept := {fun _ => true}

/-- Multi-step transition of `subsetDFA`: bit `i` is `true` after reading `w` iff it was already
`true` in `S` or `i ∈ w`. -/
theorem subsetDFA_mtr (S : Fin 4 → Bool) (w : List (Fin 4)) (i : Fin 4) :
    subsetDFA.mtr S w i = true ↔ S i = true ∨ i ∈ w := by
  induction w generalizing S with
  | nil =>
    change S i = true ↔ S i = true ∨ i ∈ []
    simp
  | cons a rest ih =>
    change subsetDFA.mtr (Function.update S a true) rest i = true ↔ S i = true ∨ i ∈ a :: rest
    rw [ih, List.mem_cons]
    by_cases hia : i = a
    · subst hia; simp [Function.update]
    · simp [Function.update, hia]

/-- The language accepted by `subsetDFA` is the set of words containing every letter of `Fin 4`. -/
theorem subsetDFA_language (w : List (Fin 4)) :
    w ∈ Acceptor.language subsetDFA ↔ ∀ i : Fin 4, i ∈ w := by
  change subsetDFA.mtr subsetDFA.start w ∈ subsetDFA.accept ↔ ∀ i : Fin 4, i ∈ w
  simp only [subsetDFA, Set.mem_singleton_iff]
  constructor
  · intro h i
    have hi : subsetDFA.mtr subsetDFA.start w i = true := congrFun h i
    simpa [subsetDFA] using (subsetDFA_mtr subsetDFA.start w i).mp hi
  · intro h
    funext i
    exact (subsetDFA_mtr subsetDFA.start w i).mpr (Or.inr (h i))

/-- Every state of `subsetDFA` is reachable from `start` (accessibility). -/
theorem subsetDFA_isAccessible : IsAccessible subsetDFA := by
  intro S
  refine ⟨(List.finRange 4).filter (fun i => S i), ?_⟩
  funext i
  cases hSi : S i
  · cases h : subsetDFA.mtr subsetDFA.start ((List.finRange 4).filter (fun j => S j)) i
    · rfl
    · exfalso
      have hmem := (subsetDFA_mtr subsetDFA.start _ i).mp h
      simp [subsetDFA, hSi] at hmem
  · exact (subsetDFA_mtr subsetDFA.start _ i).mpr
      (Or.inr (List.mem_filter.mpr ⟨List.mem_finRange i, hSi⟩))

/-- Distinct states of `subsetDFA` have distinct future languages (reducedness). -/
theorem subsetDFA_isReduced : IsReduced subsetDFA := by
  intro S₁ S₂ h
  funext i
  by_contra hne
  wlog h1 : S₁ i = true ∧ S₂ i = false generalizing S₁ S₂
  · have h2 : S₂ i = true ∧ S₁ i = false := by
      cases hS1 : S₁ i <;> cases hS2 : S₂ i <;> simp_all
    exact this S₂ S₁ (fun w => (h w).symm) (Ne.symm hne) h2
  let w := (List.finRange 4).filter (fun j => decide (j ≠ i))
  have hw1 : subsetDFA.mtr S₁ w ∈ subsetDFA.accept := by
    change subsetDFA.mtr S₁ w = fun _ => true
    funext j
    apply (subsetDFA_mtr S₁ w j).mpr
    by_cases hji : j = i
    · exact Or.inl (hji ▸ h1.1)
    · exact Or.inr (List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hji⟩)
  have hw2 : subsetDFA.mtr S₂ w ∈ subsetDFA.accept := (h w).mp hw1
  have h2i : subsetDFA.mtr S₂ w i = true := congrFun hw2 i
  have hmem := (subsetDFA_mtr S₂ w i).mp h2i
  simp [w, h1.2] at hmem

/-- `subsetDFA` is a minimal DFA (`IsMinimal` and Cslib `IsMinimalAutomaton`). -/
theorem subsetDFA_isMinimal : IsMinimal subsetDFA :=
  ⟨subsetDFA_isAccessible, subsetDFA_isReduced⟩

theorem subsetDFA_isMinimalAutomaton :
    subsetDFA.IsMinimalAutomaton (Acceptor.language subsetDFA) :=
  (isMinimal_iff_cslib subsetDFA).mp subsetDFA_isMinimal

/-- `subsetDFA` is trim (co-accessible): every state reaches an accepting state (no sink state). -/
theorem subsetDFA_isTrim (S : Fin 4 → Bool) :
    ∃ q ∈ subsetDFA.accept, Reaches subsetDFA S q := by
  refine ⟨fun _ => true, rfl, List.finRange 4, ?_⟩
  funext i
  exact (subsetDFA_mtr S (List.finRange 4) i).mpr (Or.inr (List.mem_finRange i))

/-- No letter acts as the identity on `subsetDFA`. -/
theorem subsetDFA_noIdentityLetter (a : Fin 4) : ∃ S : Fin 4 → Bool, subsetDFA.tr S a ≠ S := by
  refine ⟨subsetDFA.start, fun h => ?_⟩
  have := congrFun h a
  simp [subsetDFA] at this

/-- `subsetDFA` accepts a `1`-threshold `1`-testable language (hence locally threshold testable). -/
theorem subsetDFA_isThresholdTestable :
    IsThresholdTestable 1 1 (Acceptor.language subsetDFA) := by
  refine ⟨Nat.one_pos, fun u v _ _ heq => ?_⟩
  rw [subsetDFA_language, subsetDFA_language]
  have hmin := factorsAtLeast_eq_iff_min_eq.mp heq.2.2
  have hmem_iff : ∀ (w : List (Fin 4)) (i : Fin 4),
      i ∈ w ↔ 1 ≤ factorOccurrences [i] w := by
    intro w i
    rw [factorOccurrences_eq_ncard]
    constructor
    · intro hi
      obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hi
      have hk_in : k ∈ factorOccSet [i] w := by
        simp only [mem_factorOccSet_iff, List.length_singleton]
        refine ⟨by omega, ?_⟩
        apply List.ext_getElem
        · simp; omega
        · intro j hj1 hj2
          simp only [List.length_singleton] at hj2
          have hj0 : j = 0 := by omega
          subst hj0
          simpa using hget
      exact (Set.ncard_pos (factorOccSet_finite [i] w)).mpr ⟨k, hk_in⟩
    · intro hpos
      obtain ⟨k, hk⟩ := (Set.ncard_pos (factorOccSet_finite [i] w)).mp hpos
      simp only [mem_factorOccSet_iff, List.length_singleton] at hk
      have hget : w[k]'(by omega) = i := by
        have := congrArg (fun l => l[0]?) hk.2
        simp only [List.getElem?_take_of_lt (by omega : 0 < 1), List.getElem?_drop,
          Nat.add_zero, List.getElem?_eq_getElem (by omega : k < w.length),
          List.getElem?_cons_zero] at this
        exact Option.some.inj this
      exact hget ▸ List.getElem_mem (by omega)
  constructor <;> intro h i
  · have h1 : 1 ≤ factorOccurrences [i] u := (hmem_iff u i).mp (h i)
    have hm := hmin [i] rfl
    exact (hmem_iff v i).mpr (by omega)
  · have h1 : 1 ≤ factorOccurrences [i] v := (hmem_iff v i).mp (h i)
    have hm := hmin [i] rfl
    exact (hmem_iff u i).mpr (by omega)

/-- `subsetDFA` is locally threshold testable. -/
theorem subsetDFA_isLTT : IsLocallyThresholdTestableDA subsetDFA :=
  ⟨1, 1, subsetDFA_isThresholdTestable⟩

/-- `subsetDFA` satisfies Conditions 1–4 of Theorem 2. -/
theorem subsetDFA_satisfiesTrahtmanConditions : SatisfiesTrahtmanConditions subsetDFA :=
  (theorem14_of_minimal subsetDFA subsetDFA_isMinimal).mp subsetDFA_isLTT

/-- Reachability in `subsetDFA` is pointwise monotonicity (`S ⊆ T`). -/
theorem subsetDFA_reaches_iff (S T : Fin 4 → Bool) :
    Reaches subsetDFA S T ↔ ∀ i : Fin 4, S i = true → T i = true := by
  constructor
  · rintro ⟨w, rfl⟩ i hSi
    exact (subsetDFA_mtr S w i).mpr (Or.inl hSi)
  · intro hsub
    refine ⟨(List.finRange 4).filter (fun i => T i), ?_⟩
    funext i
    cases hTi : T i
    · cases h : subsetDFA.mtr S ((List.finRange 4).filter (fun j => T j)) i
      · rfl
      · exfalso
        rcases (subsetDFA_mtr S _ i).mp h with hSi | hmem
        · have := hsub i hSi; simp [hTi] at this
        · simp [hTi] at hmem
    · exact (subsetDFA_mtr S _ i).mpr (Or.inr (List.mem_filter.mpr ⟨List.mem_finRange i, hTi⟩))

/-- Every SCC of `subsetDFA` is a singleton (`SameSCC S T ↔ S = T`). -/
theorem subsetDFA_sameSCC_iff (S T : Fin 4 → Bool) :
    SameSCC subsetDFA S T ↔ S = T := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [subsetDFA_reaches_iff] at h1 h2
    funext i
    cases hS : S i <;> cases hT : T i
    · rfl
    · exact (Bool.false_ne_true (hS.symm.trans (h2 i hT))).elim
    · exact (Bool.false_ne_true (hT.symm.trans (h1 i hS))).elim
    · rfl
  · rintro rfl; exact sameSCC_refl subsetDFA S

/-- Any pair of states of `subsetDFA` that both contain `0` is a cycle state of `Γ²` (fixed by
letter `0`). -/
theorem subsetDFA_isCycleState₂_of_zero {S T : Fin 4 → Bool}
    (hS : S 0 = true) (hT : T 0 = true) :
    IsCycleState₂ subsetDFA (S, T) := by
  rw [isCycleState₂_iff]
  refine ⟨[0], List.cons_ne_nil _ _, ?_, ?_⟩
  · funext i
    change Function.update S 0 true i = S i
    by_cases hi : i = 0
    · subst hi; simp [hS]
    · simp [hi]
  · funext i
    change Function.update T 0 true i = T i
    by_cases hi : i = 0
    · subst hi; simp [hT]
    · simp [hi]

/-! ### Refutation of Corollary 1 and Section 4 Step 4b -/

/-- Counterexample state `p = {0}` in `subsetDFA`. -/
@[expose] def ceP : Fin 4 → Bool := fun i => i == 0

/-- Counterexample state `q = {0, 1}` in `subsetDFA`. -/
@[expose] def ceQ : Fin 4 → Bool := fun i => i == 0 || i == 1

/-- Counterexample state `r = {0, 2}` in `subsetDFA`. -/
@[expose] def ceR : Fin 4 → Bool := fun i => i == 0 || i == 2

/-- Counterexample state `q₁ = {0, 1}` reached from `q` via `[1]` in `subsetDFA`. -/
@[expose] def ceQ₁ : Fin 4 → Bool := ceQ

/-- Counterexample state `r₁ = {0, 1, 2}` reached from `r` via `[1]` in `subsetDFA`. -/
@[expose] def ceR₁ : Fin 4 → Bool := fun i => i == 0 || i == 1 || i == 2

/-- Counterexample state `q₂ = {0, 1, 3}` reached from `q` via `[3]` in `subsetDFA`. -/
@[expose] def ceQ₂ : Fin 4 → Bool := fun i => i == 0 || i == 1 || i == 3

/-- Counterexample state `r₂ = {0, 2, 3}` reached from `r` via `[3]` in `subsetDFA`. -/
@[expose] def ceR₂ : Fin 4 → Bool := fun i => i == 0 || i == 2 || i == 3

/-- Accepting full-set state `{0, 1, 2, 3}` in `subsetDFA`. -/
@[expose] def ceFull : Fin 4 → Bool := fun i => i == 0 || i == 1 || i == 2 || i == 3

private theorem ceFull_notMem_sccOf_r₁ : ceFull ∉ sccOf subsetDFA ceP ceQ ceR₁ := by
  rintro ⟨_, t, ⟨hreach, _, _⟩, hsim⟩
  have ht_eq : t = ceFull := (subsetDFA_sameSCC_iff t ceFull).mp hsim
  subst ht_eq
  obtain ⟨w, hw1, hw2⟩ := (reaches₂_iff subsetDFA ceP ceR₁ ceQ ceFull).mp hreach
  have h3_in_full : subsetDFA.mtr ceR₁ w 3 = true := congrFun hw2 3
  have h3_or := (subsetDFA_mtr ceR₁ w 3).mp h3_in_full
  have h3_not_r₁ : ceR₁ 3 ≠ true := by decide
  have h3_in_w : (3 : Fin 4) ∈ w := h3_or.resolve_left h3_not_r₁
  have h3_in_q : subsetDFA.mtr ceP w 3 = true := (subsetDFA_mtr ceP w 3).mpr (Or.inr h3_in_w)
  rw [hw1] at h3_in_q
  exact absurd h3_in_q (by decide)

private theorem ceR₁_mem_sccOf_r₁ : ceR₁ ∈ sccOf subsetDFA ceP ceQ ceR₁ := by
  have hw : HasWitnessR subsetDFA ceP ceQ ceR₁ := by
    refine ⟨subsetDFA_isCycleState₂_of_zero rfl rfl,
      (subsetDFA_reaches_iff _ _).mpr (by decide), ceR,
      subsetDFA_isCycleState₂_of_zero rfl rfl,
      (subsetDFA_reaches_iff _ _).mpr (by decide),
      (subsetDFA_reaches_iff _ _).mpr (by decide)⟩
  refine ⟨hw, ceR₁, ⟨?_, (subsetDFA_reaches_iff _ _).mpr (by decide),
    subsetDFA_isCycleState₂_of_zero rfl rfl⟩, sameSCC_refl subsetDFA ceR₁⟩
  rw [reaches₂_iff]
  exact ⟨[1], by funext i; fin_cases i <;> rfl, by funext i; fin_cases i <;> rfl⟩

private theorem ceFull_mem_sccOf_r₂ : ceFull ∈ sccOf subsetDFA ceP ceQ ceR₂ := by
  have hw : HasWitnessR subsetDFA ceP ceQ ceR₂ := by
    refine ⟨subsetDFA_isCycleState₂_of_zero rfl rfl,
      (subsetDFA_reaches_iff _ _).mpr (by decide), ceR,
      subsetDFA_isCycleState₂_of_zero rfl rfl,
      (subsetDFA_reaches_iff _ _).mpr (by decide),
      (subsetDFA_reaches_iff _ _).mpr (by decide)⟩
  refine ⟨hw, ceFull, ⟨?_, (subsetDFA_reaches_iff _ _).mpr (by decide),
    subsetDFA_isCycleState₂_of_zero rfl rfl⟩, sameSCC_refl subsetDFA ceFull⟩
  rw [reaches₂_iff]
  exact ⟨[1], by funext i; fin_cases i <;> rfl, by funext i; fin_cases i <;> rfl⟩

private theorem ceFull_mem_sccOf_q₂ : ceFull ∈ sccOf subsetDFA ceP ceR ceQ₂ := by
  have hw : HasWitnessR subsetDFA ceP ceR ceQ₂ := by
    refine ⟨subsetDFA_isCycleState₂_of_zero rfl rfl,
      (subsetDFA_reaches_iff _ _).mpr (by decide), ceQ,
      subsetDFA_isCycleState₂_of_zero rfl rfl,
      (subsetDFA_reaches_iff _ _).mpr (by decide),
      (subsetDFA_reaches_iff _ _).mpr (by decide)⟩
  refine ⟨hw, ceFull, ⟨?_, (subsetDFA_reaches_iff _ _).mpr (by decide),
    subsetDFA_isCycleState₂_of_zero rfl rfl⟩, sameSCC_refl subsetDFA ceFull⟩
  rw [reaches₂_iff]
  exact ⟨[2], by funext i; fin_cases i <;> rfl, by funext i; fin_cases i <;> rfl⟩

/-- **Refutation of Corollary 1 (`main.tex:755-763`)**:
In the 16-state minimal, trim, complete, identity-letter-free, `1`-threshold `1`-testable DFA
`subsetDFA`, there exist pairwise-distinct states `p, q, r, r₁, r₂` (and partners `q₁, q₂`) such
that:
* `(q, r)`, `(p, r₁)`, `(p, r₂)`, `(q₁, r₁)`, and `(q₂, r₂)` are cycle states of `Γ²`;
* `p ∈ P(q, r)`;
* `(q, r) ⪰ (q₁, r₁)` and `(q, r) ⪰ (q₂, r₂)` via nonempty words;
* both `SCC(p, q, r₁)` and `SCC(p, q, r₂)` are nonempty;
* yet `SCC(p, q, r₁) ≠ SCC(p, q, r₂)`. -/
theorem refutation_corollary16 :
    IsMinimal subsetDFA ∧
    (∀ S, ∃ q ∈ subsetDFA.accept, Reaches subsetDFA S q) ∧
    (∀ a, ∃ S, subsetDFA.tr S a ≠ S) ∧
    IsThresholdTestable 1 1 (Acceptor.language subsetDFA) ∧
    IsLocallyThresholdTestableDA subsetDFA ∧
    SatisfiesTrahtmanConditions subsetDFA ∧
    IsCycleState₂ subsetDFA (ceQ, ceR) ∧
    ceP ∈ setP subsetDFA ceQ ceR ∧
    IsCycleState₂ subsetDFA (ceP, ceR₁) ∧
    IsCycleState₂ subsetDFA (ceP, ceR₂) ∧
    IsCycleState₂ subsetDFA (ceQ₁, ceR₁) ∧
    IsCycleState₂ subsetDFA (ceQ₂, ceR₂) ∧
    (∃ w : List (Fin 4), w ≠ [] ∧ subsetDFA.mtr ceQ w = ceQ₁ ∧ subsetDFA.mtr ceR w = ceR₁) ∧
    (∃ w : List (Fin 4), w ≠ [] ∧ subsetDFA.mtr ceQ w = ceQ₂ ∧ subsetDFA.mtr ceR w = ceR₂) ∧
    ([ceP, ceQ, ceR, ceR₁, ceR₂] : List (Fin 4 → Bool)).Nodup ∧
    (sccOf subsetDFA ceP ceQ ceR₁).Nonempty ∧
    (sccOf subsetDFA ceP ceQ ceR₂).Nonempty ∧
    sccOf subsetDFA ceP ceQ ceR₁ ≠ sccOf subsetDFA ceP ceQ ceR₂ := by
  refine ⟨subsetDFA_isMinimal, subsetDFA_isTrim, subsetDFA_noIdentityLetter,
    subsetDFA_isThresholdTestable, subsetDFA_isLTT, subsetDFA_satisfiesTrahtmanConditions,
    subsetDFA_isCycleState₂_of_zero rfl rfl,
    ⟨⟨[0], List.cons_ne_nil _ _, by funext i; fin_cases i <;> rfl⟩,
      (subsetDFA_reaches_iff _ _).mpr (by decide),
      (subsetDFA_reaches_iff _ _).mpr (by decide)⟩,
    subsetDFA_isCycleState₂_of_zero rfl rfl,
    subsetDFA_isCycleState₂_of_zero rfl rfl,
    subsetDFA_isCycleState₂_of_zero rfl rfl,
    subsetDFA_isCycleState₂_of_zero rfl rfl,
    ⟨[1], List.cons_ne_nil _ _, by funext i; fin_cases i <;> rfl,
      by funext i; fin_cases i <;> rfl⟩,
    ⟨[3], List.cons_ne_nil _ _, by funext i; fin_cases i <;> rfl,
      by funext i; fin_cases i <;> rfl⟩,
    by decide,
    ⟨ceR₁, ceR₁_mem_sccOf_r₁⟩,
    ⟨ceFull, ceFull_mem_sccOf_r₂⟩,
    fun heq => ceFull_notMem_sccOf_r₁ (heq ▸ ceFull_mem_sccOf_r₂)⟩

/-- Explicit universal negation of Corollary 1 (`main.tex:755-763`) under all standing
and local hypotheses (even restricted to minimal, trim, complete, identity-letter-free,
`1`-threshold `1`-testable finite DFAs). -/
theorem not_corollary16_universal :
    ¬ (∀ {σ α : Type} [Finite σ] [Finite α] (A : DA.FinAcc σ α),
        IsMinimal A →
        (∀ S, ∃ q ∈ A.accept, Reaches A S q) →
        (∀ a, ∃ S, A.tr S a ≠ S) →
        IsThresholdTestable 1 1 (Acceptor.language A) →
        ∀ p q r q₁ r₁ q₂ r₂ : σ,
          IsCycleState₂ A (q, r) →
          p ∈ setP A q r →
          IsCycleState₂ A (p, r₁) →
          IsCycleState₂ A (p, r₂) →
          IsCycleState₂ A (q₁, r₁) →
          IsCycleState₂ A (q₂, r₂) →
          Reaches₂ A (q, r) (q₁, r₁) →
          Reaches₂ A (q, r) (q₂, r₂) →
          (sccOf A p q r₁).Nonempty →
          (sccOf A p q r₂).Nonempty →
          sccOf A p q r₁ = sccOf A p q r₂) := by
  intro hall
  have h := refutation_corollary16
  obtain ⟨w₁, _, hw1q, hw1r⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨w₂, _, hw2q, hw2r⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have heq := hall subsetDFA subsetDFA_isMinimal subsetDFA_isTrim subsetDFA_noIdentityLetter
    subsetDFA_isThresholdTestable ceP ceQ ceR ceQ₁ ceR₁ ceQ₂ ceR₂
    h.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.2.2.2.2.1
    ((reaches₂_iff subsetDFA ceQ ceR ceQ₁ ceR₁).mpr ⟨w₁, hw1q, hw1r⟩)
    ((reaches₂_iff subsetDFA ceQ ceR ceQ₂ ceR₂).mpr ⟨w₂, hw2q, hw2r⟩)
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 heq

/-- **Refutation of Section 4 Step 4b (`main.tex:834-854`)**:
Comparing `SCC(p, q, r₁)` against `SCC(p, r, q₂)` independently of whether `(q₂, r₁)` is jointly
reached from `(q, r)` (as Section 4 Step 4b does via Corollary 1) yields unequal nonempty
SCCs on the locally threshold testable minimal DFA `subsetDFA`, causing the algorithm of Section 4
to falsely reject `subsetDFA`. -/
theorem refutation_section4_step4b :
    IsMinimal subsetDFA ∧
    IsLocallyThresholdTestableDA subsetDFA ∧
    IsCycleState₂ subsetDFA (ceQ, ceR) ∧
    ceP ∈ setP subsetDFA ceQ ceR ∧
    IsCycleState₂ subsetDFA (ceP, ceR₁) ∧
    IsCycleState₂ subsetDFA (ceP, ceQ₂) ∧
    Reaches₂ subsetDFA (ceQ, ceR) (ceQ₁, ceR₁) ∧
    Reaches₂ subsetDFA (ceQ, ceR) (ceQ₂, ceR₂) ∧
    (sccOf subsetDFA ceP ceQ ceR₁).Nonempty ∧
    (sccOf subsetDFA ceP ceR ceQ₂).Nonempty ∧
    sccOf subsetDFA ceP ceQ ceR₁ ≠ sccOf subsetDFA ceP ceR ceQ₂ := by
  refine ⟨subsetDFA_isMinimal, subsetDFA_isLTT,
    subsetDFA_isCycleState₂_of_zero rfl rfl,
    ⟨⟨[0], List.cons_ne_nil _ _, by funext i; fin_cases i <;> rfl⟩,
      (subsetDFA_reaches_iff _ _).mpr (by decide),
      (subsetDFA_reaches_iff _ _).mpr (by decide)⟩,
    subsetDFA_isCycleState₂_of_zero rfl rfl,
    subsetDFA_isCycleState₂_of_zero rfl rfl,
    (reaches₂_iff subsetDFA ceQ ceR ceQ₁ ceR₁).mpr
      ⟨[1], by funext i; fin_cases i <;> rfl, by funext i; fin_cases i <;> rfl⟩,
    (reaches₂_iff subsetDFA ceQ ceR ceQ₂ ceR₂).mpr
      ⟨[3], by funext i; fin_cases i <;> rfl, by funext i; fin_cases i <;> rfl⟩,
    ⟨ceR₁, ceR₁_mem_sccOf_r₁⟩,
    ⟨ceFull, ceFull_mem_sccOf_q₂⟩,
    fun heq => ceFull_notMem_sccOf_r₁ (heq ▸ ceFull_mem_sccOf_q₂)⟩

end SubsetDFA

/-! ### Counterexample to the Literal Prose of Lemma 5 (`main.tex:389-398`) -/

section Lemma7Counterexample

/-- **Counterexample to the literal prose of Lemma 5 (`main.tex:389-398`)**:
Without the diagram/proof hypotheses `(p, r_i) ⪰ (q, t_i)` and `IsCycleState₂ (q, t_i)` (restored
in `lemma7_repaired`), the conclusion `t₁ ∼ t₂` fails even on the minimal, trim, `1`-threshold
`1`-testable DFA `subsetDFA` (`p = q = r = r₁ = r₂ = {0}`, `t₁ = {0, 1}`, `t₂ = {0, 2}`). -/
theorem counterexample_lemma7_literal :
    IsMinimal subsetDFA ∧
    IsLocallyThresholdTestableDA subsetDFA ∧
    IsCycleState₂ subsetDFA (ceP, ceP) ∧
    SameSCC subsetDFA ceP ceP ∧
    Reaches subsetDFA ceP ceQ ∧
    Reaches subsetDFA ceP ceR ∧
    Reaches subsetDFA ceP ceP ∧
    IsCycleState₂ subsetDFA (ceP, ceP) ∧
    ¬ SameSCC subsetDFA ceQ ceR := by
  refine ⟨subsetDFA_isMinimal, subsetDFA_isLTT,
    subsetDFA_isCycleState₂_of_zero rfl rfl,
    sameSCC_refl subsetDFA ceP,
    (subsetDFA_reaches_iff _ _).mpr (by decide),
    (subsetDFA_reaches_iff _ _).mpr (by decide),
    reaches_refl subsetDFA ceP,
    subsetDFA_isCycleState₂_of_zero rfl rfl,
    fun hsim => by
      have hEq : ceQ = ceR := (subsetDFA_sameSCC_iff ceQ ceR).mp hsim
      have := congrFun hEq 1
      exact absurd this (by decide)⟩

end Lemma7Counterexample

/-! ### Counterexample Showing Minimality Is Essential for Lemma 1 and Theorem 2 (`→`) -/

section NonMinimalCounterexample

/-- Two-state toggle DFA accepting `⊤` (all words over `Unit`): locally threshold testable, but
not minimal, and violating Condition 1 (Lemma 1). -/
@[expose] def toggleDFA : DA.FinAcc Bool Unit where
  tr b _ := !b
  start := false
  accept := Set.univ

theorem toggleDFA_isLTT : IsLocallyThresholdTestableDA toggleDFA := by
  refine ⟨0, 1, Nat.one_pos, fun u v _ _ _ => ?_⟩
  change toggleDFA.mtr toggleDFA.start u ∈ toggleDFA.accept ↔
    toggleDFA.mtr toggleDFA.start v ∈ toggleDFA.accept
  simp [toggleDFA]

/-- **Counterexample to Lemma 1 and Theorem 2 (`→`) without minimality**:
`toggleDFA` is a complete finite DFA accepting `⊤` (hence locally threshold testable), yet
`(false, true)` is a cycle state of `Γ²` with `false ∼ true` and `false ≠ true`, violating
Condition 1 and Theorem 2 (`→`). -/
theorem counterexample_nonminimal_lemma2 :
    IsLocallyThresholdTestableDA toggleDFA ∧
    IsCycleState₂ toggleDFA (false, true) ∧
    SameSCC toggleDFA false true ∧
    (false : Bool) ≠ true ∧
    ¬ Condition1 toggleDFA ∧
    ¬ SatisfiesTrahtmanConditions toggleDFA := by
  have hcyc : IsCycleState₂ toggleDFA (false, true) := by
    rw [isCycleState₂_iff]
    exact ⟨[(), ()], List.cons_ne_nil _ _, rfl, rfl⟩
  have hsim : SameSCC toggleDFA false true :=
    ⟨⟨[()], rfl⟩, ⟨[()], rfl⟩⟩
  have hnc1 : ¬ Condition1 toggleDFA := fun hc1 =>
    Bool.false_ne_true (hc1 false true hcyc hsim)
  exact ⟨toggleDFA_isLTT, hcyc, hsim, Bool.false_ne_true, hnc1, fun h => hnc1 h.1⟩

end NonMinimalCounterexample

/-! ### Non-Degenerate Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Minimal 2-state parity DFA over `Unit` accepting odd-length words: a non-LTT minimal DFA
witnessing the negative side of Theorem 2 and Theorem 1. -/
@[expose] def parityDFA : DA.FinAcc Bool Unit where
  tr b _ := !b
  start := false
  accept := {true}

theorem parityDFA_isMinimal : IsMinimal parityDFA := by
  refine ⟨fun q => ?_, fun p q h => ?_⟩
  · cases q
    · exact ⟨[], rfl⟩
    · exact ⟨[()], rfl⟩
  · have h0 := h []
    change (p ∈ ({true} : Set Bool)) ↔ (q ∈ ({true} : Set Bool)) at h0
    cases p <;> cases q <;> simp at h0 ⊢

/-- `parityDFA` violates Condition 1 and is therefore NOT locally threshold testable. -/
theorem parityDFA_not_ltt :
    IsMinimal parityDFA ∧
    ¬ Condition1 parityDFA ∧
    ¬ SatisfiesTrahtmanConditions parityDFA ∧
    ¬ IsLocallyThresholdTestableDA parityDFA := by
  have hcyc : IsCycleState₂ parityDFA (false, true) := by
    rw [isCycleState₂_iff]
    exact ⟨[(), ()], List.cons_ne_nil _ _, rfl, rfl⟩
  have hsim : SameSCC parityDFA false true := ⟨⟨[()], rfl⟩, ⟨[()], rfl⟩⟩
  have hnc1 : ¬ Condition1 parityDFA := fun hc1 => Bool.false_ne_true (hc1 false true hcyc hsim)
  have hnt : ¬ SatisfiesTrahtmanConditions parityDFA := fun h => hnc1 h.1
  have hnltt : ¬ IsLocallyThresholdTestableDA parityDFA :=
    fun hltt => hnt ((theorem14_of_minimal parityDFA parityDFA_isMinimal).mp hltt)
  exact ⟨parityDFA_isMinimal, hnc1, hnt, hnltt⟩

/-- Positive and negative non-degenerate witnesses for Theorem 2, Theorem 1, and the computable
decision procedure `decideTrahtmanConditions`:
* `subsetDFA` is a 16-state minimal DFA accepting a proper nonempty language (`[] ∉ L`,
  `[0, 1, 2, 3] ∈ L`), satisfying Theorem 2 Conditions 1–4 and `IsLocallyThresholdTestableDA`;
* `parityDFA` is a 2-state minimal DFA accepting odd-length words, failing Theorem 2 and
  `decideTrahtmanConditions`. -/
theorem witnesses_theorem14_nonvacuous :
    (IsMinimal subsetDFA ∧
      ([] ∉ Acceptor.language subsetDFA) ∧
      ([0, 1, 2, 3] ∈ Acceptor.language subsetDFA) ∧
      IsLocallyThresholdTestableDA subsetDFA ∧
      SatisfiesTrahtmanConditions subsetDFA) ∧
    (IsMinimal parityDFA ∧
      ¬ IsLocallyThresholdTestableDA parityDFA ∧
      decideTrahtmanConditions parityDFA [false, true] [()] = false) := by
  have hdec_false : decideTrahtmanConditions parityDFA [false, true] [()] = false := by
    by_contra hne
    have htrue : decideTrahtmanConditions parityDFA [false, true] [()] = true :=
      Bool.eq_true_of_not_eq_false hne
    have hsat := (decideTrahtmanConditions_eq_true_iff parityDFA [false, true] [()]
      (fun b => by cases b <;> simp) (fun u => by cases u; simp)).mp htrue
    exact parityDFA_not_ltt.2.2.1 hsat
  refine ⟨⟨subsetDFA_isMinimal, ?_, ?_, subsetDFA_isLTT, subsetDFA_satisfiesTrahtmanConditions⟩,
    ⟨parityDFA_isMinimal, parityDFA_not_ltt.2.2.2, hdec_false⟩⟩
  · rw [subsetDFA_language]; intro h; exact List.not_mem_nil (h 0)
  · rw [subsetDFA_language]; intro i; fin_cases i <;> decide

/-- Non-degenerate joint non-vacuity witness for Lemma 7 (`lemma15_of_ltt_minimal`) with
`r₁ ≠ r₂` in `subsetDFA`: `p = {0}`, `q = {0, 1}`, `r = {0}`, `r₁ = {0}`, `r₂ = {0, 1}` with
common partner `q₁ = {0, 1}`. -/
theorem witness_lemma15_nonvacuous :
    IsMinimal subsetDFA ∧
    IsLocallyThresholdTestableDA subsetDFA ∧
    IsCycleState₂ subsetDFA (ceQ, ceP) ∧
    ceP ∈ setP subsetDFA ceQ ceP ∧
    rhoRel subsetDFA ceP ceQ ceP ceP ceQ ∧
    ceP ≠ ceQ ∧
    sccOf subsetDFA ceP ceQ ceP = sccOf subsetDFA ceP ceQ ceQ := by
  have hcyc_qp : IsCycleState₂ subsetDFA (ceQ, ceP) := subsetDFA_isCycleState₂_of_zero rfl rfl
  have hp : ceP ∈ setP subsetDFA ceQ ceP :=
    ⟨⟨[0], List.cons_ne_nil _ _, by funext i; fin_cases i <;> rfl⟩,
      (subsetDFA_reaches_iff _ _).mpr (by decide),
      reaches_refl subsetDFA ceP⟩
  have hrho : rhoRel subsetDFA ceP ceQ ceP ceP ceQ := by
    refine ⟨subsetDFA_isCycleState₂_of_zero rfl rfl, subsetDFA_isCycleState₂_of_zero rfl rfl,
      ceQ, ?_, ?_⟩
    · rw [reaches₂_iff]
      exact ⟨[], rfl, rfl⟩
    · rw [reaches₂_iff]
      exact ⟨[1], by funext i; fin_cases i <;> rfl, by funext i; fin_cases i <;> rfl⟩
  have hne : ceP ≠ ceQ := fun h => absurd (congrFun h 1) (by decide)
  exact ⟨subsetDFA_isMinimal, subsetDFA_isLTT, hcyc_qp, hp, hrho, hne,
    lemma15_of_ltt_minimal subsetDFA_isMinimal subsetDFA_isLTT hcyc_qp hp hrho⟩

/-- Non-degenerate 2-state partial DFA whose sink completion (3 states) is minimal and locally
threshold testable, witnessing `theorem14_sinkCompletion`. -/
@[expose] def twoStatePartial : PartialDA Bool Bool where
  step
    | false, true => some true
    | true, true => some true
    | _, false => none
  start := false
  accept := {true}

theorem witness_sinkCompletion_nonvacuous :
    IsMinimal (completeWithSink twoStatePartial) ∧
    IsLocallyThresholdTestable (PartialDA.language twoStatePartial) ∧
    SatisfiesTrahtmanConditions (completeWithSink twoStatePartial) := by
  have hmin : IsMinimal (completeWithSink twoStatePartial) := by
    refine ⟨fun q => ?_, fun p q h => ?_⟩
    · rcases q with _ | b
      · exact ⟨[false], rfl⟩
      · cases b
        · exact ⟨[], rfl⟩
        · exact ⟨[true], rfl⟩
    · have h0 := h []
      have h1 := h [true]
      have hacc : ∀ x : Option Bool,
          x ∈ (completeWithSink twoStatePartial).accept ↔ x = some true := by
        intro x
        rw [completeWithSink_mem_accept_iff]
        simp [twoStatePartial, eq_comm]
      rcases p with _ | bp <;> rcases q with _ | bq
      · rfl
      · cases bq
        · change (completeWithSink twoStatePartial).tr none true ∈ _ ↔
            (completeWithSink twoStatePartial).tr (some false) true ∈ _ at h1
          rw [completeWithSink_tr_none, completeWithSink_tr_some, hacc, hacc] at h1
          simp [twoStatePartial] at h1
        · change none ∈ _ ↔ some true ∈ _ at h0
          simp [hacc] at h0
      · cases bp
        · change (completeWithSink twoStatePartial).tr (some false) true ∈ _ ↔
            (completeWithSink twoStatePartial).tr none true ∈ _ at h1
          rw [completeWithSink_tr_some, completeWithSink_tr_none, hacc, hacc] at h1
          simp [twoStatePartial] at h1
        · change some true ∈ _ ↔ none ∈ _ at h0
          simp [hacc] at h0
      · cases bp <;> cases bq
        · rfl
        · change some false ∈ _ ↔ some true ∈ _ at h0
          simp [hacc] at h0
        · change some true ∈ _ ↔ some false ∈ _ at h0
          simp [hacc] at h0
        · rfl
  have hltt : IsLocallyThresholdTestable (PartialDA.language twoStatePartial) := by
    rw [← completeWithSink_language twoStatePartial]
    have hacc_iff : ∀ x : Option Bool,
        x ∈ (completeWithSink twoStatePartial).accept ↔ x = some true := by
      intro x
      rw [completeWithSink_mem_accept_iff]
      simp [twoStatePartial, eq_comm]
    have hlang : ∀ w : List Bool,
        w ∈ Acceptor.language (completeWithSink twoStatePartial) ↔
        w ≠ [] ∧ ∀ b ∈ w, b = true := by
      intro w
      change (completeWithSink twoStatePartial).mtr (some false) w ∈
        (completeWithSink twoStatePartial).accept ↔ _
      rw [hacc_iff]
      cases w with
      | nil =>
        change some false = some true ↔ _
        simp
      | cons a rest =>
        cases a
        · simp only [ne_eq, List.cons_ne_nil, not_false_eq_true, true_and]
          have hnone : ∀ u : List Bool,
              (completeWithSink twoStatePartial).mtr none u = none := by
            intro u
            induction u with
            | nil => rfl
            | cons _ _ ih => exact ih
          change (completeWithSink twoStatePartial).mtr none rest = some true ↔ _
          rw [hnone rest]
          constructor
          · intro h; exact absurd h (by decide)
          · intro h; exact absurd (h false (List.mem_cons_self ..)) (by decide)
        · simp only [ne_eq, List.cons_ne_nil, not_false_eq_true, true_and]
          have htrue : ∀ u : List Bool,
              (completeWithSink twoStatePartial).mtr (some true) u = some true ↔
              ∀ b ∈ u, b = true := by
            intro u
            induction u with
            | nil =>
              change some true = some true ↔ _
              simp
            | cons x xs ih =>
              cases x
              · have hnone : ∀ v : List Bool,
                    (completeWithSink twoStatePartial).mtr none v = none := by
                  intro v
                  induction v with
                  | nil => rfl
                  | cons _ _ ihv => exact ihv
                change (completeWithSink twoStatePartial).mtr none xs = some true ↔ _
                rw [hnone xs]
                constructor
                · intro h; exact absurd h (by decide)
                · intro h; exact absurd (h false (List.mem_cons_self ..)) (by decide)
              · change (completeWithSink twoStatePartial).mtr (some true) xs = some true ↔ _
                rw [ih]
                simp
          change (completeWithSink twoStatePartial).mtr (some true) rest = some true ↔ _
          rw [htrue rest]
          simp
    refine ⟨1, 1, Nat.one_pos, fun u v hu hv heq => ?_⟩
    rw [hlang u, hlang v]
    have hmin_uv := factorsAtLeast_eq_iff_min_eq.mp heq.2.2
    have hfalse_iff : ∀ w : List Bool,
        (∀ b ∈ w, b = true) ↔ factorOccurrences [false] w = 0 := by
      intro w
      rw [factorOccurrences_eq_ncard]
      constructor
      · intro hall
        have hemp : factorOccSet [false] w = ∅ := by
          ext k
          simp only [mem_factorOccSet_iff, List.length_singleton, Set.mem_empty_iff_false,
            iff_false]
          rintro ⟨hk, htake⟩
          have hget : w[k]'(by omega) = false := by
            have := congrArg (fun l => l[0]?) htake
            simp only [List.getElem?_take_of_lt (by omega : 0 < 1), List.getElem?_drop,
              Nat.add_zero, List.getElem?_eq_getElem (by omega : k < w.length),
              List.getElem?_cons_zero] at this
            exact Option.some.inj this
          have := hall false (hget ▸ List.getElem_mem (by omega))
          exact absurd this (by decide)
        rw [hemp, Set.ncard_empty]
      · intro h0 b hb
        cases b
        · exfalso
          obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hb
          have hmem : k ∈ factorOccSet [false] w := by
            simp only [mem_factorOccSet_iff, List.length_singleton]
            refine ⟨by omega, ?_⟩
            apply List.ext_getElem
            · simp; omega
            · intro j hj1 hj2
              simp only [List.length_singleton] at hj2
              have hj0 : j = 0 := by omega
              subst hj0
              simpa using hget
          have hpos : 0 < (factorOccSet [false] w).ncard :=
            (Set.ncard_pos (factorOccSet_finite [false] w)).mpr ⟨k, hmem⟩
          omega
        · rfl
    have hm := hmin_uv [false] rfl
    simp only [hfalse_iff]
    exact ⟨fun ⟨_, h⟩ => ⟨hv, by omega⟩, fun ⟨_, h⟩ => ⟨hu, by omega⟩⟩
  exact ⟨hmin, hltt, (theorem14_sinkCompletion twoStatePartial hmin).mp hltt⟩

end NonVacuityWitnesses

end Papers.arxiv_2011_06262
