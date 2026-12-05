module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikołaj Bojańczyk, Edon Kelmendi, Rafał
   Stefański, Georg Zetzsche, "Extensions of $\omega$-Regular Languages", arXiv:2002.09393,
   https://arxiv.org/abs/2002.09393. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2002_09393.MarkedLoopFormula
import Papers.arxiv_2002_09393.RowMatch

/-!
# Soundness of `markedLoopFormula` (BPT 2016 Lemma 3.2)

This module proves soundness of `markedLoopFormula e M`: any padded `ω`-word
`u : ωSequence (Option (Option α))` satisfying `markedLoopFormula e M` erases under
`homLeOmega Option.toList` to an element `u₀ = w ++ω (# v₀)^ω` of `markedLoopRep L`, where
`M` accepts `[tm0Hdr0, tm0Hdr1] ++ v₀.flatMap (tm0LetterBlock e)` via a valid `2 × 2` computation
grid.

## Main results

* `Papers.arxiv_2002_09393.isRightChain_append`: concatenation of `.right`-cell chains.
* `Papers.arxiv_2002_09393.homLeOmega_optionToList_eq_of_blocks`: erasing a padded `ω`-word
  whose `#`-blocks stabilize to `v_block` yields `(u.take (f N₀)).reduceOption ++ω v_block^ω`.
* `Papers.arxiv_2002_09393.extract_reduceOption_eq_of_sliceFinset`: identifies
  `(u.extract a b).reduceOption` with the label list of `sliceFinset {i | u i ≠ none} a b`.
* `Papers.arxiv_2002_09393.soundness_markedLoopFormula`: soundness of `markedLoopFormula`.
-/

public section

namespace Papers.arxiv_2002_09393

open Cslib Turing

/-! ### Helper lemmas for chains, block erasure, and slice extraction -/

private theorem orderEmbOfFin_eq_cast {S₁ S₂ : Finset ℕ} (hS : S₁ = S₂) {m₁ m₂ : ℕ}
    (hm₁ : S₁.card = m₁) (hm₂ : S₂.card = m₂) (hmn : m₁ = m₂) (i : Fin m₁) :
    S₁.orderEmbOfFin hm₁ i = S₂.orderEmbOfFin hm₂ (i.cast hmn) := by
  subst hS; subst hmn; rfl

private theorem not_hasUnbCountBetween_of_slice_bdd {A B : Set ℕ} {M : ℕ}
    (h : ∀ g₁ g₂, ConsecIn B g₁ g₂ → (sliceFinset A g₁ g₂).card ≤ M) :
    ¬ HasUnbCountBetween A B := by
  classical
  simp only [hasUnbCountBetween_iff, Classical.not_forall, not_exists, not_and, not_le]
  intro _
  refine ⟨M + 1, fun g₁ g₂ hcon ↦ ?_⟩
  have hle : ((Finset.Ioo g₁ g₂).filter
      (fun z ↦ @decide (z ∈ A) (Classical.propDecidable _))).card ≤
      (sliceFinset A g₁ g₂).card := by
    refine Finset.card_le_card fun z hz ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_Ioo, decide_eq_true_eq] at hz
    exact mem_sliceFinset_iff.2 ⟨le_of_lt hz.1.1, hz.1.2, hz.2⟩
  have := h g₁ g₂ hcon
  omega

/-- Concatenation of two consecutive `IsRightChain` segments. -/
theorem isRightChain_append {Γ Λ : Type} {C : Set ℕ} {lbl : TMGridSym Γ Λ → Set ℕ}
    {x y z : ℕ} {l₁ l₂ : List Γ}
    (h₁ : IsRightChain C lbl x y l₁) (h₂ : IsRightChain C lbl y z l₂) :
    IsRightChain C lbl x z (l₁ ++ l₂) := by
  induction l₁ generalizing x with
  | nil =>
    rw [isRightChain_nil] at h₁
    simpa [h₁] using h₂
  | cons a rest ih =>
    rw [isRightChain_cons] at h₁
    obtain ⟨x', hcon, hlbl, hrest⟩ := h₁
    rw [List.cons_append, isRightChain_cons]
    exact ⟨x', hcon, hlbl, ih hrest⟩

/-- Prefix concatenation of `Option.toList ∘ u` equals `(u.take M).reduceOption`. -/
theorem prefixConcat_optionToList {β : Type*} (u : ωSequence (Option β)) (M : ℕ) :
    prefixConcat (fun n ↦ Option.toList (u n)) M = (u.take M).reduceOption := by
  have htake_succ : ∀ (s : ωSequence (Option β)) (m : ℕ),
      s.take (m + 1) = s.take m ++ [s m] := by
    intro s m
    induction m generalizing s with
    | zero => simp [ωSequence.take]
    | succ m ih =>
      simp only [ωSequence.take, List.cons_append]
      congr 1; exact ih s.tail
  induction M with
  | zero => simp [ωSequence.take]
  | succ M ih =>
    rw [prefixConcat_succ, ih, htake_succ u M, List.reduceOption_append]
    cases u M <;> simp

/-- Splitting `u.take b` at an intermediate index `a ≤ b`. -/
theorem take_eq_take_append_extract {β : Type*} (u : ωSequence β) {a b : ℕ} (hab : a ≤ b) :
    u.take b = u.take a ++ u.extract a b := by
  apply List.ext_getElem
  · simp [ωSequence.extract]; omega
  · intro j hj1 hj2
    by_cases hja : j < a
    · rw [List.getElem_append_left (by simpa using hja)]
      simp
    · push Not at hja
      rw [List.getElem_append_right (by simpa using hja)]
      simp [ωSequence.extract, Nat.add_sub_of_le hja]

/-- If `u : ωSequence (Option β)` has a strictly monotone sequence `f` of cutpoints such that every
block `(u.extract (f n) (f (n + 1))).reduceOption` for `n ≥ N₀` equals a fixed nonempty list
`v_block`, then `homLeOmega Option.toList (.inf u)` equals
`.inf ((u.take (f N₀)).reduceOption ++ω t)` where `concatSeq (fun _ ↦ v_block) = .inf t`. -/
theorem homLeOmega_optionToList_eq_of_blocks {β : Type*} (u : ωSequence (Option β))
    {f : ℕ → ℕ} (hf : StrictMono f) {N₀ : ℕ} {v_block : List β} (hv_ne : v_block ≠ [])
    (hblk : ∀ n ≥ N₀, (u.extract (f n) (f (n + 1))).reduceOption = v_block) :
    ∃ t : ωSequence β, concatSeq (fun _ ↦ v_block) = .inf t ∧
      homLeOmega Option.toList (.inf u) = .inf ((u.take (f N₀)).reduceOption ++ω t) := by
  have hinf_blk : HasInfNonempty (fun _ ↦ v_block) :=
    (hasInfNonempty_iff_frequently _).2 (Filter.frequently_atTop.2 fun k ↦ ⟨k, le_rfl, hv_ne⟩)
  obtain ⟨t, ht⟩ := exists_concatSeq_eq_inf hinf_blk
  refine ⟨t, ht, ?_⟩
  rw [homLeOmega_inf, concatSeq_eq_inf_iff]
  have htake_blk : ∀ m : ℕ,
      (u.take (f (N₀ + m))).reduceOption =
        (u.take (f N₀)).reduceOption ++ prefixConcat (fun _ ↦ v_block) m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hle : f (N₀ + m) ≤ f (N₀ + m + 1) := le_of_lt (hf (Nat.lt_succ_self _))
      rw [show N₀ + (m + 1) = N₀ + m + 1 by omega, take_eq_take_append_extract u hle,
        List.reduceOption_append, ih, hblk (N₀ + m) (Nat.le_add_right _ _),
        prefixConcat_succ, List.append_assoc]
  have hinf_u : HasInfNonempty (fun n ↦ Option.toList (u n)) := by
    rw [hasInfNonempty_iff_frequently, Filter.frequently_atTop]
    intro k
    have hk_le : k ≤ f (N₀ + k) := le_trans (Nat.le_add_left k N₀) (hf.id_le (N₀ + k))
    have hne : (u.extract (f (N₀ + k)) (f (N₀ + k + 1))).reduceOption ≠ [] := by
      rw [hblk (N₀ + k) (Nat.le_add_right _ _)]; exact hv_ne
    obtain ⟨b, hb⟩ : ∃ b, b ∈ (u.extract (f (N₀ + k)) (f (N₀ + k + 1))).reduceOption := by
      cases h : (u.extract (f (N₀ + k)) (f (N₀ + k + 1))).reduceOption with
      | nil => exact absurd h hne
      | cons b _ => exact ⟨b, List.mem_cons_self⟩
    have hmem := List.reduceOption_mem_iff.1 hb
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
    have hget' : u (f (N₀ + k) + j) = some b := by simpa [ωSequence.extract] using hget
    exact ⟨f (N₀ + k) + j, by omega, by simp [hget']⟩
  refine ⟨hinf_u, fun M i hi ↦ ?_⟩
  have hM_le : M ≤ f (N₀ + M) := le_trans (Nat.le_add_left M N₀) (hf.id_le (N₀ + M))
  have hpref_sub : (u.take M).reduceOption <+: (u.take (f (N₀ + M))).reduceOption := by
    refine ⟨(u.extract M (f (N₀ + M))).reduceOption, ?_⟩
    rw [← List.reduceOption_append, ← take_eq_take_append_extract u hM_le]
  have hi_eq : (prefixConcat (fun n ↦ Option.toList (u n)) M)[i]'hi =
      ((u.take M).reduceOption)[i]'(by rwa [← prefixConcat_optionToList u M]) := by
    congr 1; exact prefixConcat_optionToList u M
  rw [hi_eq]
  have hi_big : i < ((u.take (f (N₀ + M))).reduceOption).length :=
    lt_of_lt_of_le (by rwa [← prefixConcat_optionToList u M]) hpref_sub.length_le
  rw [hpref_sub.getElem (by rwa [← prefixConcat_optionToList u M])]
  have hi_app : i < ((u.take (f N₀)).reduceOption ++ prefixConcat (fun _ ↦ v_block) M).length := by
    rwa [← htake_blk M]
  have hget_big : ((u.take (f (N₀ + M))).reduceOption)[i]'hi_big =
      ((u.take (f N₀)).reduceOption ++ prefixConcat (fun _ ↦ v_block) M)[i]'hi_app := by
    congr 1; exact htake_blk M
  rw [hget_big]
  have hht := (concatSeq_eq_inf_iff (w := fun _ ↦ v_block) (u := t)).1 ht
  by_cases hlt : i < ((u.take (f N₀)).reduceOption).length
  · rw [List.getElem_append_left hlt, ωSequence.get_append_left (h := hlt)]
  · push Not at hlt
    rw [List.getElem_append_right hlt, ωSequence.get_append_right' hlt]
    have hj : i - ((u.take (f N₀)).reduceOption).length <
        (prefixConcat (fun _ ↦ v_block) M).length := by
      rw [List.length_append] at hi_app; omega
    exact hht.2 M _ hj

/-- The `reduceOption` of `u.extract a b` equals the list of values of `u` along the sorted
`sliceFinset` of non-`none` positions in `[a, b)`. -/
theorem extract_reduceOption_eq_of_sliceFinset {β : Type*} [Inhabited β]
    (u : ωSequence (Option β)) {a b : ℕ} (hab : a ≤ b) :
    (u.extract a b).reduceOption =
      List.ofFn fun j : Fin (sliceFinset {i | u i ≠ none} a b).card ↦
        (u ((sliceFinset {i | u i ≠ none} a b).orderEmbOfFin rfl j)).getD default := by
  classical
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero =>
    have hS : sliceFinset {i | u i ≠ none} a (a + 0) = ∅ := by
      ext x; simp only [mem_sliceFinset_iff, Finset.notMem_empty, iff_false]; omega
    have hcard : (sliceFinset {i | u i ≠ none} a (a + 0)).card = 0 := by rw [hS]; rfl
    have hext0 : u.extract a (a + 0) = [] := by
      apply List.eq_nil_of_length_eq_zero; simp [ωSequence.extract]
    rw [hext0, List.reduceOption_nil]
    symm
    apply List.eq_nil_of_length_eq_zero
    rw [List.length_ofFn, hcard]
  | succ d ih =>
    have hext : u.extract a (a + (d + 1)) = u.extract a (a + d) ++ [u (a + d)] := by
      apply List.ext_getElem
      · simp [ωSequence.extract]
      · intro j hj1 hj2
        by_cases hjd : j < d
        · rw [List.getElem_append_left (by simp [ωSequence.extract]; omega)]
          simp [ωSequence.extract]
        · have hj_eq : j = d := by simp [ωSequence.extract] at hj1; omega
          subst hj_eq
          rw [List.getElem_append_right (by simp [ωSequence.extract])]
          simp [ωSequence.extract]
    rw [hext, List.reduceOption_append, ih (Nat.le_add_right a d)]
    cases hu : u (a + d) with
    | none =>
      have hS_eq : sliceFinset {i | u i ≠ none} a (a + (d + 1)) =
          sliceFinset {i | u i ≠ none} a (a + d) := by
        ext x
        simp only [mem_sliceFinset_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨h1, h2, hne⟩
          refine ⟨h1, ?_, hne⟩
          by_contra hge
          have hx : x = a + d := by omega
          subst hx; exact hne hu
        · rintro ⟨h1, h2, hne⟩; exact ⟨h1, by omega, hne⟩
      simp only [List.reduceOption_cons_of_none, List.reduceOption_nil, List.append_nil]
      apply List.ext_getElem
      · simp [hS_eq]
      · intro j hj1 hj2
        simp only [List.getElem_ofFn]
        congr 2
        have hcast : ∀ {S₁ S₂ : Finset ℕ} (hS : S₁ = S₂) (k : ℕ) (hk1 : k < S₁.card)
            (hk2 : k < S₂.card),
            S₁.orderEmbOfFin rfl ⟨k, hk1⟩ = S₂.orderEmbOfFin rfl ⟨k, hk2⟩ := by
          intro S₁ S₂ hS k hk1 hk2; subst hS; rfl
        exact hcast hS_eq.symm j _ _
    | some x =>
      let S := sliceFinset {i | u i ≠ none} a (a + d)
      let S' := sliceFinset {i | u i ≠ none} a (a + (d + 1))
      have hnotmem : a + d ∉ S := by
        intro hm; have := (mem_sliceFinset_iff.1 hm).2.1; omega
      have hS'_eq : S' = insert (a + d) S := by
        ext z
        simp only [S', S, mem_sliceFinset_iff, Finset.mem_insert, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨h1, h2, hne⟩
          by_cases hzd : z = a + d
          · left; exact hzd
          · right; exact ⟨h1, by omega, hne⟩
        · rintro (rfl | ⟨h1, h2, hne⟩)
          · exact ⟨by omega, by omega, by simp [hu]⟩
          · exact ⟨h1, by omega, hne⟩
      have hcard' : S'.card = S.card + 1 := by
        rw [hS'_eq, Finset.card_insert_of_notMem hnotmem]
      have hmax : ∀ z ∈ S, z < a + d := fun z hz ↦ (mem_sliceFinset_iff.1 hz).2.1
      have hemb_lt : ∀ (j : ℕ) (hj : j < S.card),
          S'.orderEmbOfFin rfl ⟨j, by omega⟩ = S.orderEmbOfFin rfl ⟨j, hj⟩ := by
        intro j hj
        have hlt_all : ∀ k : Fin S.card, (S.orderEmbOfFin rfl k : ℕ) < a + d := fun k ↦
          hmax _ (S.orderEmbOfFin_mem rfl k)
        let f_emb : Fin S'.card ↪o ℕ :=
          OrderEmbedding.ofStrictMono
            (fun i : Fin S'.card ↦
              if hi : i.1 < S.card then S.orderEmbOfFin rfl ⟨i.1, hi⟩ else a + d)
            (fun i₁ i₂ hlt ↦ by
              by_cases h2 : i₂.1 < S.card
              · have h1 : i₁.1 < S.card := lt_trans hlt h2
                simp only [h1, h2, ↓reduceDIte]
                exact (S.orderEmbOfFin rfl).strictMono (show (⟨i₁.1, h1⟩ : Fin S.card) < ⟨i₂.1, h2⟩
                  from hlt)
              · have h1 : i₁.1 < S.card := by have := i₂.2; change i₁.1 < i₂.1 at hlt; omega
                simp only [h1, h2, ↓reduceDIte]
                exact hlt_all ⟨i₁.1, h1⟩)
        have hrange : Set.range f_emb = (S' : Set ℕ) := by
          ext z
          simp only [Set.mem_range, Finset.mem_coe, hS'_eq, Finset.mem_insert]
          constructor
          · rintro ⟨i, rfl⟩
            change (if hi : i.1 < S.card then S.orderEmbOfFin rfl ⟨i.1, hi⟩ else a + d) = a + d ∨
              (if hi : i.1 < S.card then S.orderEmbOfFin rfl ⟨i.1, hi⟩ else a + d) ∈ S
            split_ifs with hi
            · right; exact S.orderEmbOfFin_mem rfl ⟨i.1, hi⟩
            · left; rfl
          · rintro (rfl | hzS)
            · refine ⟨⟨S.card, by omega⟩, ?_⟩
              change (if hi : S.card < S.card then S.orderEmbOfFin rfl ⟨S.card, hi⟩ else a + d) =
                a + d
              simp
            · have hr := S.range_orderEmbOfFin rfl
              obtain ⟨k, rfl⟩ := show z ∈ Set.range (S.orderEmbOfFin rfl) by rw [hr]; exact hzS
              refine ⟨⟨k.1, by have := k.2; omega⟩, ?_⟩
              change (if hi : k.1 < S.card then S.orderEmbOfFin rfl ⟨k.1, hi⟩ else a + d) =
                S.orderEmbOfFin rfl k
              simp only [k.2, ↓reduceDIte]
        have huniq := Finset.orderEmbOfFin_unique' (s := S') rfl (fun i ↦ by
          have : f_emb i ∈ Set.range f_emb := ⟨i, rfl⟩
          rw [hrange] at this; exact this)
        have hval := congrArg (fun g : Fin S'.card ↪o ℕ ↦ g ⟨j, by omega⟩) huniq
        exact hval.symm.trans (by
          change (if hi : j < S.card then S.orderEmbOfFin rfl ⟨j, hi⟩ else a + d) = _
          simp only [hj, ↓reduceDIte])
      have hemb_last : S'.orderEmbOfFin rfl ⟨S.card, by omega⟩ = a + d := by
        have hmem : (S'.orderEmbOfFin rfl ⟨S.card, by omega⟩ : ℕ) ∈ insert (a + d) S :=
          hS'_eq ▸ S'.orderEmbOfFin_mem rfl ⟨S.card, by omega⟩
        rw [Finset.mem_insert] at hmem
        rcases hmem with heq | hSmem
        · exact heq
        · exfalso
          have hr := S.range_orderEmbOfFin rfl
          obtain ⟨k, hk⟩ := show (S'.orderEmbOfFin rfl ⟨S.card, by omega⟩ : ℕ) ∈
              Set.range (S.orderEmbOfFin rfl) by rw [hr]; exact hSmem
          have heq' := hemb_lt k.1 k.2
          have hinj := (S'.orderEmbOfFin rfl).injective (heq'.trans hk).symm
          have hcontra : S.card = k.1 := congrArg Fin.val hinj
          have := k.2; omega
      simp only [List.reduceOption_cons_of_some, List.reduceOption_nil]
      apply List.ext_getElem
      · simp [S', S, hcard']
      · intro j hj1 hj2
        by_cases hjs : j < S.card
        · rw [List.getElem_append_left (by simpa using hjs)]
          simp only [List.getElem_ofFn]
          change (u (S.orderEmbOfFin rfl ⟨j, hjs⟩)).getD default =
            (u (S'.orderEmbOfFin rfl ⟨j, by omega⟩)).getD default
          rw [hemb_lt j hjs]
        · have hjeq : j = S.card := by simp [S', hcard'] at hj2; omega
          subst hjeq
          rw [List.getElem_append_right (by simp only [List.length_ofFn]; exact le_rfl)]
          simp only [List.length_ofFn, List.getElem_ofFn]
          change ([x] : List β)[S.card - S.card]'(by simp) =
            (u (S'.orderEmbOfFin rfl ⟨S.card, _⟩)).getD default
          simp [hemb_last, hu]

/-! ### Helper: `RowMatchSem` on separated blocks implies equality of visible blocks -/

private theorem blockWord_stabilizes {α : Type}
    {u : ωSequence (Option (Option α))} {pos0 : ℕ}
    {H Vis : Set ℕ} (hH_def : H = {i | pos0 ≤ i ∧ u i = some none})
    (hVis_def : Vis = {i | pos0 ≤ i ∧ u i ≠ none})
    (hHinf : H.Infinite) (hBndVis : ¬ HasUnbCountBetween Vis H)
    (hAllEq : ∀ Fsub ⊆ H, Fsub.Infinite →
      (∀ x y, x ∈ Fsub → y ∈ Fsub → x < y → ∃ h ∈ H, x < h ∧ h < y) →
      ∃ EU ED, RowMatchSem Fsub
        {c | c ∈ Vis ∧ ∃ h h', h ∈ Fsub ∧ ConsecIn H h h' ∧ h ≤ c ∧ c < h'}
        {c | c ∈ Vis ∧ ∃ h h' h'', h ∈ Fsub ∧ ConsecIn H h h' ∧
          ConsecIn H h' h'' ∧ h' ≤ c ∧ c < h''}
        Vis Vis EU ED (fun o ↦ {i | u i = some o}) (fun o ↦ {i | u i = some o})
        (· = ·) (fun _ _ _ _ ↦ True)) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (u.extract (nthElem H n) (nthElem H (n + 1))).reduceOption =
        (u.extract (nthElem H N₀) (nthElem H (N₀ + 1))).reduceOption := by
  classical
  let f := nthElem H
  have hf_strict : StrictMono f := strictMono_nthElem hHinf
  have hf_con : ∀ n, ConsecIn H (f n) (f (n + 1)) := fun n ↦
    (consecIn_iff_nthElem hHinf _ _).2 ⟨n, rfl, rfl⟩
  have hHVis : H ⊆ Vis := by
    intro i hi
    rw [hH_def, Set.mem_ofPred_eq] at hi
    rw [hVis_def, Set.mem_ofPred_eq]
    exact ⟨hi.1, by simp [hi.2]⟩
  have hVis_inf : Vis.Infinite := hHinf.mono hHVis
  have hslice_vis : ∀ n, sliceFinset Vis (f n) (f (n + 1)) =
      sliceFinset {i | u i ≠ none} (f n) (f (n + 1)) := fun n ↦ by
    have hpos : pos0 ≤ f n :=
      (hH_def ▸ nthElem_mem hHinf n : f n ∈ {i | pos0 ≤ i ∧ u i = some none}).1
    ext x
    simp only [mem_sliceFinset_iff, hVis_def, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, _, hne⟩; exact ⟨h1, h2, hne⟩
    · rintro ⟨h1, h2, hne⟩; exact ⟨h1, h2, le_trans hpos h1, hne⟩
  let blk : ℕ → List (Option α) := fun n ↦ (u.extract (f n) (f (n + 1))).reduceOption
  let Bad : Set ℕ := {n | blk n ≠ blk (n + 1)}
  have hBad_fin : Bad.Finite := by
    by_contra hBad_inf
    change Bad.Infinite at hBad_inf
    have hsplit : Bad = {n ∈ Bad | Even n} ∪ {n ∈ Bad | Odd n} := by
      ext n; simp only [Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · intro hn
        rcases Nat.even_or_odd n with he | ho
        · exact Or.inl ⟨hn, he⟩
        · exact Or.inr ⟨hn, ho⟩
      · rintro (⟨hn, _⟩ | ⟨hn, _⟩) <;> exact hn
    have hB_exists : ∃ B : Set ℕ, B ⊆ Bad ∧ B.Infinite ∧ ∀ m ∈ B, ∀ n ∈ B, m < n → m + 2 ≤ n := by
      by_cases he : {n ∈ Bad | Even n}.Infinite
      · refine ⟨{n ∈ Bad | Even n}, fun _ h ↦ h.1, he, fun m hm n hn hlt ↦ ?_⟩
        obtain ⟨a, rfl⟩ := hm.2; obtain ⟨b, rfl⟩ := hn.2; omega
      · have ho : {n ∈ Bad | Odd n}.Infinite := by
          intro hfin
          exact hBad_inf (hsplit ▸ (Set.not_infinite.1 he).union hfin)
        refine ⟨{n ∈ Bad | Odd n}, fun _ h ↦ h.1, ho, fun m hm n hn hlt ↦ ?_⟩
        obtain ⟨a, rfl⟩ := hm.2; obtain ⟨b, rfl⟩ := hn.2; omega
    obtain ⟨B, hBsub, hBinf, hBsep⟩ := hB_exists
    let Fsub : Set ℕ := f '' B
    have hFsub_sub : Fsub ⊆ H := by rintro _ ⟨n, _, rfl⟩; exact nthElem_mem hHinf n
    have hFsub_inf : Fsub.Infinite := hBinf.image hf_strict.injective.injOn
    have hFsub_sep : ∀ x y, x ∈ Fsub → y ∈ Fsub → x < y → ∃ h ∈ H, x < h ∧ h < y := by
      rintro _ _ ⟨m, hm, rfl⟩ ⟨n, hn, rfl⟩ hlt
      have hmn : m < n := hf_strict.lt_iff_lt.1 hlt
      have hsep := hBsep m hm n hn hmn
      exact ⟨f (m + 1), nthElem_mem hHinf (m + 1), hf_strict (Nat.lt_succ_self m),
        hf_strict (by omega)⟩
    obtain ⟨EU, ED, hMatch⟩ := hAllEq Fsub hFsub_sub hFsub_inf hFsub_sep
    let CU := {c | c ∈ Vis ∧ ∃ h h', h ∈ Fsub ∧ ConsecIn H h h' ∧ h ≤ c ∧ c < h'}
    let CD := {c | c ∈ Vis ∧ ∃ h h' h'', h ∈ Fsub ∧ ConsecIn H h h' ∧
      ConsecIn H h' h'' ∧ h' ≤ c ∧ c < h''}
    have hslice_eq : ∀ g₁ g₂, ConsecIn Fsub g₁ g₂ →
        ∃ m ∈ B, g₁ = f m ∧
          sliceFinset CU g₁ g₂ = sliceFinset Vis (f m) (f (m + 1)) ∧
          sliceFinset CD g₁ g₂ = sliceFinset Vis (f (m + 1)) (f (m + 2)) := by
      intro g₁ g₂ hcon
      have hcon' := (consecIn_iff Fsub g₁ g₂).1 hcon
      obtain ⟨m, hm, rfl⟩ := hcon'.1
      obtain ⟨n, hn, rfl⟩ := hcon'.2.1
      have hmn : m + 2 ≤ n := hBsep m hm n hn (hf_strict.lt_iff_lt.1 hcon'.2.2.1)
      have hfm1_le : f (m + 1) < f (m + 2) := hf_strict (Nat.lt_succ_self (m + 1))
      have hfm2_le : f (m + 2) ≤ f n := hf_strict.monotone hmn
      have huniq : ∀ p ∈ B, f m ≤ f p → f p < f n → p = m := fun p hp h1 h2 ↦ by
        by_contra hne
        have hlt1 : f m < f p := lt_of_le_of_ne h1 (fun heq ↦ hne (hf_strict.injective heq).symm)
        exact hcon'.2.2.2 (f p) hlt1 h2 ⟨p, hp, rfl⟩
      refine ⟨m, hm, rfl, ?_, ?_⟩
      · ext c
        simp only [mem_sliceFinset_iff, Set.mem_ofPred_eq, CU]
        constructor
        · rintro ⟨hc1, hc2, hcVis, h, h', ⟨p, hp, rfl⟩, hch, h1, h2⟩
          obtain ⟨p', hp1, hp2⟩ := (consecIn_iff_nthElem hHinf _ _).1 hch
          have hpp : p = p' := hf_strict.injective hp1
          subst hpp hp2
          have hpm : p = m := by
            by_cases hlt_p : p < m
            · have hle : f (p + 1) ≤ f m := hf_strict.monotone (by omega)
              have h2' : c < f (p + 1) := h2
              omega
            · exact huniq p hp (hf_strict.monotone (by omega)) (lt_of_le_of_lt h1 hc2)
          subst hpm; exact ⟨h1, h2, hcVis⟩
        · rintro ⟨h1, h2, hcVis⟩
          exact ⟨h1, lt_of_lt_of_le h2 (le_trans (le_of_lt hfm1_le) hfm2_le), hcVis,
            f m, f (m + 1), ⟨m, hm, rfl⟩, hf_con m, h1, h2⟩
      · ext c
        simp only [mem_sliceFinset_iff, Set.mem_ofPred_eq, CD]
        constructor
        · rintro ⟨hc1, hc2, hcVis, h, h', h'', ⟨p, hp, rfl⟩, hch1, hch2, h1, h2⟩
          obtain ⟨p', hp1, hp2⟩ := (consecIn_iff_nthElem hHinf _ _).1 hch1
          have hpp : p = p' := hf_strict.injective hp1
          subst hpp hp2
          obtain ⟨p'', hp1', hp2'⟩ := (consecIn_iff_nthElem hHinf _ _).1 hch2
          have hpp' : p + 1 = p'' := hf_strict.injective hp1'
          subst hpp' hp2'
          have hpm : p = m := by
            by_cases hlt_p : p < m
            · have hsep := hBsep p hp m hm hlt_p
              have hle : f (p + 2) ≤ f m := hf_strict.monotone hsep
              have h2' : c < f (p + 2) := h2
              omega
            · exact huniq p hp (hf_strict.monotone (by omega))
                (lt_trans (hf_strict (Nat.lt_succ_self p)) (lt_of_le_of_lt h1 hc2))
          subst hpm; exact ⟨h1, h2, hcVis⟩
        · rintro ⟨h1, h2, hcVis⟩
          exact ⟨le_trans (le_of_lt (hf_strict (Nat.lt_succ_self m))) h1,
            lt_of_lt_of_le h2 hfm2_le, hcVis, f m, f (m + 1), f (m + 2),
            ⟨m, hm, rfl⟩, hf_con m, hf_con (m + 1), h1, h2⟩
    obtain ⟨M_bd, hM_bd⟩ := card_sliceFinset_bounded_of_not_unb hHinf hBndVis
    have hBndCU : ¬ HasUnbCountBetween CU Fsub :=
      not_hasUnbCountBetween_of_slice_bdd (M := M_bd) fun g₁ g₂ hcon ↦ by
        obtain ⟨m, _, _, hCUeq, _⟩ := hslice_eq g₁ g₂ hcon
        rw [hCUeq]; exact hM_bd _ _ (hf_con m)
    have hBndCD : ¬ HasUnbCountBetween CD Fsub :=
      not_hasUnbCountBetween_of_slice_bdd (M := M_bd) fun g₁ g₂ hcon ↦ by
        obtain ⟨m, _, _, _, hCDeq⟩ := hslice_eq g₁ g₂ hcon
        rw [hCDeq]; exact hM_bd _ _ (hf_con (m + 1))
    have hNeCU : ∀ g₁ g₂, ConsecIn Fsub g₁ g₂ → ∃ x ∈ CU, g₁ ≤ x ∧ x < g₂ := by
      intro g₁ g₂ hcon
      obtain ⟨m, hm, rfl, hCUeq, _⟩ := hslice_eq g₁ g₂ hcon
      have hfm : f m ∈ sliceFinset Vis (f m) (f (m + 1)) :=
        mem_sliceFinset_iff.2 ⟨le_rfl, hf_strict (Nat.lt_succ_self m), hHVis (nthElem_mem hHinf m)⟩
      rw [← hCUeq] at hfm
      have hm' := mem_sliceFinset_iff.1 hfm
      exact ⟨f m, hm'.2.2, hm'.1, hm'.2.1⟩
    have hNeCD : ∀ g₁ g₂, ConsecIn Fsub g₁ g₂ → ∃ y ∈ CD, g₁ ≤ y ∧ y < g₂ := by
      intro g₁ g₂ hcon
      obtain ⟨m, hm, rfl, _, hCDeq⟩ := hslice_eq g₁ g₂ hcon
      have hfm1 : f (m + 1) ∈ sliceFinset Vis (f (m + 1)) (f (m + 2)) :=
        mem_sliceFinset_iff.2 ⟨le_rfl, hf_strict (Nat.lt_succ_self (m + 1)),
          hHVis (nthElem_mem hHinf (m + 1))⟩
      rw [← hCDeq] at hfm1
      have hm' := mem_sliceFinset_iff.1 hfm1
      exact ⟨f (m + 1), hm'.2.2, hm'.1, hm'.2.1⟩
    have hLblVis : ∀ x ∈ Vis, ∃ o : Option α, x ∈ {i | u i = some o} := fun x hx ↦ by
      rw [hVis_def, Set.mem_ofPred_eq] at hx
      cases hux : u x with
      | none => exact absurd hux hx.2
      | some o => exact ⟨o, hux⟩
    have hUniqVis : ∀ x ∈ Vis, ∀ o₁ o₂ : Option α,
        x ∈ {i | u i = some o₁} → x ∈ {i | u i = some o₂} → o₁ = o₂ := fun x _ o₁ o₂ h1 h2 ↦
      Option.some.inj (h1.symm.trans h2)
    obtain ⟨g₁, g₂, hcon, hcard, hQ, _⟩ := exists_frame_match_of_rowMatchSem hFsub_inf hVis_inf
      hVis_inf (fun _ h ↦ (Set.mem_ofPred_eq ▸ h).1) (fun _ h ↦ (Set.mem_ofPred_eq ▸ h).1)
      hBndCU hBndCD hNeCU hNeCD
      (fun x hx ↦ hLblVis x (Set.mem_ofPred_eq ▸ hx).1)
      (fun y hy ↦ hLblVis y (Set.mem_ofPred_eq ▸ hy).1)
      (fun x hx ↦ hUniqVis x (Set.mem_ofPred_eq ▸ hx).1)
      (fun y hy ↦ hUniqVis y (Set.mem_ofPred_eq ▸ hy).1) hMatch
    obtain ⟨m, hmB, rfl, hCUeq, hCDeq⟩ := hslice_eq g₁ g₂ hcon
    have hblk_eq : blk m = blk (m + 1) := by
      dsimp only [blk]
      rw [extract_reduceOption_eq_of_sliceFinset u (le_of_lt (hf_strict (Nat.lt_succ_self m))),
        extract_reduceOption_eq_of_sliceFinset u (le_of_lt (hf_strict (Nat.lt_succ_self (m + 1))))]
      have hS1 : sliceFinset {i | u i ≠ none} (f m) (f (m + 1)) = sliceFinset CU (f m) g₂ := by
        rw [← hslice_vis m, hCUeq]
      have hS2 : sliceFinset {i | u i ≠ none} (f (m + 1)) (f (m + 2)) =
          sliceFinset CD (f m) g₂ := by
        rw [← hslice_vis (m + 1), hCDeq]
      have hlen : (sliceFinset {i | u i ≠ none} (f m) (f (m + 1))).card =
          (sliceFinset {i | u i ≠ none} (f (m + 1)) (f (m + 2))).card := by
        rw [hS1, hS2, hcard]
      apply List.ext_getElem
      · simp [hlen]
      · intro j hj1 hj2
        simp only [List.length_ofFn] at hj1 hj2
        simp only [List.getElem_ofFn]
        have hjCU : j < (sliceFinset CU (f m) g₂).card := by rwa [← hS1]
        obtain ⟨a, b, ha, hb, hab⟩ := hQ ⟨j, hjCU⟩
        subst hab
        have hpos1 : (sliceFinset {i | u i ≠ none} (f m) (f (m + 1))).orderEmbOfFin rfl ⟨j, hj1⟩ =
            (sliceFinset CU (f m) g₂).orderEmbOfFin rfl ⟨j, hjCU⟩ :=
          orderEmbOfFin_eq_cast hS1 rfl rfl (congrArg Finset.card hS1) ⟨j, hj1⟩
        have hpos2 :
            (sliceFinset {i | u i ≠ none} (f (m + 1)) (f (m + 2))).orderEmbOfFin rfl ⟨j, hj2⟩ =
              (sliceFinset CD (f m) g₂).orderEmbOfFin hcard.symm ⟨j, hjCU⟩ :=
          orderEmbOfFin_eq_cast hS2 rfl hcard.symm ((congrArg Finset.card hS2).trans hcard.symm)
            ⟨j, hj2⟩
        rw [hpos1, hpos2]
        have ha' : u ((sliceFinset CU (f m) g₂).orderEmbOfFin rfl ⟨j, hjCU⟩) = some a := ha
        have hb' : u ((sliceFinset CD (f m) g₂).orderEmbOfFin hcard.symm ⟨j, hjCU⟩) = some a := hb
        simp [ha', hb']
    exact (hBsub hmB) hblk_eq
  obtain ⟨N₀, hN₀⟩ := hBad_fin.bddAbove
  refine ⟨N₀ + 1, fun n hn ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero => rfl
  | succ d ih =>
    have hnotBad : N₀ + 1 + d ∉ Bad := fun hm ↦ by have := hN₀ hm; omega
    have heq : blk (N₀ + 1 + d) = blk (N₀ + 1 + d + 1) := by
      by_contra hne; exact hnotBad hne
    change blk (N₀ + 1 + (d + 1)) = blk (N₀ + 1)
    rw [show N₀ + 1 + (d + 1) = N₀ + 1 + d + 1 by omega, ← heq]
    exact ih (by omega)

/-! ### Helper: `IsRightChain` from consecutive `Enc` steps along row 0 -/

private theorem isRightChain_of_encSlice {α : Type} {k : ℕ} {Λ : Type}
    (e : α ≃ Fin k) {C Enc : Set ℕ} {lblSet : TMGridSym TM0TapeΓ Λ → Set ℕ}
    {encLblSet : Option α → Set ℕ} {f₁ f₂ h₁ endW : ℕ}
    (hUniqEnc : ∀ x ∈ Enc, ∀ o₁ o₂, x ∈ encLblSet o₁ → x ∈ encLblSet o₂ → o₁ = o₂)
    (hh₁_le : f₁ ≤ h₁) (hh₁_le_end : h₁ ≤ endW) (hend_lt : endW < f₂)
    (hh₁_Enc : h₁ ∈ Enc) (hend_Enc : endW ∈ Enc)
    (hEnc_range : ∀ z ∈ Enc, f₁ ≤ z → z < f₂ → h₁ ≤ z ∧ z ≤ endW)
    (hStepEnc : ∀ p q, ConsecIn Enc p q → h₁ ≤ p → q ≤ endW →
      ∃ a : α, q ∈ encLblSet (some a) ∧
        IsRightChain C lblSet p q (tm0LetterBlock e a))
    {v : List α}
    (hEnc_word : (sliceFinset Enc f₁ f₂).card = v.length + 1)
    (hEnc_lbl : ∀ j : Fin (v.length + 1),
      ((sliceFinset Enc f₁ f₂).orderEmbOfFin hEnc_word j : ℕ) ∈
        encLblSet (none :: v.map some)[j.1]) :
    IsRightChain C lblSet h₁ endW (v.flatMap (tm0LetterBlock e)) := by
  let S := sliceFinset Enc f₁ f₂
  let emb := S.orderEmbOfFin hEnc_word
  have hfirst : (emb ⟨0, Nat.zero_lt_succ _⟩ : ℕ) = h₁ := by
    have hm0 := mem_sliceFinset_iff.1 (S.orderEmbOfFin_mem hEnc_word ⟨0, Nat.zero_lt_succ _⟩)
    have hge : h₁ ≤ emb ⟨0, Nat.zero_lt_succ _⟩ := (hEnc_range _ hm0.2.2 hm0.1 hm0.2.1).1
    have hh₁S : h₁ ∈ S := mem_sliceFinset_iff.2 ⟨hh₁_le, lt_of_le_of_lt hh₁_le_end hend_lt, hh₁_Enc⟩
    have hr := S.range_orderEmbOfFin hEnc_word
    obtain ⟨j, hj⟩ := show h₁ ∈ Set.range emb by rw [hr]; exact hh₁S
    have hle : emb ⟨0, Nat.zero_lt_succ _⟩ ≤ h₁ := by
      rw [← hj]; exact emb.monotone (Nat.zero_le j.1)
    exact le_antisymm hle hge
  have hlast : (emb ⟨v.length, Nat.lt_succ_self _⟩ : ℕ) = endW := by
    have hmL := mem_sliceFinset_iff.1 (S.orderEmbOfFin_mem hEnc_word ⟨v.length, Nat.lt_succ_self _⟩)
    have hle : (emb ⟨v.length, Nat.lt_succ_self _⟩ : ℕ) ≤ endW :=
      (hEnc_range _ hmL.2.2 hmL.1 hmL.2.1).2
    have hendS : endW ∈ S :=
      mem_sliceFinset_iff.2 ⟨le_trans hh₁_le hh₁_le_end, hend_lt, hend_Enc⟩
    have hr := S.range_orderEmbOfFin hEnc_word
    obtain ⟨j, hj⟩ := show endW ∈ Set.range emb by rw [hr]; exact hendS
    have hge : endW ≤ emb ⟨v.length, Nat.lt_succ_self _⟩ := by
      rw [← hj]; exact emb.monotone (show j ≤ ⟨v.length, Nat.lt_succ_self _⟩ by
        have := j.2; change j.1 ≤ v.length; omega)
    exact le_antisymm hle hge
  have hprefix : ∀ (m : ℕ) (hm : m ≤ v.length),
      IsRightChain C lblSet h₁ (emb ⟨m, by omega⟩) ((v.take m).flatMap (tm0LetterBlock e)) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [List.take_zero, List.flatMap_nil, isRightChain_nil, hfirst]
    | succ m ih =>
      intro hm
      have htake : v.take (m + 1) = v.take m ++ [v[m]'(by omega)] := by
        rw [List.take_succ_eq_append_getElem (by omega)]
      rw [htake, List.flatMap_append, List.flatMap_singleton]
      refine isRightChain_append (ih (by omega)) ?_
      have hcon : ConsecIn Enc (emb ⟨m, by omega⟩) (emb ⟨m + 1, by omega⟩) := by
        have h1 := orderEmbOfFin_eq_cast (S₁ := S) rfl hEnc_word rfl hEnc_word.symm ⟨m, by omega⟩
        have h2 := orderEmbOfFin_eq_cast (S₁ := S) rfl hEnc_word rfl hEnc_word.symm
          ⟨m + 1, by omega⟩
        dsimp only [emb]
        dsimp only [Fin.cast] at h1 h2
        rw [h1, h2]
        exact consecIn_orderEmbOfFin (j := m) (by
          have : S.card = v.length + 1 := hEnc_word; omega)
      have hm1 := mem_sliceFinset_iff.1 (S.orderEmbOfFin_mem hEnc_word ⟨m, by omega⟩)
      have hm2 := mem_sliceFinset_iff.1 (S.orderEmbOfFin_mem hEnc_word ⟨m + 1, by omega⟩)
      obtain ⟨a, haLbl, hch⟩ := hStepEnc _ _ hcon (hEnc_range _ hm1.2.2 hm1.1 hm1.2.1).1
        (hEnc_range _ hm2.2.2 hm2.1 hm2.2.1).2
      have hlbl_v := hEnc_lbl ⟨m + 1, by omega⟩
      simp only [List.getElem_cons_succ, List.getElem_map] at hlbl_v
      have ha_eq : a = v[m]'(by omega) :=
        Option.some.inj (hUniqEnc _ hm2.2.2 (some a) (some (v[m]'(by omega))) haLbl hlbl_v)
      rwa [← ha_eq]
  have hfull := hprefix v.length le_rfl
  rw [List.take_length, hlast] at hfull
  exact hfull

/-! ### Main soundness theorem for `markedLoopFormula` -/

/-- **Soundness of `markedLoopFormula`**: if `u : ωSequence (Option (Option α))` satisfies
`markedLoopFormula e M`, then `homLeOmega Option.toList (.inf u) = .inf u₀` for some `u₀` of the
form `w ++ω (# v₀)^ω` where `M` accepts `[tm0Hdr0, tm0Hdr1] ++ v₀.flatMap (tm0LetterBlock e)`. -/
theorem soundness_markedLoopFormula {α : Type} [Fintype α] {k : ℕ} {Λ : Type}
    [Fintype Λ] [Inhabited Λ] (e : α ≃ Fin k) (M : TM0.Machine TM0TapeΓ Λ)
    {u : ωSequence (Option (Option α))}
    (hReal : (markedLoopFormula e M).Realize langU (fun _ ↦ 0) (wordEnv (mlWordVar e) u)) :
    ∃ (w : List (Option α)) (v₀ : List α) (t : ωSequence (Option α)),
      HasValidTMGrid M ([tm0Hdr0, tm0Hdr1] ++ v₀.flatMap (tm0LetterBlock e)) ∧
      concatSeq (fun _ ↦ none :: v₀.map some) = .inf t ∧
      homLeOmega Option.toList (.inf u) = .inf (w ++ω t) := by
  classical
  rw [realize_markedLoopFormula] at hReal
  obtain ⟨pos0, R, C, Enc, lblSet, encLblSet,
    hHinf, hHR, hRC, hEncC, hBndVis, hBndC, hAllEq, hPart, hRowLoc, hHalt, hStep,
    hEncPart, hVarInit, hInpMatch⟩ := hReal
  let H : Set ℕ := {i | pos0 ≤ i ∧ u i = some none}
  let Vis : Set ℕ := {i | pos0 ≤ i ∧ u i ≠ none}
  let f := nthElem H
  have hf_strict : StrictMono f := strictMono_nthElem hHinf
  have hf_con : ∀ n, ConsecIn H (f n) (f (n + 1)) := fun n ↦
    (consecIn_iff_nthElem hHinf _ _).2 ⟨n, rfl, rfl⟩
  have hHVis : H ⊆ Vis := fun i hi ↦ ⟨hi.1, by simp [hi.2]⟩
  have hVis_inf : Vis.Infinite := hHinf.mono hHVis
  have hRinf : R.Infinite := hHinf.mono hHR
  have hCinf : C.Infinite := hHinf.mono (hHR.trans hRC)
  -- Step 1: Visible blocks stabilize after `N₀`.
  obtain ⟨N₀, hStab⟩ := blockWord_stabilizes rfl rfl hHinf hBndVis hAllEq
  have hblock_shape : ∀ n, ∃ v : List α,
      (u.extract (f n) (f (n + 1))).reduceOption = none :: v.map some := by
    intro n
    have hlt : f n < f (n + 1) := hf_strict (Nat.lt_succ_self n)
    have hfn_H : f n ∈ H := nthElem_mem hHinf n
    have hext : u.extract (f n) (f (n + 1)) =
        some none :: u.extract (f n + 1) (f (n + 1)) := by
      apply List.ext_getElem
      · simp [ωSequence.extract]; omega
      · intro j hj1 hj2
        cases j with
        | zero =>
          simp [ωSequence.extract, hfn_H.2]
        | succ j =>
          simp [ωSequence.extract, show f n + (j + 1) = f n + 1 + j by omega]
    rw [hext, List.reduceOption_cons_of_some]
    have hno_none : ∀ o ∈ (u.extract (f n + 1) (f (n + 1))).reduceOption, o ≠ none := by
      intro o ho hEq
      subst hEq
      have hmem := List.reduceOption_mem_iff.1 ho
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
      have hget' : u (f n + 1 + j) = some none := by simpa [ωSequence.extract] using hget
      have hcon' := (consecIn_iff H (f n) (f (n + 1))).1 (hf_con n)
      have hj_lt : f n + 1 + j < f (n + 1) := by simp [ωSequence.extract] at hj; omega
      exact hcon'.2.2.2 (f n + 1 + j) (by omega) hj_lt ⟨le_trans hfn_H.1 (by omega), hget'⟩
    let tail := (u.extract (f n + 1) (f (n + 1))).reduceOption
    refine ⟨tail.reduceOption, ?_⟩
    congr 1
    have hmap : ∀ (l : List (Option α)), (∀ o ∈ l, o ≠ none) → l = l.reduceOption.map some := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons x xs ih =>
        intro hx
        cases x with
        | none => exact absurd rfl (hx none List.mem_cons_self)
        | some a =>
          simp only [List.reduceOption_cons_of_some, List.map_cons]
          congr 1; exact ih fun o ho ↦ hx o (List.mem_cons_of_mem _ ho)
    exact hmap tail hno_none
  obtain ⟨v₀, hv₀_eq⟩ := hblock_shape N₀
  have hblk_v₀ : ∀ n ≥ N₀, (u.extract (f n) (f (n + 1))).reduceOption = none :: v₀.map some :=
    fun n hn ↦ (hStab n hn).trans hv₀_eq
  obtain ⟨t, ht, hhom⟩ := homLeOmega_optionToList_eq_of_blocks u hf_strict
    (List.cons_ne_nil _ _) hblk_v₀
  refine ⟨(u.take (f N₀)).reduceOption, v₀, t, ?_, ht, hhom⟩
  -- Step 2: Pigeonhole on row count `T` and collect finite bad sets.
  obtain ⟨M_bd, hM_bd⟩ := card_sliceFinset_bounded_of_not_unb hHinf hBndC
  let rowsOf : ℕ → Finset ℕ := fun n ↦ sliceFinset R (f n) (f (n + 1))
  have hrows_le : ∀ n, (rowsOf n).card ≤ M_bd := fun n ↦
    le_trans (Finset.card_le_card fun x hx ↦ by
      have hm := mem_sliceFinset_iff.1 hx; exact mem_sliceFinset_iff.2 ⟨hm.1, hm.2.1, hRC hm.2.2⟩)
      (hM_bd _ _ (hf_con n))
  have hrows_pos : ∀ n, 1 ≤ (rowsOf n).card := fun n ↦
    Finset.card_pos.2 ⟨f n, mem_sliceFinset_iff.2
      ⟨le_rfl, hf_strict (Nat.lt_succ_self n), hHR (nthElem_mem hHinf n)⟩⟩
  obtain ⟨Tfin, hK_inf⟩ := Finite.exists_infinite_fiber
    (fun n : ℕ ↦ (⟨(rowsOf n).card, Nat.lt_succ_of_le (hrows_le n)⟩ : Fin (M_bd + 1)))
  let T := Tfin.1
  let K : Set ℕ := {n | (rowsOf n).card = T}
  have hK_eq : (fun n : ℕ ↦ (⟨(rowsOf n).card, Nat.lt_succ_of_le (hrows_le n)⟩ :
      Fin (M_bd + 1))) ⁻¹' {Tfin} = K := by ext n; simp [K, T, Fin.ext_iff]
  rw [hK_eq] at hK_inf
  have hT_pos : 1 ≤ T := by
    obtain ⟨n₁, hn₁⟩ := hK_inf.nonempty
    have := hrows_pos n₁; have hn₁' : (rowsOf n₁).card = T := hn₁; omega
  let rowStart : ∀ n t, t < (rowsOf n).card → ℕ := fun n t ht ↦
    (rowsOf n).orderEmbOfFin rfl ⟨t, ht⟩
  let rowEnd : ∀ n t, t < (rowsOf n).card → ℕ := fun n t ht ↦
    if ht1 : t + 1 < (rowsOf n).card then (rowsOf n).orderEmbOfFin rfl ⟨t + 1, ht1⟩ else f (n + 1)
  have hrow_consec : ∀ n t (ht : t < (rowsOf n).card),
      ConsecIn R (rowStart n t ht) (rowEnd n t ht) := by
    intro n t ht
    by_cases ht1 : t + 1 < (rowsOf n).card
    · simp only [rowStart, rowEnd, ht1, ↓reduceDIte]; exact consecIn_orderEmbOfFin ht1
    · simp only [rowStart, rowEnd, ht1, ↓reduceDIte]
      have hm := mem_sliceFinset_iff.1 ((rowsOf n).orderEmbOfFin_mem rfl ⟨t, ht⟩)
      rw [consecIn_iff]
      refine ⟨hm.2.2, hHR (nthElem_mem hHinf (n + 1)), hm.2.1, fun z hz1 hz2 hzR ↦ ?_⟩
      have hzS : z ∈ rowsOf n := mem_sliceFinset_iff.2 ⟨le_trans hm.1 (le_of_lt hz1), hz2, hzR⟩
      have hr := (rowsOf n).range_orderEmbOfFin rfl
      obtain ⟨j, hjeq⟩ := show z ∈ Set.range ((rowsOf n).orderEmbOfFin rfl) by rw [hr]; exact hzS
      have htj : t < j.1 :=
        ((rowsOf n).orderEmbOfFin rfl).strictMono.lt_iff_lt.1 (hjeq ▸ hz1)
      have := j.2; omega
  have hrow0_eq : ∀ n, rowStart n 0 (hrows_pos n) = f n := by
    intro n
    have hm0 := mem_sliceFinset_iff.1 ((rowsOf n).orderEmbOfFin_mem rfl ⟨0, hrows_pos n⟩)
    have hfnS : f n ∈ rowsOf n := mem_sliceFinset_iff.2
      ⟨le_rfl, hf_strict (Nat.lt_succ_self n), hHR (nthElem_mem hHinf n)⟩
    have hr := (rowsOf n).range_orderEmbOfFin rfl
    obtain ⟨j, hjeq⟩ := show f n ∈ Set.range ((rowsOf n).orderEmbOfFin rfl) by rw [hr]; exact hfnS
    have hle : (rowsOf n).orderEmbOfFin rfl ⟨0, hrows_pos n⟩ ≤ f n := by
      rw [← hjeq]; exact ((rowsOf n).orderEmbOfFin rfl).monotone (Nat.zero_le j.1)
    exact le_antisymm hle hm0.1
  let cellLbl : ℕ → TMGridSym TM0TapeΓ Λ := fun x ↦
    if h : ∃ a, x ∈ lblSet a then Classical.choose h else .left default
  have hcellLbl_mem : ∀ x ∈ C, x ∈ lblSet (cellLbl x) := fun x hx ↦ by
    have hex : ∃ a, x ∈ lblSet a := (hPart x hx).1
    dsimp only [cellLbl]; simp only [hex, ↓reduceDIte]; exact Classical.choose_spec hex
  have hcellLbl_eq : ∀ x ∈ C, ∀ a, x ∈ lblSet a → cellLbl x = a := fun x hx a ha ↦
    (hPart x hx).2 _ a (hcellLbl_mem x hx) ha
  -- Step 2a: Bad frames for `rowStepMatch` at each row `t < T - 1` are finite.
  let rowMatches : ℕ → ℕ → Prop := fun n t ↦
    ∃ (ht : t < (rowsOf n).card) (ht1 : t + 1 < (rowsOf n).card),
      ∃ hcard : (sliceFinset C (rowStart n t ht) (rowEnd n t ht)).card =
          (sliceFinset C (rowStart n (t + 1) ht1) (rowEnd n (t + 1) ht1)).card,
        ∀ j (hj : j + 1 < (sliceFinset C (rowStart n t ht) (rowEnd n t ht)).card),
          tmTile M
            (cellLbl ((sliceFinset C (rowStart n t ht) (rowEnd n t ht)).orderEmbOfFin rfl
              ⟨j, by omega⟩))
            (cellLbl ((sliceFinset C (rowStart n t ht) (rowEnd n t ht)).orderEmbOfFin rfl
              ⟨j + 1, hj⟩))
            (cellLbl ((sliceFinset C (rowStart n (t + 1) ht1)
              (rowEnd n (t + 1) ht1)).orderEmbOfFin hcard.symm ⟨j, by omega⟩))
            (cellLbl ((sliceFinset C (rowStart n (t + 1) ht1)
              (rowEnd n (t + 1) ht1)).orderEmbOfFin hcard.symm ⟨j + 1, hj⟩))
  have hBadRow_fin : ∀ t, t + 1 < T → {n ∈ K | ¬ rowMatches n t}.Finite := by
    intro t htT
    by_contra hBad_inf
    change {n ∈ K | ¬ rowMatches n t}.Infinite at hBad_inf
    let Bad := {n ∈ K | ¬ rowMatches n t}
    let Fsub : Set ℕ := f '' Bad
    have hFsub_sub : Fsub ⊆ H := by rintro _ ⟨n, _, rfl⟩; exact nthElem_mem hHinf n
    have hFsub_inf : Fsub.Infinite := hBad_inf.image hf_strict.injective.injOn
    let SU : Set ℕ := {u | ∃ (n : ℕ) (hn : n ∈ Bad), u = rowStart n t (by
      have hcard : (rowsOf n).card = T := hn.1; omega)}
    have hSU_valid : ValidNonLastRowSel H Fsub R SU := by
      rw [validNonLastRowSel_iff]
      refine ⟨?_, ?_, ?_⟩
      · rintro u ⟨n, hn, rfl⟩
        have ht_n : t < (rowsOf n).card := by have : (rowsOf n).card = T := hn.1; omega
        exact (mem_sliceFinset_iff.1 ((rowsOf n).orderEmbOfFin_mem rfl ⟨t, ht_n⟩)).2.2
      · rintro u ⟨n, hn, rfl⟩
        have ht_n : t < (rowsOf n).card := by have : (rowsOf n).card = T := hn.1; omega
        have hm := mem_sliceFinset_iff.1 ((rowsOf n).orderEmbOfFin_mem rfl ⟨t, ht_n⟩)
        exact ⟨f n, f (n + 1), hf_con n, ⟨n, hn, rfl⟩, hm.1, hm.2.1⟩
      · intro f₁ f₂ hcon ⟨n, hn, hf₁eq⟩
        obtain ⟨n', hn1, hn2⟩ := (consecIn_iff_nthElem hHinf _ _).1 hcon
        have hnn' : n = n' := hf_strict.injective (hf₁eq.trans hn1)
        subst hnn' hn1 hn2
        have ht_n : t < (rowsOf n).card := by have : (rowsOf n).card = T := hn.1; omega
        have ht1_n : t + 1 < (rowsOf n).card := by have : (rowsOf n).card = T := hn.1; omega
        have hm := mem_sliceFinset_iff.1 ((rowsOf n).orderEmbOfFin_mem rfl ⟨t, ht_n⟩)
        have hm1 := mem_sliceFinset_iff.1 ((rowsOf n).orderEmbOfFin_mem rfl ⟨t + 1, ht1_n⟩)
        refine ⟨rowStart n t ht_n, hm.1, hm.2.1, ⟨n, hn, rfl⟩, ?_, ?_⟩
        · rintro u' h1 h2 ⟨m, hmBad, rfl⟩
          have ht_m : t < (rowsOf m).card := by have : (rowsOf m).card = T := hmBad.1; omega
          have hm' := mem_sliceFinset_iff.1 ((rowsOf m).orderEmbOfFin_mem rfl ⟨t, ht_m⟩)
          have hmn : m = n := frame_idx_inj hHinf hm'.1 hm'.2.1 h1 h2
          rcases hmn.symm with rfl; rfl
        · exact ⟨rowStart n (t + 1) ht1_n, hm1.2.2,
            ((rowsOf n).orderEmbOfFin rfl).strictMono
              (show (⟨t, ht_n⟩ : Fin (rowsOf n).card) < ⟨t + 1, ht1_n⟩ from Nat.lt_succ_self t),
            hm1.2.1⟩
    obtain ⟨EU, ED, hMatch⟩ := hStep Fsub hFsub_sub hFsub_inf SU hSU_valid
    let CU := {c | c ∈ C ∧ ∃ u u', u ∈ SU ∧ ConsecIn R u u' ∧ u ≤ c ∧ c < u'}
    let CD := {c | c ∈ C ∧ ∃ u u' u'', u ∈ SU ∧ ConsecIn R u u' ∧
      ConsecIn R u' u'' ∧ u' ≤ c ∧ c < u''}
    have hslice_eq : ∀ g₁ g₂, ConsecIn Fsub g₁ g₂ →
        ∃ (n : ℕ) (hn : n ∈ Bad), g₁ = f n ∧
          (∃ (ht : t < (rowsOf n).card) (ht1 : t + 1 < (rowsOf n).card),
            sliceFinset CU g₁ g₂ = sliceFinset C (rowStart n t ht) (rowEnd n t ht) ∧
            sliceFinset CD g₁ g₂ =
              sliceFinset C (rowStart n (t + 1) ht1) (rowEnd n (t + 1) ht1)) := by
      intro g₁ g₂ hcon
      have hcon' := (consecIn_iff Fsub g₁ g₂).1 hcon
      obtain ⟨n, hn, rfl⟩ := hcon'.1
      obtain ⟨n₂, hn₂, rfl⟩ := hcon'.2.1
      have hlt_n : n < n₂ := hf_strict.lt_iff_lt.1 hcon'.2.2.1
      have hfn1_le : f (n + 1) ≤ f n₂ := hf_strict.monotone (by omega)
      have ht_n : t < (rowsOf n).card := by have : (rowsOf n).card = T := hn.1; omega
      have ht1_n : t + 1 < (rowsOf n).card := by have : (rowsOf n).card = T := hn.1; omega
      have huniq_bad : ∀ m ∈ Bad, f n ≤ f m → f m < f n₂ → m = n := fun m hm h1 h2 ↦ by
        by_contra hne
        have hlt1 : f n < f m := lt_of_le_of_ne h1 (fun heq ↦ hne (hf_strict.injective heq).symm)
        exact hcon'.2.2.2 (f m) hlt1 h2 ⟨m, hm, rfl⟩
      have hm_u := mem_sliceFinset_iff.1 ((rowsOf n).orderEmbOfFin_mem rfl ⟨t, ht_n⟩)
      have hm_u1 := mem_sliceFinset_iff.1 ((rowsOf n).orderEmbOfFin_mem rfl ⟨t + 1, ht1_n⟩)
      have hend_eq : rowEnd n t ht_n = rowStart n (t + 1) ht1_n := by
        simp [rowEnd, rowStart, ht1_n]
      have hend1_le : rowEnd n (t + 1) ht1_n ≤ f (n + 1) := by
        dsimp only [rowEnd]
        split_ifs with h2
        · exact le_of_lt (mem_sliceFinset_iff.1 ((rowsOf n).orderEmbOfFin_mem rfl ⟨t + 2, h2⟩)).2.1
        · exact le_rfl
      refine ⟨n, hn, rfl, ht_n, ht1_n, ?_, ?_⟩
      · ext c
        simp only [mem_sliceFinset_iff, Set.mem_ofPred_eq, CU]
        constructor
        · rintro ⟨hc1, hc2, hcC, u, u', ⟨m, hmBad, rfl⟩, hcuu', huc, hcu'⟩
          have htm : t < (rowsOf m).card := by have : (rowsOf m).card = T := hmBad.1; omega
          have htm1 : t + 1 < (rowsOf m).card := by have : (rowsOf m).card = T := hmBad.1; omega
          have hu'_eq : u' = rowEnd m t htm :=
            (nextInInf_eq_of_consecIn hRinf hcuu').trans
              (nextInInf_eq_of_consecIn hRinf (hrow_consec m t htm)).symm
          subst hu'_eq
          have hm_m := mem_sliceFinset_iff.1 ((rowsOf m).orderEmbOfFin_mem rfl ⟨t, htm⟩)
          have hm_m1 := mem_sliceFinset_iff.1 ((rowsOf m).orderEmbOfFin_mem rfl ⟨t + 1, htm1⟩)
          have hrend_lt : rowEnd m t htm < f (m + 1) := by
            dsimp only [rowEnd]; simp only [htm1, ↓reduceDIte]; exact hm_m1.2.1
          have hmn : m = n := by
            by_cases hlt_m : m < n
            · have hle : f (m + 1) ≤ f n := hf_strict.monotone (by omega)
              omega
            · exact huniq_bad m hmBad (hf_strict.monotone (by omega))
                (lt_of_le_of_lt hm_m.1 (lt_of_le_of_lt huc hc2))
          subst hmn; exact ⟨huc, hcu', hcC⟩
        · rintro ⟨h1, h2, hcC⟩
          have hrend_le : rowEnd n t ht_n ≤ f (n + 1) := by rw [hend_eq]; exact le_of_lt hm_u1.2.1
          exact ⟨le_trans hm_u.1 h1, lt_of_lt_of_le h2 (le_trans hrend_le hfn1_le), hcC,
            rowStart n t ht_n, rowEnd n t ht_n, ⟨n, hn, rfl⟩, hrow_consec n t ht_n, h1, h2⟩
      · ext c
        simp only [mem_sliceFinset_iff, Set.mem_ofPred_eq, CD]
        constructor
        · rintro ⟨hc1, hc2, hcC, u, u', u'', ⟨m, hmBad, rfl⟩, hcon1, hcon2, hu'c, hcu''⟩
          have htm : t < (rowsOf m).card := by have : (rowsOf m).card = T := hmBad.1; omega
          have htm1 : t + 1 < (rowsOf m).card := by have : (rowsOf m).card = T := hmBad.1; omega
          have hu'_eq : u' = rowStart m (t + 1) htm1 := by
            have := (nextInInf_eq_of_consecIn hRinf hcon1).trans
              (nextInInf_eq_of_consecIn hRinf (hrow_consec m t htm)).symm
            simpa [rowEnd, rowStart, htm1] using this
          subst hu'_eq
          have hu''_eq : u'' = rowEnd m (t + 1) htm1 :=
            (nextInInf_eq_of_consecIn hRinf hcon2).trans
              (nextInInf_eq_of_consecIn hRinf (hrow_consec m (t + 1) htm1)).symm
          subst hu''_eq
          have hm_m1 := mem_sliceFinset_iff.1 ((rowsOf m).orderEmbOfFin_mem rfl ⟨t + 1, htm1⟩)
          have hrend_le : rowEnd m (t + 1) htm1 ≤ f (m + 1) := by
            dsimp only [rowEnd]
            split_ifs with h2
            · exact le_of_lt (mem_sliceFinset_iff.1
                ((rowsOf m).orderEmbOfFin_mem rfl ⟨t + 2, h2⟩)).2.1
            · exact le_rfl
          have hmn : m = n := by
            by_cases hlt_m : m < n
            · have hle : f (m + 1) ≤ f n := hf_strict.monotone (by omega)
              omega
            · exact huniq_bad m hmBad (hf_strict.monotone (by omega))
                (lt_of_le_of_lt hm_m1.1 (lt_of_le_of_lt hu'c hc2))
          subst hmn; exact ⟨hu'c, hcu'', hcC⟩
        · rintro ⟨h1, h2, hcC⟩
          exact ⟨le_trans hm_u1.1 h1, lt_of_lt_of_le h2 (le_trans hend1_le hfn1_le), hcC,
            rowStart n t ht_n, rowStart n (t + 1) ht1_n, rowEnd n (t + 1) ht1_n, ⟨n, hn, rfl⟩,
            by rw [← hend_eq]; exact hrow_consec n t ht_n, hrow_consec n (t + 1) ht1_n, h1, h2⟩
    have hBndCU : ¬ HasUnbCountBetween CU Fsub :=
      not_hasUnbCountBetween_of_slice_bdd (M := M_bd) fun g₁ g₂ hcon ↦ by
        obtain ⟨n, _, _, ht_n, ht1_n, hCUeq, _⟩ := hslice_eq g₁ g₂ hcon
        rw [hCUeq]
        refine le_trans (Finset.card_le_card fun x hx ↦ ?_) (hM_bd _ _ (hf_con n))
        have hmx := mem_sliceFinset_iff.1 hx
        have hmr := mem_sliceFinset_iff.1 ((rowsOf n).orderEmbOfFin_mem rfl ⟨t, ht_n⟩)
        have hrend_le : rowEnd n t ht_n ≤ f (n + 1) := by
          dsimp only [rowEnd]; simp only [ht1_n, ↓reduceDIte]
          exact le_of_lt
            (mem_sliceFinset_iff.1 ((rowsOf n).orderEmbOfFin_mem rfl ⟨t + 1, ht1_n⟩)).2.1
        exact mem_sliceFinset_iff.2 ⟨le_trans hmr.1 hmx.1, lt_of_lt_of_le hmx.2.1 hrend_le, hmx.2.2⟩
    have hBndCD : ¬ HasUnbCountBetween CD Fsub :=
      not_hasUnbCountBetween_of_slice_bdd (M := M_bd) fun g₁ g₂ hcon ↦ by
        obtain ⟨n, _, _, _, ht1_n, _, hCDeq⟩ := hslice_eq g₁ g₂ hcon
        rw [hCDeq]
        refine le_trans (Finset.card_le_card fun x hx ↦ ?_) (hM_bd _ _ (hf_con n))
        have hmx := mem_sliceFinset_iff.1 hx
        have hmr := mem_sliceFinset_iff.1 ((rowsOf n).orderEmbOfFin_mem rfl ⟨t + 1, ht1_n⟩)
        have hrend_le : rowEnd n (t + 1) ht1_n ≤ f (n + 1) := by
          dsimp only [rowEnd]
          split_ifs with h2
          · exact le_of_lt
              (mem_sliceFinset_iff.1 ((rowsOf n).orderEmbOfFin_mem rfl ⟨t + 2, h2⟩)).2.1
          · exact le_rfl
        exact mem_sliceFinset_iff.2 ⟨le_trans hmr.1 hmx.1, lt_of_lt_of_le hmx.2.1 hrend_le, hmx.2.2⟩
    have hNeCU : ∀ g₁ g₂, ConsecIn Fsub g₁ g₂ → ∃ x ∈ CU, g₁ ≤ x ∧ x < g₂ := by
      intro g₁ g₂ hcon
      obtain ⟨n, _, _, ht_n, _, hCUeq, _⟩ := hslice_eq g₁ g₂ hcon
      have hmr := mem_sliceFinset_iff.1 ((rowsOf n).orderEmbOfFin_mem rfl ⟨t, ht_n⟩)
      have hlt := ((consecIn_iff R _ _).1 (hrow_consec n t ht_n)).2.2.1
      have hmS : rowStart n t ht_n ∈ sliceFinset C (rowStart n t ht_n) (rowEnd n t ht_n) :=
        mem_sliceFinset_iff.2 ⟨le_rfl, hlt, hRC hmr.2.2⟩
      rw [← hCUeq] at hmS
      have h' := mem_sliceFinset_iff.1 hmS
      exact ⟨rowStart n t ht_n, h'.2.2, h'.1, h'.2.1⟩
    have hNeCD : ∀ g₁ g₂, ConsecIn Fsub g₁ g₂ → ∃ y ∈ CD, g₁ ≤ y ∧ y < g₂ := by
      intro g₁ g₂ hcon
      obtain ⟨n, _, _, _, ht1_n, _, hCDeq⟩ := hslice_eq g₁ g₂ hcon
      have hmr := mem_sliceFinset_iff.1 ((rowsOf n).orderEmbOfFin_mem rfl ⟨t + 1, ht1_n⟩)
      have hlt := ((consecIn_iff R _ _).1 (hrow_consec n (t + 1) ht1_n)).2.2.1
      have hmS : rowStart n (t + 1) ht1_n ∈
          sliceFinset C (rowStart n (t + 1) ht1_n) (rowEnd n (t + 1) ht1_n) :=
        mem_sliceFinset_iff.2 ⟨le_rfl, hlt, hRC hmr.2.2⟩
      rw [← hCDeq] at hmS
      have h' := mem_sliceFinset_iff.1 hmS
      exact ⟨rowStart n (t + 1) ht1_n, h'.2.2, h'.1, h'.2.1⟩
    obtain ⟨g₁, g₂, hcon, hcard, _, hP⟩ := @exists_frame_match_of_rowMatchSem (TMGridSym TM0TapeΓ Λ)
      ⟨.left default⟩ Fsub CU CD C C EU ED lblSet lblSet (fun _ _ ↦ True) (tmTile M)
      hFsub_inf hCinf hCinf (fun _ h ↦ (Set.mem_ofPred_eq ▸ h).1)
      (fun _ h ↦ (Set.mem_ofPred_eq ▸ h).1) hBndCU hBndCD hNeCU hNeCD
      (fun x hx ↦ (hPart x (Set.mem_ofPred_eq ▸ hx).1).1)
      (fun y hy ↦ (hPart y (Set.mem_ofPred_eq ▸ hy).1).1)
      (fun x hx ↦ (hPart x (Set.mem_ofPred_eq ▸ hx).1).2)
      (fun y hy ↦ (hPart y (Set.mem_ofPred_eq ▸ hy).1).2) hMatch
    obtain ⟨n, hnBad, _, ht_n, ht1_n, hCUeq, hCDeq⟩ := hslice_eq g₁ g₂ hcon
    apply hnBad.2
    have hcard' : (sliceFinset C (rowStart n t ht_n) (rowEnd n t ht_n)).card =
        (sliceFinset C (rowStart n (t + 1) ht1_n) (rowEnd n (t + 1) ht1_n)).card := by
      rw [← hCUeq, ← hCDeq, hcard]
    refine ⟨ht_n, ht1_n, hcard', fun j hj ↦ ?_⟩
    have hj' : j + 1 < (sliceFinset CU g₁ g₂).card := by rwa [hCUeq]
    obtain ⟨a₁, a₂, b₁, b₂, ha₁, ha₂, hb₁, hb₂, htile⟩ := hP j hj'
    have hcast : ∀ {S₁ S₂ : Finset ℕ} (hS : S₁ = S₂) {m₁ m₂ : ℕ} (hm₁ : S₁.card = m₁)
        (hm₂ : S₂.card = m₂) (hmn : m₁ = m₂) (i : Fin m₁),
        S₁.orderEmbOfFin hm₁ i = S₂.orderEmbOfFin hm₂ (i.cast hmn) := by
      intro S₁ S₂ hS m₁ m₂ hm₁ hm₂ hmn i; subst hS; subst hmn; rfl
    have heqU1 := hcast hCUeq rfl rfl (congrArg Finset.card hCUeq) ⟨j, by omega⟩
    have heqU2 := hcast hCUeq rfl rfl (congrArg Finset.card hCUeq) ⟨j + 1, hj'⟩
    have heqD1 := hcast hCDeq hcard.symm hcard'.symm (congrArg Finset.card hCUeq) ⟨j, by omega⟩
    have heqD2 := hcast hCDeq hcard.symm hcard'.symm (congrArg Finset.card hCUeq) ⟨j + 1, hj'⟩
    dsimp only [Fin.cast] at heqU1 heqU2 heqD1 heqD2
    rw [heqU1] at ha₁; rw [heqU2] at ha₂; rw [heqD1] at hb₁; rw [heqD2] at hb₂
    have hm1 := (mem_sliceFinset_iff.1 ((sliceFinset C (rowStart n t ht_n)
      (rowEnd n t ht_n)).orderEmbOfFin_mem rfl ⟨j, by omega⟩)).2.2
    have hm2 := (mem_sliceFinset_iff.1 ((sliceFinset C (rowStart n t ht_n)
      (rowEnd n t ht_n)).orderEmbOfFin_mem rfl ⟨j + 1, hj⟩)).2.2
    have hm3 := (mem_sliceFinset_iff.1 ((sliceFinset C (rowStart n (t + 1) ht1_n)
      (rowEnd n (t + 1) ht1_n)).orderEmbOfFin_mem hcard'.symm ⟨j, by omega⟩)).2.2
    have hm4 := (mem_sliceFinset_iff.1 ((sliceFinset C (rowStart n (t + 1) ht1_n)
      (rowEnd n (t + 1) ht1_n)).orderEmbOfFin_mem hcard'.symm ⟨j + 1, hj⟩)).2.2
    rw [hcellLbl_eq _ hm1 a₁ ha₁, hcellLbl_eq _ hm2 a₂ ha₂,
      hcellLbl_eq _ hm3 b₁ hb₁, hcellLbl_eq _ hm4 b₂ hb₂]
    exact htile
  -- Step 2b: Bad frames for `inputMatch` (where `Enc` slice doesn't match `Vis` slice) are finite.
  let encMatches : ℕ → Prop := fun n ↦
    ∃ hcard : (sliceFinset Vis (f n) (f (n + 1))).card = (sliceFinset Enc (f n) (f (n + 1))).card,
      ∀ j : Fin (sliceFinset Vis (f n) (f (n + 1))).card,
        ∃ o : Option α,
          u ((sliceFinset Vis (f n) (f (n + 1))).orderEmbOfFin rfl j) = some o ∧
          ((sliceFinset Enc (f n) (f (n + 1))).orderEmbOfFin hcard.symm j : ℕ) ∈ encLblSet o
  have hBadEnc_fin : {n ∈ K | ¬ encMatches n}.Finite := by
    by_contra hBad_inf
    change {n ∈ K | ¬ encMatches n}.Infinite at hBad_inf
    let Bad := {n ∈ K | ¬ encMatches n}
    let Fsub : Set ℕ := f '' Bad
    have hFsub_sub : Fsub ⊆ H := by rintro _ ⟨n, _, rfl⟩; exact nthElem_mem hHinf n
    have hFsub_inf : Fsub.Infinite := hBad_inf.image hf_strict.injective.injOn
    obtain ⟨EU, ED, hMatch⟩ := hInpMatch Fsub hFsub_sub hFsub_inf
    let CU := {c | c ∈ Vis ∧ ∃ h h', h ∈ Fsub ∧ ConsecIn H h h' ∧ h ≤ c ∧ c < h'}
    let CD := {c | c ∈ Enc ∧ ∃ h h', h ∈ Fsub ∧ ConsecIn H h h' ∧ h ≤ c ∧ c < h'}
    have hslice_eq : ∀ g₁ g₂, ConsecIn Fsub g₁ g₂ →
        ∃ n ∈ Bad, g₁ = f n ∧
          sliceFinset CU g₁ g₂ = sliceFinset Vis (f n) (f (n + 1)) ∧
          sliceFinset CD g₁ g₂ = sliceFinset Enc (f n) (f (n + 1)) := by
      intro g₁ g₂ hcon
      have hcon' := (consecIn_iff Fsub g₁ g₂).1 hcon
      obtain ⟨n, hn, rfl⟩ := hcon'.1
      obtain ⟨n₂, _, rfl⟩ := hcon'.2.1
      have hfn1_le : f (n + 1) ≤ f n₂ := hf_strict.monotone (by
        have := hf_strict.lt_iff_lt.1 hcon'.2.2.1; omega)
      have huniq : ∀ m ∈ Bad, f n ≤ f m → f m < f n₂ → m = n := fun m hm h1 h2 ↦ by
        by_contra hne
        have hlt1 : f n < f m := lt_of_le_of_ne h1 (fun heq ↦ hne (hf_strict.injective heq).symm)
        exact hcon'.2.2.2 (f m) hlt1 h2 ⟨m, hm, rfl⟩
      refine ⟨n, hn, rfl, ?_, ?_⟩
      · ext c
        simp only [mem_sliceFinset_iff, Set.mem_ofPred_eq, CU]
        constructor
        · rintro ⟨hc1, hc2, hcVis, h, h', ⟨m, hm, rfl⟩, hch, h1, h2⟩
          obtain ⟨m', hm1, hm2⟩ := (consecIn_iff_nthElem hHinf _ _).1 hch
          have hmm : m = m' := hf_strict.injective hm1
          subst hmm hm2
          have hmn : m = n := by
            by_cases hlt_m : m < n
            · have hle : f (m + 1) ≤ f n := hf_strict.monotone (by omega)
              have h2' : c < f (m + 1) := h2
              omega
            · exact huniq m hm (hf_strict.monotone (by omega)) (lt_of_le_of_lt h1 hc2)
          subst hmn; exact ⟨h1, h2, hcVis⟩
        · rintro ⟨h1, h2, hcVis⟩
          exact ⟨h1, lt_of_lt_of_le h2 hfn1_le, hcVis, f n, f (n + 1), ⟨n, hn, rfl⟩, hf_con n,
            h1, h2⟩
      · ext c
        simp only [mem_sliceFinset_iff, Set.mem_ofPred_eq, CD]
        constructor
        · rintro ⟨hc1, hc2, hcEnc, h, h', ⟨m, hm, rfl⟩, hch, h1, h2⟩
          obtain ⟨m', hm1, hm2⟩ := (consecIn_iff_nthElem hHinf _ _).1 hch
          have hmm : m = m' := hf_strict.injective hm1
          subst hmm hm2
          have hmn : m = n := by
            by_cases hlt_m : m < n
            · have hle : f (m + 1) ≤ f n := hf_strict.monotone (by omega)
              have h2' : c < f (m + 1) := h2
              omega
            · exact huniq m hm (hf_strict.monotone (by omega)) (lt_of_le_of_lt h1 hc2)
          subst hmn; exact ⟨h1, h2, hcEnc⟩
        · rintro ⟨h1, h2, hcEnc⟩
          exact ⟨h1, lt_of_lt_of_le h2 hfn1_le, hcEnc, f n, f (n + 1), ⟨n, hn, rfl⟩, hf_con n,
            h1, h2⟩
    obtain ⟨M_vis, hM_vis⟩ := card_sliceFinset_bounded_of_not_unb hHinf hBndVis
    have hBndCU : ¬ HasUnbCountBetween CU Fsub :=
      not_hasUnbCountBetween_of_slice_bdd (M := M_vis) fun g₁ g₂ hcon ↦ by
        obtain ⟨n, _, _, hCUeq, _⟩ := hslice_eq g₁ g₂ hcon
        rw [hCUeq]; exact hM_vis _ _ (hf_con n)
    have hBndCD : ¬ HasUnbCountBetween CD Fsub :=
      not_hasUnbCountBetween_of_slice_bdd (M := M_bd) fun g₁ g₂ hcon ↦ by
        obtain ⟨n, _, _, _, hCDeq⟩ := hslice_eq g₁ g₂ hcon
        rw [hCDeq]
        refine le_trans (Finset.card_le_card fun x hx ↦ ?_) (hM_bd _ _ (hf_con n))
        have hm := mem_sliceFinset_iff.1 hx
        exact mem_sliceFinset_iff.2 ⟨hm.1, hm.2.1, hEncC hm.2.2⟩
    have hNeCU : ∀ g₁ g₂, ConsecIn Fsub g₁ g₂ → ∃ x ∈ CU, g₁ ≤ x ∧ x < g₂ := by
      intro g₁ g₂ hcon
      obtain ⟨n, _, _, hCUeq, _⟩ := hslice_eq g₁ g₂ hcon
      have hm : f n ∈ sliceFinset Vis (f n) (f (n + 1)) :=
        mem_sliceFinset_iff.2 ⟨le_rfl, hf_strict (Nat.lt_succ_self n), hHVis (nthElem_mem hHinf n)⟩
      rw [← hCUeq] at hm
      have h' := mem_sliceFinset_iff.1 hm
      exact ⟨f n, h'.2.2, h'.1, h'.2.1⟩
    have hNeCD : ∀ g₁ g₂, ConsecIn Fsub g₁ g₂ → ∃ y ∈ CD, g₁ ≤ y ∧ y < g₂ := by
      intro g₁ g₂ hcon
      obtain ⟨n, _, _, _, hCDeq⟩ := hslice_eq g₁ g₂ hcon
      have hcon0 := hrow_consec n 0 (hrows_pos n)
      rw [hrow0_eq n] at hcon0
      obtain ⟨h₀, h₁, _, _, hh₀_gt, _, _, _, hcon_h01, hh₁_lt, _, _, _, _, _, hh₁Enc, _⟩ :=
        hVarInit (f n) (f (n + 1)) (rowEnd n 0 (hrows_pos n)) (hf_con n) hcon0
      have hrend_le : rowEnd n 0 (hrows_pos n) ≤ f (n + 1) := by
        dsimp only [rowEnd]
        split_ifs with h2
        · exact le_of_lt (mem_sliceFinset_iff.1 ((rowsOf n).orderEmbOfFin_mem rfl ⟨1, h2⟩)).2.1
        · exact le_rfl
      have hh₁_ge : f n ≤ h₁ := le_of_lt (lt_trans hh₀_gt ((consecIn_iff C h₀ h₁).1 hcon_h01).2.2.1)
      have hm : h₁ ∈ sliceFinset Enc (f n) (f (n + 1)) :=
        mem_sliceFinset_iff.2 ⟨hh₁_ge, lt_of_lt_of_le hh₁_lt hrend_le, hh₁Enc⟩
      rw [← hCDeq] at hm
      have h' := mem_sliceFinset_iff.1 hm
      exact ⟨h₁, h'.2.2, h'.1, h'.2.1⟩
    obtain ⟨g₁, g₂, hcon, hcard, hQ, _⟩ :=
      exists_frame_match_of_rowMatchSem hFsub_inf hVis_inf hCinf
      (fun _ h ↦ (Set.mem_ofPred_eq ▸ h).1) (fun _ h ↦ hEncC (Set.mem_ofPred_eq ▸ h).1)
      hBndCU hBndCD hNeCU hNeCD
      (fun x hx ↦ by
        have hx' := (Set.mem_ofPred_eq ▸ hx).1
        cases hux : u x with
        | none => exact absurd hux hx'.2
        | some o => exact ⟨o, hux⟩)
      (fun y hy ↦ (hEncPart y (Set.mem_ofPred_eq ▸ hy).1).1)
      (fun _ _ _ _ h1 h2 ↦
        Option.some.inj (Eq.trans (Eq.symm (show u _ = _ from h1)) (show u _ = _ from h2)))
      (fun y hy ↦ (hEncPart y (Set.mem_ofPred_eq ▸ hy).1).2) hMatch
    obtain ⟨n, hnBad, _, hCUeq, hCDeq⟩ := hslice_eq g₁ g₂ hcon
    apply hnBad.2
    have hcard' : (sliceFinset Vis (f n) (f (n + 1))).card =
        (sliceFinset Enc (f n) (f (n + 1))).card := by
      rw [← hCUeq, ← hCDeq, hcard]
    refine ⟨hcard', fun j ↦ ?_⟩
    have hj' : j.1 < (sliceFinset CU g₁ g₂).card := by rw [hCUeq]; exact j.2
    obtain ⟨a, b, ha, hb, hab⟩ := hQ ⟨j.1, hj'⟩
    subst hab
    have hcast : ∀ {S₁ S₂ : Finset ℕ} (hS : S₁ = S₂) {m₁ m₂ : ℕ} (hm₁ : S₁.card = m₁)
        (hm₂ : S₂.card = m₂) (hmn : m₁ = m₂) (i : Fin m₁),
        S₁.orderEmbOfFin hm₁ i = S₂.orderEmbOfFin hm₂ (i.cast hmn) := by
      intro S₁ S₂ hS m₁ m₂ hm₁ hm₂ hmn i; subst hS; subst hmn; rfl
    have heqU := hcast hCUeq rfl rfl (congrArg Finset.card hCUeq) ⟨j.1, hj'⟩
    have heqD := hcast hCDeq hcard.symm hcard'.symm (congrArg Finset.card hCUeq) ⟨j.1, hj'⟩
    dsimp only [Fin.cast] at heqU heqD
    rw [heqU] at ha; rw [heqD] at hb
    exact ⟨a, ha, hb⟩
  -- Step 3: Pick one good frame `n ∈ K` with `n ≥ N₀`, all row matches, and `encMatches n`!
  have hUnion_fin :
      ((⋃ t ∈ Finset.range (T - 1), {n ∈ K | ¬ rowMatches n t}) ∪
        {n ∈ K | ¬ encMatches n} ∪ {n : ℕ | n < N₀}).Finite :=
    (((Finset.range (T - 1)).finite_toSet.biUnion fun t ht ↦
      hBadRow_fin t (by have := Finset.mem_range.1 ht; omega)).union hBadEnc_fin).union
      (Set.finite_lt_nat N₀)
  obtain ⟨n, hnK, hnGood⟩ := ((Set.infinite_coe_iff.1 hK_inf).sdiff hUnion_fin).nonempty
  have hrows_n : (rowsOf n).card = T := hnK
  have hn_ge : N₀ ≤ n := by
    by_contra hlt; push Not at hlt
    exact hnGood (Or.inr hlt)
  have hEnc_n : encMatches n := by
    by_contra hbad; exact hnGood (Or.inl (Or.inr ⟨hnK, hbad⟩))
  have hGood_all : ∀ t, t + 1 < T → rowMatches n t := fun t htT ↦ by
    by_contra hbad
    exact hnGood (Or.inl (Or.inl (Set.mem_biUnion (Finset.mem_range.2 (by omega)) ⟨hnK, hbad⟩)))
  -- Step 4: Build the `T × W` grid `g` from frame `n`!
  let rowCells : Fin T → Finset ℕ := fun t ↦
    sliceFinset C (rowStart n t.1 (by omega)) (rowEnd n t.1 (by omega))
  let W := (rowCells ⟨0, by omega⟩).card
  have hrow_card : ∀ t : Fin T, (rowCells t).card = W := by
    rintro ⟨t, ht⟩
    induction t with
    | zero => rfl
    | succ t ih =>
      obtain ⟨ht_n, ht1_n, hcard, _⟩ := hGood_all t ht
      exact hcard.symm.trans (ih (by omega))
  have hW_ge2 : 2 ≤ W := by
    obtain ⟨c, hcC, hc1, hc2⟩ := (hRowLoc _ _ (hrow_consec n 0 (by omega))).1
    have hr0_mem : rowStart n 0 (by omega) ∈ rowCells ⟨0, by omega⟩ := by
      have hm := mem_sliceFinset_iff.1 ((rowsOf n).orderEmbOfFin_mem rfl ⟨0, by omega⟩)
      exact mem_sliceFinset_iff.2 ⟨le_rfl, lt_trans hc1 hc2, hRC hm.2.2⟩
    have hc_mem : c ∈ rowCells ⟨0, by omega⟩ :=
      mem_sliceFinset_iff.2 ⟨le_of_lt hc1, hc2, hcC⟩
    have hsub : ({rowStart n 0 (by omega), c} : Finset ℕ) ⊆ rowCells ⟨0, by omega⟩ := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have := Finset.card_le_card hsub
    rw [Finset.card_pair (ne_of_lt hc1)] at this; exact this
  let g : Fin T → Fin W → TMGridSym TM0TapeΓ Λ := fun t j ↦
    cellLbl ((rowCells t).orderEmbOfFin (hrow_card t) j)
  have hfirst_eq : ∀ t : Fin T,
      ((rowCells t).orderEmbOfFin (hrow_card t) ⟨0, by omega⟩ : ℕ) = rowStart n t.1 (by omega) := by
    intro t
    have hm0 := mem_sliceFinset_iff.1 ((rowCells t).orderEmbOfFin_mem (hrow_card t) ⟨0, by omega⟩)
    have hrm := mem_sliceFinset_iff.1 ((rowsOf n).orderEmbOfFin_mem rfl ⟨t.1, by omega⟩)
    have hcon := (consecIn_iff R _ _).1 (hrow_consec n t.1 (by omega))
    have hrs_mem : rowStart n t.1 (by omega) ∈ rowCells t :=
      mem_sliceFinset_iff.2 ⟨le_rfl, hcon.2.2.1, hRC hrm.2.2⟩
    have hr := (rowCells t).range_orderEmbOfFin (hrow_card t)
    obtain ⟨j, hjeq⟩ := show rowStart n t.1 (by omega) ∈
        Set.range ((rowCells t).orderEmbOfFin (hrow_card t)) by rw [hr]; exact hrs_mem
    have hle : (rowCells t).orderEmbOfFin (hrow_card t) ⟨0, by omega⟩ ≤
        rowStart n t.1 (by omega) := by
      rw [← hjeq]; exact ((rowCells t).orderEmbOfFin (hrow_card t)).monotone (Nat.zero_le j.1)
    exact le_antisymm hle hm0.1
  let wIn : List TM0TapeΓ := [tm0Hdr0, tm0Hdr1] ++ v₀.flatMap (tm0LetterBlock e)
  rw [hasValidTMGrid_iff]
  refine ⟨T, W, g, (isValidTMGrid_iff M wIn g).2 ⟨hT_pos, hW_ge2, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- Row 0 matches `wIn = [tm0Hdr0, tm0Hdr1] ++ v₀.flatMap (tm0LetterBlock e)`!
    intro _
    have hcon0 := hrow_consec n 0 (by omega)
    rw [hrow0_eq n] at hcon0
    obtain ⟨h₀pos, h₁pos, endW, hh₀C, hh₀_gt, hh₀_lt, hleft, hhead, hcon01, hh₁_lt, hh₁_lbl,
        hh₁_le_end, hend_lt_r1, ⟨cR, hcRC, hcR1, hcR2⟩, hright,
        hh₁Enc, hendEnc, hh₁_none, hEnc_range, hStepEnc⟩ :=
      hVarInit (f n) (f (n + 1)) (rowEnd n 0 (by omega)) (hf_con n) hcon0
    have hrend_le : rowEnd n 0 (by omega) ≤ f (n + 1) := by
      dsimp only [rowEnd]
      split_ifs with h2
      · exact le_of_lt (mem_sliceFinset_iff.1 ((rowsOf n).orderEmbOfFin_mem rfl ⟨1, h2⟩)).2.1
      · exact le_rfl
    -- Show `Enc` slice on frame `n` carries `none :: v₀.map some`!
    obtain ⟨hcardVE, hMatchVE⟩ := hEnc_n
    have hVis_slice_eq : sliceFinset Vis (f n) (f (n + 1)) =
        sliceFinset {i | u i ≠ none} (f n) (f (n + 1)) := by
      have hpos : pos0 ≤ f n := (nthElem_mem hHinf n).1
      ext x; simp only [mem_sliceFinset_iff, Vis, Set.mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2, _, hne⟩ ↦ ⟨h1, h2, hne⟩,
        fun ⟨h1, h2, hne⟩ ↦ ⟨h1, h2, le_trans hpos h1, hne⟩⟩
    have hofFn_eq : List.ofFn (fun j : Fin (sliceFinset {i | u i ≠ none} (f n) (f (n + 1))).card ↦
        (u ((sliceFinset {i | u i ≠ none} (f n) (f (n + 1))).orderEmbOfFin rfl j)).getD default) =
        none :: v₀.map some := by
      rw [← extract_reduceOption_eq_of_sliceFinset u (le_of_lt (hf_strict (Nat.lt_succ_self n)))]
      exact hblk_v₀ n hn_ge
    have hcardVis : (sliceFinset Vis (f n) (f (n + 1))).card = v₀.length + 1 := by
      have := congrArg List.length hofFn_eq
      simp only [List.length_ofFn, List.length_cons, List.length_map] at this
      rwa [hVis_slice_eq]
    have hcardEnc : (sliceFinset Enc (f n) (f (n + 1))).card = v₀.length + 1 :=
      hcardVE.symm.trans hcardVis
    have hEnc_lbl : ∀ j : Fin (v₀.length + 1),
        ((sliceFinset Enc (f n) (f (n + 1))).orderEmbOfFin hcardEnc j : ℕ) ∈
          encLblSet (none :: v₀.map some)[j.1] := by
      intro j
      have hjV : j.1 < (sliceFinset Vis (f n) (f (n + 1))).card := by rw [hcardVis]; exact j.2
      obtain ⟨o, huo, henco⟩ := hMatchVE ⟨j.1, hjV⟩
      have hget := congrArg (fun l : List (Option α) ↦ l[j.1]?) hofFn_eq
      have hjRaw : j.1 < (sliceFinset {i | u i ≠ none} (f n) (f (n + 1))).card := by
        rwa [← hVis_slice_eq]
      rw [List.getElem?_eq_getElem (by simp only [List.length_ofFn]; exact hjRaw),
        List.getElem?_eq_getElem (by simp only [List.length_cons, List.length_map]; exact j.2)]
        at hget
      simp only [List.getElem_ofFn, Option.some.injEq] at hget
      have hposV : (sliceFinset {i | u i ≠ none} (f n) (f (n + 1))).orderEmbOfFin rfl ⟨j.1, hjRaw⟩ =
          (sliceFinset Vis (f n) (f (n + 1))).orderEmbOfFin rfl ⟨j.1, hjV⟩ :=
        orderEmbOfFin_eq_cast hVis_slice_eq.symm rfl rfl (congrArg Finset.card hVis_slice_eq.symm)
          ⟨j.1, hjRaw⟩
      rw [hposV, huo] at hget
      have ho_eq : o = (none :: v₀.map some)[j.1] := hget
      have hposE : (sliceFinset Enc (f n) (f (n + 1))).orderEmbOfFin hcardEnc j =
          (sliceFinset Enc (f n) (f (n + 1))).orderEmbOfFin hcardVE.symm ⟨j.1, hjV⟩ :=
        orderEmbOfFin_eq_cast rfl hcardEnc hcardVE.symm hcardVis.symm j
      rw [hposE, ← ho_eq]
      exact henco
    have hch_v₀ : IsRightChain C lblSet h₁pos endW (v₀.flatMap (tm0LetterBlock e)) :=
      isRightChain_of_encSlice e (fun x hx ↦ (hEncPart x hx).2)
        (le_of_lt (lt_trans hh₀_gt ((consecIn_iff C h₀pos h₁pos).1 hcon01).2.2.1))
        hh₁_le_end (lt_of_lt_of_le hend_lt_r1 hrend_le) hh₁Enc hendEnc hEnc_range hStepEnc
        hcardEnc hEnc_lbl
    have hch_full : IsRightChain C lblSet h₀pos endW wIn.tail := by
      change IsRightChain C lblSet h₀pos endW (tm0Hdr1 :: v₀.flatMap (tm0LetterBlock e))
      rw [isRightChain_cons]
      exact ⟨h₁pos, hcon01, hh₁_lbl, hch_v₀⟩
    have hrc0 : rowCells ⟨0, by omega⟩ = sliceFinset C (f n) (rowEnd n 0 (by omega)) := by
      dsimp only [rowCells]; rw [hrow0_eq n]
    have hh₀_mem : h₀pos ∈ sliceFinset C (f n) (rowEnd n 0 (by omega)) :=
      mem_sliceFinset_iff.2 ⟨le_of_lt hh₀_gt, hh₀_lt, hh₀C⟩
    have hr0 := (sliceFinset C (f n) (rowEnd n 0 (by omega))).range_orderEmbOfFin rfl
    obtain ⟨h₀fin, hh₀eq⟩ := show h₀pos ∈
        Set.range ((sliceFinset C (f n) (rowEnd n 0 (by omega))).orderEmbOfFin rfl) by
      rw [hr0]; exact hh₀_mem
    have hW0 : (sliceFinset C (f n) (rowEnd n 0 (by omega))).card = W := by rw [← hrc0]
    have hcast0 : ∀ (j : Fin W),
        (rowCells ⟨0, by omega⟩).orderEmbOfFin (hrow_card ⟨0, by omega⟩) j =
          (sliceFinset C (f n) (rowEnd n 0 (by omega))).orderEmbOfFin rfl
            ⟨j.1, by rw [hW0]; exact j.2⟩ := fun j ↦ by
      have hcast : ∀ {S₁ S₂ : Finset ℕ} (hS : S₁ = S₂) {m₁ m₂ : ℕ} (hm₁ : S₁.card = m₁)
          (hm₂ : S₂.card = m₂) (hmn : m₁ = m₂) (i : Fin m₁),
          S₁.orderEmbOfFin hm₁ i = S₂.orderEmbOfFin hm₂ (i.cast hmn) := by
        intro S₁ S₂ hS m₁ m₂ hm₁ hm₂ hmn i; subst hS; subst hmn; rfl
      exact hcast hrc0 (hrow_card ⟨0, by omega⟩) rfl hW0.symm j
    have hh₀_ge1 : 1 ≤ h₀fin.1 := by
      by_contra h0
      have hz : h₀fin = ⟨0, by omega⟩ := Fin.ext (show h₀fin.1 = 0 by omega)
      have h0eq : h₀pos = f n := by
        rw [← hh₀eq, hz]
        have := (hcast0 ⟨0, by omega⟩).symm
        rw [hfirst_eq ⟨0, by omega⟩, hrow0_eq n] at this
        exact this
      omega
    obtain ⟨hlen, hend_eq, htail_lbl⟩ :=
      isRightChain_slice h₀fin.2 hh₀eq.symm (lt_trans hcR1 hcR2) hch_full
    have hcR_mem : cR ∈ sliceFinset C (f n) (rowEnd n 0 (by omega)) := by
      have hmEnd := mem_sliceFinset_iff.1
        ((sliceFinset C (f n) (rowEnd n 0 (by omega))).orderEmbOfFin_mem rfl
          ⟨h₀fin.1 + wIn.tail.length, hlen⟩)
      exact mem_sliceFinset_iff.2 ⟨le_trans hmEnd.1 (le_of_lt (hend_eq ▸ hcR1)), hcR2, hcRC⟩
    obtain ⟨cRfin, hcReq⟩ := show cR ∈
        Set.range ((sliceFinset C (f n) (rowEnd n 0 (by omega))).orderEmbOfFin rfl) by
      rw [hr0]; exact hcR_mem
    have hlt_cR : h₀fin.1 + wIn.tail.length < cRfin.1 := by
      have hlt' : (sliceFinset C (f n) (rowEnd n 0 (by omega))).orderEmbOfFin rfl
          ⟨h₀fin.1 + wIn.tail.length, hlen⟩ <
          (sliceFinset C (f n) (rowEnd n 0 (by omega))).orderEmbOfFin rfl cRfin := by
        rw [← hend_eq, hcReq]; exact hcR1
      exact ((sliceFinset C (f n) (rowEnd n 0 (by omega))).orderEmbOfFin rfl).strictMono.lt_iff_lt.1
        hlt'
    rw [isTMInitRow_iff]
    refine ⟨h₀fin.1, hh₀_ge1, by have := cRfin.2; omega, ?_, ?_, ?_, ?_⟩
    · intro c hc
      have hcW0 : c.1 < (sliceFinset C (f n) (rowEnd n 0 (by omega))).card := by rw [hW0]; exact c.2
      have hlt : ((rowCells ⟨0, by omega⟩).orderEmbOfFin
          (hrow_card ⟨0, by omega⟩) c : ℕ) < h₀pos := by
        rw [hcast0 c, ← hh₀eq]
        exact ((sliceFinset C (f n) (rowEnd n 0 (by omega))).orderEmbOfFin rfl).strictMono
          (show (⟨c.1, hcW0⟩ : Fin _) < h₀fin from hc)
      have hm := mem_sliceFinset_iff.1
        ((sliceFinset C (f n) (rowEnd n 0 (by omega))).orderEmbOfFin_mem rfl ⟨c.1, hcW0⟩)
      rw [← hcast0 c] at hm
      exact hcellLbl_eq _ hm.2.2 _ (hleft _ hm.2.2 hm.1 hlt)
    · intro hh
      have heq : ((rowCells ⟨0, by omega⟩).orderEmbOfFin (hrow_card ⟨0, by omega⟩)
          ⟨h₀fin.1, hh⟩ : ℕ) = h₀pos := by rw [hcast0 ⟨h₀fin.1, hh⟩]; exact hh₀eq
      dsimp only [g]; rw [heq]
      exact hcellLbl_eq _ hh₀C _ hhead
    · intro i hi hc
      have hcW0 : h₀fin.1 + 1 + i < (sliceFinset C (f n) (rowEnd n 0 (by omega))).card := by omega
      dsimp only [g]; rw [hcast0 ⟨h₀fin.1 + 1 + i, hc⟩]
      have hm := mem_sliceFinset_iff.1
        ((sliceFinset C (f n) (rowEnd n 0 (by omega))).orderEmbOfFin_mem rfl
          ⟨h₀fin.1 + 1 + i, hcW0⟩)
      exact hcellLbl_eq _ hm.2.2 _ (htail_lbl i hi hcW0)
    · intro c hc
      have hcW0 : c.1 < (sliceFinset C (f n) (rowEnd n 0 (by omega))).card := by rw [hW0]; exact c.2
      have hgt : endW < ((rowCells ⟨0, by omega⟩).orderEmbOfFin
          (hrow_card ⟨0, by omega⟩) c : ℕ) := by
        rw [hcast0 c, hend_eq]
        exact ((sliceFinset C (f n) (rowEnd n 0 (by omega))).orderEmbOfFin rfl).strictMono
          (show (⟨h₀fin.1 + wIn.tail.length, hlen⟩ : Fin _) < ⟨c.1, hcW0⟩ by
            change h₀fin.1 + wIn.tail.length < c.1; omega)
      have hm := mem_sliceFinset_iff.1
        ((sliceFinset C (f n) (rowEnd n 0 (by omega))).orderEmbOfFin_mem rfl ⟨c.1, hcW0⟩)
      rw [← hcast0 c] at hm
      exact hcellLbl_eq _ hm.2.2 _ (hright _ hm.2.2 hgt hm.2.1)
  · -- Left edge of every row
    intro t _
    obtain ⟨s, hs, hleft⟩ := (hRowLoc _ _ (hrow_consec n t.1 (by omega))).2.1
    dsimp only [g]; rw [hfirst_eq t]
    have hrm := mem_sliceFinset_iff.1 ((rowsOf n).orderEmbOfFin_mem rfl ⟨t.1, by omega⟩)
    rw [hcellLbl_eq _ (hRC hrm.2.2) s hs]; exact hleft
  · -- Right edge of every row
    intro t _
    have hcon := hrow_consec n t.1 (by omega)
    let cL := ((rowCells t).orderEmbOfFin (hrow_card t) ⟨W - 1, by omega⟩ : ℕ)
    have hmL := mem_sliceFinset_iff.1
      ((rowCells t).orderEmbOfFin_mem (hrow_card t) ⟨W - 1, by omega⟩)
    have hIsLast : IsLastInFrame R C cL := by
      rw [isLastInFrame_iff]
      refine ⟨rowStart n t.1 (by omega), rowEnd n t.1 (by omega), hcon, hmL.1, hmL.2.1, hmL.2.2,
        fun z hzC hz2 ↦ ?_⟩
      by_cases hz1 : rowStart n t.1 (by omega) ≤ z
      · have hzS : z ∈ rowCells t := mem_sliceFinset_iff.2 ⟨hz1, hz2, hzC⟩
        have hr := (rowCells t).range_orderEmbOfFin (hrow_card t)
        obtain ⟨j, rfl⟩ := show z ∈ Set.range ((rowCells t).orderEmbOfFin (hrow_card t)) by
          rw [hr]; exact hzS
        exact ((rowCells t).orderEmbOfFin (hrow_card t)).monotone
          (show j ≤ ⟨W - 1, by omega⟩ by have := j.2; change j.1 ≤ W - 1; omega)
      · exact le_trans (le_of_lt (not_le.1 hz1)) hmL.1
    obtain ⟨s, hs, hright⟩ := (hRowLoc _ _ hcon).2.2.1 cL hIsLast
    dsimp only [g]; rw [hcellLbl_eq cL hmL.2.2 s hs]; exact hright
  · -- Horizontal adjacency on every row
    intro t c hc
    have hcon := hrow_consec n t.1 (by omega)
    have hcast : ∀ (i : Fin W),
        (rowCells t).orderEmbOfFin (hrow_card t) i =
          (rowCells t).orderEmbOfFin rfl ⟨i.1, (hrow_card t).symm ▸ i.2⟩ := fun i ↦ by
      have h := fun {m₁ m₂ : ℕ} (hm₁ : (rowCells t).card = m₁) (hm₂ : (rowCells t).card = m₂)
          (hmn : m₁ = m₂) (j : Fin m₁) ↦ (by subst hmn; rfl :
            (rowCells t).orderEmbOfFin hm₁ j = (rowCells t).orderEmbOfFin hm₂ (j.cast hmn))
      exact h (hrow_card t) rfl (hrow_card t).symm i
    have hconC : ConsecIn C ((rowCells t).orderEmbOfFin (hrow_card t) c)
        ((rowCells t).orderEmbOfFin (hrow_card t) ⟨c.1 + 1, hc⟩) := by
      rw [hcast c, hcast ⟨c.1 + 1, hc⟩]
      exact consecIn_orderEmbOfFin ((hrow_card t).symm ▸ hc)
    have hm1 := mem_sliceFinset_iff.1 ((rowCells t).orderEmbOfFin_mem (hrow_card t) c)
    have hm2 := mem_sliceFinset_iff.1 ((rowCells t).orderEmbOfFin_mem (hrow_card t) ⟨c.1 + 1, hc⟩)
    obtain ⟨a, b, ha, hb, hH⟩ := (hRowLoc _ _ hcon).2.2.2 _ _ hm1.1 hm2.2.1 hconC
    dsimp only [g]; rw [hcellLbl_eq _ hm1.2.2 a ha, hcellLbl_eq _ hm2.2.2 b hb]; exact hH
  · -- Vertical `tmTile M` on every adjacent pair of rows
    intro t ht c hc
    obtain ⟨ht_n, ht1_n, hcard, htile⟩ := hGood_all t.1 ht
    have hc' : c.1 + 1 < (rowCells t).card := by rw [hrow_card t]; exact hc
    have h := htile c.1 hc'
    have hcast : ∀ {S : Finset ℕ} {m₁ m₂ : ℕ} (hm₁ : S.card = m₁) (hm₂ : S.card = m₂)
        (hmn : m₁ = m₂) (i : Fin m₁), S.orderEmbOfFin hm₁ i = S.orderEmbOfFin hm₂ (i.cast hmn) := by
      intro S m₁ m₂ hm₁ hm₂ hmn i; subst hmn; rfl
    have h1 := hcast (S := rowCells t) rfl (hrow_card t) (hrow_card t) ⟨c.1, Nat.lt_of_succ_lt hc'⟩
    have h2 := hcast (S := rowCells t) rfl (hrow_card t) (hrow_card t) ⟨c.1 + 1, hc'⟩
    have h3 := hcast (S := rowCells ⟨t.1 + 1, ht⟩) hcard.symm (hrow_card ⟨t.1 + 1, ht⟩)
      (hrow_card t) ⟨c.1, Nat.lt_of_succ_lt hc'⟩
    have h4 := hcast (S := rowCells ⟨t.1 + 1, ht⟩) hcard.symm (hrow_card ⟨t.1 + 1, ht⟩)
      (hrow_card t) ⟨c.1 + 1, hc'⟩
    dsimp only [Fin.cast] at h1 h2 h3 h4
    dsimp only [g]; rw [← h1, ← h2, ← h3, ← h4]; exact h
  · -- Halting cell in the last row `T - 1`
    intro _
    have hlast_end : rowEnd n (T - 1) (by omega) = f (n + 1) := by
      dsimp only [rowEnd]; simp only [show ¬ (T - 1 + 1 < (rowsOf n).card) by omega, ↓reduceDIte]
    have hconL : ConsecIn R (rowStart n (T - 1) (by omega)) (f (n + 1)) := by
      rw [← hlast_end]; exact hrow_consec n (T - 1) (by omega)
    have hmR := mem_sliceFinset_iff.1 ((rowsOf n).orderEmbOfFin_mem rfl ⟨T - 1, by omega⟩)
    obtain ⟨c, hcC, hc1, hc2, s, hs, hhalt⟩ :=
      hHalt (f n) (f (n + 1)) (hf_con n) (rowStart n (T - 1) (by omega)) hmR.1 hmR.2.1 hconL
    have hcS : c ∈ rowCells ⟨T - 1, by omega⟩ := by
      dsimp only [rowCells]; rw [hlast_end]; exact mem_sliceFinset_iff.2 ⟨hc1, hc2, hcC⟩
    have hr := (rowCells ⟨T - 1, by omega⟩).range_orderEmbOfFin (hrow_card ⟨T - 1, by omega⟩)
    obtain ⟨j, hjeq⟩ := show c ∈ Set.range
        ((rowCells ⟨T - 1, by omega⟩).orderEmbOfFin (hrow_card ⟨T - 1, by omega⟩)) by
      rw [hr]; exact hcS
    refine ⟨j, ?_⟩
    dsimp only [g]; rw [hjeq, hcellLbl_eq c hcC s hs]; exact hhalt

end Papers.arxiv_2002_09393
