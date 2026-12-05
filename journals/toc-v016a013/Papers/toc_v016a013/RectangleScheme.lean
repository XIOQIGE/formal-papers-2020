module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankit Garg, Mika Göös, Pritish Kamath,
   Dmitry Sokolov, "Monotone Circuit Lower Bounds from Resolution", toc-v016a013, DOI:
   https://doi.org/10.4086/toc.2020.v016a013. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.toc_v016a013.Defs
public import CslibFrontier.Computability.Communication.Lifting.Partition
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rectangle Scheme and the Rectangle Lemma (Sections 4.2 and 7.1)

This module formalizes:

* **Rectangle Scheme** (`rectSchemeRound1` and `rectScheme`, `paper.md:180-191`), parameterized by
  a free coordinate set `J ⊆ Fin n` so that it applies directly to both the Rectangle Lemma
  (`J = univ`) and the Triangle Scheme (Section 7.2).
* **Claim 7.2** (`claim_7_2_dense` and `claim_7_2_tail_card`, `paper.md:307-318`): each piece
  `X^i` from Round 1 is `0.95`-dense on `J \ I_i` and its tail `X^{≥i}` satisfies
  `|X^{≥i}| ≤ m ^ (|J| - 0.05 |I_i|)` (and the sharper ratio bound
  `|X^{≥i}| ≤ |X^i| · m ^ (0.95 |I_i|)` also used in Lemma 7.5).
* **Lemma 4.5 (Rectangle Lemma)** (`lemma_4_5`, `paper.md:195-200`, `paper.md:320-324`):
  partitioning any rectangle `X × Y ⊆ [m]^n × {0,1}^{mn}` into `ρ`-structured subrectangles of
  width `≤ 20 k / log₂ m` plus error rows/columns `X_err`, `Y_err` of density `≤ 2 ^ (-k)`,
  with the query alignment property.
-/

public section

namespace Papers.toc_v016a013

open Finset Cslib.Communication.Lifting

/-! ### Round 1 of Rectangle Scheme (relative to free coordinates `J`) -/

/-- Auxiliary strong-recursion builder for Round 1 of Rectangle Scheme (`paper.md:184-187`),
returning a list of pieces together with a full partition certificate and tail-ratio bounds. -/
private theorem exists_rectSchemeRound1 {n m : ℕ} (hm : 1 ≤ m) (J : Finset (Fin n))
    (X : Finset (Fin n → Fin m)) :
    ∃ L : List (Piece n m),
      (∀ q ∈ L, q.P.Nonempty) ∧
      (∀ q ∈ L, q.P ⊆ X) ∧
      (∀ q ∈ L, q.I ⊆ J) ∧
      (∀ q ∈ L, ∀ x ∈ q.P, ∀ i ∈ q.I, x i = q.α i) ∧
      L.Pairwise (fun q₁ q₂ => Disjoint q₁.P q₂.P) ∧
      (∀ x ∈ X, ∃ q ∈ L, x ∈ q.P) ∧
      (∀ q ∈ L, IsDeltaDense (19 / 20 : ℝ) (J \ q.I) q.P) ∧
      (∀ i : Fin L.length,
        (((L.drop i.val).foldr (fun (q : Piece n m) acc => q.P ∪ acc) ∅).card : ℝ) ≤
          ((L.get i).P.card : ℝ) * ((m : ℝ) ^ (19 / 20 : ℝ)) ^ (L.get i).I.card) ∧
      (∀ (i j : Fin L.length), i < j →
        ∀ x ∈ (L.get j).P, ¬ (∀ k ∈ (L.get i).I, x k = (L.get i).α k)) := by
  classical
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set τ : ℝ := (m : ℝ) ^ (19 / 20 : ℝ)
  have hτ : 0 < τ := by positivity
  suffices h : ∀ (k : ℕ) (W : Finset (Fin n → Fin m)), W.card = k →
      ∃ L : List (Piece n m),
        (∀ q ∈ L, q.P.Nonempty) ∧
        (∀ q ∈ L, q.P ⊆ W) ∧
        (∀ q ∈ L, q.I ⊆ J) ∧
        (∀ q ∈ L, ∀ x ∈ q.P, ∀ i ∈ q.I, x i = q.α i) ∧
        L.Pairwise (fun q₁ q₂ => Disjoint q₁.P q₂.P) ∧
        (∀ x ∈ W, ∃ q ∈ L, x ∈ q.P) ∧
        (∀ q ∈ L, IsDense τ (J \ q.I) q.P) ∧
        (∀ i : Fin L.length,
          (((L.drop i.val).foldr (fun (q : Piece n m) acc => q.P ∪ acc) ∅).card : ℝ) ≤
            ((L.get i).P.card : ℝ) * τ ^ (L.get i).I.card) ∧
        (∀ (i j : Fin L.length), i < j →
          ∀ x ∈ (L.get j).P, ¬ (∀ k ∈ (L.get i).I, x k = (L.get i).α k)) by
    exact h X.card X rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro W hWk
    by_cases hWe : W = ∅
    · subst hWe
      exact ⟨[], by simp, by simp, by simp, by simp, by simp, by simp, by simp,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    have hWne : W.Nonempty := nonempty_iff_ne_empty.mpr hWe
    obtain ⟨x₀, hx₀⟩ := hWne
    obtain ⟨I, α, hIJ, hWcard, hmax, hstrict⟩ :=
      exists_max_violates_or_empty (W := W) x₀ J τ
    set P := agreeOn W I α
    have hPW : P ⊆ W := filter_subset _ _
    have hPne : P.Nonempty := agreeOn_nonempty_of_card_le ⟨x₀, hx₀⟩ hWcard
    have hlt : (W \ P).card < k := by
      rw [← hWk]
      exact card_lt_card (sdiff_ssubset hPW hPne)
    obtain ⟨L, hne, hsub, hIsub, hfix, hpw, hcov, hden, htail, huniq⟩ := ih _ hlt (W \ P) rfl
    have hfold_eq : L.foldr (fun q acc => q.P ∪ acc) ∅ = W \ P := by
      ext x
      have hmem_fold : ∀ (M : List (Piece n m)),
          x ∈ M.foldr (fun q acc => q.P ∪ acc) ∅ ↔ ∃ q ∈ M, x ∈ q.P := by
        intro M
        induction M with
        | nil => simp
        | cons q M ihM => simp [ihM]
      rw [hmem_fold]
      constructor
      · rintro ⟨q, hq, hxq⟩; exact hsub q hq hxq
      · intro hx; exact hcov x hx
    refine ⟨⟨I, α, P⟩ :: L, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact List.forall_mem_cons.mpr ⟨hPne, hne⟩
    · exact List.forall_mem_cons.mpr ⟨hPW, fun q hq => (hsub q hq).trans sdiff_subset⟩
    · exact List.forall_mem_cons.mpr ⟨hIJ, hIsub⟩
    · exact List.forall_mem_cons.mpr ⟨fun x hx i hi => (mem_filter.mp hx).2 i hi, hfix⟩
    · exact List.Pairwise.cons (fun q hq => disjoint_of_subset_right (hsub q hq) disjoint_sdiff) hpw
    · intro x hx
      by_cases hxP : x ∈ P
      · exact ⟨⟨I, α, P⟩, List.mem_cons_self, hxP⟩
      · obtain ⟨q, hq, hxq⟩ := hcov x (mem_sdiff.mpr ⟨hx, hxP⟩)
        exact ⟨q, List.mem_cons_of_mem _ hq, hxq⟩
    · exact List.forall_mem_cons.mpr ⟨isDense_agreeOn hτ hWcard hmax hIJ hstrict, hden⟩
    · intro i
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.val_zero, List.get_eq_getElem, List.getElem_cons_zero]
        rw [List.drop_zero, List.foldr_cons, hfold_eq, union_sdiff_of_subset hPW]
        exact hWcard
      | succ i' =>
        simpa only [Fin.val_succ, List.drop_succ_cons, List.get_eq_getElem,
          List.getElem_cons_succ] using htail i'
    · intro i j hij x hx
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact absurd hij (lt_irrefl _)
        | succ j' =>
          simp only [List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ] at hx
          simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero]
          have hmem_sdiff : x ∈ W \ P := hsub _ (List.getElem_mem _) hx
          intro hall
          exact (mem_sdiff.mp hmem_sdiff).2 (mem_filter.mpr ⟨(mem_sdiff.mp hmem_sdiff).1, hall⟩)
      | succ i' =>
        cases j using Fin.cases with
        | zero => exact absurd hij (Fin.not_lt_zero _)
        | succ j' =>
          have hij' : i' < j' := Fin.succ_lt_succ_iff.mp hij
          simp only [List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ] at hx ⊢
          exact huniq i' j' hij' x hx

/-- Output of Round 1 of Rectangle Scheme on `X ⊆ [m]^n` relative to free coordinates `J`
(`paper.md:184-187`). -/
noncomputable def rectSchemeRound1 {n m : ℕ} (hm : 1 ≤ m) (J : Finset (Fin n))
    (X : Finset (Fin n → Fin m)) : List (Piece n m) :=
  (exists_rectSchemeRound1 hm J X).choose

/-- Every piece produced by Round 1 of Rectangle Scheme is nonempty. -/
theorem rectSchemeRound1_nonempty {n m : ℕ} (hm : 1 ≤ m) (J : Finset (Fin n))
    (X : Finset (Fin n → Fin m)) {q : Piece n m} (hq : q ∈ rectSchemeRound1 hm J X) :
    q.P.Nonempty :=
  (exists_rectSchemeRound1 hm J X).choose_spec.1 q hq

/-- Every piece produced by Round 1 is contained in `X`. -/
theorem rectSchemeRound1_subset {n m : ℕ} (hm : 1 ≤ m) (J : Finset (Fin n))
    (X : Finset (Fin n → Fin m)) {q : Piece n m} (hq : q ∈ rectSchemeRound1 hm J X) :
    q.P ⊆ X :=
  (exists_rectSchemeRound1 hm J X).choose_spec.2.1 q hq

/-- Every piece produced by Round 1 fixes a subset `q.I ⊆ J`. -/
theorem rectSchemeRound1_I_subset {n m : ℕ} (hm : 1 ≤ m) (J : Finset (Fin n))
    (X : Finset (Fin n → Fin m)) {q : Piece n m} (hq : q ∈ rectSchemeRound1 hm J X) :
    q.I ⊆ J :=
  (exists_rectSchemeRound1 hm J X).choose_spec.2.2.1 q hq

/-- Every row `x ∈ q.P` agrees with `q.α` on `q.I`. -/
theorem rectSchemeRound1_fixed {n m : ℕ} (hm : 1 ≤ m) (J : Finset (Fin n))
    (X : Finset (Fin n → Fin m)) {q : Piece n m} (hq : q ∈ rectSchemeRound1 hm J X)
    {x : Fin n → Fin m} (hx : x ∈ q.P) {i : Fin n} (hi : i ∈ q.I) :
    x i = q.α i :=
  (exists_rectSchemeRound1 hm J X).choose_spec.2.2.2.1 q hq x hx i hi

/-- Pieces produced by Round 1 are pairwise disjoint. -/
theorem rectSchemeRound1_pairwise {n m : ℕ} (hm : 1 ≤ m) (J : Finset (Fin n))
    (X : Finset (Fin n → Fin m)) :
    (rectSchemeRound1 hm J X).Pairwise (fun q₁ q₂ => Disjoint q₁.P q₂.P) :=
  (exists_rectSchemeRound1 hm J X).choose_spec.2.2.2.2.1

/-- Round 1 covers every element of `X`. -/
theorem rectSchemeRound1_cover {n m : ℕ} (hm : 1 ≤ m) (J : Finset (Fin n))
    (X : Finset (Fin n → Fin m)) {x : Fin n → Fin m} (hx : x ∈ X) :
    ∃ q ∈ rectSchemeRound1 hm J X, x ∈ q.P :=
  (exists_rectSchemeRound1 hm J X).choose_spec.2.2.2.2.2.1 x hx

/-- **Claim 7.2 (Blockwise-density)** (`paper.md:309`): every piece `X^i` from Round 1 is
`0.95`-dense on `J \ I_i`. -/
theorem claim_7_2_dense {n m : ℕ} (hm : 1 ≤ m) (J : Finset (Fin n))
    (X : Finset (Fin n → Fin m)) {q : Piece n m} (hq : q ∈ rectSchemeRound1 hm J X) :
    IsDeltaDense (19 / 20 : ℝ) (J \ q.I) q.P :=
  (exists_rectSchemeRound1 hm J X).choose_spec.2.2.2.2.2.2.1 q hq

/-- The tail union `X^{≥i} = ⋃_{j ≥ i} X^j` of Round 1 (`paper.md:310`). -/
@[expose] noncomputable def rectSchemeTail {n m : ℕ} (L : List (Piece n m)) (i : ℕ) :
    Finset (Fin n → Fin m) :=
  (L.drop i).foldr (fun q acc => q.P ∪ acc) ∅

/-- Membership in the tail union `rectSchemeTail L i`. -/
theorem mem_rectSchemeTail_iff {n m : ℕ} (L : List (Piece n m)) (i : ℕ)
    (x : Fin n → Fin m) :
    x ∈ rectSchemeTail L i ↔ ∃ q ∈ L.drop i, x ∈ q.P := by
  unfold rectSchemeTail
  induction (L.drop i) with
  | nil => simp
  | cons q tl ih => simp [ih]

/-- The tail union starting at `L.length` is empty. -/
theorem rectSchemeTail_length {n m : ℕ} (L : List (Piece n m)) :
    rectSchemeTail L L.length = ∅ := by
  simp [rectSchemeTail]

/-- Splitting the head piece off the tail union at index `i`. -/
theorem rectSchemeTail_get_eq_union {n m : ℕ} (L : List (Piece n m)) (i : Fin L.length) :
    rectSchemeTail L i.val = (L.get i).P ∪ rectSchemeTail L (i.val + 1) := by
  have hdrop : L.drop i.val = L.get i :: L.drop (i.val + 1) := by
    rw [List.get_eq_getElem]; exact List.drop_eq_getElem_cons i.isLt
  rw [rectSchemeTail, hdrop, List.foldr_cons]; rfl

/-- Sharp ratio bound for Round 1 tails: `|X^{≥i}| ≤ |X^i| · m ^ (0.95 |I_i|)` (`paper.md:318`,
also used in Lemma 7.5 Substep 1, `paper.md:443`). -/
theorem rectSchemeRound1_tail_le_mul {n m : ℕ} (hm : 1 ≤ m) (J : Finset (Fin n))
    (X : Finset (Fin n → Fin m)) (i : Fin (rectSchemeRound1 hm J X).length) :
    ((rectSchemeTail (rectSchemeRound1 hm J X) i.val).card : ℝ) ≤
      (((rectSchemeRound1 hm J X).get i).P.card : ℝ) *
        ((m : ℝ) ^ (19 / 20 : ℝ)) ^ ((rectSchemeRound1 hm J X).get i).I.card :=
  (exists_rectSchemeRound1 hm J X).choose_spec.2.2.2.2.2.2.2.1 i

/-- **Claim 7.2 (Relative size)** (`paper.md:310`): for `J = univ` (full Rectangle Scheme),
`|X^{≥i}| ≤ m ^ (n - 0.05 |I_i|)`. -/
theorem claim_7_2_tail_card {n m : ℕ} (hm : 1 ≤ m) (X : Finset (Fin n → Fin m))
    (i : Fin (rectSchemeRound1 hm univ X).length) :
    ((rectSchemeTail (rectSchemeRound1 hm univ X) i.val).card : ℝ) ≤
      (m : ℝ) ^ ((n : ℝ) - (1 / 20 : ℝ) * (((rectSchemeRound1 hm univ X).get i).I.card : ℝ)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have htail := rectSchemeRound1_tail_le_mul hm univ X i
  let q := (rectSchemeRound1 hm univ X).get i
  have hqmem : q ∈ rectSchemeRound1 hm univ X := List.get_mem _ i
  have hcard_q : (q.P.card : ℝ) ≤ (m : ℝ) ^ (n - q.I.card) := by
    have hfixed : ∀ x ∈ q.P, ∀ x' ∈ q.P, ∀ j ∈ q.I, x j = x' j := by
      intro x hx x' hx' j hj
      rw [rectSchemeRound1_fixed hm univ X hqmem hx hj,
        rectSchemeRound1_fixed hm univ X hqmem hx' hj]
    have hc := card_le_pow_of_fixed hfixed
    rw [card_compl, Fintype.card_fin] at hc
    exact_mod_cast hc
  have hIle : q.I.card ≤ n := by simpa using card_le_univ q.I
  refine htail.trans ?_
  change (q.P.card : ℝ) * ((m : ℝ) ^ (19 / 20 : ℝ)) ^ q.I.card ≤
    (m : ℝ) ^ ((n : ℝ) - (1 / 20 : ℝ) * (q.I.card : ℝ))
  calc (q.P.card : ℝ) * ((m : ℝ) ^ (19 / 20 : ℝ)) ^ q.I.card
      ≤ (m : ℝ) ^ (n - q.I.card) * ((m : ℝ) ^ (19 / 20 : ℝ)) ^ q.I.card := by gcongr
    _ = (m : ℝ) ^ ((n : ℝ) - (1 / 20 : ℝ) * (q.I.card : ℝ)) := by
        rw [← Real.rpow_natCast (m : ℝ) (n - q.I.card),
          ← Real.rpow_natCast ((m : ℝ) ^ (19 / 20 : ℝ)) q.I.card,
          ← Real.rpow_mul hm0.le, ← Real.rpow_add hm0, Nat.cast_sub hIle]
        congr 1; ring

/-- Distinct pieces in Round 1 have distinct pairs `(I, α|_I)`, so there are at most `(2 m)^n`
pieces (`paper.md:320`). -/
theorem rectSchemeRound1_length_le {n m : ℕ} (hm : 1 ≤ m) (J : Finset (Fin n))
    (X : Finset (Fin n → Fin m)) :
    (rectSchemeRound1 hm J X).length ≤ (2 * m) ^ n := by
  classical
  let L := rectSchemeRound1 hm J X
  have huniq : ∀ (i j : Fin L.length), i < j →
      ∀ x ∈ (L.get j).P, ¬ (∀ k ∈ (L.get i).I, x k = (L.get i).α k) :=
    (exists_rectSchemeRound1 hm J X).choose_spec.2.2.2.2.2.2.2.2
  let tag : Fin L.length → (Fin n → Option (Fin m)) := fun i k =>
    if k ∈ (L.get i).I then some ((L.get i).α k) else none
  have hlt_absurd : ∀ (i j : Fin L.length), i < j → tag i = tag j → False := by
    intro i j hij h
    have hIeq : (L.get i).I = (L.get j).I := by
      ext k
      have hk := congrFun h k
      dsimp only [tag] at hk
      by_cases hi : k ∈ (L.get i).I
      · by_cases hj : k ∈ (L.get j).I
        · exact iff_of_true hi hj
        · rw [ite_eq_left hi, ite_eq_right hj] at hk; cases hk
      · by_cases hj : k ∈ (L.get j).I
        · rw [ite_eq_right hi, ite_eq_left hj] at hk; cases hk
        · exact iff_of_false hi hj
    obtain ⟨x, hx⟩ := rectSchemeRound1_nonempty hm J X (List.get_mem L j)
    refine huniq i j hij x hx fun k hk => ?_
    have hk' : k ∈ (L.get j).I := hIeq ▸ hk
    have hxk : x k = (L.get j).α k := rectSchemeRound1_fixed hm J X (List.get_mem L j) hx hk'
    have hα := congrFun h k
    dsimp only [tag] at hα
    rw [ite_eq_left hk, ite_eq_left hk'] at hα
    exact hxk.trans (Option.some.inj hα).symm
  have hinj : Function.Injective tag := by
    intro i j h
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact False.elim (hlt_absurd i j hlt h)
    · exact heq
    · exact False.elim (hlt_absurd j i hgt h.symm)
  have hcard : Fintype.card (Fin L.length) ≤ Fintype.card (Fin n → Option (Fin m)) :=
    Fintype.card_le_of_injective tag hinj
  simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_option] at hcard
  exact hcard.trans (Nat.pow_le_pow_left (by omega) n)

/-! ### Round 2 of Rectangle Scheme and Lemma 4.5 (Rectangle Lemma) -/

/-- A single output subrectangle of Rectangle Scheme (`paper.md:189-190`), carrying its row set,
column set, and associated partial assignment `ρ`. -/
structure RectPart (n m : ℕ) where
  /-- Row set `X^i`. -/
  row : Finset (Fin n → Fin m)
  /-- Column set `Y^{i, γ}`. -/
  col : Finset (Fin n → Fin m → Bool)
  /-- Partial assignment `ρ` fixing `I_i` to `γ`. -/
  assign : PartialAssign n

/-- Partial assignment that fixes coordinates in `I` to `γ` and leaves all others free. -/
@[expose] def partialAssignOf {n : ℕ} (I : Finset (Fin n)) (γ : I → Bool) : PartialAssign n :=
  fun i => if hi : i ∈ I then some (γ ⟨i, hi⟩) else none

@[simp] theorem fix_partialAssignOf {n : ℕ} (I : Finset (Fin n)) (γ : I → Bool) :
    (partialAssignOf I γ).fix = I := by
  ext i
  by_cases hi : i ∈ I <;> simp [partialAssignOf, hi]

@[simp] theorem free_partialAssignOf {n : ℕ} (I : Finset (Fin n)) (γ : I → Bool) :
    (partialAssignOf I γ).free = Iᶜ := by
  rw [← PartialAssign.compl_fix, fix_partialAssignOf]

@[simp] theorem width_partialAssignOf {n : ℕ} (I : Finset (Fin n)) (γ : I → Bool) :
    (partialAssignOf I γ).width = I.card := by
  rw [PartialAssign.width_eq_card_fix, fix_partialAssignOf]

/-- Column fiber `Y_{I, α, γ} = {y ∈ Y | ∀ i ∈ I, y i (α i) = γ i}` (`paper.md:189`, `368`). -/
@[expose] def colFiber {n m : ℕ} (Y : Finset (Fin n → Fin m → Bool)) (I : Finset (Fin n))
    (α : Fin n → Fin m) (γ : I → Bool) : Finset (Fin n → Fin m → Bool) :=
  Y.filter fun y => ∀ i : I, y i.1 (α i.1) = γ i

/-- Membership characterization of `colFiber`. -/
theorem mem_colFiber_iff {n m : ℕ} {Y : Finset (Fin n → Fin m → Bool)} {I : Finset (Fin n)}
    {α : Fin n → Fin m} {γ : I → Bool} {y : Fin n → Fin m → Bool} :
    y ∈ colFiber Y I α γ ↔ y ∈ Y ∧ ∀ i : I, y i.1 (α i.1) = γ i := by
  simp [colFiber]

/-- Filtering by the empty coordinate set leaves `Y` unchanged. -/
theorem colFiber_empty {n m : ℕ} (Y : Finset (Fin n → Fin m → Bool)) (α : Fin n → Fin m)
    (γ : (∅ : Finset (Fin n)) → Bool) :
    colFiber Y ∅ α γ = Y := by
  ext y; simp [colFiber]

/-- Full Rectangle Scheme output on `X × Y` relative to free coordinates `J`:
`{(X^i, Y^{i, γ}, ρ^{i, γ}) | Y^{i, γ} ≠ ∅}` (`paper.md:189-190`). -/
noncomputable def rectScheme {n m : ℕ} (hm : 1 ≤ m) (J : Finset (Fin n))
    (X : Finset (Fin n → Fin m)) (Y : Finset (Fin n → Fin m → Bool)) : List (RectPart n m) :=
  (rectSchemeRound1 hm J X).flatMap fun q =>
    ((univ : Finset (q.I → Bool)).toList).filterMap fun γ =>
      let Yγ := colFiber Y q.I q.α γ
      if Yγ.Nonempty then some ⟨q.P, Yγ, partialAssignOf q.I γ⟩ else none

/-- Every element `(x, y) ∈ X × Y` belongs to a unique part of `rectScheme`. -/
theorem rectScheme_cover {n m : ℕ} (hm : 1 ≤ m) (J : Finset (Fin n))
    (X : Finset (Fin n → Fin m)) (Y : Finset (Fin n → Fin m → Bool))
    {x : Fin n → Fin m} {y : Fin n → Fin m → Bool} (hx : x ∈ X) (hy : y ∈ Y) :
    ∃ P ∈ rectScheme hm J X Y, x ∈ P.row ∧ y ∈ P.col := by
  classical
  obtain ⟨q, hq, hxq⟩ := rectSchemeRound1_cover hm J X hx
  let γ : q.I → Bool := fun i => y i.1 (q.α i.1)
  have hyγ : y ∈ colFiber Y q.I q.α γ := mem_filter.mpr ⟨hy, fun _ => rfl⟩
  have hne : (colFiber Y q.I q.α γ).Nonempty := ⟨y, hyγ⟩
  refine ⟨⟨q.P, colFiber Y q.I q.α γ, partialAssignOf q.I γ⟩, ?_, hxq, hyγ⟩
  simp only [rectScheme, List.mem_flatMap, List.mem_filterMap, mem_toList, mem_univ, true_and]
  exact ⟨q, hq, γ, by simp [hne]⟩

/-- Every part produced by `rectScheme` is contained in `X × Y`. -/
theorem rectScheme_subset {n m : ℕ} (hm : 1 ≤ m) (J : Finset (Fin n))
    (X : Finset (Fin n → Fin m)) (Y : Finset (Fin n → Fin m → Bool))
    {P : RectPart n m} (hP : P ∈ rectScheme hm J X Y) :
    P.row ⊆ X ∧ P.col ⊆ Y := by
  simp only [rectScheme, List.mem_flatMap, List.mem_filterMap] at hP
  obtain ⟨q, hq, γ, -, hsome⟩ := hP
  split_ifs at hsome with hne
  simp only [Option.some.injEq] at hsome
  subst hsome
  exact ⟨rectSchemeRound1_subset hm J X hq, filter_subset _ _⟩

/-- The number of parts returned by `rectScheme` is at most `(4 m)^n` (`paper.md:320`). -/
theorem rectScheme_length_le {n m : ℕ} (hm : 1 ≤ m) (J : Finset (Fin n))
    (X : Finset (Fin n → Fin m)) (Y : Finset (Fin n → Fin m → Bool)) :
    (rectScheme hm J X Y).length ≤ (4 * m) ^ n := by
  have hper : ∀ q ∈ rectSchemeRound1 hm J X,
      (((univ : Finset (q.I → Bool)).toList).filterMap fun γ =>
        let Yγ := colFiber Y q.I q.α γ
        if Yγ.Nonempty then some (⟨q.P, Yγ, partialAssignOf q.I γ⟩ : RectPart n m)
        else none).length ≤ 2 ^ n := by
    intro q _
    calc _ ≤ ((univ : Finset (q.I → Bool)).toList).length := List.length_filterMap_le _ _
      _ = Fintype.card (q.I → Bool) := by simp
      _ = 2 ^ q.I.card := by simp
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by simpa using card_le_univ q.I)
  have hflat : (rectScheme hm J X Y).length ≤ (rectSchemeRound1 hm J X).length * 2 ^ n := by
    rw [rectScheme, List.length_flatMap]
    calc ((rectSchemeRound1 hm J X).map _).sum
        ≤ ((rectSchemeRound1 hm J X).map fun _ => 2 ^ n).sum :=
          List.sum_le_sum fun q hq => hper q hq
      _ = (rectSchemeRound1 hm J X).length * 2 ^ n := by simp
  calc (rectScheme hm J X Y).length
      ≤ (rectSchemeRound1 hm J X).length * 2 ^ n := hflat
    _ ≤ (2 * m) ^ n * 2 ^ n := Nat.mul_le_mul_right _ (rectSchemeRound1_length_le hm J X)
    _ = (4 * m) ^ n := by rw [← mul_pow]; congr 1; ring

/-- **Lemma 4.5 (Rectangle Lemma)** (`paper.md:195-200`, `paper.md:320-324`):
given `X × Y ⊆ [m]^n × {0, 1}^{mn}` with `m ≥ 2 ^ 20` and a parameter `k ≥ 0` satisfying
`(4 m)^n · 2^(-n²) ≤ 2^(-k)`, there exist error sets `X_err ⊆ [m]^n` and `Y_err ⊆ {0, 1}^{mn}`,
each of density `≤ 2^(-k)`, such that every output part `P ∈ rectScheme hm univ X Y` is either:
* **Structured**: `IsRhoStructured P.assign P.row P.col` with
  `P.assign.width ≤ 20 * k / log₂ m`, or
* **Error**: `P.row × P.col ⊆ X_err × univ ∪ univ × Y_err`.

Moreover, **query alignment** holds: for every `x ∉ X_err`, there exists `I_x ⊆ [n]` with
`|I_x| ≤ 20 * k / log₂ m` such that every part `P` containing `x` (and not covered by error)
has `fix P.assign ⊆ I_x`. -/
theorem lemma_4_5 {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ^ 20 ≤ m) {k : ℝ} (hk : 0 ≤ k)
    (hYbound : (4 * (m : ℝ)) ^ n * (2 : ℝ) ^ (-(n ^ 2 : ℝ)) ≤ (2 : ℝ) ^ (-k))
    (X : Finset (Fin n → Fin m)) (Y : Finset (Fin n → Fin m → Bool)) :
    ∃ (Xerr : Finset (Fin n → Fin m)) (Yerr : Finset (Fin n → Fin m → Bool)),
      (Xerr.card : ℝ) / (m : ℝ) ^ n ≤ (2 : ℝ) ^ (-k) ∧
      (Yerr.card : ℝ) / (2 : ℝ) ^ (m * n) ≤ (2 : ℝ) ^ (-k) ∧
      (∀ P ∈ rectScheme (by omega : 1 ≤ m) univ X Y,
        (IsRhoStructured P.assign P.row P.col ∧
          (P.assign.width : ℝ) ≤ 20 * k / Real.logb 2 m) ∨
        ((P.row : Set (Fin n → Fin m)) ×ˢ (P.col : Set (Fin n → Fin m → Bool)) ⊆
          (Xerr : Set (Fin n → Fin m)) ×ˢ Set.univ ∪
            Set.univ ×ˢ (Yerr : Set (Fin n → Fin m → Bool)))) ∧
      (∀ x : Fin n → Fin m, x ∉ Xerr →
        ∃ Ix : Finset (Fin n), (Ix.card : ℝ) ≤ 20 * k / Real.logb 2 m ∧
          ∀ P ∈ rectScheme (by omega : 1 ≤ m) univ X Y, x ∈ P.row → P.assign.fix ⊆ Ix) := by
  classical
  have hm1 : 1 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hlogm_pos : 0 < Real.logb 2 m :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < m))
  set L := rectSchemeRound1 hm1 univ X
  set parts := rectScheme hm1 univ X Y
  let smallParts : Finset (RectPart n m) :=
    parts.toFinset.filter fun P => (2 : ℝ) ^ (n ^ 2) * (P.col.card : ℝ) < (2 : ℝ) ^ (m * n)
  let Yerr : Finset (Fin n → Fin m → Bool) := smallParts.biUnion RectPart.col
  let widePieces : Finset (Piece n m) :=
    L.toFinset.filter fun q => 20 * k / Real.logb 2 m < (q.I.card : ℝ)
  let Xerr : Finset (Fin n → Fin m) := widePieces.biUnion Piece.P
  have hYerr_dens : (Yerr.card : ℝ) / (2 : ℝ) ^ (m * n) ≤ (2 : ℝ) ^ (-k) := by
    have hcard_le : (Yerr.card : ℝ) ≤
        (parts.length : ℝ) * ((2 : ℝ) ^ (m * n) / (2 : ℝ) ^ (n ^ 2)) := by
      have h1 : (Yerr.card : ℝ) ≤ ∑ P ∈ smallParts, (P.col.card : ℝ) := by
        exact_mod_cast card_biUnion_le
      have h2 : ∑ P ∈ smallParts, (P.col.card : ℝ) ≤
          ∑ _P ∈ smallParts, ((2 : ℝ) ^ (m * n) / (2 : ℝ) ^ (n ^ 2)) := by
        refine sum_le_sum fun P hP => ?_
        have hlt := (mem_filter.mp hP).2
        rw [le_div_iff₀ (by positivity)]
        linarith
      have h3 : (smallParts.card : ℝ) ≤ parts.length := by
        exact_mod_cast (card_le_card (filter_subset _ _)).trans (List.toFinset_card_le parts)
      calc (Yerr.card : ℝ) ≤ (smallParts.card : ℝ) * ((2 : ℝ) ^ (m * n) / (2 : ℝ) ^ (n ^ 2)) := by
            simpa using h1.trans h2
        _ ≤ (parts.length : ℝ) * ((2 : ℝ) ^ (m * n) / (2 : ℝ) ^ (n ^ 2)) := by gcongr
    have hlen : (parts.length : ℝ) ≤ (4 * (m : ℝ)) ^ n := by
      exact_mod_cast rectScheme_length_le hm1 univ X Y
    have hpow2 : ((2 : ℝ) ^ (n ^ 2))⁻¹ = (2 : ℝ) ^ (-(n ^ 2 : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), ← Real.rpow_natCast (2 : ℝ) (n ^ 2)]
      push_cast; rfl
    calc (Yerr.card : ℝ) / (2 : ℝ) ^ (m * n)
        ≤ ((parts.length : ℝ) * ((2 : ℝ) ^ (m * n) / (2 : ℝ) ^ (n ^ 2))) / (2 : ℝ) ^ (m * n) := by
          gcongr
      _ = (parts.length : ℝ) * ((2 : ℝ) ^ (n ^ 2))⁻¹ := by
          have hpos : (0 : ℝ) < (2 : ℝ) ^ (m * n) := by positivity
          field_simp [hpos.ne']
      _ ≤ (4 * (m : ℝ)) ^ n * (2 : ℝ) ^ (-(n ^ 2 : ℝ)) := by rw [← hpow2]; gcongr
      _ ≤ (2 : ℝ) ^ (-k) := hYbound
  have hXerr_dens : (Xerr.card : ℝ) / (m : ℝ) ^ n ≤ (2 : ℝ) ^ (-k) := by
    by_cases hemp : widePieces = ∅
    · simp only [Xerr, hemp, biUnion_empty, card_empty, Nat.cast_zero, zero_div]
      positivity
    have hne : widePieces.Nonempty := nonempty_iff_ne_empty.mpr hemp
    have hex_idx : ∃ j : ℕ, ∃ hj : j < L.length,
        20 * k / Real.logb 2 m < ((L.get ⟨j, hj⟩).I.card : ℝ) := by
      obtain ⟨q, hq⟩ := hne
      obtain ⟨hqL, hqwide⟩ := mem_filter.mp hq
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hqL)
      exact ⟨i.val, i.isLt, hi ▸ hqwide⟩
    let j₀ : ℕ := Nat.find hex_idx
    obtain ⟨hj₀, hwide₀⟩ := Nat.find_spec hex_idx
    have hXerr_sub : Xerr ⊆ rectSchemeTail L j₀ := by
      intro x hx
      obtain ⟨q, hq, hxq⟩ := mem_biUnion.mp hx
      obtain ⟨hqL, hqwide⟩ := mem_filter.mp hq
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hqL)
      have hjle : j₀ ≤ i.val := Nat.find_min' hex_idx ⟨i.isLt, hqwide⟩
      have hmem_drop : L.get i ∈ L.drop j₀ := by
        rw [List.mem_iff_getElem]
        refine ⟨i.val - j₀, by simp; omega, ?_⟩
        simp [Nat.add_sub_of_le hjle]
      have hmem_fold : ∀ (M : List (Piece n m)),
          x ∈ M.foldr (fun q acc => q.P ∪ acc) ∅ ↔ ∃ q ∈ M, x ∈ q.P := by
        intro M; induction M with
        | nil => simp
        | cons a M ihM => simp [ihM]
      exact (hmem_fold (L.drop j₀)).mpr ⟨L.get i, hmem_drop, hxq⟩
    have htail := claim_7_2_tail_card hm1 X ⟨j₀, hj₀⟩
    have hXle : (Xerr.card : ℝ) ≤
        (m : ℝ) ^ ((n : ℝ) - (1 / 20 : ℝ) * ((L.get ⟨j₀, hj₀⟩).I.card : ℝ)) :=
      (Nat.cast_le.mpr (card_le_card hXerr_sub)).trans htail
    have hk_le : k < (1 / 20 : ℝ) * ((L.get ⟨j₀, hj₀⟩).I.card : ℝ) * Real.logb 2 m := by
      rw [div_lt_iff₀ hlogm_pos] at hwide₀
      linarith
    have hpow_le : (m : ℝ) ^ (-(1 / 20 : ℝ) * ((L.get ⟨j₀, hj₀⟩).I.card : ℝ)) ≤ (2 : ℝ) ^ (-k) := by
      have hm_eq : (m : ℝ) = (2 : ℝ) ^ (Real.logb 2 m) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hm0).symm
      rw [hm_eq, ← Real.rpow_mul (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      linarith
    calc (Xerr.card : ℝ) / (m : ℝ) ^ n
        ≤ (m : ℝ) ^ ((n : ℝ) - (1 / 20 : ℝ) * ((L.get ⟨j₀, hj₀⟩).I.card : ℝ)) / (m : ℝ) ^ n := by
          gcongr
      _ = (m : ℝ) ^ (-(1 / 20 : ℝ) * ((L.get ⟨j₀, hj₀⟩).I.card : ℝ)) := by
          rw [sub_eq_add_neg, Real.rpow_add hm0, Real.rpow_natCast, neg_mul]
          have hpos : (0 : ℝ) < (m : ℝ) ^ n := by positivity
          field_simp [hpos.ne']
      _ ≤ (2 : ℝ) ^ (-k) := hpow_le
  refine ⟨Xerr, Yerr, hXerr_dens, hYerr_dens, ?_, ?_⟩
  · intro P hP
    have hP_orig := hP
    simp only [parts, rectScheme, List.mem_flatMap, List.mem_filterMap] at hP
    obtain ⟨q, hqL, γ, -, hsome⟩ := hP
    split_ifs at hsome with hYγne
    simp only [Option.some.injEq] at hsome
    subst hsome
    by_cases hwide : 20 * k / Real.logb 2 m < (q.I.card : ℝ)
    · right
      intro ⟨x, y⟩ ⟨hx, _⟩
      exact .inl ⟨mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨List.mem_toFinset.mpr hqL, hwide⟩, hx⟩,
        trivial⟩
    · by_cases hsmall :
          (2 : ℝ) ^ (n ^ 2) * ((colFiber Y q.I q.α γ).card : ℝ) < (2 : ℝ) ^ (m * n)
      · right
        intro ⟨x, y⟩ ⟨_, hy⟩
        exact .inr ⟨trivial, mem_biUnion.mpr
          ⟨⟨q.P, colFiber Y q.I q.α γ, partialAssignOf q.I γ⟩,
            mem_filter.mpr ⟨List.mem_toFinset.mpr hP_orig, hsmall⟩, hy⟩⟩
      · left
        push Not at hwide hsmall
        refine ⟨?_, ?_⟩
        · refine ⟨rectSchemeRound1_nonempty hm1 univ X hqL, ?_, ?_, ?_, ?_⟩
          · intro x hx x' hx' i hi
            rw [fix_partialAssignOf] at hi
            rw [rectSchemeRound1_fixed hm1 univ X hqL hx hi,
              rectSchemeRound1_fixed hm1 univ X hqL hx' hi]
          · intro x hx y hy i b hρ
            simp only [partialAssignOf] at hρ
            split_ifs at hρ with hi
            simp only [Option.some.injEq] at hρ
            subst hρ
            rw [ind_apply, rectSchemeRound1_fixed hm1 univ X hqL hx hi]
            exact (mem_filter.mp hy).2 ⟨i, hi⟩
          · have hd95 := claim_7_2_dense hm1 univ X hqL
            rw [free_partialAssignOf]
            have hcompl : (univ : Finset (Fin n)) \ q.I = q.Iᶜ := by ext i; simp
            rw [hcompl] at hd95
            intro I hI hIne α
            have h1 := hd95 I hI hIne α
            have hpow : ((m : ℝ) ^ (9 / 10 : ℝ)) ^ I.card ≤
                ((m : ℝ) ^ (19 / 20 : ℝ)) ^ I.card :=
              pow_le_pow_left₀ (by positivity)
                (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1) (by norm_num)) _
            exact (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)).trans h1
          · have hn23 : n ^ 2 ≤ n ^ 3 := by
              have : n ^ 2 * 1 ≤ n ^ 2 * n := Nat.mul_le_mul_left (n ^ 2) hn
              simpa [pow_succ] using this
            have h2le : (2 : ℝ) ^ (n ^ 2) ≤ (2 : ℝ) ^ (n ^ 3) :=
              pow_le_pow_right₀ (by norm_num) hn23
            exact hsmall.trans (mul_le_mul_of_nonneg_right h2le (Nat.cast_nonneg _))
        · simpa [width_partialAssignOf] using hwide
  · intro x hxnot
    by_cases hxX : x ∈ X
    · obtain ⟨q, hqL, hxq⟩ := rectSchemeRound1_cover hm1 univ X hxX
      have hnotwide : ¬ 20 * k / Real.logb 2 m < (q.I.card : ℝ) := fun hw =>
        hxnot (mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨List.mem_toFinset.mpr hqL, hw⟩, hxq⟩)
      refine ⟨q.I, not_lt.mp hnotwide, fun P hP hxP => ?_⟩
      simp only [parts, rectScheme, List.mem_flatMap, List.mem_filterMap] at hP
      obtain ⟨q', hq'L, γ, -, hsome⟩ := hP
      split_ifs at hsome with hne
      simp only [Option.some.injEq] at hsome
      subst hsome
      have hqq' : q' = q := by
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hqL
        obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hq'L
        by_contra hne_ij
        have hne_idx : i ≠ j := fun h => hne_ij (congrArg L.get h).symm
        have hdisj : Disjoint (L.get i).P (L.get j).P := by
          rcases lt_or_gt_of_ne hne_idx with hlt | hgt
          · exact (List.pairwise_iff_get.mp (rectSchemeRound1_pairwise hm1 univ X)) i j hlt
          · exact ((List.pairwise_iff_get.mp (rectSchemeRound1_pairwise hm1 univ X)) j i hgt).symm
        exact Finset.disjoint_left.mp hdisj hxq hxP
      subst hqq'
      simp [fix_partialAssignOf]
    · refine ⟨∅, by simp only [card_empty, Nat.cast_zero]; positivity,
        fun P hP hxP => False.elim (hxX ((rectScheme_subset hm1 univ X Y hP).1 hxP))⟩

end Papers.toc_v016a013
