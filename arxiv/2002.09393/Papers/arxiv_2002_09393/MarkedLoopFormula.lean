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

public import Papers.arxiv_2002_09393.GridFormulaSoundness

/-!
# `MSO+langU` Formula for Padded Marked Loop Representations (BPT 2016 Lemma 3.2)

This module constructs the `MSO+langU` formula `markedLoopFormula e M` over the padded alphabet
`Option (Option α)` (where `none` is padding, `some none` is the separator `#`, and
`some (some a)` is `a : α`) used in Bojańczyk–Parys–Toruńczyk (2016) Lemma 3.2 (`main.tex`
Theorem 5.1).

The formula asserts that from some starting position `pos0` onward:
1. `#` occurs infinitely often, with boundedly many visible letters and grid cells per `#`-block;
2. all adjacent `#`-blocks eventually carry the same visible word (`allBlocksEqualFormula`);
3. every `#`-block carries a local `TM0` computation grid (`lblPartitionFormula`, `rowLocalFormula`,
   `haltingLastRowFormula`, `rowStepMatchFormula`) whose row `0` encodes a variable input word via
   `tm0LetterBlock e` (`varInitRowFormula`);
4. the encoded row-0 input word matches the visible word of the `#`-block (`inputMatchFormula`).

## Main definitions

* `Papers.arxiv_2002_09393.mlWordVar`: canonical injective SO-variable assignment for
  `Option (Option α)`.
* `Papers.arxiv_2002_09393.optLblPartitionFormula`,
  `Papers.arxiv_2002_09393.allBlocksEqualFormula`,
  `Papers.arxiv_2002_09393.varInitRowFormula`,
  `Papers.arxiv_2002_09393.inputMatchFormula`: component formulas.
* `Papers.arxiv_2002_09393.markedLoopFormula`: complete `MSO+langU` formula for padded
  `markedLoopRep`.

## Main results

* `Papers.arxiv_2002_09393.freeFOVars_markedLoopFormula`,
  `Papers.arxiv_2002_09393.freeSOVars_markedLoopFormula`: free-variable bounds.
* `Papers.arxiv_2002_09393.realize_markedLoopFormula`: semantic characterization.
-/

public section

namespace Papers.arxiv_2002_09393

open Cslib Turing

/-! ### Variable layout for `Option (Option α)` -/

/-- Canonical SO-variable assignment for `Option (Option α)` given `e : α ≃ Fin k`:
`none ↦ 0` (padding), `some none ↦ 1` (`#`), `some (some a) ↦ 2 + (e a).1`. -/
def mlWordVar {α : Type} {k : ℕ} (e : α ≃ Fin k) : Option (Option α) → ℕ
  | none => 0
  | some none => 1
  | some (some a) => 2 + (e a).1

/-- `mlWordVar e` is injective. -/
theorem mlWordVar_injective {α : Type} {k : ℕ} (e : α ≃ Fin k) :
    Function.Injective (mlWordVar e) := by
  intro x y h
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some o => cases o <;> simp [mlWordVar] at h; omega
  | some ox =>
    cases ox with
    | none =>
      cases y with
      | none => simp [mlWordVar] at h
      | some oy =>
        cases oy with
        | none => rfl
        | some b => simp [mlWordVar] at h; omega
    | some a =>
      cases y with
      | none => simp [mlWordVar] at h
      | some oy =>
        cases oy with
        | none => simp [mlWordVar] at h; omega
        | some b =>
          simp only [mlWordVar, Nat.add_left_cancel_iff] at h
          exact congrArg (fun z ↦ some (some z)) (e.injective (Fin.ext h))

/-- Every `mlWordVar e c` lies strictly below `k + 2`. -/
theorem mlWordVar_lt {α : Type} {k : ℕ} (e : α ≃ Fin k) (c : Option (Option α)) :
    mlWordVar e c < k + 2 := by
  cases c with
  | none => simp [mlWordVar]
  | some o =>
    cases o with
    | none => simp [mlWordVar]
    | some a => simp only [mlWordVar]; have := (e a).2; omega

/-- Every natural number `< k + 2` lies in `Finset.univ.image (mlWordVar e)`. -/
theorem mem_image_mlWordVar_of_lt {α : Type} [Fintype α] {k : ℕ} (e : α ≃ Fin k)
    {W : ℕ} (hW : W < k + 2) :
    W ∈ (Finset.univ : Finset (Option (Option α))).image (mlWordVar e) := by
  rw [Finset.mem_image]
  by_cases h0 : W = 0
  · exact ⟨none, Finset.mem_univ _, by simp [mlWordVar, h0]⟩
  · by_cases h1 : W = 1
    · exact ⟨some none, Finset.mem_univ _, by simp [mlWordVar, h1]⟩
    · refine ⟨some (some (e.symm ⟨W - 2, by omega⟩)), Finset.mem_univ _, ?_⟩
      simp only [mlWordVar, Equiv.apply_symm_apply]
      omega

/-- Index of an `Option α` label inside `{0, ..., k}`. -/
def optIdx {α : Type} {k : ℕ} (e : α ≃ Fin k) : Option α → ℕ
  | none => 0
  | some a => 1 + (e a).1

/-- `optIdx e` is injective. -/
theorem optIdx_injective {α : Type} {k : ℕ} (e : α ≃ Fin k) :
    Function.Injective (optIdx e) := by
  intro x y h
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some b => simp [optIdx] at h; omega
  | some a =>
    cases y with
    | none => simp [optIdx] at h
    | some b =>
      simp only [optIdx, Nat.add_left_cancel_iff] at h
      exact congrArg some (e.injective (Fin.ext h))

/-- `optIdx e o < k + 1`. -/
theorem optIdx_lt {α : Type} {k : ℕ} (e : α ≃ Fin k) (o : Option α) :
    optIdx e o < k + 1 := by
  cases o with
  | none => simp [optIdx]
  | some a => simp only [optIdx]; have := (e a).2; omega

/-- Canonical SO variable for a `TMGridSym TM0TapeΓ Λ` label in `markedLoopFormula`. -/
noncomputable def mlGridLblVar (Λ : Type) [Fintype Λ] (k : ℕ) (s : TMGridSym TM0TapeΓ Λ) : ℕ :=
  k + 7 + (Fintype.equivFin (TMGridSym TM0TapeΓ Λ) s).1

/-- Canonical SO variable for an `Option α` encoded-input label in `markedLoopFormula`. -/
def mlEncLblVar {α : Type} {k : ℕ} (Λ : Type) [Fintype Λ] (e : α ≃ Fin k) (o : Option α) : ℕ :=
  k + 7 + Fintype.card (TMGridSym TM0TapeΓ Λ) + optIdx e o

/-- Upper bound for all body SO variables of `markedLoopFormula`. -/
def mlTopSO (Λ : Type) [Fintype Λ] (k : ℕ) : ℕ :=
  k + 7 + Fintype.card (TMGridSym TM0TapeΓ Λ) + (k + 1)

/-- `mlGridLblVar Λ k s` lies in `[k + 7, k + 7 + card)`. -/
theorem mlGridLblVar_lt {Λ : Type} [Fintype Λ] (k : ℕ) (s : TMGridSym TM0TapeΓ Λ) :
    mlGridLblVar Λ k s < k + 7 + Fintype.card (TMGridSym TM0TapeΓ Λ) := by
  unfold mlGridLblVar
  have := (Fintype.equivFin (TMGridSym TM0TapeΓ Λ) s).2
  omega

/-- `mlEncLblVar Λ e o < mlTopSO Λ k`. -/
theorem mlEncLblVar_lt {α : Type} {k : ℕ} {Λ : Type} [Fintype Λ] (e : α ≃ Fin k) (o : Option α) :
    mlEncLblVar Λ e o < mlTopSO Λ k := by
  unfold mlEncLblVar mlTopSO
  have := optIdx_lt e o
  omega

/-! ### Component 1: unique `Option α` label partition on a set -/

/-- Canonical list of all elements of `Option α`. -/
noncomputable def allOptSyms (α : Type) [Fintype α] : List (Option α) :=
  (Finset.univ : Finset (Option α)).toList

/-- Every element of `Option α` belongs to `allOptSyms α`. -/
theorem mem_allOptSyms {α : Type} [Fintype α] (o : Option α) : o ∈ allOptSyms α :=
  Finset.mem_toList.2 (Finset.mem_univ o)

/-- `MSO+langU` formula stating that `lbl` assigns a unique `Option α` label to every element of
`vSet`. -/
noncomputable def optLblPartitionFormula (α : Type) [Fintype α]
    (vSet : ℕ) (lbl : Option α → ℕ) : MSOPlusLFormula Bool :=
  let syms := allOptSyms α
  let nePairs := (syms.flatMap fun a ↦ syms.map fun b ↦ (a, b)).filter
    fun p ↦ @decide (p.1 ≠ p.2) (Classical.propDecidable _)
  .all 0 (.imp (.mem 0 vSet) (.and
    (.bigOr (syms.map fun o ↦ .mem 0 (lbl o)))
    (.bigAnd (nePairs.map fun p ↦ .not (.and (.mem 0 (lbl p.1)) (.mem 0 (lbl p.2)))))))

/-- Free FO variables of `optLblPartitionFormula`. -/
theorem freeFOVars_optLblPartitionFormula (α : Type) [Fintype α]
    (vSet : ℕ) (lbl : Option α → ℕ) :
    (optLblPartitionFormula α vSet lbl).freeFOVars = ∅ := by
  ext a
  simp only [optLblPartitionFormula, MSOPlusLFormula.freeFOVars_all,
    MSOPlusLFormula.freeFOVars_imp, MSOPlusLFormula.freeFOVars_mem,
    MSOPlusLFormula.freeFOVars_and, Finset.mem_erase, Finset.mem_union, Finset.mem_singleton,
    Finset.notMem_empty, iff_false]
  rintro ⟨hne0, rfl | h1 | h2⟩
  · exact hne0 rfl
  · have := freeFOVars_bigOr_subset (s := {0}) (fun ψ hψ ↦ by
      obtain ⟨s, _, rfl⟩ := List.mem_map.1 hψ; intro c hc; simpa using hc) h1
    exact hne0 (Finset.mem_singleton.1 this)
  · have := freeFOVars_bigAnd_subset (s := {0}) (fun ψ hψ ↦ by
      obtain ⟨p, _, rfl⟩ := List.mem_map.1 hψ; intro c hc; simpa using hc) h2
    exact hne0 (Finset.mem_singleton.1 this)

/-- Free SO variables of `optLblPartitionFormula`. -/
theorem freeSOVars_optLblPartitionFormula_lt {α : Type} [Fintype α]
    {vSet bound : ℕ} {lbl : Option α → ℕ}
    (hvS : vSet < bound) (hlbl : ∀ o, lbl o < bound) :
    ∀ W ∈ (optLblPartitionFormula α vSet lbl).freeSOVars, W < bound := by
  intro W hW
  simp only [optLblPartitionFormula, MSOPlusLFormula.freeSOVars_all,
    MSOPlusLFormula.freeSOVars_imp, MSOPlusLFormula.freeSOVars_mem,
    MSOPlusLFormula.freeSOVars_and, Finset.mem_union, Finset.mem_singleton] at hW
  rcases hW with rfl | h1 | h2
  · exact hvS
  · have := freeSOVars_bigOr_subset (s := Finset.range bound) (fun ψ hψ ↦ by
      obtain ⟨s, _, rfl⟩ := List.mem_map.1 hψ
      intro U hU; simp only [MSOPlusLFormula.freeSOVars_mem, Finset.mem_singleton] at hU
      rw [Finset.mem_range, hU]; exact hlbl s) h1
    exact Finset.mem_range.1 this
  · have := freeSOVars_bigAnd_subset (s := Finset.range bound) (fun ψ hψ ↦ by
      obtain ⟨p, _, rfl⟩ := List.mem_map.1 hψ
      intro U hU
      simp only [MSOPlusLFormula.freeSOVars_not, MSOPlusLFormula.freeSOVars_and,
        MSOPlusLFormula.freeSOVars_mem, Finset.mem_union, Finset.mem_singleton] at hU
      rw [Finset.mem_range]
      rcases hU with rfl | rfl
      · exact hlbl p.1
      · exact hlbl p.2) h2
    exact Finset.mem_range.1 this

/-- Semantics of `optLblPartitionFormula`. -/
theorem realize_optLblPartitionFormula {α : Type} [Fintype α]
    (vSet : ℕ) (lbl : Option α → ℕ) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (optLblPartitionFormula α vSet lbl).Realize langU v V ↔
      ∀ x ∈ V vSet,
        (∃ o : Option α, x ∈ V (lbl o)) ∧
        (∀ o₁ o₂ : Option α, x ∈ V (lbl o₁) → x ∈ V (lbl o₂) → o₁ = o₂) := by
  simp only [optLblPartitionFormula, MSOPlusLFormula.realize_all, MSOPlusLFormula.realize_imp,
    MSOPlusLFormula.realize_mem, MSOPlusLFormula.realize_and, MSOPlusLFormula.realize_bigOr,
    MSOPlusLFormula.realize_bigAnd, List.mem_map, List.mem_filter, List.mem_flatMap,
    decide_eq_true_eq, Function.update_self]
  refine forall_congr' fun x ↦ imp_congr_right fun _ ↦ and_congr ?_ ?_
  · constructor
    · rintro ⟨_, ⟨o, _, rfl⟩, hx⟩
      simp only [MSOPlusLFormula.realize_mem, Function.update_self] at hx
      exact ⟨o, hx⟩
    · rintro ⟨o, hx⟩
      refine ⟨_, ⟨o, mem_allOptSyms o, rfl⟩, ?_⟩
      simp only [MSOPlusLFormula.realize_mem, Function.update_self]
      exact hx
  · constructor
    · intro h o₁ o₂ h1 h2
      by_contra hne
      have hmem : (o₁, o₂) ∈ ((allOptSyms α).flatMap fun a ↦
          (allOptSyms α).map fun b ↦ (a, b)).filter
          (fun p ↦ @decide (p.1 ≠ p.2) (Classical.propDecidable _)) := by
        simp only [List.mem_filter, List.mem_flatMap, List.mem_map, decide_eq_true_eq]
        exact ⟨⟨o₁, mem_allOptSyms o₁, o₂, mem_allOptSyms o₂, rfl⟩, hne⟩
      have hnot := h _ ⟨(o₁, o₂), by simpa using hmem, rfl⟩
      simp only [MSOPlusLFormula.realize_not, MSOPlusLFormula.realize_and,
        MSOPlusLFormula.realize_mem, Function.update_self] at hnot
      exact hnot ⟨h1, h2⟩
    · rintro h _ ⟨⟨o₁, o₂⟩, ⟨_, hne⟩, rfl⟩
      simp only [MSOPlusLFormula.realize_not, MSOPlusLFormula.realize_and,
        MSOPlusLFormula.realize_mem, Function.update_self]
      rintro ⟨h1, h2⟩
      exact hne (h o₁ o₂ h1 h2)

/-! ### Component 2: all adjacent `#`-blocks eventually match (`allBlocksEqualFormula`) -/

/-- Pair table for equality on `Option α`. -/
noncomputable def optEqPairs (α : Type) [Fintype α] : List (Option α × Option α) :=
  (allOptSyms α).map fun o ↦ (o, o)

/-- Quad table for the constantly-true relation on `Option α`. -/
noncomputable def optAllQuads (α : Type) [Fintype α] :
    List (Option α × Option α × Option α × Option α) :=
  (allOptSyms α).flatMap fun a₁ ↦ (allOptSyms α).flatMap fun a₂ ↦
    (allOptSyms α).flatMap fun b₁ ↦ (allOptSyms α).map fun b₂ ↦ (a₁, a₂, b₁, b₂)

private theorem mem_optEqPairs {α : Type} [Fintype α] (a b : Option α) :
    (a, b) ∈ optEqPairs α ↔ a = b := by
  simp only [optEqPairs, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨o, _, rfl, rfl⟩; rfl
  · rintro rfl; exact ⟨a, mem_allOptSyms a, rfl, rfl⟩

private theorem mem_optAllQuads {α : Type} [Fintype α] (a₁ a₂ b₁ b₂ : Option α) :
    (a₁, a₂, b₁, b₂) ∈ optAllQuads α ↔ True := by
  simp only [optAllQuads, List.mem_flatMap, List.mem_map, iff_true]
  exact ⟨a₁, mem_allOptSyms a₁, a₂, mem_allOptSyms a₂, b₁, mem_allOptSyms b₁,
    b₂, mem_allOptSyms b₂, rfl⟩

/-- `MSO+langU` formula stating that for every infinite separated subset `Fsub ⊆ vH`, the visible
block starting at each `h ∈ Fsub` matches its immediate successor `#`-block via `RowMatchSem`. -/
noncomputable def allBlocksEqualFormula (α : Type) [Fintype α]
    (vH vVis : ℕ) (visLbl : Option α → ℕ) (baseSO : ℕ) : MSOPlusLFormula Bool :=
  let vFsub := baseSO
  let vCU := baseSO + 1
  let vCD := baseSO + 2
  let vEU := baseSO + 3
  let vED := baseSO + 4
  let rmBase := baseSO + 5
  let sepF : MSOPlusLFormula Bool :=
    .all 0 (.all 1 (.imp (.bigAnd [.mem 0 vFsub, .mem 1 vFsub, .lt 0 1])
      (.ex 2 (.bigAnd [.mem 2 vH, .lt 0 2, .lt 2 1]))))
  .allSet vFsub (.imp (.bigAnd [subsetFormula vFsub vH 0, isInfiniteFormula vFsub, sepF])
    (.exSet vCU (.exSet vCD (.exSet vEU (.exSet vED (.bigAnd [
      defCUFormula vCU vVis vH vFsub,
      defCDFormula vCD vVis vH vFsub,
      rowMatchFormula vFsub vCU vCD vVis vVis vEU vED visLbl visLbl
        (optEqPairs α) (optAllQuads α) rmBase]))))))

/-- Free FO variables of `allBlocksEqualFormula`. -/
theorem freeFOVars_allBlocksEqualFormula (α : Type) [Fintype α]
    (vH vVis : ℕ) (visLbl : Option α → ℕ) (baseSO : ℕ) :
    (allBlocksEqualFormula α vH vVis visLbl baseSO).freeFOVars = ∅ := by
  ext a
  simp only [allBlocksEqualFormula, MSOPlusLFormula.freeFOVars_allSet,
    MSOPlusLFormula.freeFOVars_imp, MSOPlusLFormula.freeFOVars_exSet, Finset.mem_union,
    Finset.notMem_empty, iff_false]
  rintro (hpre | hbig)
  · have hsub := freeFOVars_bigAnd_subset (s := ∅) (fun ψ hψ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl
      · simp [freeFOVars_subsetFormula]
      · simp [freeFOVars_isInfiniteFormula]
      · intro c hc
        simp only [MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_imp,
          MSOPlusLFormula.freeFOVars_ex, Finset.mem_erase, Finset.mem_union] at hc
        rcases hc with ⟨hc0, hc1, h1 | ⟨hc2, h2⟩⟩
        · have := freeFOVars_bigAnd_subset (s := {0, 1}) (fun χ hχ ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
            rcases hχ with rfl | rfl | rfl <;> intro d hd <;> simp at hd ⊢ <;> tauto) h1
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl <;> omega
        · have := freeFOVars_bigAnd_subset (s := {0, 1, 2}) (fun χ hχ ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
            rcases hχ with rfl | rfl | rfl <;> intro d hd <;> simp at hd ⊢ <;> tauto) h2
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl <;> omega) hpre
    exact Finset.notMem_empty a hsub
  · have hsub := freeFOVars_bigAnd_subset (s := ∅) (fun ψ hψ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl
      · simp [freeFOVars_defCUFormula]
      · simp [freeFOVars_defCDFormula]
      · simp [freeFOVars_rowMatchFormula]) hbig
    exact Finset.notMem_empty a hsub

/-- Free SO variables of `allBlocksEqualFormula`. -/
theorem freeSOVars_allBlocksEqualFormula_lt {α : Type} [Fintype α]
    {vH vVis baseSO : ℕ} {visLbl : Option α → ℕ}
    (hvH : vH < baseSO) (hvVis : vVis < baseSO) (hvis : ∀ o, visLbl o < baseSO) :
    ∀ W ∈ (allBlocksEqualFormula α vH vVis visLbl baseSO).freeSOVars, W < baseSO := by
  intro W hW
  dsimp only [allBlocksEqualFormula] at hW
  simp only [MSOPlusLFormula.freeSOVars_allSet, MSOPlusLFormula.freeSOVars_imp,
    MSOPlusLFormula.freeSOVars_exSet, Finset.mem_erase, Finset.mem_union] at hW
  rcases hW with ⟨hne0, hpre | ⟨hne1, hne2, hne3, hne4, hbig⟩⟩
  · have hsub := freeSOVars_bigAnd_subset (s := Finset.range (baseSO + 1)) (fun ψ hψ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl
      · intro U hU; rw [Finset.mem_range]
        have := freeSOVars_subsetFormula baseSO vH 0 hU
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> omega
      · intro U hU; rw [Finset.mem_range]
        have := Finset.mem_singleton.1 (freeSOVars_isInfiniteFormula baseSO hU); omega
      · intro U hU; rw [Finset.mem_range]
        simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp,
          MSOPlusLFormula.freeSOVars_ex, Finset.mem_union] at hU
        rcases hU with h1 | h2
        · have := freeSOVars_bigAnd_subset (s := {baseSO}) (fun χ hχ ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
            rcases hχ with rfl | rfl | rfl <;> intro R hR <;> simp at hR <;> simp [hR]) h1
          simp only [Finset.mem_singleton] at this; omega
        · have := freeSOVars_bigAnd_subset (s := {vH}) (fun χ hχ ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
            rcases hχ with rfl | rfl | rfl <;> intro R hR <;> simp at hR; simp [hR]) h2
          simp only [Finset.mem_singleton] at this; omega) hpre
    have := Finset.mem_range.1 hsub; omega
  · have hsub := freeSOVars_bigAnd_subset (s := Finset.range (baseSO + 5)) (fun ψ hψ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl
      · intro U hU; rw [Finset.mem_range]
        have := freeSOVars_defCUFormula (baseSO + 1) vVis vH baseSO hU
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl | rfl <;> omega
      · intro U hU; rw [Finset.mem_range]
        have := freeSOVars_defCDFormula (baseSO + 2) vVis vH baseSO hU
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl | rfl <;> omega
      · intro U hU; rw [Finset.mem_range]
        exact freeSOVars_rowMatchFormula_lt (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)
          (fun p _ ↦ ⟨lt_trans (hvis p.1) (by omega), lt_trans (hvis p.2) (by omega)⟩)
          (fun q _ ↦ ⟨lt_trans (hvis q.1) (by omega), lt_trans (hvis q.2.1) (by omega),
            lt_trans (hvis q.2.2.1) (by omega), lt_trans (hvis q.2.2.2) (by omega)⟩) U hU) hbig
    have := Finset.mem_range.1 hsub; omega

/-- Semantics of `allBlocksEqualFormula`. -/
theorem realize_allBlocksEqualFormula {α : Type} [Fintype α]
    {vH vVis baseSO : ℕ} {visLbl : Option α → ℕ}
    (hvH : vH < baseSO) (hvVis : vVis < baseSO) (hvis : ∀ o, visLbl o < baseSO)
    (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (allBlocksEqualFormula α vH vVis visLbl baseSO).Realize langU v V ↔
      ∀ Fsub ⊆ V vH, Fsub.Infinite →
        (∀ x y, x ∈ Fsub → y ∈ Fsub → x < y → ∃ h ∈ V vH, x < h ∧ h < y) →
        ∃ EU ED,
          RowMatchSem Fsub
            {c | c ∈ V vVis ∧ ∃ u u', u ∈ Fsub ∧ ConsecIn (V vH) u u' ∧ u ≤ c ∧ c < u'}
            {c | c ∈ V vVis ∧ ∃ u u' u'', u ∈ Fsub ∧ ConsecIn (V vH) u u' ∧
              ConsecIn (V vH) u' u'' ∧ u' ≤ c ∧ c < u''}
            (V vVis) (V vVis) EU ED (fun o ↦ V (visLbl o)) (fun o ↦ V (visLbl o))
            (· = ·) (fun _ _ _ _ ↦ True) := by
  dsimp only [allBlocksEqualFormula]
  simp only [MSOPlusLFormula.realize_allSet, MSOPlusLFormula.realize_imp,
    MSOPlusLFormula.realize_bigAnd, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, realize_subsetFormula, realize_isInfiniteFormula,
    MSOPlusLFormula.realize_all, MSOPlusLFormula.realize_ex, MSOPlusLFormula.realize_mem,
    MSOPlusLFormula.realize_lt, MSOPlusLFormula.realize_exSet,
    realize_defCUFormula, realize_defCDFormula,
    realize_rowMatchFormula (by omega : baseSO < baseSO + 5)
      (by omega : baseSO + 1 < baseSO + 5) (by omega : baseSO + 2 < baseSO + 5)
      (by omega : vVis < baseSO + 5) (by omega : vVis < baseSO + 5)
      (by omega : baseSO + 3 < baseSO + 5) (by omega : baseSO + 4 < baseSO + 5)
      (fun p _ ↦ ⟨lt_trans (hvis p.1) (by omega), lt_trans (hvis p.2) (by omega)⟩)
      (fun q _ ↦ ⟨lt_trans (hvis q.1) (by omega), lt_trans (hvis q.2.1) (by omega),
        lt_trans (hvis q.2.2.1) (by omega), lt_trans (hvis q.2.2.2) (by omega)⟩)
      mem_optEqPairs mem_optAllQuads,
    Function.update_self,
    Function.update_of_ne (by omega : (0 : ℕ) ≠ 1),
    Function.update_of_ne (by omega : (0 : ℕ) ≠ 2),
    Function.update_of_ne (by omega : (1 : ℕ) ≠ 2),
    Function.update_of_ne (by omega : vH ≠ baseSO),
    Function.update_of_ne (by omega : vH ≠ baseSO + 1),
    Function.update_of_ne (by omega : vH ≠ baseSO + 2),
    Function.update_of_ne (by omega : vH ≠ baseSO + 3),
    Function.update_of_ne (by omega : vH ≠ baseSO + 4),
    Function.update_of_ne (by omega : vVis ≠ baseSO),
    Function.update_of_ne (by omega : vVis ≠ baseSO + 1),
    Function.update_of_ne (by omega : vVis ≠ baseSO + 2),
    Function.update_of_ne (by omega : vVis ≠ baseSO + 3),
    Function.update_of_ne (by omega : vVis ≠ baseSO + 4),
    Function.update_of_ne (by omega : baseSO ≠ baseSO + 1),
    Function.update_of_ne (by omega : baseSO ≠ baseSO + 2),
    Function.update_of_ne (by omega : baseSO ≠ baseSO + 3),
    Function.update_of_ne (by omega : baseSO ≠ baseSO + 4),
    Function.update_of_ne (by omega : baseSO + 1 ≠ baseSO + 2),
    Function.update_of_ne (by omega : baseSO + 1 ≠ baseSO + 3),
    Function.update_of_ne (by omega : baseSO + 1 ≠ baseSO + 4),
    Function.update_of_ne (by omega : baseSO + 2 ≠ baseSO + 3),
    Function.update_of_ne (by omega : baseSO + 2 ≠ baseSO + 4),
    Function.update_of_ne (by omega : baseSO + 3 ≠ baseSO + 4), and_imp]
  have hlbl_upd : ∀ (Fsub CU CD EU ED : Set ℕ) (o : Option α),
      Function.update (Function.update (Function.update (Function.update
        (Function.update V baseSO Fsub) (baseSO + 1) CU) (baseSO + 2) CD) (baseSO + 3) EU)
        (baseSO + 4) ED (visLbl o) = V (visLbl o) := fun Fsub CU CD EU ED o ↦ by
    have hlt := hvis o
    simp only [Function.update_of_ne (by omega : visLbl o ≠ baseSO + 4),
      Function.update_of_ne (by omega : visLbl o ≠ baseSO + 3),
      Function.update_of_ne (by omega : visLbl o ≠ baseSO + 2),
      Function.update_of_ne (by omega : visLbl o ≠ baseSO + 1),
      Function.update_of_ne (by omega : visLbl o ≠ baseSO)]
  simp only [hlbl_upd]
  refine forall_congr' fun Fsub ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨CU, CD, EU, ED, rfl, rfl, hrm⟩
    exact ⟨EU, ED, hrm⟩
  · rintro ⟨EU, ED, hrm⟩
    exact ⟨_, _, EU, ED, rfl, rfl, hrm⟩

/-! ### Component 3: variable-input initial-row formula (`varInitRowFormula`) -/

/-- `MSO+langU` formula stating that in every `#`-frame `[f₁, f₂)`, row 0 starts with blanks left of
`h₀`, head `tm0Hdr0` at `h₀`, `tm0Hdr1` at `h₁ ∈ vEnc`, followed by `tm0LetterBlock e a` segments
linking consecutive `vEnc` positions in `[h₁, endW]`, and right blanks after `endW`, with
`vEnc ∩ [f₁, f₂) ⊆ [h₁, endW]` and unique `Option α` labels on `vEnc`. -/
noncomputable def varInitRowFormula {α : Type} [Fintype α] {k : ℕ} {Λ : Type} [Inhabited Λ]
    (e : α ≃ Fin k) (vH vRow vCell vEnc : ℕ)
    (vLbl : TMGridSym TM0TapeΓ Λ → ℕ) (vEncLbl : Option α → ℕ) : MSOPlusLFormula Bool :=
  let allA : List α := (Finset.univ : Finset α).toList
  let frameBody : MSOPlusLFormula Bool :=
    .ex 3 (.ex 4 (.ex 5 (.bigAnd [
      .mem 3 vCell,
      .lt 0 3,
      .lt 3 2,
      .all 6 (.imp (.bigAnd [.mem 6 vCell, .le 0 6, .lt 6 3]) (.mem 6 (vLbl (.left default)))),
      .mem 3 (vLbl (.head default tm0Hdr0)),
      consecInFormula vCell 3 4 6,
      .lt 4 2,
      .mem 4 (vLbl (.right tm0Hdr1)),
      .le 4 5,
      .lt 5 2,
      .ex 6 (.bigAnd [.mem 6 vCell, .lt 5 6, .lt 6 2]),
      .all 6 (.imp (.bigAnd [.mem 6 vCell, .lt 5 6, .lt 6 2]) (.mem 6 (vLbl (.right default)))),
      .mem 4 vEnc,
      .mem 5 vEnc,
      .mem 4 (vEncLbl none),
      .all 6 (.imp (.bigAnd [.mem 6 vEnc, .le 0 6, .lt 6 1]) (.and (.le 4 6) (.le 6 5))),
      .all 6 (.all 7 (.imp (.bigAnd [consecInFormula vEnc 6 7 8, .le 4 6, .le 7 5])
        (.bigOr (allA.map fun a ↦
          .and (.mem 7 (vEncLbl (some a)))
            (chainRightAux vCell vLbl 6 8 7 9 (tm0LetterBlock e a))))))])))
  .and (optLblPartitionFormula α vEnc vEncLbl)
    (.all 0 (.all 1 (.all 2
      (.imp (.and (consecInFormula vH 0 1 6) (consecInFormula vRow 0 2 6)) frameBody))))

/-- Free FO variables of `varInitRowFormula`. -/
theorem freeFOVars_varInitRowFormula {α : Type} [Fintype α] {k : ℕ} {Λ : Type} [Inhabited Λ]
    (e : α ≃ Fin k) (vH vRow vCell vEnc : ℕ)
    (vLbl : TMGridSym TM0TapeΓ Λ → ℕ) (vEncLbl : Option α → ℕ) :
    (varInitRowFormula e vH vRow vCell vEnc vLbl vEncLbl).freeFOVars = ∅ := by
  ext a
  simp only [varInitRowFormula, MSOPlusLFormula.freeFOVars_and,
    freeFOVars_optLblPartitionFormula, Finset.empty_union, MSOPlusLFormula.freeFOVars_all,
    MSOPlusLFormula.freeFOVars_imp, MSOPlusLFormula.freeFOVars_ex, Finset.mem_erase,
    Finset.mem_union, Finset.notMem_empty, iff_false]
  rintro ⟨ha0, ha1, ha2, (hconH | hconR) | ⟨ha3, ha4, ha5, hbig⟩⟩
  · have := freeFOVars_consecInFormula vH 0 1 6 hconH
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> omega
  · have := freeFOVars_consecInFormula vRow 0 2 6 hconR
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> omega
  · have hsub := freeFOVars_bigAnd_subset (s := {0, 1, 2, 3, 4, 5}) (fun ψ hψ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl
      · intro c hc; simp at hc ⊢; omega
      · intro c hc; simp at hc ⊢; omega
      · intro c hc; simp at hc ⊢; omega
      · intro c hc
        simp only [MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_imp,
          MSOPlusLFormula.freeFOVars_mem, Finset.mem_erase, Finset.mem_union,
          Finset.mem_singleton] at hc
        rcases hc with ⟨hc6, h1 | rfl⟩
        · have := freeFOVars_bigAnd_subset (s := {0, 3, 6}) (fun χ hχ ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
            rcases hχ with rfl | rfl | rfl <;> intro d hd <;> simp at hd ⊢ <;> omega) h1
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl <;> omega
        · exact absurd rfl hc6
      · intro c hc; simp at hc ⊢; omega
      · intro c hc
        have := freeFOVars_consecInFormula vCell 3 4 6 hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl <;> omega
      · intro c hc; simp at hc ⊢; omega
      · intro c hc; simp at hc ⊢; omega
      · intro c hc; simp at hc ⊢; omega
      · intro c hc; simp at hc ⊢; omega
      · intro c hc
        simp only [MSOPlusLFormula.freeFOVars_ex, Finset.mem_erase] at hc
        have := freeFOVars_bigAnd_subset (s := {2, 5, 6}) (fun χ hχ ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
          rcases hχ with rfl | rfl | rfl <;> intro d hd <;> simp at hd ⊢ <;> omega) hc.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl <;> omega
      · intro c hc
        simp only [MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_imp,
          MSOPlusLFormula.freeFOVars_mem, Finset.mem_erase, Finset.mem_union,
          Finset.mem_singleton] at hc
        rcases hc with ⟨hc6, h1 | rfl⟩
        · have := freeFOVars_bigAnd_subset (s := {2, 5, 6}) (fun χ hχ ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
            rcases hχ with rfl | rfl | rfl <;> intro d hd <;> simp at hd ⊢ <;> omega) h1
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl <;> omega
        · exact absurd rfl hc6
      · intro c hc; simp at hc ⊢; omega
      · intro c hc; simp at hc ⊢; omega
      · intro c hc; simp at hc ⊢; omega
      · intro c hc
        simp only [MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_imp,
          MSOPlusLFormula.freeFOVars_and, MSOPlusLFormula.freeFOVars_le, Finset.mem_erase,
          Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with ⟨hc6, h1 | (rfl | rfl) | (rfl | rfl)⟩
        · have := freeFOVars_bigAnd_subset (s := {0, 1, 6}) (fun χ hχ ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
            rcases hχ with rfl | rfl | rfl <;> intro d hd <;> simp at hd ⊢ <;> omega) h1
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl <;> omega
        · exact absurd rfl hc6
        · simp
        · simp
        · exact absurd rfl hc6
      · intro c hc
        simp only [MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_imp,
          Finset.mem_erase, Finset.mem_union] at hc
        rcases hc with ⟨hc6, hc7, h1 | h2⟩
        · have := freeFOVars_bigAnd_subset (s := {4, 5, 6, 7}) (fun χ hχ ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
            rcases hχ with rfl | rfl | rfl
            · intro d hd; have := freeFOVars_consecInFormula vEnc 6 7 8 hd
              simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
              rcases this with rfl | rfl <;> omega
            · intro d hd; simp at hd ⊢; omega
            · intro d hd; simp at hd ⊢; omega) h1
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl <;> omega
        · have := freeFOVars_bigOr_subset (s := {6, 7}) (fun χ hχ ↦ by
            obtain ⟨b, _, rfl⟩ := List.mem_map.1 hχ
            intro d hd
            simp only [MSOPlusLFormula.freeFOVars_and, MSOPlusLFormula.freeFOVars_mem,
              Finset.mem_union, Finset.mem_singleton] at hd
            rcases hd with rfl | hch
            · simp
            · exact freeFOVars_chainRightAux vCell vLbl 6 8 7 9 (by omega) (by omega) _ hch) h2
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl <;> omega) hbig
    simp only [Finset.mem_insert, Finset.mem_singleton] at hsub
    rcases hsub with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Free SO variables of `varInitRowFormula`. -/
theorem freeSOVars_varInitRowFormula_lt {α : Type} [Fintype α] {k : ℕ} {Λ : Type} [Inhabited Λ]
    (e : α ≃ Fin k) {vH vRow vCell vEnc bound : ℕ}
    {vLbl : TMGridSym TM0TapeΓ Λ → ℕ} {vEncLbl : Option α → ℕ}
    (hvH : vH < bound) (hvR : vRow < bound) (hvC : vCell < bound) (hvE : vEnc < bound)
    (hlbl : ∀ s, vLbl s < bound) (henc : ∀ o, vEncLbl o < bound) :
    ∀ W ∈ (varInitRowFormula e vH vRow vCell vEnc vLbl vEncLbl).freeSOVars, W < bound := by
  intro W hW
  dsimp only [varInitRowFormula] at hW
  simp only [MSOPlusLFormula.freeSOVars_and, MSOPlusLFormula.freeSOVars_all,
    MSOPlusLFormula.freeSOVars_imp, MSOPlusLFormula.freeSOVars_ex, Finset.mem_union] at hW
  rcases hW with hpart | (hconH | hconR) | hbig
  · exact freeSOVars_optLblPartitionFormula_lt hvE henc W hpart
  · rw [Finset.mem_singleton.1 (freeSOVars_consecInFormula vH 0 1 6 hconH)]; exact hvH
  · rw [Finset.mem_singleton.1 (freeSOVars_consecInFormula vRow 0 2 6 hconR)]; exact hvR
  · have hsub := freeSOVars_bigAnd_subset (s := Finset.range bound) (fun ψ hψ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl
      · intro U hU
        simp only [MSOPlusLFormula.freeSOVars_mem, Finset.mem_singleton] at hU
        rw [Finset.mem_range, hU]; exact hvC
      · intro U hU; simp at hU
      · intro U hU; simp at hU
      · intro U hU
        simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp,
          MSOPlusLFormula.freeSOVars_mem, Finset.mem_union, Finset.mem_singleton] at hU
        rcases hU with h1 | rfl
        · exact freeSOVars_bigAnd_subset (fun χ hχ ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
            rcases hχ with rfl | rfl | rfl
            · intro R hR
              simp only [MSOPlusLFormula.freeSOVars_mem, Finset.mem_singleton] at hR
              rw [Finset.mem_range, hR]; exact hvC
            · intro R hR; simp at hR
            · intro R hR; simp at hR) h1
        · exact Finset.mem_range.2 (hlbl _)
      · intro U hU
        simp only [MSOPlusLFormula.freeSOVars_mem, Finset.mem_singleton] at hU
        rw [Finset.mem_range, hU]; exact hlbl _
      · intro U hU; rw [Finset.mem_range,
          Finset.mem_singleton.1 (freeSOVars_consecInFormula vCell 3 4 6 hU)]; exact hvC
      · intro U hU; simp at hU
      · intro U hU
        simp only [MSOPlusLFormula.freeSOVars_mem, Finset.mem_singleton] at hU
        rw [Finset.mem_range, hU]; exact hlbl _
      · intro U hU; simp at hU
      · intro U hU; simp at hU
      · intro U hU
        simp only [MSOPlusLFormula.freeSOVars_ex] at hU
        exact freeSOVars_bigAnd_subset (fun χ hχ ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
          rcases hχ with rfl | rfl | rfl
          · intro R hR
            simp only [MSOPlusLFormula.freeSOVars_mem, Finset.mem_singleton] at hR
            rw [Finset.mem_range, hR]; exact hvC
          · intro R hR; simp at hR
          · intro R hR; simp at hR) hU
      · intro U hU
        simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp,
          MSOPlusLFormula.freeSOVars_mem, Finset.mem_union, Finset.mem_singleton] at hU
        rcases hU with h1 | rfl
        · exact freeSOVars_bigAnd_subset (fun χ hχ ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
            rcases hχ with rfl | rfl | rfl
            · intro R hR
              simp only [MSOPlusLFormula.freeSOVars_mem, Finset.mem_singleton] at hR
              rw [Finset.mem_range, hR]; exact hvC
            · intro R hR; simp at hR
            · intro R hR; simp at hR) h1
        · exact Finset.mem_range.2 (hlbl _)
      · intro U hU
        simp only [MSOPlusLFormula.freeSOVars_mem, Finset.mem_singleton] at hU
        rw [Finset.mem_range, hU]; exact hvE
      · intro U hU
        simp only [MSOPlusLFormula.freeSOVars_mem, Finset.mem_singleton] at hU
        rw [Finset.mem_range, hU]; exact hvE
      · intro U hU
        simp only [MSOPlusLFormula.freeSOVars_mem, Finset.mem_singleton] at hU
        rw [Finset.mem_range, hU]; exact henc none
      · intro U hU
        simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp,
          MSOPlusLFormula.freeSOVars_and, MSOPlusLFormula.freeSOVars_le,
          Finset.union_empty] at hU
        exact freeSOVars_bigAnd_subset (fun χ hχ ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
          rcases hχ with rfl | rfl | rfl
          · intro R hR
            simp only [MSOPlusLFormula.freeSOVars_mem, Finset.mem_singleton] at hR
            rw [Finset.mem_range, hR]; exact hvE
          · intro R hR; simp at hR
          · intro R hR; simp at hR) hU
      · intro U hU
        simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp,
          Finset.mem_union] at hU
        rcases hU with h1 | h2
        · exact freeSOVars_bigAnd_subset (fun χ hχ ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
            rcases hχ with rfl | rfl | rfl
            · intro R hR; rw [Finset.mem_range,
                Finset.mem_singleton.1 (freeSOVars_consecInFormula vEnc 6 7 8 hR)]; exact hvE
            · intro R hR; simp at hR
            · intro R hR; simp at hR) h1
        · exact freeSOVars_bigOr_subset (fun χ hχ ↦ by
            obtain ⟨b, _, rfl⟩ := List.mem_map.1 hχ
            intro R hR
            simp only [MSOPlusLFormula.freeSOVars_and, MSOPlusLFormula.freeSOVars_mem,
              Finset.mem_union, Finset.mem_singleton] at hR
            rw [Finset.mem_range]
            rcases hR with rfl | hch
            · exact henc (some b)
            · exact freeSOVars_chainRightAux_lt hvC hlbl 6 8 7 9 _ R hch) h2) hbig
    exact Finset.mem_range.1 hsub

/-- Semantics of `varInitRowFormula`. -/
theorem realize_varInitRowFormula {α : Type} [Fintype α] {k : ℕ} {Λ : Type} [Inhabited Λ]
    (e : α ≃ Fin k) (vH vRow vCell vEnc : ℕ)
    (vLbl : TMGridSym TM0TapeΓ Λ → ℕ) (vEncLbl : Option α → ℕ)
    (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (varInitRowFormula e vH vRow vCell vEnc vLbl vEncLbl).Realize langU v V ↔
      (∀ x ∈ V vEnc,
        (∃ o : Option α, x ∈ V (vEncLbl o)) ∧
        (∀ o₁ o₂ : Option α, x ∈ V (vEncLbl o₁) → x ∈ V (vEncLbl o₂) → o₁ = o₂)) ∧
      ∀ f₁ f₂ r₁, ConsecIn (V vH) f₁ f₂ → ConsecIn (V vRow) f₁ r₁ →
        ∃ h₀ h₁ endW,
          h₀ ∈ V vCell ∧ f₁ < h₀ ∧ h₀ < r₁ ∧
          (∀ c, c ∈ V vCell → f₁ ≤ c → c < h₀ → c ∈ V (vLbl (.left default))) ∧
          h₀ ∈ V (vLbl (.head default tm0Hdr0)) ∧
          ConsecIn (V vCell) h₀ h₁ ∧ h₁ < r₁ ∧
          h₁ ∈ V (vLbl (.right tm0Hdr1)) ∧
          h₁ ≤ endW ∧ endW < r₁ ∧
          (∃ c, c ∈ V vCell ∧ endW < c ∧ c < r₁) ∧
          (∀ c, c ∈ V vCell → endW < c → c < r₁ → c ∈ V (vLbl (.right default))) ∧
          h₁ ∈ V vEnc ∧ endW ∈ V vEnc ∧ h₁ ∈ V (vEncLbl none) ∧
          (∀ z, z ∈ V vEnc → f₁ ≤ z → z < f₂ → h₁ ≤ z ∧ z ≤ endW) ∧
          (∀ p q, ConsecIn (V vEnc) p q → h₁ ≤ p → q ≤ endW →
            ∃ a : α, q ∈ V (vEncLbl (some a)) ∧
              IsRightChain (V vCell) (fun s ↦ V (vLbl s)) p q (tm0LetterBlock e a)) := by
  dsimp only [varInitRowFormula]
  simp only [MSOPlusLFormula.realize_and, realize_optLblPartitionFormula,
    MSOPlusLFormula.realize_all, MSOPlusLFormula.realize_imp, MSOPlusLFormula.realize_ex,
    MSOPlusLFormula.realize_bigAnd, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, MSOPlusLFormula.realize_mem, MSOPlusLFormula.realize_lt,
    MSOPlusLFormula.realize_le, MSOPlusLFormula.realize_bigOr, List.mem_map,
    realize_consecInFormula (by omega : (0 : ℕ) ≠ 6) (by omega : (1 : ℕ) ≠ 6),
    realize_consecInFormula (by omega : (0 : ℕ) ≠ 6) (by omega : (2 : ℕ) ≠ 6),
    realize_consecInFormula (by omega : (3 : ℕ) ≠ 6) (by omega : (4 : ℕ) ≠ 6),
    realize_consecInFormula (by omega : (6 : ℕ) ≠ 8) (by omega : (7 : ℕ) ≠ 8),
    Function.update_self,
    Function.update_of_ne (by omega : (0 : ℕ) ≠ 1),
    Function.update_of_ne (by omega : (0 : ℕ) ≠ 2),
    Function.update_of_ne (by omega : (0 : ℕ) ≠ 3),
    Function.update_of_ne (by omega : (0 : ℕ) ≠ 4),
    Function.update_of_ne (by omega : (0 : ℕ) ≠ 5),
    Function.update_of_ne (by omega : (0 : ℕ) ≠ 6),
    Function.update_of_ne (by omega : (1 : ℕ) ≠ 2),
    Function.update_of_ne (by omega : (1 : ℕ) ≠ 3),
    Function.update_of_ne (by omega : (1 : ℕ) ≠ 4),
    Function.update_of_ne (by omega : (1 : ℕ) ≠ 5),
    Function.update_of_ne (by omega : (1 : ℕ) ≠ 6),
    Function.update_of_ne (by omega : (2 : ℕ) ≠ 3),
    Function.update_of_ne (by omega : (2 : ℕ) ≠ 4),
    Function.update_of_ne (by omega : (2 : ℕ) ≠ 5),
    Function.update_of_ne (by omega : (2 : ℕ) ≠ 6),
    Function.update_of_ne (by omega : (3 : ℕ) ≠ 4),
    Function.update_of_ne (by omega : (3 : ℕ) ≠ 5),
    Function.update_of_ne (by omega : (4 : ℕ) ≠ 5),
    Function.update_of_ne (by omega : (4 : ℕ) ≠ 6),
    Function.update_of_ne (by omega : (4 : ℕ) ≠ 7),
    Function.update_of_ne (by omega : (5 : ℕ) ≠ 6),
    Function.update_of_ne (by omega : (5 : ℕ) ≠ 7),
    Function.update_of_ne (by omega : (6 : ℕ) ≠ 7),
    and_imp]
  refine and_congr Iff.rfl (forall_congr' fun f₁ ↦ forall_congr' fun f₂ ↦ forall_congr' fun r₁ ↦
    imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
    exists_congr fun h₀ ↦ exists_congr fun h₁ ↦ exists_congr fun endW ↦ ?_)
  repeat first
    | refine and_congr Iff.rfl ?_
  refine forall_congr' fun p ↦ forall_congr' fun q ↦
    imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨_, ⟨a, _, rfl⟩, ha⟩
    simp only [MSOPlusLFormula.realize_and, MSOPlusLFormula.realize_mem,
      realize_chainRightAux (by omega : (6 : ℕ) ≠ 8) (by omega : (6 : ℕ) ≠ 7)
        (by omega : (6 : ℕ) ≠ 9) (by omega : (8 : ℕ) ≠ 7) (by omega : (8 : ℕ) ≠ 9),
      Function.update_self, Function.update_of_ne (by omega : (6 : ℕ) ≠ 7)] at ha
    exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    refine ⟨_, ⟨a, Finset.mem_toList.2 (Finset.mem_univ a), rfl⟩, ?_⟩
    simp only [MSOPlusLFormula.realize_and, MSOPlusLFormula.realize_mem,
      realize_chainRightAux (by omega : (6 : ℕ) ≠ 8) (by omega : (6 : ℕ) ≠ 7)
        (by omega : (6 : ℕ) ≠ 9) (by omega : (8 : ℕ) ≠ 7) (by omega : (8 : ℕ) ≠ 9),
      Function.update_self, Function.update_of_ne (by omega : (6 : ℕ) ≠ 7)]
    exact ha

/-! ### Component 4: matching visible `#`-block against `vEnc` (`inputMatchFormula`) -/

/-- `MSO+langU` formula stating that for every infinite `Fsub ⊆ vH`, the visible block
`vVis ∩ [h, h')` matches the encoded-input slice `vEnc ∩ [h, h')` via `RowMatchSem`. -/
noncomputable def inputMatchFormula (α : Type) [Fintype α]
    (vH vVis vCell vEnc : ℕ) (visLbl encLbl : Option α → ℕ)
    (baseSO : ℕ) : MSOPlusLFormula Bool :=
  let vFsub := baseSO
  let vCU := baseSO + 1
  let vCD := baseSO + 2
  let vEU := baseSO + 3
  let vED := baseSO + 4
  let rmBase := baseSO + 5
  .allSet vFsub (.imp (.and (subsetFormula vFsub vH 0) (isInfiniteFormula vFsub))
    (.exSet vCU (.exSet vCD (.exSet vEU (.exSet vED (.bigAnd [
      defCUFormula vCU vVis vH vFsub,
      defCUFormula vCD vEnc vH vFsub,
      rowMatchFormula vFsub vCU vCD vVis vCell vEU vED visLbl encLbl
        (optEqPairs α) (optAllQuads α) rmBase]))))))

/-- Free FO variables of `inputMatchFormula`. -/
theorem freeFOVars_inputMatchFormula (α : Type) [Fintype α]
    (vH vVis vCell vEnc : ℕ) (visLbl encLbl : Option α → ℕ) (baseSO : ℕ) :
    (inputMatchFormula α vH vVis vCell vEnc visLbl encLbl baseSO).freeFOVars = ∅ := by
  ext a
  simp only [inputMatchFormula, MSOPlusLFormula.freeFOVars_allSet,
    MSOPlusLFormula.freeFOVars_imp, MSOPlusLFormula.freeFOVars_and,
    freeFOVars_subsetFormula, freeFOVars_isInfiniteFormula,
    MSOPlusLFormula.freeFOVars_exSet, Finset.union_empty, Finset.empty_union,
    Finset.notMem_empty, iff_false]
  intro hbig
  have hsub := freeFOVars_bigAnd_subset (s := ∅) (fun ψ hψ ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl | rfl
    · simp [freeFOVars_defCUFormula]
    · simp [freeFOVars_defCUFormula]
    · simp [freeFOVars_rowMatchFormula]) hbig
  exact Finset.notMem_empty a hsub

/-- Free SO variables of `inputMatchFormula`. -/
theorem freeSOVars_inputMatchFormula_lt {α : Type} [Fintype α]
    {vH vVis vCell vEnc baseSO : ℕ} {visLbl encLbl : Option α → ℕ}
    (hvH : vH < baseSO) (hvVis : vVis < baseSO) (hvC : vCell < baseSO) (hvE : vEnc < baseSO)
    (hvis : ∀ o, visLbl o < baseSO) (henc : ∀ o, encLbl o < baseSO) :
    ∀ W ∈ (inputMatchFormula α vH vVis vCell vEnc visLbl encLbl baseSO).freeSOVars, W < baseSO := by
  intro W hW
  dsimp only [inputMatchFormula] at hW
  simp only [MSOPlusLFormula.freeSOVars_allSet, MSOPlusLFormula.freeSOVars_imp,
    MSOPlusLFormula.freeSOVars_and, MSOPlusLFormula.freeSOVars_exSet,
    Finset.mem_erase, Finset.mem_union] at hW
  rcases hW with ⟨hne0, (hsub | hinf) | ⟨hne1, hne2, hne3, hne4, hbig⟩⟩
  · have := freeSOVars_subsetFormula baseSO vH 0 hsub
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> omega
  · have := Finset.mem_singleton.1 (freeSOVars_isInfiniteFormula baseSO hinf); omega
  · have hsub := freeSOVars_bigAnd_subset (s := Finset.range (baseSO + 5)) (fun ψ hψ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl
      · intro U hU; rw [Finset.mem_range]
        have := freeSOVars_defCUFormula (baseSO + 1) vVis vH baseSO hU
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl | rfl <;> omega
      · intro U hU; rw [Finset.mem_range]
        have := freeSOVars_defCUFormula (baseSO + 2) vEnc vH baseSO hU
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl | rfl <;> omega
      · intro U hU; rw [Finset.mem_range]
        exact freeSOVars_rowMatchFormula_lt (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)
          (fun p _ ↦ ⟨lt_trans (hvis p.1) (by omega), lt_trans (henc p.2) (by omega)⟩)
          (fun q _ ↦ ⟨lt_trans (hvis q.1) (by omega), lt_trans (hvis q.2.1) (by omega),
            lt_trans (henc q.2.2.1) (by omega), lt_trans (henc q.2.2.2) (by omega)⟩) U hU) hbig
    have := Finset.mem_range.1 hsub; omega

/-- Semantics of `inputMatchFormula`. -/
theorem realize_inputMatchFormula {α : Type} [Fintype α]
    {vH vVis vCell vEnc baseSO : ℕ} {visLbl encLbl : Option α → ℕ}
    (hvH : vH < baseSO) (hvVis : vVis < baseSO) (hvC : vCell < baseSO) (hvE : vEnc < baseSO)
    (hvis : ∀ o, visLbl o < baseSO) (henc : ∀ o, encLbl o < baseSO)
    (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (inputMatchFormula α vH vVis vCell vEnc visLbl encLbl baseSO).Realize langU v V ↔
      ∀ Fsub ⊆ V vH, Fsub.Infinite →
        ∃ EU ED,
          RowMatchSem Fsub
            {c | c ∈ V vVis ∧ ∃ u u', u ∈ Fsub ∧ ConsecIn (V vH) u u' ∧ u ≤ c ∧ c < u'}
            {c | c ∈ V vEnc ∧ ∃ u u', u ∈ Fsub ∧ ConsecIn (V vH) u u' ∧ u ≤ c ∧ c < u'}
            (V vVis) (V vCell) EU ED (fun o ↦ V (visLbl o)) (fun o ↦ V (encLbl o))
            (· = ·) (fun _ _ _ _ ↦ True) := by
  dsimp only [inputMatchFormula]
  simp only [MSOPlusLFormula.realize_allSet, MSOPlusLFormula.realize_imp,
    MSOPlusLFormula.realize_and, realize_subsetFormula, realize_isInfiniteFormula,
    MSOPlusLFormula.realize_exSet, MSOPlusLFormula.realize_bigAnd,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    realize_defCUFormula,
    realize_rowMatchFormula (by omega : baseSO < baseSO + 5)
      (by omega : baseSO + 1 < baseSO + 5) (by omega : baseSO + 2 < baseSO + 5)
      (by omega : vVis < baseSO + 5) (by omega : vCell < baseSO + 5)
      (by omega : baseSO + 3 < baseSO + 5) (by omega : baseSO + 4 < baseSO + 5)
      (fun p _ ↦ ⟨lt_trans (hvis p.1) (by omega), lt_trans (henc p.2) (by omega)⟩)
      (fun q _ ↦ ⟨lt_trans (hvis q.1) (by omega), lt_trans (hvis q.2.1) (by omega),
        lt_trans (henc q.2.2.1) (by omega), lt_trans (henc q.2.2.2) (by omega)⟩)
      mem_optEqPairs mem_optAllQuads,
    Function.update_self,
    Function.update_of_ne (by omega : vH ≠ baseSO),
    Function.update_of_ne (by omega : vH ≠ baseSO + 1),
    Function.update_of_ne (by omega : vH ≠ baseSO + 2),
    Function.update_of_ne (by omega : vH ≠ baseSO + 3),
    Function.update_of_ne (by omega : vH ≠ baseSO + 4),
    Function.update_of_ne (by omega : vVis ≠ baseSO),
    Function.update_of_ne (by omega : vVis ≠ baseSO + 1),
    Function.update_of_ne (by omega : vVis ≠ baseSO + 2),
    Function.update_of_ne (by omega : vVis ≠ baseSO + 3),
    Function.update_of_ne (by omega : vVis ≠ baseSO + 4),
    Function.update_of_ne (by omega : vCell ≠ baseSO),
    Function.update_of_ne (by omega : vCell ≠ baseSO + 1),
    Function.update_of_ne (by omega : vCell ≠ baseSO + 2),
    Function.update_of_ne (by omega : vCell ≠ baseSO + 3),
    Function.update_of_ne (by omega : vCell ≠ baseSO + 4),
    Function.update_of_ne (by omega : vEnc ≠ baseSO),
    Function.update_of_ne (by omega : vEnc ≠ baseSO + 1),
    Function.update_of_ne (by omega : vEnc ≠ baseSO + 2),
    Function.update_of_ne (by omega : vEnc ≠ baseSO + 3),
    Function.update_of_ne (by omega : vEnc ≠ baseSO + 4),
    Function.update_of_ne (by omega : baseSO ≠ baseSO + 1),
    Function.update_of_ne (by omega : baseSO ≠ baseSO + 2),
    Function.update_of_ne (by omega : baseSO ≠ baseSO + 3),
    Function.update_of_ne (by omega : baseSO ≠ baseSO + 4),
    Function.update_of_ne (by omega : baseSO + 1 ≠ baseSO + 2),
    Function.update_of_ne (by omega : baseSO + 1 ≠ baseSO + 3),
    Function.update_of_ne (by omega : baseSO + 1 ≠ baseSO + 4),
    Function.update_of_ne (by omega : baseSO + 2 ≠ baseSO + 3),
    Function.update_of_ne (by omega : baseSO + 2 ≠ baseSO + 4),
    Function.update_of_ne (by omega : baseSO + 3 ≠ baseSO + 4), and_imp]
  have hvis_upd : ∀ (Fsub CU CD EU ED : Set ℕ) (o : Option α),
      Function.update (Function.update (Function.update (Function.update
        (Function.update V baseSO Fsub) (baseSO + 1) CU) (baseSO + 2) CD) (baseSO + 3) EU)
        (baseSO + 4) ED (visLbl o) = V (visLbl o) := fun Fsub CU CD EU ED o ↦ by
    have hlt := hvis o
    simp only [Function.update_of_ne (by omega : visLbl o ≠ baseSO + 4),
      Function.update_of_ne (by omega : visLbl o ≠ baseSO + 3),
      Function.update_of_ne (by omega : visLbl o ≠ baseSO + 2),
      Function.update_of_ne (by omega : visLbl o ≠ baseSO + 1),
      Function.update_of_ne (by omega : visLbl o ≠ baseSO)]
  have henc_upd : ∀ (Fsub CU CD EU ED : Set ℕ) (o : Option α),
      Function.update (Function.update (Function.update (Function.update
        (Function.update V baseSO Fsub) (baseSO + 1) CU) (baseSO + 2) CD) (baseSO + 3) EU)
        (baseSO + 4) ED (encLbl o) = V (encLbl o) := fun Fsub CU CD EU ED o ↦ by
    have hlt := henc o
    simp only [Function.update_of_ne (by omega : encLbl o ≠ baseSO + 4),
      Function.update_of_ne (by omega : encLbl o ≠ baseSO + 3),
      Function.update_of_ne (by omega : encLbl o ≠ baseSO + 2),
      Function.update_of_ne (by omega : encLbl o ≠ baseSO + 1),
      Function.update_of_ne (by omega : encLbl o ≠ baseSO)]
  simp only [hvis_upd, henc_upd]
  refine forall_congr' fun Fsub ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨CU, CD, EU, ED, rfl, rfl, hrm⟩
    exact ⟨EU, ED, hrm⟩
  · rintro ⟨EU, ED, hrm⟩
    exact ⟨_, _, EU, ED, rfl, rfl, hrm⟩

/-! ### Complete `markedLoopFormula` and its semantics -/

/-- Quantifier-free body of `markedLoopFormula` with free FO variable `0` (`pos0`) and free SO
variables below `mlTopSO Λ k`. -/
noncomputable def markedLoopBody {α : Type} [Fintype α] {k : ℕ} {Λ : Type}
    [Fintype Λ] [Inhabited Λ] (e : α ≃ Fin k) (M : TM0.Machine TM0TapeΓ Λ) :
    MSOPlusLFormula Bool :=
  let vH := k + 2
  let vVis := k + 3
  let vRow := k + 4
  let vCell := k + 5
  let vEnc := k + 6
  let vLbl := mlGridLblVar Λ k
  let vEncLbl := mlEncLblVar Λ e
  let visLbl : Option α → ℕ := fun o ↦ mlWordVar e (some o)
  let topSO := mlTopSO Λ k
  .bigAnd [
    .all 1 (.iff (.mem 1 vH) (.and (.le 0 1) (.mem 1 (mlWordVar e (some none))))),
    .all 1 (.iff (.mem 1 vVis) (.and (.le 0 1) (.not (.mem 1 (mlWordVar e none))))),
    isInfiniteFormula vH,
    subsetFormula vH vRow 0,
    subsetFormula vRow vCell 0,
    subsetFormula vEnc vCell 0,
    .not (unbCountBetweenFormula vVis vH),
    .not (unbCountBetweenFormula vCell vH),
    allBlocksEqualFormula α vH vVis visLbl topSO,
    lblPartitionFormula TM0TapeΓ Λ vCell vLbl,
    rowLocalFormula TM0TapeΓ Λ vRow vCell vLbl,
    haltingLastRowFormula M vH vRow vCell vLbl,
    rowStepMatchFormula M vH vRow vCell vLbl topSO,
    varInitRowFormula e vH vRow vCell vEnc vLbl vEncLbl,
    inputMatchFormula α vH vVis vCell vEnc visLbl vEncLbl topSO]

/-- Complete `MSO+langU` formula defining the padded marked loop representation `K_L` over
`Option (Option α)` via word variables `mlWordVar e`. -/
noncomputable def markedLoopFormula {α : Type} [Fintype α] {k : ℕ} {Λ : Type}
    [Fintype Λ] [Inhabited Λ] (e : α ≃ Fin k) (M : TM0.Machine TM0TapeΓ Λ) :
    MSOPlusLFormula Bool :=
  .ex 0 (exSetRange (k + 2) (mlTopSO Λ k - (k + 2)) (markedLoopBody e M))

/-- `markedLoopFormula e M` has no free first-order variables. -/
theorem freeFOVars_markedLoopFormula {α : Type} [Fintype α] {k : ℕ} {Λ : Type}
    [Fintype Λ] [Inhabited Λ] (e : α ≃ Fin k) (M : TM0.Machine TM0TapeΓ Λ) :
    (markedLoopFormula e M).freeFOVars = ∅ := by
  ext a
  simp only [markedLoopFormula, MSOPlusLFormula.freeFOVars_ex, freeFOVars_exSetRange,
    Finset.mem_erase, Finset.notMem_empty, iff_false]
  rintro ⟨ha0, hbody⟩
  have hsub := freeFOVars_bigAnd_subset (s := {0}) (fun ψ hψ ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
    · intro c hc
      simp only [MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_iff,
        MSOPlusLFormula.freeFOVars_mem, MSOPlusLFormula.freeFOVars_and,
        MSOPlusLFormula.freeFOVars_le, Finset.mem_erase, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with ⟨hc1, rfl | (rfl | rfl) | rfl⟩ <;> simp_all
    · intro c hc
      simp only [MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_iff,
        MSOPlusLFormula.freeFOVars_mem, MSOPlusLFormula.freeFOVars_and,
        MSOPlusLFormula.freeFOVars_le, MSOPlusLFormula.freeFOVars_not, Finset.mem_erase,
        Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with ⟨hc1, rfl | (rfl | rfl) | rfl⟩ <;> simp_all
    · simp [freeFOVars_isInfiniteFormula]
    · simp [freeFOVars_subsetFormula]
    · simp [freeFOVars_subsetFormula]
    · simp [freeFOVars_subsetFormula]
    · simp [freeFOVars_unbCountBetweenFormula]
    · simp [freeFOVars_unbCountBetweenFormula]
    · simp [freeFOVars_allBlocksEqualFormula]
    · simp [freeFOVars_lblPartitionFormula]
    · simp [freeFOVars_rowLocalFormula]
    · simp [freeFOVars_haltingLastRowFormula]
    · simp [freeFOVars_rowStepMatchFormula]
    · simp [freeFOVars_varInitRowFormula]
    · simp [freeFOVars_inputMatchFormula]) hbody
  exact ha0 (Finset.mem_singleton.1 hsub)

/-- All free SO variables of `markedLoopFormula e M` lie in `Finset.univ.image (mlWordVar e)`. -/
theorem freeSOVars_markedLoopFormula {α : Type} [Fintype α] {k : ℕ} {Λ : Type}
    [Fintype Λ] [Inhabited Λ] (e : α ≃ Fin k) (M : TM0.Machine TM0TapeΓ Λ) :
    (markedLoopFormula e M).freeSOVars ⊆
      (Finset.univ : Finset (Option (Option α))).image (mlWordVar e) := by
  intro W hW
  simp only [markedLoopFormula, MSOPlusLFormula.freeSOVars_ex, freeSOVars_exSetRange,
    Finset.mem_filter] at hW
  obtain ⟨hbody, hnot⟩ := hW
  have hlt : W < mlTopSO Λ k := by
    have hsub := freeSOVars_bigAnd_subset (s := Finset.range (mlTopSO Λ k)) (fun ψ hψ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      have htop_ge : k + 7 ≤ mlTopSO Λ k := by unfold mlTopSO; omega
      have hvis_lt : ∀ o, mlWordVar e (some o) < mlTopSO Λ k := fun o ↦
        lt_trans (mlWordVar_lt e (some o)) (by unfold mlTopSO; omega)
      have hlbl_lt : ∀ s, mlGridLblVar Λ k s < mlTopSO Λ k := fun s ↦
        lt_trans (mlGridLblVar_lt k s) (by unfold mlTopSO; omega)
      have henc_lt : ∀ o, mlEncLblVar Λ e o < mlTopSO Λ k := fun o ↦ mlEncLblVar_lt e o
      rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl
      · intro U hU; rw [Finset.mem_range]
        simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_iff,
          MSOPlusLFormula.freeSOVars_mem, MSOPlusLFormula.freeSOVars_and,
          MSOPlusLFormula.freeSOVars_le, Finset.empty_union, Finset.mem_union,
          Finset.mem_singleton] at hU
        rcases hU with rfl | rfl
        · omega
        · exact hvis_lt none
      · intro U hU; rw [Finset.mem_range]
        simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_iff,
          MSOPlusLFormula.freeSOVars_mem, MSOPlusLFormula.freeSOVars_and,
          MSOPlusLFormula.freeSOVars_le, MSOPlusLFormula.freeSOVars_not, Finset.empty_union,
          Finset.mem_union, Finset.mem_singleton] at hU
        rcases hU with rfl | rfl
        · omega
        · exact lt_trans (mlWordVar_lt e none) (by omega)
      · intro U hU; rw [Finset.mem_range]
        have := Finset.mem_singleton.1 (freeSOVars_isInfiniteFormula (k + 2) hU); omega
      · intro U hU; rw [Finset.mem_range]
        have := freeSOVars_subsetFormula (k + 2) (k + 4) 0 hU
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> omega
      · intro U hU; rw [Finset.mem_range]
        have := freeSOVars_subsetFormula (k + 4) (k + 5) 0 hU
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> omega
      · intro U hU; rw [Finset.mem_range]
        have := freeSOVars_subsetFormula (k + 6) (k + 5) 0 hU
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> omega
      · intro U hU; rw [Finset.mem_range]
        simp only [MSOPlusLFormula.freeSOVars_not] at hU
        have := freeSOVars_unbCountBetweenFormula (k + 3) (k + 2) hU
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> omega
      · intro U hU; rw [Finset.mem_range]
        simp only [MSOPlusLFormula.freeSOVars_not] at hU
        have := freeSOVars_unbCountBetweenFormula (k + 5) (k + 2) hU
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> omega
      · intro U hU; rw [Finset.mem_range]
        exact freeSOVars_allBlocksEqualFormula_lt (by omega) (by omega) hvis_lt U hU
      · intro U hU; rw [Finset.mem_range]
        exact freeSOVars_lblPartitionFormula_lt (by omega) hlbl_lt U hU
      · intro U hU; rw [Finset.mem_range]
        exact freeSOVars_rowLocalFormula_lt (by omega) (by omega) hlbl_lt U hU
      · intro U hU; rw [Finset.mem_range]
        exact freeSOVars_haltingLastRowFormula_lt M (by omega) (by omega) (by omega) hlbl_lt U hU
      · intro U hU; rw [Finset.mem_range]
        exact freeSOVars_rowStepMatchFormula_lt M (by omega) (by omega) (by omega) hlbl_lt U hU
      · intro U hU; rw [Finset.mem_range]
        exact freeSOVars_varInitRowFormula_lt e (by omega) (by omega) (by omega) (by omega)
          hlbl_lt henc_lt U hU
      · intro U hU; rw [Finset.mem_range]
        exact freeSOVars_inputMatchFormula_lt (by omega) (by omega) (by omega) (by omega)
          hvis_lt henc_lt U hU) hbody
    exact Finset.mem_range.1 hsub
  have hW_lt : W < k + 2 := by
    have : k + 2 + (mlTopSO Λ k - (k + 2)) = mlTopSO Λ k := by unfold mlTopSO; omega
    omega
  exact mem_image_mlWordVar_of_lt e hW_lt

/-- Semantic characterization of `markedLoopFormula e M` on a padded word
`u : ωSequence (Option (Option α))`. -/
theorem realize_markedLoopFormula {α : Type} [Fintype α] {k : ℕ} {Λ : Type}
    [Fintype Λ] [Inhabited Λ] (e : α ≃ Fin k) (M : TM0.Machine TM0TapeΓ Λ)
    (u : ωSequence (Option (Option α))) :
    (markedLoopFormula e M).Realize langU (fun _ ↦ 0) (wordEnv (mlWordVar e) u) ↔
      ∃ (pos0 : ℕ) (R C Enc : Set ℕ)
        (lblSet : TMGridSym TM0TapeΓ Λ → Set ℕ) (encLblSet : Option α → Set ℕ),
        let H : Set ℕ := {i | pos0 ≤ i ∧ u i = some none}
        let Vis : Set ℕ := {i | pos0 ≤ i ∧ u i ≠ none}
        let visLbl : Option α → Set ℕ := fun o ↦ {i | u i = some o}
        H.Infinite ∧
        H ⊆ R ∧ R ⊆ C ∧ Enc ⊆ C ∧
        ¬ HasUnbCountBetween Vis H ∧
        ¬ HasUnbCountBetween C H ∧
        (∀ Fsub ⊆ H, Fsub.Infinite →
          (∀ x y, x ∈ Fsub → y ∈ Fsub → x < y → ∃ h ∈ H, x < h ∧ h < y) →
          ∃ EU ED, RowMatchSem Fsub
            {c | c ∈ Vis ∧ ∃ h h', h ∈ Fsub ∧ ConsecIn H h h' ∧ h ≤ c ∧ c < h'}
            {c | c ∈ Vis ∧ ∃ h h' h'', h ∈ Fsub ∧ ConsecIn H h h' ∧
              ConsecIn H h' h'' ∧ h' ≤ c ∧ c < h''}
            Vis Vis EU ED visLbl visLbl (· = ·) (fun _ _ _ _ ↦ True)) ∧
        (∀ x ∈ C, (∃ s, x ∈ lblSet s) ∧ (∀ a b, x ∈ lblSet a → x ∈ lblSet b → a = b)) ∧
        (∀ r₁ r₂, ConsecIn R r₁ r₂ →
          (∃ c ∈ C, r₁ < c ∧ c < r₂) ∧
          (∃ s, r₁ ∈ lblSet s ∧ tmIsLeftEdge s) ∧
          (∀ c, IsLastInFrame R C c → ∃ s, c ∈ lblSet s ∧ tmIsRightEdge s) ∧
          (∀ x y, r₁ ≤ x → y < r₂ → ConsecIn C x y →
            ∃ a b, x ∈ lblSet a ∧ y ∈ lblSet b ∧ tmHoriz a b)) ∧
        (∀ f₁ f₂, ConsecIn H f₁ f₂ → ∀ rL, f₁ ≤ rL → rL < f₂ → ConsecIn R rL f₂ →
          ∃ c ∈ C, rL ≤ c ∧ c < f₂ ∧ ∃ s, c ∈ lblSet s ∧ tmIsHalting M s) ∧
        (∀ Fsub ⊆ H, Fsub.Infinite → ∀ SU, ValidNonLastRowSel H Fsub R SU →
          ∃ EU ED, RowMatchSem Fsub
            {c | c ∈ C ∧ ∃ u u', u ∈ SU ∧ ConsecIn R u u' ∧ u ≤ c ∧ c < u'}
            {c | c ∈ C ∧ ∃ u u' u'', u ∈ SU ∧ ConsecIn R u u' ∧
              ConsecIn R u' u'' ∧ u' ≤ c ∧ c < u''}
            C C EU ED lblSet lblSet (fun _ _ ↦ True) (tmTile M)) ∧
        (∀ x ∈ Enc,
          (∃ o, x ∈ encLblSet o) ∧ (∀ o₁ o₂, x ∈ encLblSet o₁ → x ∈ encLblSet o₂ → o₁ = o₂)) ∧
        (∀ f₁ f₂ r₁, ConsecIn H f₁ f₂ → ConsecIn R f₁ r₁ →
          ∃ h₀ h₁ endW,
            h₀ ∈ C ∧ f₁ < h₀ ∧ h₀ < r₁ ∧
            (∀ c, c ∈ C → f₁ ≤ c → c < h₀ → c ∈ lblSet (.left default)) ∧
            h₀ ∈ lblSet (.head default tm0Hdr0) ∧
            ConsecIn C h₀ h₁ ∧ h₁ < r₁ ∧
            h₁ ∈ lblSet (.right tm0Hdr1) ∧
            h₁ ≤ endW ∧ endW < r₁ ∧
            (∃ c, c ∈ C ∧ endW < c ∧ c < r₁) ∧
            (∀ c, c ∈ C → endW < c → c < r₁ → c ∈ lblSet (.right default)) ∧
            h₁ ∈ Enc ∧ endW ∈ Enc ∧ h₁ ∈ encLblSet none ∧
            (∀ z, z ∈ Enc → f₁ ≤ z → z < f₂ → h₁ ≤ z ∧ z ≤ endW) ∧
            (∀ p q, ConsecIn Enc p q → h₁ ≤ p → q ≤ endW →
              ∃ a : α, q ∈ encLblSet (some a) ∧
                IsRightChain C lblSet p q (tm0LetterBlock e a))) ∧
        (∀ Fsub ⊆ H, Fsub.Infinite →
          ∃ EU ED, RowMatchSem Fsub
            {c | c ∈ Vis ∧ ∃ h h', h ∈ Fsub ∧ ConsecIn H h h' ∧ h ≤ c ∧ c < h'}
            {c | c ∈ Enc ∧ ∃ h h', h ∈ Fsub ∧ ConsecIn H h h' ∧ h ≤ c ∧ c < h'}
            Vis C EU ED visLbl encLblSet (· = ·) (fun _ _ _ _ ↦ True)) := by
  have htop_ge : k + 7 ≤ mlTopSO Λ k := by unfold mlTopSO; omega
  have hspan : k + 2 + (mlTopSO Λ k - (k + 2)) = mlTopSO Λ k := by unfold mlTopSO; omega
  have hvis_lt : ∀ o, mlWordVar e (some o) < mlTopSO Λ k := fun o ↦
    lt_trans (mlWordVar_lt e (some o)) (by omega)
  have hlbl_lt : ∀ s, mlGridLblVar Λ k s < mlTopSO Λ k := fun s ↦
    lt_trans (mlGridLblVar_lt k s) (by unfold mlTopSO; omega)
  have henc_lt : ∀ o, mlEncLblVar Λ e o < mlTopSO Λ k := fun o ↦ mlEncLblVar_lt e o
  have hword : ∀ c : Option (Option α), wordEnv (mlWordVar e) u (mlWordVar e c) = {i | u i = c} :=
    fun c ↦ by
      ext i
      exact mem_wordEnv_iff (mlWordVar_injective e) u c i
  dsimp only [markedLoopFormula]
  rw [MSOPlusLFormula.realize_ex]
  refine exists_congr fun pos0 ↦ ?_
  rw [realize_exSetRange]
  simp only [hspan, markedLoopBody, MSOPlusLFormula.realize_bigAnd, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, MSOPlusLFormula.realize_all,
    MSOPlusLFormula.realize_iff, MSOPlusLFormula.realize_mem, MSOPlusLFormula.realize_and,
    MSOPlusLFormula.realize_le, MSOPlusLFormula.realize_not, realize_isInfiniteFormula,
    realize_subsetFormula, realize_unbCountBetweenFormula,
    realize_allBlocksEqualFormula (by omega : k + 2 < mlTopSO Λ k)
      (by omega : k + 3 < mlTopSO Λ k) hvis_lt,
    realize_lblPartitionFormula, realize_rowLocalFormula, realize_haltingLastRowFormula,
    realize_rowStepMatchFormula M (by omega : k + 2 < mlTopSO Λ k)
      (by omega : k + 4 < mlTopSO Λ k) (by omega : k + 5 < mlTopSO Λ k) hlbl_lt,
    realize_varInitRowFormula,
    realize_inputMatchFormula (by omega : k + 2 < mlTopSO Λ k)
      (by omega : k + 3 < mlTopSO Λ k) (by omega : k + 5 < mlTopSO Λ k)
      (by omega : k + 6 < mlTopSO Λ k) hvis_lt henc_lt,
    Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 1)]
  have hif_word : ∀ (f : ℕ → Set ℕ) (c : Option (Option α)),
      (if k + 2 ≤ mlWordVar e c ∧ mlWordVar e c < mlTopSO Λ k then f (mlWordVar e c)
        else wordEnv (mlWordVar e) u (mlWordVar e c)) = {i | u i = c} := fun f c ↦ by
    have := mlWordVar_lt e c
    have hneg : ¬ (k + 2 ≤ mlWordVar e c ∧ mlWordVar e c < mlTopSO Λ k) := by omega
    simp only [hneg, ↓reduceIte, hword c]
  have hif_body : ∀ (f : ℕ → Set ℕ) (W : ℕ), k + 2 ≤ W → W < mlTopSO Λ k →
      (if k + 2 ≤ W ∧ W < mlTopSO Λ k then f W else wordEnv (mlWordVar e) u W) = f W :=
    fun f W h1 h2 ↦ by simp only [h1, h2, and_self, ↓reduceIte]
  have hif_lbl_app : ∀ (f : ℕ → Set ℕ) (s : TMGridSym TM0TapeΓ Λ),
      (if k + 2 ≤ mlGridLblVar Λ k s ∧ mlGridLblVar Λ k s < mlTopSO Λ k
        then f (mlGridLblVar Λ k s) else wordEnv (mlWordVar e) u (mlGridLblVar Λ k s)) =
        f (mlGridLblVar Λ k s) := fun f s ↦
    hif_body f (mlGridLblVar Λ k s) (by unfold mlGridLblVar; omega) (hlbl_lt s)
  have hif_enc_app : ∀ (f : ℕ → Set ℕ) (o : Option α),
      (if k + 2 ≤ mlEncLblVar Λ e o ∧ mlEncLblVar Λ e o < mlTopSO Λ k
        then f (mlEncLblVar Λ e o) else wordEnv (mlWordVar e) u (mlEncLblVar Λ e o)) =
        f (mlEncLblVar Λ e o) := fun f o ↦
    hif_body f (mlEncLblVar Λ e o) (by unfold mlEncLblVar; omega) (henc_lt o)
  simp only [hif_word, hif_lbl_app, hif_enc_app,
    hif_body _ (k + 2) (by omega) (by omega),
    hif_body _ (k + 3) (by omega) (by omega),
    hif_body _ (k + 4) (by omega) (by omega),
    hif_body _ (k + 5) (by omega) (by omega),
    hif_body _ (k + 6) (by omega) (by omega)]
  constructor
  · rintro ⟨f, hHdef, hVisdef, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
      ⟨h14a, h14b⟩, h15⟩
    have hfH : f (k + 2) = {i | pos0 ≤ i ∧ u i = some none} := by ext i; exact hHdef i
    have hfVis : f (k + 3) = {i | pos0 ≤ i ∧ u i ≠ none} := by ext i; exact hVisdef i
    refine ⟨f (k + 4), f (k + 5), f (k + 6), fun s ↦ f (mlGridLblVar Λ k s),
      fun o ↦ f (mlEncLblVar Λ e o), ?_⟩
    rw [← hfH, ← hfVis]
    exact ⟨h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14a, h14b, h15⟩
  · rintro ⟨R, C, Enc, lblSet, encLblSet, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
      h14a, h14b, h15⟩
    classical
    let H : Set ℕ := {i | pos0 ≤ i ∧ u i = some none}
    let Vis : Set ℕ := {i | pos0 ≤ i ∧ u i ≠ none}
    let f : ℕ → Set ℕ := fun W ↦
      if W = k + 2 then H
      else if W = k + 3 then Vis
      else if W = k + 4 then R
      else if W = k + 5 then C
      else if W = k + 6 then Enc
      else if h : ∃ s : TMGridSym TM0TapeΓ Λ, mlGridLblVar Λ k s = W then
        lblSet (Classical.choose h)
      else if h2 : ∃ o : Option α, mlEncLblVar Λ e o = W then
        encLblSet (Classical.choose h2)
      else ∅
    have hf2 : f (k + 2) = H := by simp [f]
    have hf3 : f (k + 3) = Vis := by simp [f]
    have hf4 : f (k + 4) = R := by simp [f]
    have hf5 : f (k + 5) = C := by simp [f]
    have hf6 : f (k + 6) = Enc := by simp [f]
    have hlbl_inj : Function.Injective (mlGridLblVar Λ k) := fun s₁ s₂ h ↦ by
      unfold mlGridLblVar at h
      exact (Fintype.equivFin (TMGridSym TM0TapeΓ Λ)).injective (Fin.ext (by omega))
    have henc_inj : Function.Injective (mlEncLblVar Λ e) := fun o₁ o₂ h ↦ by
      unfold mlEncLblVar at h
      exact optIdx_injective e (by omega)
    have hfLbl : ∀ s, f (mlGridLblVar Λ k s) = lblSet s := fun s ↦ by
      have h1 : mlGridLblVar Λ k s ≠ k + 2 := by unfold mlGridLblVar; omega
      have h2 : mlGridLblVar Λ k s ≠ k + 3 := by unfold mlGridLblVar; omega
      have h3' : mlGridLblVar Λ k s ≠ k + 4 := by unfold mlGridLblVar; omega
      have h4' : mlGridLblVar Λ k s ≠ k + 5 := by unfold mlGridLblVar; omega
      have h5' : mlGridLblVar Λ k s ≠ k + 6 := by unfold mlGridLblVar; omega
      have hex : ∃ s', mlGridLblVar Λ k s' = mlGridLblVar Λ k s := ⟨s, rfl⟩
      dsimp only [f]
      simp only [h1, h2, h3', h4', h5', hex, ↓reduceIte, ↓reduceDIte]
      exact congrArg lblSet (hlbl_inj (Classical.choose_spec hex))
    have hfEnc : ∀ o, f (mlEncLblVar Λ e o) = encLblSet o := fun o ↦ by
      have h1 : mlEncLblVar Λ e o ≠ k + 2 := by unfold mlEncLblVar; omega
      have h2 : mlEncLblVar Λ e o ≠ k + 3 := by unfold mlEncLblVar; omega
      have h3' : mlEncLblVar Λ e o ≠ k + 4 := by unfold mlEncLblVar; omega
      have h4' : mlEncLblVar Λ e o ≠ k + 5 := by unfold mlEncLblVar; omega
      have h5' : mlEncLblVar Λ e o ≠ k + 6 := by unfold mlEncLblVar; omega
      have hno : ¬ ∃ s, mlGridLblVar Λ k s = mlEncLblVar Λ e o := by
        rintro ⟨s, hs⟩
        have := mlGridLblVar_lt k s
        unfold mlEncLblVar at hs
        omega
      have hex : ∃ o', mlEncLblVar Λ e o' = mlEncLblVar Λ e o := ⟨o, rfl⟩
      dsimp only [f]
      simp only [h1, h2, h3', h4', h5', hno, hex, ↓reduceIte, ↓reduceDIte]
      exact congrArg encLblSet (henc_inj (Classical.choose_spec hex))
    refine ⟨f, ?_⟩
    simp only [hf2, hf3, hf4, hf5, hf6, hfLbl, hfEnc]
    exact ⟨fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
      ⟨h14a, h14b⟩, h15⟩

end Papers.arxiv_2002_09393
