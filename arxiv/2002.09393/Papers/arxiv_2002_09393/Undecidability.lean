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

public import Papers.arxiv_2002_09393.CongruenceGameFormula
public import Papers.arxiv_2002_09393.GridFormula
public import Papers.arxiv_2002_09393.IntroExamples
public import Papers.arxiv_2002_09393.MSOPlusU

import Mathlib.Computability.Halting

/-!
# Undecidability of `MSO+L`, `MSO+P`, and `MSO+langU` (Theorem 1.4 & Example 1.3)

Proves the main theorem of Bojańczyk, Kelmendi, Stefański, and Zetzsche (`arXiv:2002.09393`,
Theorem 1.4 `th:mso el`): if `L : ωLanguage α` has a neutral letter and is not `ω`-regular, then
the logic `MSO+L` is undecidable, both for truth of sentences in `(ω, <)` and for satisfiability on
`ω`-words.

The proof combines:
1. Primitive-recursive reduction from the universal halting problem to truth of `MSO+langU`
   sentences (`GridFormula.holds_localGridSentence_iff`, `primrec_localGridSentence_univ`).
2. Generic capture-free substitution `substLangU` translating `MSO+langU` into `MSO+L` whenever
   `MSOPlusLDefinable L langU`, yielding undecidability of `MSO+L` (`th:mso el`), `MSO+P`
   (Example 1.3), and `MSO+langU'` (Example 1.5).

## Main definitions

* `Papers.arxiv_2002_09393.substLangU`: capture-free translation of `MSO+langU` formulas into
  `MSO+L` given a defining formula `φU` of `langU` on SO variables `{0, 1}`.
* `Papers.arxiv_2002_09393.gridFixedPart`: input-independent `MSO+langU` grid body.

## Main results

* `Papers.arxiv_2002_09393.not_exists_decider_msoPlusLangU`,
  `Papers.arxiv_2002_09393.undecidable_msoPlusLangU`: `MSO+langU` truth in `(ω, <)` is
  undecidable.
* `Papers.arxiv_2002_09393.not_exists_decider_of_langU_definable`,
  `Papers.arxiv_2002_09393.undecidable_of_langU_definable`: whenever `langU` is definable in
  `MSO+L`, truth of `MSO+L` sentences in `(ω, <)` is undecidable.
* `Papers.arxiv_2002_09393.undecidable_msoPlusP`: `MSO+P` is undecidable (Example 1.3).
* `Papers.arxiv_2002_09393.not_exists_decider_msoPlusL`,
  `Papers.arxiv_2002_09393.undecidable_msoPlusL`: **Theorem 1.4 (`th:mso el`)** — if `L` is not
  `ω`-regular and has a neutral letter, then `MSO+L` sentence truth in `(ω, <)` is undecidable.
* `Papers.arxiv_2002_09393.undecidable_msoPlusL_sat`: **Theorem 1.4 (`th:mso el`)** —
  equivalently, satisfiability of `MSO+L` formulas on `ω`-words is undecidable.
-/

public section

namespace Papers.arxiv_2002_09393

open Cslib Turing

/-! ### Undecidability of `MSO+langU` -/

/-- No computable Boolean procedure decides truth of `MSO+langU` sentences in `(ω, <)`. -/
theorem not_exists_decider_msoPlusLangU :
    ¬ ∃ f : MSOPlusLFormula Bool → Bool, Computable f ∧
        ∀ φ : MSOPlusLFormula Bool, φ.IsSentence → (f φ = true ↔ φ.Holds langU) := by
  rintro ⟨f, hf_comp, hf_spec⟩
  apply ComputablePred.halting_problem 0
  have hg : Computable fun c : Nat.Partrec.Code ↦
      f (localGridSentence TM0.Universal.M₀' (TM0.Universal.input (Encodable.encode c))) :=
    hf_comp.comp (primrec_localGridSentence_univ.to_comp.comp Primrec.encode.to_comp)
  refine ComputablePred.computable_iff.2 ⟨_, hg, funext fun c ↦ propext ?_⟩
  rw [hf_spec _ (isSentence_localGridSentence _ _), holds_localGridSentence_iff,
    hasValidTMGrid_univ_iff, Denumerable.ofNat_encode]

/-- The set of true `MSO+langU` sentences is not a computable predicate. -/
theorem undecidable_msoPlusLangU :
    ¬ ComputablePred fun φ : MSOPlusLFormula Bool ↦ φ.IsSentence ∧ φ.Holds langU := by
  intro h
  obtain ⟨f, hf_comp, hf_spec⟩ := ComputablePred.computable_iff.1 h
  refine not_exists_decider_msoPlusLangU ⟨f, hf_comp, fun φ hφ ↦ ?_⟩
  have hEq := congrFun hf_spec φ
  rw [← hEq]
  exact ⟨fun h1 ↦ h1.2, fun h2 ↦ ⟨hφ, h2⟩⟩

/-! ### Generic capture-free substitution `substLangU` -/

/-- Capture-free translation from `MSO+langU` (`MSOPlusLFormula Bool`) into `MSO+L`
(`MSOPlusLFormula α`) given a formula `φU` defining `langU` on SO variables `{0, 1}` with no free
FO variables. Outer SO variables are shifted by `+ 2`. -/
def substLangU {α : Type} (φU : MSOPlusLFormula α) : MSOPlusLFormula Bool → MSOPlusLFormula α
  | .lt x y => .lt x y
  | .mem x X => .mem x (X + 2)
  | .falsum => .falsum
  | .imp φ ψ => .imp (substLangU φU φ) (substLangU φU ψ)
  | .ex x φ => .ex x (substLangU φU φ)
  | .exSet X φ => .exSet (X + 2) (substLangU φU φ)
  | .langPred Xs =>
      .and (boolPartitionFormula (Xs true + 2) (Xs false + 2))
        (.exSet 0 (.exSet 1
          (.and (.and
              (.all 0 (.iff (.mem 0 0) (.mem 0 (Xs true + 2))))
              (.all 0 (.iff (.mem 0 1) (.mem 0 (Xs false + 2)))))
            φU)))

/-- Semantic preservation of `substLangU` whenever `φU` defines `langU` on `{0, 1}`. -/
theorem realize_substLangU {α : Type} [Fintype α] {L : ωLanguage α} {φU : MSOPlusLFormula α}
    (hfo : φU.freeFOVars = ∅) (hso : φU.freeSOVars ⊆ {0, 1})
    (hdef : ∀ u : ωSequence Bool,
      u ∈ langU ↔ φU.Realize L (fun _ ↦ 0) (wordEnv (fun b ↦ if b then 0 else 1) u))
    (φ : MSOPlusLFormula Bool) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (substLangU φU φ).Realize L v V ↔ φ.Realize langU v (fun X ↦ V (X + 2)) := by
  induction φ generalizing v V with
  | lt x y => simp [substLangU]
  | mem x X => simp [substLangU]
  | falsum => simp [substLangU]
  | imp φ ψ ihφ ihψ =>
    simp only [substLangU, MSOPlusLFormula.realize_imp]
    exact imp_congr (ihφ v V) (ihψ v V)
  | ex x φ ih =>
    simp only [substLangU, MSOPlusLFormula.realize_ex]
    exact exists_congr fun a ↦ ih _ V
  | exSet X φ ih =>
    simp only [substLangU, MSOPlusLFormula.realize_exSet]
    refine exists_congr fun S ↦ ?_
    rw [ih]
    have hV : (fun Y ↦ Function.update V (X + 2) S (Y + 2)) =
        Function.update (fun Y ↦ V (Y + 2)) X S := by
      funext Y
      by_cases hYX : Y = X
      · subst hYX; simp
      · have hne : Y + 2 ≠ X + 2 := by omega
        simp [Function.update_of_ne hYX, Function.update_of_ne hne]
    rw [hV]
  | langPred Xs =>
    simp only [substLangU, MSOPlusLFormula.realize_and, realize_boolPartitionFormula,
      MSOPlusLFormula.realize_exSet, MSOPlusLFormula.realize_all, MSOPlusLFormula.realize_iff,
      MSOPlusLFormula.realize_mem, MSOPlusLFormula.realize_langPred,
      Function.update_self, Function.update_of_ne (by omega : (0 : ℕ) ≠ 1),
      Function.update_of_ne (by omega : Xs true + 2 ≠ 0),
      Function.update_of_ne (by omega : Xs true + 2 ≠ 1),
      Function.update_of_ne (by omega : Xs false + 2 ≠ 0),
      Function.update_of_ne (by omega : Xs false + 2 ≠ 1)]
    let Ys01 : Bool → ℕ := fun b ↦ if b then 0 else 1
    have hYs01 : Function.Injective Ys01 := fun a b h ↦ by
      cases a <;> cases b <;> simp [Ys01] at h ⊢
    constructor
    · rintro ⟨hpart, S0, S1, ⟨hS0, hS1⟩, hφU⟩
      classical
      let u : ωSequence Bool := ωSequence.mk fun i ↦ decide (i ∈ V (Xs true + 2))
      have hu : ∀ (i : ℕ) (b : Bool), i ∈ V (Xs b + 2) ↔ u i = b := by
        intro i b
        cases b
        · change i ∈ V (Xs false + 2) ↔ decide (i ∈ V (Xs true + 2)) = false
          rw [decide_eq_false_iff_not, ← not_iff_not, not_not]
          exact (hpart i).symm
        · change i ∈ V (Xs true + 2) ↔ decide (i ∈ V (Xs true + 2)) = true
          simp
      have hcongr : φU.Realize L v (Function.update (Function.update V 0 S0) 1 S1) ↔
          φU.Realize L (fun _ ↦ 0) (wordEnv Ys01 u) := by
        refine MSOPlusLFormula.realize_congr (fun x hx ↦ by rw [hfo] at hx; simp at hx)
          fun Z hZ ↦ ?_
        have hZ01 := hso hZ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hZ01
        rcases hZ01 with rfl | rfl
        · ext i
          simp only [Function.update_of_ne (by omega : (0 : ℕ) ≠ 1), Function.update_self, hS0]
          rw [show (0 : ℕ) = Ys01 true from rfl, mem_wordEnv_iff hYs01]
          exact hu i true
        · ext i
          simp only [Function.update_self, hS1]
          rw [show (1 : ℕ) = Ys01 false from rfl, mem_wordEnv_iff hYs01]
          exact hu i false
      exact ⟨u, hu, (hdef u).2 (hcongr.1 hφU)⟩
    · rintro ⟨u, hu, huU⟩
      have hpart : ∀ i, i ∈ V (Xs true + 2) ↔ i ∉ V (Xs false + 2) := fun i ↦ by
        rw [hu i true, hu i false]; cases u i <;> simp
      refine ⟨hpart, V (Xs true + 2), V (Xs false + 2), ⟨fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl⟩, ?_⟩
      have hcongr : φU.Realize L v
          (Function.update (Function.update V 0 (V (Xs true + 2))) 1 (V (Xs false + 2))) ↔
          φU.Realize L (fun _ ↦ 0) (wordEnv Ys01 u) := by
        refine MSOPlusLFormula.realize_congr (fun x hx ↦ by rw [hfo] at hx; simp at hx)
          fun Z hZ ↦ ?_
        have hZ01 := hso hZ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hZ01
        rcases hZ01 with rfl | rfl
        · ext i
          simp only [Function.update_of_ne (by omega : (0 : ℕ) ≠ 1), Function.update_self]
          rw [show (0 : ℕ) = Ys01 true from rfl, mem_wordEnv_iff hYs01]
          exact hu i true
        · ext i
          simp only [Function.update_self]
          rw [show (1 : ℕ) = Ys01 false from rfl, mem_wordEnv_iff hYs01]
          exact hu i false
      exact hcongr.2 ((hdef u).1 huU)

/-- Free FO variables of `substLangU φU φ` are contained in `φ.freeFOVars`. -/
theorem freeFOVars_substLangU {α : Type} {φU : MSOPlusLFormula α} (hfo : φU.freeFOVars = ∅)
    (φ : MSOPlusLFormula Bool) :
    (substLangU φU φ).freeFOVars ⊆ φ.freeFOVars := by
  induction φ with
  | lt _ _ => simp [substLangU]
  | mem _ _ => simp [substLangU]
  | falsum => simp [substLangU]
  | imp φ ψ ihφ ihψ =>
    intro a ha
    simp only [substLangU, MSOPlusLFormula.freeFOVars_imp, Finset.mem_union] at ha ⊢
    exact ha.elim (fun h ↦ Or.inl (ihφ h)) (fun h ↦ Or.inr (ihψ h))
  | ex x φ ih =>
    intro a ha
    simp only [substLangU, MSOPlusLFormula.freeFOVars_ex, Finset.mem_erase] at ha ⊢
    exact ⟨ha.1, ih ha.2⟩
  | exSet X φ ih => simpa [substLangU] using ih
  | langPred Xs =>
    intro a ha
    simp [substLangU, freeFOVars_boolPartitionFormula, hfo] at ha

/-- Free SO variables of `substLangU φU φ` are contained in `{X + 2 | X ∈ φ.freeSOVars}`. -/
theorem freeSOVars_substLangU {α : Type} [Fintype α] {φU : MSOPlusLFormula α}
    (hso : φU.freeSOVars ⊆ {0, 1}) (φ : MSOPlusLFormula Bool) :
    (substLangU φU φ).freeSOVars ⊆ φ.freeSOVars.image (· + 2) := by
  induction φ with
  | lt _ _ => simp [substLangU]
  | mem _ _ => simp [substLangU]
  | falsum => simp [substLangU]
  | imp φ ψ ihφ ihψ =>
    intro Z hZ
    simp only [substLangU, MSOPlusLFormula.freeSOVars_imp, Finset.mem_union] at hZ
    rw [MSOPlusLFormula.freeSOVars_imp, Finset.image_union, Finset.mem_union]
    exact hZ.elim (fun h ↦ Or.inl (ihφ h)) (fun h ↦ Or.inr (ihψ h))
  | ex _ _ ih => simpa [substLangU] using ih
  | exSet X φ ih =>
    intro Z hZ
    simp only [substLangU, MSOPlusLFormula.freeSOVars_exSet, Finset.mem_erase] at hZ
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 (ih hZ.2)
    rw [MSOPlusLFormula.freeSOVars_exSet]
    exact Finset.mem_image.2 ⟨Y, Finset.mem_erase.2 ⟨fun h ↦ hZ.1 (by omega), hY⟩, rfl⟩
  | langPred Xs =>
    intro Z hZ
    simp only [substLangU, MSOPlusLFormula.freeSOVars_and, MSOPlusLFormula.freeSOVars_exSet,
      MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_iff,
      MSOPlusLFormula.freeSOVars_mem, Finset.mem_union, Finset.mem_erase,
      Finset.mem_singleton] at hZ
    rw [MSOPlusLFormula.freeSOVars_langPred, Finset.mem_image]
    rcases hZ with hp | ⟨hne0, hne1, ((rfl | rfl) | (rfl | rfl)) | hφ⟩
    · have hp' := freeSOVars_boolPartitionFormula _ _ hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
      rcases hp' with rfl | rfl
      · exact ⟨Xs true, Finset.mem_image.2 ⟨true, Finset.mem_univ _, rfl⟩, rfl⟩
      · exact ⟨Xs false, Finset.mem_image.2 ⟨false, Finset.mem_univ _, rfl⟩, rfl⟩
    · exact absurd rfl hne0
    · exact ⟨Xs true, Finset.mem_image.2 ⟨true, Finset.mem_univ _, rfl⟩, rfl⟩
    · exact absurd rfl hne1
    · exact ⟨Xs false, Finset.mem_image.2 ⟨false, Finset.mem_univ _, rfl⟩, rfl⟩
    · have h01 := hso hφ
      simp only [Finset.mem_insert, Finset.mem_singleton] at h01
      rcases h01 with rfl | rfl
      · exact absurd rfl hne0
      · exact absurd rfl hne1

/-- `substLangU` preserves sentences. -/
theorem isSentence_substLangU {α : Type} [Fintype α] {φU : MSOPlusLFormula α}
    (hfo : φU.freeFOVars = ∅) (hso : φU.freeSOVars ⊆ {0, 1}) {φ : MSOPlusLFormula Bool}
    (hφ : φ.IsSentence) : (substLangU φU φ).IsSentence := by
  rw [MSOPlusLFormula.isSentence_iff] at hφ ⊢
  exact ⟨Finset.subset_empty.1 (hφ.1 ▸ freeFOVars_substLangU hfo φ),
    Finset.subset_empty.1 (by
      have h := freeSOVars_substLangU hso φ
      rwa [hφ.2, Finset.image_empty] at h)⟩

/-! ### Constant-skeleton + pure-MSO initial-row compilation for arbitrary `MSO+L` -/

/-- The input-independent portion of `localGridBody M w` (all 8 conjuncts other than
`initRowFormula`). -/
noncomputable def gridFixedPart {Γ Λ : Type}
    [Fintype Γ] [Fintype Λ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) : MSOPlusLFormula Bool :=
  MSOPlusLFormula.bigAnd [
    isInfiniteFormula 0,
    subsetFormula 0 1 0,
    subsetFormula 1 2 0,
    .not (unbCountBetweenFormula 2 0),
    lblPartitionFormula Γ Λ 2 (gridLblVar Γ Λ),
    rowLocalFormula Γ Λ 1 2 (gridLblVar Γ Λ),
    haltingLastRowFormula M 0 1 2 (gridLblVar Γ Λ),
    rowStepMatchFormula M 0 1 2 (gridLblVar Γ Λ) (3 + Fintype.card (TMGridSym Γ Λ))]

/-- Definitional expansion of `gridFixedPart`. -/
theorem gridFixedPart_eq {Γ Λ : Type} [Fintype Γ] [Fintype Λ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) :
    gridFixedPart M = MSOPlusLFormula.bigAnd [
      isInfiniteFormula 0,
      subsetFormula 0 1 0,
      subsetFormula 1 2 0,
      .not (unbCountBetweenFormula 2 0),
      lblPartitionFormula Γ Λ 2 (gridLblVar Γ Λ),
      rowLocalFormula Γ Λ 1 2 (gridLblVar Γ Λ),
      haltingLastRowFormula M 0 1 2 (gridLblVar Γ Λ),
      rowStepMatchFormula M 0 1 2 (gridLblVar Γ Λ) (3 + Fintype.card (TMGridSym Γ Λ))] := by rfl

/-- `gridFixedPart` has no free FO variables. -/
theorem freeFOVars_gridFixedPart {Γ Λ : Type}
    [Fintype Γ] [Fintype Λ] [Inhabited Λ] (M : TM0.Machine Γ Λ) :
    (gridFixedPart M).freeFOVars = ∅ := by
  ext a
  simp only [gridFixedPart, Finset.notMem_empty, iff_false]
  intro ha
  obtain ⟨ψ, hψ, haψ⟩ := MSOPlusLFormula.freeFOVars_bigAnd _ a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
  rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [freeFOVars_isInfiniteFormula] at haψ; exact Finset.notMem_empty a haψ
  · rw [freeFOVars_subsetFormula] at haψ; exact Finset.notMem_empty a haψ
  · rw [freeFOVars_subsetFormula] at haψ; exact Finset.notMem_empty a haψ
  · rw [MSOPlusLFormula.freeFOVars_not, freeFOVars_unbCountBetweenFormula] at haψ
    exact Finset.notMem_empty a haψ
  · rw [freeFOVars_lblPartitionFormula] at haψ; exact Finset.notMem_empty a haψ
  · rw [freeFOVars_rowLocalFormula] at haψ; exact Finset.notMem_empty a haψ
  · rw [freeFOVars_haltingLastRowFormula] at haψ; exact Finset.notMem_empty a haψ
  · rw [freeFOVars_rowStepMatchFormula] at haψ; exact Finset.notMem_empty a haψ

/-- All free SO variables of `gridFixedPart` lie below `3 + Fintype.card (TMGridSym Γ Λ)`. -/
theorem freeSOVars_gridFixedPart_lt {Γ Λ : Type}
    [Fintype Γ] [Fintype Λ] [Inhabited Λ] (M : TM0.Machine Γ Λ) :
    ∀ W ∈ (gridFixedPart M).freeSOVars, W < 3 + Fintype.card (TMGridSym Γ Λ) := by
  intro W hW
  obtain ⟨ψ, hψ, hWψ⟩ := MSOPlusLFormula.freeSOVars_bigAnd _ W hW
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
  rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have := Finset.mem_singleton.1 (freeSOVars_isInfiniteFormula 0 hWψ); omega
  · have := freeSOVars_subsetFormula 0 1 0 hWψ
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> omega
  · have := freeSOVars_subsetFormula 1 2 0 hWψ
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> omega
  · rw [MSOPlusLFormula.freeSOVars_not] at hWψ
    have := freeSOVars_unbCountBetweenFormula 2 0 hWψ
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> omega
  · exact freeSOVars_lblPartitionFormula_lt (by omega) (fun s ↦ gridLblVar_lt s) W hWψ
  · exact freeSOVars_rowLocalFormula_lt (by omega) (by omega) (fun s ↦ gridLblVar_lt s) W hWψ
  · exact freeSOVars_haltingLastRowFormula_lt M (by omega) (by omega) (by omega)
      (fun s ↦ gridLblVar_lt s) W hWψ
  · exact freeSOVars_rowStepMatchFormula_lt M (by omega) (by omega) (by omega)
      (fun s ↦ gridLblVar_lt s) W hWψ

private def exSetRangeAlpha {α : Type} (start : ℕ) :
    ℕ → MSOPlusLFormula α → MSOPlusLFormula α
  | 0, φ => φ
  | m + 1, φ => .exSet start (exSetRangeAlpha (start + 1) m φ)

private theorem freeFOVars_exSetRangeAlpha {α : Type} (start count : ℕ) (φ : MSOPlusLFormula α) :
    (exSetRangeAlpha start count φ).freeFOVars = φ.freeFOVars := by
  induction count generalizing start with
  | zero => rfl
  | succ m ih => simp [exSetRangeAlpha, ih]

private theorem freeSOVars_exSetRangeAlpha {α : Type} [Fintype α] (start count : ℕ)
    (φ : MSOPlusLFormula α) (Z : ℕ) :
    Z ∈ (exSetRangeAlpha start count φ).freeSOVars ↔
      Z ∈ φ.freeSOVars ∧ ¬ (start ≤ Z ∧ Z < start + count) := by
  induction count generalizing start with
  | zero => simp [exSetRangeAlpha]
  | succ m ih =>
    simp only [exSetRangeAlpha, MSOPlusLFormula.freeSOVars_exSet, Finset.mem_erase, ih]
    constructor
    · rintro ⟨hne, hZ, hnot⟩; exact ⟨hZ, by omega⟩
    · rintro ⟨hZ, hnot⟩; exact ⟨by omega, hZ, by omega⟩

private theorem realize_exSetRangeAlpha {α : Type} (L : ωLanguage α) (start count : ℕ)
    (φ : MSOPlusLFormula α) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (exSetRangeAlpha start count φ).Realize L v V ↔
      ∃ V' : ℕ → Set ℕ, (∀ W, ¬ (start ≤ W ∧ W < start + count) → V' W = V W) ∧
        φ.Realize L v V' := by
  induction count generalizing start V with
  | zero =>
    simp only [exSetRangeAlpha, Nat.add_zero, not_and, not_lt]
    exact ⟨fun h ↦ ⟨V, fun _ _ ↦ rfl, h⟩, fun ⟨V', hV', h⟩ ↦ by
      have : V' = V := funext fun W ↦ hV' W fun h1 ↦ h1
      rwa [← this]⟩
  | succ m ih =>
    simp only [exSetRangeAlpha, MSOPlusLFormula.realize_exSet, ih]
    constructor
    · rintro ⟨S, V', hV', hφ⟩
      refine ⟨V', fun W hW ↦ ?_, hφ⟩
      rw [hV' W (by omega), Function.update_of_ne (by omega)]
    · rintro ⟨V', hV', hφ⟩
      refine ⟨V' start, V', fun W hW ↦ ?_, hφ⟩
      by_cases hWs : W = start
      · subst hWs; simp
      · rw [Function.update_of_ne hWs, hV' W (by omega)]

private theorem primrec_exSetRangeAlpha {α : Type} [Fintype α] (start count : ℕ) :
    Primrec fun φ : MSOPlusLFormula α ↦ exSetRangeAlpha start count φ := by
  induction count generalizing start with
  | zero => exact Primrec.id
  | succ m ih =>
    simpa only [exSetRangeAlpha] using
      MSOPlusLFormula.primrec_exSet.comp (Primrec.const start) (ih (start + 1))

private def consecAlpha {α : Type} (vS x y z : ℕ) : MSOPlusLFormula α :=
  .bigAnd [.mem x vS, .mem y vS, .lt x y,
    .all z (.imp (.bigAnd [.mem z vS, .lt x z]) (.le y z))]

private theorem freeFOVars_consecAlpha {α : Type} (vS x y z : ℕ) :
    (consecAlpha (α := α) vS x y z).freeFOVars ⊆ {x, y} := by
  intro a ha
  obtain ⟨ψ, hψ, haψ⟩ := MSOPlusLFormula.freeFOVars_bigAnd _ a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
  rcases hψ with rfl | rfl | rfl | rfl
  · simp only [MSOPlusLFormula.freeFOVars_mem, Finset.mem_singleton] at haψ; simp [haψ]
  · simp only [MSOPlusLFormula.freeFOVars_mem, Finset.mem_singleton] at haψ; simp [haψ]
  · simp only [MSOPlusLFormula.freeFOVars_lt, Finset.mem_insert, Finset.mem_singleton] at haψ ⊢
    exact haψ
  · simp only [MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_imp,
      MSOPlusLFormula.freeFOVars_le, Finset.mem_erase, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton] at haψ ⊢
    rcases haψ with ⟨haz, hpre | (rfl | rfl)⟩
    · obtain ⟨χ, hχ, haχ⟩ := MSOPlusLFormula.freeFOVars_bigAnd _ a hpre
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
      rcases hχ with rfl | rfl
      · simp only [MSOPlusLFormula.freeFOVars_mem, Finset.mem_singleton] at haχ
        exact absurd haχ haz
      · simp only [MSOPlusLFormula.freeFOVars_lt, Finset.mem_insert, Finset.mem_singleton] at haχ
        rcases haχ with rfl | rfl
        · left; rfl
        · exact absurd rfl haz
    · exact absurd rfl haz
    · right; rfl

private theorem freeSOVars_consecAlpha {α : Type} [Fintype α] (vS x y z : ℕ) :
    (consecAlpha (α := α) vS x y z).freeSOVars ⊆ {vS} := by
  intro W hW
  obtain ⟨ψ, hψ, hWψ⟩ := MSOPlusLFormula.freeSOVars_bigAnd _ W hW
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
  rcases hψ with rfl | rfl | rfl | rfl
  · simpa using hWψ
  · simpa using hWψ
  · simp at hWψ
  · simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp,
      MSOPlusLFormula.freeSOVars_le, Finset.union_empty] at hWψ
    obtain ⟨χ, hχ, hWχ⟩ := MSOPlusLFormula.freeSOVars_bigAnd _ W hWψ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
    rcases hχ with rfl | rfl
    · simpa using hWχ
    · simp at hWχ

private theorem realize_consecAlpha {α : Type} (L : ωLanguage α) {vS x y z : ℕ}
    (hxz : x ≠ z) (hyz : y ≠ z) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (consecAlpha (α := α) vS x y z).Realize L v V ↔ ConsecIn (V vS) (v x) (v y) := by
  rw [consecIn_iff]
  simp only [consecAlpha, MSOPlusLFormula.realize_bigAnd, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, MSOPlusLFormula.realize_mem, MSOPlusLFormula.realize_lt,
    MSOPlusLFormula.realize_all, MSOPlusLFormula.realize_imp, MSOPlusLFormula.realize_le,
    Function.update_self, Function.update_of_ne hxz, Function.update_of_ne hyz, and_imp]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h a ha1 ha2 haS ↦ not_le.2 ha2 (h a haS ha1),
     fun h a haS ha1 ↦ by_contra fun hgt ↦ h a ha1 (not_le.1 hgt) haS⟩

private def chainRightAlpha {α Γ Λ : Type} (vCell : ℕ) (lbl : TMGridSym Γ Λ → ℕ)
    (xCur xNext xEnd xAux : ℕ) : List Γ → MSOPlusLFormula α
  | [] => .eq xCur xEnd
  | a :: rest =>
      .ex xNext (.bigAnd [
        consecAlpha vCell xCur xNext xAux,
        .mem xNext (lbl (.right a)),
        .ex xCur (.and (.eq xCur xNext) (chainRightAlpha vCell lbl xCur xNext xEnd xAux rest))])

private theorem freeFOVars_chainRightAlpha {α Γ Λ : Type} (vCell : ℕ) (lbl : TMGridSym Γ Λ → ℕ)
    (xCur xNext xEnd xAux : ℕ) (l : List Γ) :
    (chainRightAlpha (α := α) vCell lbl xCur xNext xEnd xAux l).freeFOVars ⊆ {xCur, xEnd} := by
  induction l with
  | nil => intro b hb; simpa [chainRightAlpha] using hb
  | cons a rest ih =>
    intro b hb
    simp only [chainRightAlpha, MSOPlusLFormula.freeFOVars_ex, Finset.mem_erase] at hb
    obtain ⟨hbN, hbig⟩ := hb
    obtain ⟨ψ, hψ, hbψ⟩ := MSOPlusLFormula.freeFOVars_bigAnd _ b hbig
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl | rfl
    · have h := freeFOVars_consecAlpha vCell xCur xNext xAux hbψ
      simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
      rcases h with rfl | rfl
      · left; rfl
      · exact absurd rfl hbN
    · simp only [MSOPlusLFormula.freeFOVars_mem, Finset.mem_singleton] at hbψ
      exact absurd hbψ hbN
    · simp only [MSOPlusLFormula.freeFOVars_ex, MSOPlusLFormula.freeFOVars_and,
        MSOPlusLFormula.freeFOVars_eq, Finset.mem_erase, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton] at hbψ
      rcases hbψ with ⟨hbC, (rfl | rfl) | hrest⟩
      · exact absurd rfl hbC
      · exact absurd rfl hbN
      · have h := ih hrest
        simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
        rcases h with rfl | rfl
        · exact absurd rfl hbC
        · right; rfl

private theorem freeSOVars_chainRightAlpha_range {α Γ Λ : Type} [Fintype α] {vCell lo hi : ℕ}
    {lbl : TMGridSym Γ Λ → ℕ} (hvC : lo ≤ vCell ∧ vCell < hi)
    (hlbl : ∀ s, lo ≤ lbl s ∧ lbl s < hi) (xCur xNext xEnd xAux : ℕ) (l : List Γ) :
    ∀ W ∈ (chainRightAlpha (α := α) vCell lbl xCur xNext xEnd xAux l).freeSOVars,
      lo ≤ W ∧ W < hi := by
  induction l with
  | nil => intro W hW; simp [chainRightAlpha] at hW
  | cons a rest ih =>
    intro W hW
    simp only [chainRightAlpha, MSOPlusLFormula.freeSOVars_ex] at hW
    obtain ⟨ψ, hψ, hWψ⟩ := MSOPlusLFormula.freeSOVars_bigAnd _ W hW
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl | rfl
    · rw [Finset.mem_singleton.1 (freeSOVars_consecAlpha vCell xCur xNext xAux hWψ)]; exact hvC
    · simp only [MSOPlusLFormula.freeSOVars_mem, Finset.mem_singleton] at hWψ
      rw [hWψ]; exact hlbl _
    · simp only [MSOPlusLFormula.freeSOVars_ex, MSOPlusLFormula.freeSOVars_and,
        MSOPlusLFormula.freeSOVars_eq, Finset.empty_union] at hWψ
      exact ih W hWψ

private theorem realize_chainRightAlpha {α Γ Λ : Type} (L : ωLanguage α)
    (vCell : ℕ) (lbl : TMGridSym Γ Λ → ℕ)
    {xCur xNext xEnd xAux : ℕ} (h1 : xCur ≠ xNext) (h2 : xCur ≠ xEnd) (h3 : xCur ≠ xAux)
    (h4 : xNext ≠ xEnd) (h5 : xNext ≠ xAux) (l : List Γ) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (chainRightAlpha (α := α) vCell lbl xCur xNext xEnd xAux l).Realize L v V ↔
      IsRightChain (V vCell) (fun s ↦ V (lbl s)) (v xCur) (v xEnd) l := by
  induction l generalizing v with
  | nil => simp [chainRightAlpha]
  | cons a rest ih =>
    rw [isRightChain_cons]
    simp only [chainRightAlpha, MSOPlusLFormula.realize_ex, MSOPlusLFormula.realize_bigAnd,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      realize_consecAlpha L h3 h5, MSOPlusLFormula.realize_mem, MSOPlusLFormula.realize_and,
      MSOPlusLFormula.realize_eq, Function.update_self, Function.update_of_ne h1,
      Function.update_of_ne h1.symm]
    refine exists_congr fun nxt ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    constructor
    · rintro ⟨c, rfl, hrest⟩
      rw [ih] at hrest
      simpa [Function.update_self, Function.update_of_ne h2.symm, Function.update_of_ne h4.symm]
        using hrest
    · intro hrest
      refine ⟨nxt, rfl, (ih _).2 ?_⟩
      simpa [Function.update_self, Function.update_of_ne h2.symm, Function.update_of_ne h4.symm]
        using hrest

private theorem primrec_chainRightAlpha {α Γ Λ : Type} [Fintype α] [Finite Γ] [Primcodable Γ]
    (vCell : ℕ) (lbl : TMGridSym Γ Λ → ℕ) (xCur xNext xEnd xAux : ℕ) :
    Primrec (chainRightAlpha (α := α) vCell lbl xCur xNext xEnd xAux) := by
  have hmem : Primrec fun a : Γ ↦ MSOPlusLFormula.mem (α := α) xNext (lbl (.right a)) :=
    Primrec.dom_finite _
  have hstep : Primrec₂ (fun (_ : List Γ) (p : Γ × List Γ × MSOPlusLFormula α) ↦
      MSOPlusLFormula.ex xNext (.bigAnd [
        consecAlpha vCell xCur xNext xAux,
        .mem xNext (lbl (.right p.1)),
        .ex xCur (.and (.eq xCur xNext) p.2.2)])) := by
    have hpa : Primrec fun q : List Γ × (Γ × List Γ × MSOPlusLFormula α) ↦ q.2.1 :=
      Primrec.fst.comp Primrec.snd
    have hprec : Primrec fun q : List Γ × (Γ × List Γ × MSOPlusLFormula α) ↦ q.2.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    have hinner : Primrec fun q : List Γ × (Γ × List Γ × MSOPlusLFormula α) ↦
        MSOPlusLFormula.ex xCur (.and (.eq xCur xNext) q.2.2.2) :=
      MSOPlusLFormula.primrec_ex.comp (Primrec.const xCur)
        (MSOPlusLFormula.primrec_and.comp
          (Primrec.const (MSOPlusLFormula.eq (α := α) xCur xNext)) hprec)
    have hlist : Primrec fun q : List Γ × (Γ × List Γ × MSOPlusLFormula α) ↦
        [consecAlpha vCell xCur xNext xAux,
         .mem xNext (lbl (.right q.2.1)),
         .ex xCur (.and (.eq xCur xNext) q.2.2.2)] :=
      Primrec.list_cons.comp (Primrec.const _)
        (Primrec.list_cons.comp (hmem.comp hpa) (Primrec.list_cons.comp hinner (Primrec.const [])))
    exact MSOPlusLFormula.primrec_ex.comp (Primrec.const xNext)
      (MSOPlusLFormula.primrec_bigAnd.comp hlist)
  refine (Primrec.list_rec Primrec.id
    (Primrec.const (MSOPlusLFormula.eq (α := α) xCur xEnd)) hstep).of_eq fun l ↦ ?_
  induction l with
  | nil => rfl
  | cons a rest ih =>
    exact congrArg (fun φ ↦ MSOPlusLFormula.ex xNext (.bigAnd [
      consecAlpha vCell xCur xNext xAux,
      .mem xNext (lbl (.right a)),
      .ex xCur (.and (.eq xCur xNext) φ)])) ih

private def initRowAlpha {α Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    (vF vRow vCell : ℕ) (lbl : TMGridSym Γ Λ → ℕ) (w : List Γ) : MSOPlusLFormula α :=
  .all 0 (.all 1 (.imp (.and (.mem 0 vF) (consecAlpha vRow 0 1 5))
    (.ex 3 (.ex 2 (.bigAnd [
      .mem 3 vCell, .lt 0 3, .lt 3 1,
      .all 4 (.imp (.bigAnd [.mem 4 vCell, .le 0 4, .lt 4 3]) (.mem 4 (lbl (.left default)))),
      .mem 3 (lbl (.head default w.headI)),
      chainRightAlpha vCell lbl 3 4 2 5 w.tail,
      .ex 4 (.bigAnd [.mem 4 vCell, .lt 2 4, .lt 4 1]),
      .all 4 (.imp (.bigAnd [.mem 4 vCell, .lt 2 4, .lt 4 1]) (.mem 4 (lbl (.right default))))])))))

private theorem freeFOVars_initRowAlpha {α Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    (vF vRow vCell : ℕ) (lbl : TMGridSym Γ Λ → ℕ) (w : List Γ) :
    (initRowAlpha (α := α) vF vRow vCell lbl w).freeFOVars = ∅ := by
  ext a
  simp only [initRowAlpha, MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_imp,
    MSOPlusLFormula.freeFOVars_and, MSOPlusLFormula.freeFOVars_mem, MSOPlusLFormula.freeFOVars_ex,
    Finset.mem_erase, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, iff_false]
  rintro ⟨ha0, ha1, (rfl | hcon) | ⟨ha3, ha2, hbig⟩⟩
  · exact ha0 rfl
  · have := freeFOVars_consecAlpha vRow 0 1 5 hcon
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> omega
  · obtain ⟨ψ, hψ, haψ⟩ := MSOPlusLFormula.freeFOVars_bigAnd _ a hbig
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [MSOPlusLFormula.freeFOVars_mem, Finset.mem_singleton] at haψ; exact ha3 haψ
    · simp only [MSOPlusLFormula.freeFOVars_lt, Finset.mem_insert, Finset.mem_singleton] at haψ
      rcases haψ with rfl | rfl <;> omega
    · simp only [MSOPlusLFormula.freeFOVars_lt, Finset.mem_insert, Finset.mem_singleton] at haψ
      rcases haψ with rfl | rfl <;> omega
    · simp only [MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_imp,
        MSOPlusLFormula.freeFOVars_mem, Finset.mem_erase, Finset.mem_union,
        Finset.mem_singleton] at haψ
      rcases haψ with ⟨ha4, hpre | rfl⟩
      · obtain ⟨χ, hχ, haχ⟩ := MSOPlusLFormula.freeFOVars_bigAnd _ a hpre
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
        rcases hχ with rfl | rfl | rfl
        · simp only [MSOPlusLFormula.freeFOVars_mem, Finset.mem_singleton] at haχ; omega
        · simp only [MSOPlusLFormula.freeFOVars_le, Finset.mem_insert, Finset.mem_singleton] at haχ
          rcases haχ with rfl | rfl <;> omega
        · simp only [MSOPlusLFormula.freeFOVars_lt, Finset.mem_insert, Finset.mem_singleton] at haχ
          rcases haχ with rfl | rfl <;> omega
      · exact ha4 rfl
    · simp only [MSOPlusLFormula.freeFOVars_mem, Finset.mem_singleton] at haψ; exact ha3 haψ
    · have := freeFOVars_chainRightAlpha vCell lbl 3 4 2 5 w.tail haψ
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl <;> omega
    · simp only [MSOPlusLFormula.freeFOVars_ex, Finset.mem_erase] at haψ
      obtain ⟨χ, hχ, haχ⟩ := MSOPlusLFormula.freeFOVars_bigAnd _ a haψ.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
      rcases hχ with rfl | rfl | rfl
      · simp only [MSOPlusLFormula.freeFOVars_mem, Finset.mem_singleton] at haχ; exact haψ.1 haχ
      · simp only [MSOPlusLFormula.freeFOVars_lt, Finset.mem_insert, Finset.mem_singleton] at haχ
        rcases haχ with rfl | rfl <;> omega
      · simp only [MSOPlusLFormula.freeFOVars_lt, Finset.mem_insert, Finset.mem_singleton] at haχ
        rcases haχ with rfl | rfl <;> omega
    · simp only [MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_imp,
        MSOPlusLFormula.freeFOVars_mem, Finset.mem_erase, Finset.mem_union,
        Finset.mem_singleton] at haψ
      rcases haψ with ⟨ha4, hpre | rfl⟩
      · obtain ⟨χ, hχ, haχ⟩ := MSOPlusLFormula.freeFOVars_bigAnd _ a hpre
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
        rcases hχ with rfl | rfl | rfl
        · simp only [MSOPlusLFormula.freeFOVars_mem, Finset.mem_singleton] at haχ; omega
        · simp only [MSOPlusLFormula.freeFOVars_lt, Finset.mem_insert, Finset.mem_singleton] at haχ
          rcases haχ with rfl | rfl <;> omega
        · simp only [MSOPlusLFormula.freeFOVars_lt, Finset.mem_insert, Finset.mem_singleton] at haχ
          rcases haχ with rfl | rfl <;> omega
      · exact ha4 rfl

private theorem freeSOVars_initRowAlpha_range {α Γ Λ : Type} [Fintype α] [Inhabited Γ] [Inhabited Λ]
    {vF vRow vCell lo hi : ℕ} {lbl : TMGridSym Γ Λ → ℕ}
    (hvF : lo ≤ vF ∧ vF < hi) (hvR : lo ≤ vRow ∧ vRow < hi) (hvC : lo ≤ vCell ∧ vCell < hi)
    (hlbl : ∀ s, lo ≤ lbl s ∧ lbl s < hi) (w : List Γ) :
    ∀ W ∈ (initRowAlpha (α := α) vF vRow vCell lbl w).freeSOVars, lo ≤ W ∧ W < hi := by
  intro W hW
  simp only [initRowAlpha, MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp,
    MSOPlusLFormula.freeSOVars_and, MSOPlusLFormula.freeSOVars_mem, MSOPlusLFormula.freeSOVars_ex,
    Finset.mem_union, Finset.mem_singleton] at hW
  rcases hW with (rfl | hcon) | hbig
  · exact hvF
  · rw [Finset.mem_singleton.1 (freeSOVars_consecAlpha vRow 0 1 5 hcon)]; exact hvR
  · obtain ⟨ψ, hψ, hWψ⟩ := MSOPlusLFormula.freeSOVars_bigAnd _ W hbig
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [MSOPlusLFormula.freeSOVars_mem, Finset.mem_singleton] at hWψ; rw [hWψ]; exact hvC
    · simp at hWψ
    · simp at hWψ
    · simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp,
        MSOPlusLFormula.freeSOVars_mem, Finset.mem_union, Finset.mem_singleton] at hWψ
      rcases hWψ with hpre | rfl
      · obtain ⟨χ, hχ, hWχ⟩ := MSOPlusLFormula.freeSOVars_bigAnd _ W hpre
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
        rcases hχ with rfl | rfl | rfl
        · simp only [MSOPlusLFormula.freeSOVars_mem, Finset.mem_singleton] at hWχ
          rw [hWχ]; exact hvC
        · simp at hWχ
        · simp at hWχ
      · exact hlbl _
    · simp only [MSOPlusLFormula.freeSOVars_mem, Finset.mem_singleton] at hWψ
      rw [hWψ]; exact hlbl _
    · exact freeSOVars_chainRightAlpha_range hvC hlbl 3 4 2 5 w.tail W hWψ
    · simp only [MSOPlusLFormula.freeSOVars_ex] at hWψ
      obtain ⟨χ, hχ, hWχ⟩ := MSOPlusLFormula.freeSOVars_bigAnd _ W hWψ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
      rcases hχ with rfl | rfl | rfl
      · simp only [MSOPlusLFormula.freeSOVars_mem, Finset.mem_singleton] at hWχ; rw [hWχ]; exact hvC
      · simp at hWχ
      · simp at hWχ
    · simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp,
        MSOPlusLFormula.freeSOVars_mem, Finset.mem_union, Finset.mem_singleton] at hWψ
      rcases hWψ with hpre | rfl
      · obtain ⟨χ, hχ, hWχ⟩ := MSOPlusLFormula.freeSOVars_bigAnd _ W hpre
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
        rcases hχ with rfl | rfl | rfl
        · simp only [MSOPlusLFormula.freeSOVars_mem, Finset.mem_singleton] at hWχ
          rw [hWχ]; exact hvC
        · simp at hWχ
        · simp at hWχ
      · exact hlbl _

private theorem realize_initRowAlpha {α Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    (L : ωLanguage α) (vF vRow vCell : ℕ) (lbl : TMGridSym Γ Λ → ℕ) (w : List Γ)
    (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (initRowAlpha (α := α) vF vRow vCell lbl w).Realize L v V ↔
      ∀ f₁ r₁, f₁ ∈ V vF → ConsecIn (V vRow) f₁ r₁ →
        ∃ h₀ endW,
          h₀ ∈ V vCell ∧ f₁ < h₀ ∧ h₀ < r₁ ∧
          (∀ c, c ∈ V vCell → f₁ ≤ c → c < h₀ → c ∈ V (lbl (.left default))) ∧
          h₀ ∈ V (lbl (.head default w.headI)) ∧
          IsRightChain (V vCell) (fun s ↦ V (lbl s)) h₀ endW w.tail ∧
          (∃ c, c ∈ V vCell ∧ endW < c ∧ c < r₁) ∧
          (∀ c, c ∈ V vCell → endW < c → c < r₁ → c ∈ V (lbl (.right default))) := by
  simp only [initRowAlpha, MSOPlusLFormula.realize_all, MSOPlusLFormula.realize_imp,
    MSOPlusLFormula.realize_and, MSOPlusLFormula.realize_mem, MSOPlusLFormula.realize_ex,
    MSOPlusLFormula.realize_bigAnd, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, MSOPlusLFormula.realize_lt, MSOPlusLFormula.realize_le,
    realize_consecAlpha L (by omega : (0 : ℕ) ≠ 5) (by omega : (1 : ℕ) ≠ 5),
    realize_chainRightAlpha L vCell lbl (by omega : (3 : ℕ) ≠ 4) (by omega : (3 : ℕ) ≠ 2)
      (by omega : (3 : ℕ) ≠ 5) (by omega : (4 : ℕ) ≠ 2) (by omega : (4 : ℕ) ≠ 5),
    Function.update_self,
    Function.update_of_ne (by omega : (0 : ℕ) ≠ 1),
    Function.update_of_ne (by omega : (0 : ℕ) ≠ 2),
    Function.update_of_ne (by omega : (0 : ℕ) ≠ 3),
    Function.update_of_ne (by omega : (0 : ℕ) ≠ 4),
    Function.update_of_ne (by omega : (1 : ℕ) ≠ 2),
    Function.update_of_ne (by omega : (1 : ℕ) ≠ 3),
    Function.update_of_ne (by omega : (1 : ℕ) ≠ 4),
    Function.update_of_ne (by omega : (3 : ℕ) ≠ 2),
    Function.update_of_ne (by omega : (2 : ℕ) ≠ 4),
    Function.update_of_ne (by omega : (3 : ℕ) ≠ 4), and_imp]

private theorem primrec_initRowAlpha {α Γ Λ : Type} [Fintype α] [Finite Γ] [Primcodable Γ]
    [Inhabited Γ] [Inhabited Λ] (vF vRow vCell : ℕ) (lbl : TMGridSym Γ Λ → ℕ) :
    Primrec (initRowAlpha (α := α) vF vRow vCell lbl) := by
  have hheadI : Primrec (List.headI : List Γ → Γ) := by
    have h := Primrec.list_casesOn (f := id) (g := fun _ : List Γ ↦ (default : Γ))
      (h := fun (_ : List Γ) (p : Γ × List Γ) ↦ p.1)
      Primrec.id (Primrec.const default) (Primrec.fst.comp Primrec.snd)
    refine h.of_eq fun w ↦ ?_
    cases w <;> rfl
  have hmemHead : Primrec fun w : List Γ ↦
      MSOPlusLFormula.mem (α := α) 3 (lbl (.head default w.headI)) :=
    MSOPlusLFormula.primrec_mem.comp (Primrec.const 3)
      ((Primrec.dom_finite fun a : Γ ↦ lbl (.head default a)).comp hheadI)
  have hchain : Primrec fun w : List Γ ↦
      chainRightAlpha (α := α) vCell lbl 3 4 2 5 w.tail :=
    (primrec_chainRightAlpha vCell lbl 3 4 2 5).comp Primrec.list_tail
  have hlist : Primrec fun w : List Γ ↦ [
      MSOPlusLFormula.mem (α := α) 3 vCell, .lt 0 3, .lt 3 1,
      .all 4 (.imp (.bigAnd [.mem 4 vCell, .le 0 4, .lt 4 3]) (.mem 4 (lbl (.left default)))),
      .mem 3 (lbl (.head default w.headI)),
      chainRightAlpha (α := α) vCell lbl 3 4 2 5 w.tail,
      .ex 4 (.bigAnd [.mem 4 vCell, .lt 2 4, .lt 4 1]),
      .all 4 (.imp (.bigAnd [.mem 4 vCell, .lt 2 4, .lt 4 1]) (.mem 4 (lbl (.right default))))] :=
    Primrec.list_cons.comp (Primrec.const _)
      (Primrec.list_cons.comp (Primrec.const _)
        (Primrec.list_cons.comp (Primrec.const _)
          (Primrec.list_cons.comp (Primrec.const _)
            (Primrec.list_cons.comp hmemHead
              (Primrec.list_cons.comp hchain
                (Primrec.list_cons.comp (Primrec.const _)
                  (Primrec.list_cons.comp (Primrec.const _) (Primrec.const []))))))))
  exact MSOPlusLFormula.primrec_all.comp (Primrec.const 0)
    (MSOPlusLFormula.primrec_all.comp (Primrec.const 1)
      (MSOPlusLFormula.primrec_imp.comp (Primrec.const _)
        (MSOPlusLFormula.primrec_ex.comp (Primrec.const 3)
          (MSOPlusLFormula.primrec_ex.comp (Primrec.const 2)
            (MSOPlusLFormula.primrec_bigAnd.comp hlist)))))

private noncomputable def compiledGridSentenceAlpha {α Γ Λ : Type}
    [Fintype Γ] [Inhabited Γ] [Fintype Λ] [Inhabited Λ]
    (φU : MSOPlusLFormula α) (M : TM0.Machine Γ Λ) (w : List Γ) : MSOPlusLFormula α :=
  exSetRangeAlpha 2 (3 + Fintype.card (TMGridSym Γ Λ))
    (.and (substLangU φU (gridFixedPart M))
      (initRowAlpha 2 3 4 (fun s ↦ gridLblVar Γ Λ s + 2) w))

private theorem isSentence_compiledGridSentenceAlpha {α Γ Λ : Type}
    [Fintype α] [Fintype Γ] [Inhabited Γ] [Fintype Λ] [Inhabited Λ]
    {φU : MSOPlusLFormula α} (hfo : φU.freeFOVars = ∅) (hso : φU.freeSOVars ⊆ {0, 1})
    (M : TM0.Machine Γ Λ) (w : List Γ) :
    (compiledGridSentenceAlpha φU M w).IsSentence := by
  rw [MSOPlusLFormula.isSentence_iff]
  constructor
  · rw [compiledGridSentenceAlpha, freeFOVars_exSetRangeAlpha, MSOPlusLFormula.freeFOVars_and,
      freeFOVars_initRowAlpha, Finset.union_empty]
    exact Finset.subset_empty.1
      (freeFOVars_gridFixedPart M ▸ freeFOVars_substLangU hfo (gridFixedPart M))
  · ext Z
    rw [compiledGridSentenceAlpha, freeSOVars_exSetRangeAlpha, MSOPlusLFormula.freeSOVars_and,
      Finset.mem_union]
    simp only [Finset.notMem_empty, iff_false]
    rintro ⟨h1 | h2, hnot⟩
    · obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 (freeSOVars_substLangU hso (gridFixedPart M) h1)
      have hYlt := freeSOVars_gridFixedPart_lt M Y hY
      exact hnot ⟨by omega, by omega⟩
    · exact hnot (freeSOVars_initRowAlpha_range (lo := 2)
        (hi := 2 + (3 + Fintype.card (TMGridSym Γ Λ)))
        (by omega) (by omega) (by omega)
        (fun s ↦ ⟨by omega, by have := gridLblVar_lt s; omega⟩) w Z h2)

private theorem holds_compiledGridSentenceAlpha_iff {α Γ Λ : Type}
    [Fintype α] [Fintype Γ] [Inhabited Γ] [Fintype Λ] [Inhabited Λ]
    {L : ωLanguage α} {φU : MSOPlusLFormula α}
    (hfo : φU.freeFOVars = ∅) (hso : φU.freeSOVars ⊆ {0, 1})
    (hdef : ∀ u : ωSequence Bool,
      u ∈ langU ↔ φU.Realize L (fun _ ↦ 0) (wordEnv (fun b ↦ if b then 0 else 1) u))
    (M : TM0.Machine Γ Λ) (w : List Γ) :
    (compiledGridSentenceAlpha φU M w).Holds L ↔ (localGridSentence M w).Holds langU := by
  rw [MSOPlusLFormula.holds_iff, MSOPlusLFormula.holds_iff, compiledGridSentenceAlpha,
    localGridSentence_eq, realize_exSetRangeAlpha,
    realize_exSetRange_zero (freeSOVars_localGridBody_lt M w)]
  simp only [MSOPlusLFormula.realize_and, realize_substLangU hfo hso hdef,
    realize_initRowAlpha, localGridBody_eq, gridFixedPart, MSOPlusLFormula.realize_bigAnd,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, realize_initRowFormula]
  constructor
  · rintro ⟨V', _, ⟨h1, h2, h3, h4, h5, h6, h8, h9⟩, h7⟩
    exact ⟨fun X ↦ V' (X + 2), h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  · rintro ⟨V, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨fun W ↦ if 2 ≤ W ∧ W < 2 + (3 + Fintype.card (TMGridSym Γ Λ)) then V (W - 2) else ∅,
      fun W hW ↦ by simp [hW], ?_⟩
    have hshift : (fun X ↦ if 2 ≤ X + 2 ∧ X + 2 < 2 + (3 + Fintype.card (TMGridSym Γ Λ))
        then V (X + 2 - 2) else ∅) =
        fun X ↦ if X < 3 + Fintype.card (TMGridSym Γ Λ) then V X else ∅ := by
      funext X; simp only [Nat.add_sub_cancel]; split_ifs <;> first | rfl | omega
    have hV_agree : ∀ ψ : MSOPlusLFormula Bool,
        (∀ W ∈ ψ.freeSOVars, W < 3 + Fintype.card (TMGridSym Γ Λ)) →
        (ψ.Realize langU (fun _ ↦ 0)
          (fun X ↦ if 2 ≤ X + 2 ∧ X + 2 < 2 + (3 + Fintype.card (TMGridSym Γ Λ))
            then V (X + 2 - 2) else ∅) ↔ ψ.Realize langU (fun _ ↦ 0) V) := fun ψ hψ ↦ by
      rw [hshift]
      refine MSOPlusLFormula.realize_congr (fun _ _ ↦ rfl) fun X hX ↦ ?_
      simp [hψ X hX]
    refine ⟨?_, ?_⟩
    · refine ⟨(hV_agree _ (fun W hW ↦ by
          have := Finset.mem_singleton.1 (freeSOVars_isInfiniteFormula 0 hW); omega)).2 h1,
        (hV_agree _ (fun W hW ↦ by
          have := freeSOVars_subsetFormula 0 1 0 hW
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl <;> omega)).2 h2,
        (hV_agree _ (fun W hW ↦ by
          have := freeSOVars_subsetFormula 1 2 0 hW
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl <;> omega)).2 h3,
        (hV_agree _ (fun W hW ↦ by
          rw [MSOPlusLFormula.freeSOVars_not] at hW
          have := freeSOVars_unbCountBetweenFormula 2 0 hW
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl <;> omega)).2 h4,
        (hV_agree _ (freeSOVars_lblPartitionFormula_lt (by omega)
          (fun s ↦ gridLblVar_lt s))).2 h5,
        (hV_agree _ (freeSOVars_rowLocalFormula_lt (by omega) (by omega)
          (fun s ↦ gridLblVar_lt s))).2 h6,
        (hV_agree _ (freeSOVars_haltingLastRowFormula_lt M (by omega) (by omega) (by omega)
          (fun s ↦ gridLblVar_lt s))).2 h8,
        (hV_agree _ (freeSOVars_rowStepMatchFormula_lt M (by omega) (by omega) (by omega)
          (fun s ↦ gridLblVar_lt s))).2 h9⟩
    · have h0 : (if (2 : ℕ) ≤ 2 ∧ 2 < 2 + (3 + Fintype.card (TMGridSym Γ Λ)) then V (2 - 2)
          else ∅) = V 0 := by simp
      have h1v : (if (2 : ℕ) ≤ 3 ∧ 3 < 2 + (3 + Fintype.card (TMGridSym Γ Λ)) then V (3 - 2)
          else ∅) = V 1 := by
        simp [show 3 < 2 + (3 + Fintype.card (TMGridSym Γ Λ)) by omega]
      have h2v : (if (2 : ℕ) ≤ 4 ∧ 4 < 2 + (3 + Fintype.card (TMGridSym Γ Λ)) then V (4 - 2)
          else ∅) = V 2 := by
        simp [show 4 < 2 + (3 + Fintype.card (TMGridSym Γ Λ)) by omega]
      have hlv : ∀ s : TMGridSym Γ Λ,
          (if 2 ≤ gridLblVar Γ Λ s + 2 ∧
              gridLblVar Γ Λ s + 2 < 2 + (3 + Fintype.card (TMGridSym Γ Λ))
            then V (gridLblVar Γ Λ s + 2 - 2) else ∅) = V (gridLblVar Γ Λ s) := fun s ↦ by
        have := gridLblVar_lt s
        simp [show 2 ≤ gridLblVar Γ Λ s + 2 by omega,
          show gridLblVar Γ Λ s + 2 < 2 + (3 + Fintype.card (TMGridSym Γ Λ)) by omega]
      simpa only [h0, h1v, h2v, hlv] using h7

/-- Whenever `langU` is definable in `MSO+L`, no computable Boolean procedure decides truth of
`MSO+L` sentences in `(ω, <)`. -/
theorem not_exists_decider_of_langU_definable {α : Type} [Fintype α] {L : ωLanguage α}
    (hU : MSOPlusLDefinable L langU) :
    ¬ ∃ f : MSOPlusLFormula α → Bool, Computable f ∧
        ∀ φ : MSOPlusLFormula α, φ.IsSentence → (f φ = true ↔ φ.Holds L) := by
  let Ys01 : Bool → ℕ := fun b ↦ if b then 0 else 1
  have hYs01 : Function.Injective Ys01 := fun a b h ↦ by cases a <;> cases b <;> simp [Ys01] at h ⊢
  obtain ⟨φU, hfo, hso, hdef⟩ := msoPlusLDefinable_with_vars hU hYs01
  have hso01 : φU.freeSOVars ⊆ {0, 1} := by
    intro Z hZ
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 (hso hZ)
    cases b <;> simp [Ys01]
  rintro ⟨f, hf_comp, hf_spec⟩
  apply ComputablePred.halting_problem 0
  have hcomp_sent : Primrec (compiledGridSentenceAlpha φU TM0.Universal.M₀') :=
    (primrec_exSetRangeAlpha 2 (3 + Fintype.card (TMGridSym TM0TapeΓ _))).comp
      (MSOPlusLFormula.primrec_and.comp (Primrec.const _)
        (primrec_initRowAlpha 2 3 4 (fun s ↦ gridLblVar TM0TapeΓ _ s + 2)))
  have hred : Primrec fun c : Nat.Partrec.Code ↦
      compiledGridSentenceAlpha φU TM0.Universal.M₀'
        (TM0.Universal.input (Encodable.encode c)) :=
    hcomp_sent.comp (TM0.Universal.primrec_input.comp Primrec.encode)
  refine ComputablePred.computable_iff.2 ⟨_, hf_comp.comp hred.to_comp, funext fun c ↦ propext ?_⟩
  rw [hf_spec _ (isSentence_compiledGridSentenceAlpha hfo hso01 _ _),
    holds_compiledGridSentenceAlpha_iff hfo hso01 hdef, holds_localGridSentence_iff,
    hasValidTMGrid_univ_iff, Denumerable.ofNat_encode]

/-- Whenever `langU` is definable in `MSO+L`, the set of true `MSO+L` sentences is not
computable. -/
theorem undecidable_of_langU_definable {α : Type} [Fintype α] {L : ωLanguage α}
    (hU : MSOPlusLDefinable L langU) :
    ¬ ComputablePred fun φ : MSOPlusLFormula α ↦ φ.IsSentence ∧ φ.Holds L := by
  intro h
  obtain ⟨f, hf_comp, hf_spec⟩ := ComputablePred.computable_iff.1 h
  refine not_exists_decider_of_langU_definable hU ⟨f, hf_comp, fun φ hφ ↦ ?_⟩
  have hEq := congrFun hf_spec φ
  rw [← hEq]
  exact ⟨fun h1 ↦ h1.2, fun h2 ↦ ⟨hφ, h2⟩⟩

/-! ### Theorem 1.4 (`th:mso el`), Example 1.3 (`MSO+P`), and Example 1.5 (`MSO+U'`) -/

/-- **Theorem 1.4 (`th:mso el`)**: If `L : ωLanguage α` is not `ω`-regular and has a neutral letter
`e`, then there is no computable algorithm deciding which `MSO+L` sentences are true in
`(ω, <)`. -/
theorem not_exists_decider_msoPlusL {α : Type} [Fintype α] {L : ωLanguage α} {e : α}
    (hnotreg : ¬ L.IsRegular) (he : HasNeutralLetter L e) :
    ¬ ∃ f : MSOPlusLFormula α → Bool, Computable f ∧
        ∀ φ : MSOPlusLFormula α, φ.IsSentence → (f φ = true ↔ φ.Holds L) :=
  not_exists_decider_of_langU_definable (langU_definable_in_msoPlusL hnotreg he)

/-- **Theorem 1.4 (`th:mso el`)**: If `L : ωLanguage α` is not `ω`-regular and has a neutral letter
`e`, then the set of true `MSO+L` sentences in `(ω, <)` is undecidable (`¬ ComputablePred`). -/
theorem undecidable_msoPlusL {α : Type} [Fintype α] {L : ωLanguage α} {e : α}
    (hnotreg : ¬ L.IsRegular) (he : HasNeutralLetter L e) :
    ¬ ComputablePred fun φ : MSOPlusLFormula α ↦ φ.IsSentence ∧ φ.Holds L :=
  undecidable_of_langU_definable (langU_definable_in_msoPlusL hnotreg he)

/-- **Theorem 1.4 (`th:mso el`, `ω`-word satisfiability, `main.tex:188`)**: For any nonempty finite
word alphabet `β` and variable assignment `Ys : β → ℕ`, if `L : ωLanguage α` is not `ω`-regular
and has a neutral letter `e`, then satisfiability of `MSO+L` formulas on `β^ω` is undecidable. -/
theorem undecidable_msoPlusL_sat {α β : Type} [Fintype α] [Fintype β] [Nonempty β]
    {L : ωLanguage α} {e : α} (hnotreg : ¬ L.IsRegular) (he : HasNeutralLetter L e)
    (Ys : β → ℕ) :
    ¬ ∃ f : MSOPlusLFormula α → Bool, Computable f ∧
        ∀ φ : MSOPlusLFormula α, φ.freeFOVars = ∅ → φ.freeSOVars ⊆ Finset.univ.image Ys →
          (f φ = true ↔ ∃ u : ωSequence β, φ.Realize L (fun _ ↦ 0) (wordEnv Ys u)) := by
  rintro ⟨f, hf_comp, hf_spec⟩
  apply not_exists_decider_msoPlusL hnotreg he
  refine ⟨f, hf_comp, fun φ hφ ↦ ?_⟩
  rw [MSOPlusLFormula.isSentence_iff] at hφ
  rw [hf_spec φ hφ.1 (by rw [hφ.2]; exact Finset.empty_subset _), MSOPlusLFormula.holds_iff]
  obtain ⟨b₀⟩ := ‹Nonempty β›
  let u₀ : ωSequence β := ωSequence.mk fun _ ↦ b₀
  constructor
  · rintro ⟨u, hu⟩
    exact (MSOPlusLFormula.realize_congr
      (fun x hx ↦ absurd (hφ.1 ▸ hx) (Finset.notMem_empty x))
      (fun X hX ↦ absurd (hφ.2 ▸ hX) (Finset.notMem_empty X))).1 hu
  · intro h
    exact ⟨u₀, (MSOPlusLFormula.realize_congr
      (fun x hx ↦ absurd (hφ.1 ▸ hx) (Finset.notMem_empty x))
      (fun X hX ↦ absurd (hφ.2 ▸ hX) (Finset.notMem_empty X))).2 h⟩

/-- **Example 1.3 (`ex:ultimately-periodic`)**: `MSO+P` is undecidable. -/
theorem undecidable_msoPlusP :
    ¬ ∃ f : MSOPlusLFormula Bool → Bool, Computable f ∧
        ∀ φ : MSOPlusLFormula Bool, φ.IsSentence → (f φ = true ↔ φ.Holds langP) :=
  not_exists_decider_of_langU_definable langU_definable_in_msoPlusP

/-- **Example 1.5 (`ex:u-neutral`)**: `MSO+langU'` is undecidable. -/
theorem undecidable_msoPlusLangU' :
    ¬ ∃ f : MSOPlusLFormula (Option Bool) → Bool, Computable f ∧
        ∀ φ : MSOPlusLFormula (Option Bool), φ.IsSentence → (f φ = true ↔ φ.Holds langU') :=
  not_exists_decider_of_langU_definable langU_definable_in_msoPlusLangU'

end Papers.arxiv_2002_09393
