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

public import Papers.arxiv_2002_09393.BuchiMSO

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Language-Closure Characterization of `MSO+L` and Examples 1.1 & 1.3

Completes the equivalence between `MSO+L` definability and `MSOPlusLClosure`
(`arXiv:2002.09393`, Section 1), proves transitivity of `MSO+L` definability, and formalizes
Example 1.1 (singleton `L` vs. unary predicates) and Example 1.3 (definability of `langU` in
`MSO+P`).

## Main definitions

* `MSOPlusLFormula.shiftSO`: uniform shift of second-order variables.
* `MSOPlusUnaryFormula`, `MSOPlusUnaryDefinable`: `MSO` extended with unary letter predicates for a
  fixed `ω`-word (Example 1.1).

## Main results

* `msoPlusLDefinable_with_vars`: re-indexing an `MSO+L` definition to arbitrary injective variables.
* `msoPlusLDefinable_iff_closure`: `MSO+L` definability equals `MSOPlusLClosure`.
* `msoPlusLDefinable_trans`: transitivity of `MSO+L` definability.
* `msoPlusSingleton_iff_msoPlusUnary`: Example 1.1 (`ex:singleton`).
* `langU_definable_in_msoPlusP`, `msoPlusP_of_msoPlusLangU`: Example 1.3 (`ex:ultimately-periodic`).
-/

public section

namespace Papers.arxiv_2002_09393

open Cslib

/-! ### `MSO+L` definability equals `MSOPlusLClosure` (`main.tex:149-150`) -/

/-- Shift all second-order variables in an `MSOPlusLFormula α` by `+ k`. -/
def MSOPlusLFormula.shiftSO {α : Type} (k : ℕ) : MSOPlusLFormula α → MSOPlusLFormula α
  | .lt x y => .lt x y
  | .mem x X => .mem x (X + k)
  | .falsum => .falsum
  | .imp φ ψ => .imp (φ.shiftSO k) (ψ.shiftSO k)
  | .ex x φ => .ex x (φ.shiftSO k)
  | .exSet X φ => .exSet (X + k) (φ.shiftSO k)
  | .langPred Xs => .langPred (fun a ↦ Xs a + k)

private theorem MSOPlusLFormula.realize_shiftSO {α : Type} (L : ωLanguage α) (k : ℕ)
    (φ : MSOPlusLFormula α) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (φ.shiftSO k).Realize L v V ↔ φ.Realize L v (fun X ↦ V (X + k)) := by
  induction φ generalizing v V with
  | lt _ _ => simp [shiftSO]
  | mem _ _ => simp [shiftSO]
  | falsum => simp [shiftSO]
  | imp φ ψ ihφ ihψ =>
    simp only [shiftSO, realize_imp]
    exact imp_congr (ihφ v V) (ihψ v V)
  | ex x φ ih =>
    simp only [shiftSO, realize_ex]
    exact exists_congr fun a ↦ ih _ V
  | exSet X φ ih =>
    simp only [shiftSO, realize_exSet]
    refine exists_congr fun S ↦ ?_
    rw [ih]
    have hV : (fun Y ↦ Function.update V (X + k) S (Y + k)) =
        Function.update (fun Y ↦ V (Y + k)) X S := by
      funext Y
      by_cases hYX : Y = X
      · subst hYX; simp
      · have hne : Y + k ≠ X + k := by omega
        simp [Function.update_of_ne hYX, Function.update_of_ne hne]
    rw [hV]
  | langPred Xs =>
    simp [shiftSO]

private theorem MSOPlusLFormula.freeFOVars_shiftSO {α : Type} (k : ℕ) (φ : MSOPlusLFormula α) :
    (φ.shiftSO k).freeFOVars = φ.freeFOVars := by
  induction φ with
  | lt _ _ => simp [shiftSO]
  | mem _ _ => simp [shiftSO]
  | falsum => simp [shiftSO]
  | imp _ _ ih₁ ih₂ => simp [shiftSO, ih₁, ih₂]
  | ex _ _ ih => simp [shiftSO, ih]
  | exSet _ _ ih => simp [shiftSO, ih]
  | langPred _ => simp [shiftSO]

private theorem MSOPlusLFormula.freeSOVars_shiftSO {α : Type} [Fintype α] (k : ℕ)
    (φ : MSOPlusLFormula α) :
    (φ.shiftSO k).freeSOVars = φ.freeSOVars.image (· + k) := by
  induction φ with
  | lt _ _ => simp [shiftSO]
  | mem _ _ => simp [shiftSO]
  | falsum => simp [shiftSO]
  | imp _ _ ih₁ ih₂ => simp [shiftSO, ih₁, ih₂, Finset.image_union]
  | ex _ _ ih => simp [shiftSO, ih]
  | exSet X φ ih =>
    simp only [shiftSO, freeSOVars_exSet, ih]
    ext Z
    simp only [Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨hne, Y, hY, rfl⟩
      exact ⟨Y, ⟨fun h ↦ hne (by omega), hY⟩, rfl⟩
    · rintro ⟨Y, ⟨hne, hY⟩, rfl⟩
      exact ⟨by omega, Y, hY, rfl⟩
  | langPred Xs =>
    simp only [shiftSO, freeSOVars_langPred]
    ext Z
    simp

/-- Re-indexing lemma: any `MSO+L`-definable language can be defined on any chosen injective
second-order variable assignment `Zs : β → ℕ`. -/
theorem msoPlusLDefinable_with_vars {α β : Type} [Fintype α] [Fintype β] {L : ωLanguage α}
    {K : ωLanguage β} (hK : MSOPlusLDefinable L K) {Zs : β → ℕ} (hZs : Function.Injective Zs) :
    ∃ φ : MSOPlusLFormula α, φ.freeFOVars = ∅ ∧ φ.freeSOVars ⊆ Finset.univ.image Zs ∧
      ∀ u : ωSequence β, u ∈ K ↔ φ.Realize L (fun _ ↦ 0) (wordEnv Zs u) := by
  rw [msoPlusLDefinable_iff] at hK
  obtain ⟨φ, Ys, hYs, hfo, hso, hdef⟩ := hK
  let k := 1 + (Finset.univ.image Zs).sup id
  let eqv := Fintype.equivFin β
  let vars : Fin (Fintype.card β) → ℕ := fun i ↦ Ys (eqv.symm i) + k
  have hvars_inj : Function.Injective vars := fun a b h ↦
    eqv.symm.injective (hYs (by dsimp [vars] at h; omega))
  have hZlt : ∀ b : β, Zs b < k := fun b ↦ by
    have hle : Zs b ≤ (Finset.univ.image Zs).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image.2 ⟨b, Finset.mem_univ _, rfl⟩)
    omega
  let eqF : MSOPlusLFormula α :=
    .bigAnd (List.ofFn fun i : Fin (Fintype.card β) ↦
      .all 0 (.iff (.mem 0 (vars i)) (.mem 0 (Zs (eqv.symm i)))))
  let ψ : MSOPlusLFormula α :=
    .exSetList (List.ofFn vars) (.and eqF (φ.shiftSO k))
  refine ⟨ψ, ?_, ?_, ?_⟩
  · -- `ψ.freeFOVars = ∅`
    rw [MSOPlusLFormula.freeFOVars_exSetList, MSOPlusLFormula.freeFOVars_and,
      MSOPlusLFormula.freeFOVars_shiftSO, hfo, Finset.union_empty]
    ext w
    simp only [Finset.notMem_empty, iff_false]
    intro hw
    obtain ⟨f, hf, hwf⟩ := MSOPlusLFormula.freeFOVars_bigAnd _ w hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hf
    simp at hwf
  · -- `ψ.freeSOVars ⊆ image Zs`
    intro Z hZ
    rw [MSOPlusLFormula.freeSOVars_exSetList, MSOPlusLFormula.freeSOVars_and,
      Finset.mem_union] at hZ
    rcases hZ with ⟨heqF | hφs, hnotv⟩
    · obtain ⟨f, hf, hZf⟩ := MSOPlusLFormula.freeSOVars_bigAnd _ Z heqF
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hf
      simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_iff,
        MSOPlusLFormula.freeSOVars_mem, Finset.mem_union, Finset.mem_singleton] at hZf
      rcases hZf with rfl | rfl
      · exact False.elim (hnotv (List.mem_ofFn.2 ⟨i, rfl⟩))
      · exact Finset.mem_image.2 ⟨eqv.symm i, Finset.mem_univ _, rfl⟩
    · rw [MSOPlusLFormula.freeSOVars_shiftSO] at hφs
      obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 hφs
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 (hso hY)
      exact False.elim (hnotv (List.mem_ofFn.2 ⟨eqv b, by simp [vars]⟩))
  · -- Semantics
    intro u
    rw [hdef u]
    change φ.Realize L (fun _ ↦ 0) (wordEnv Ys u) ↔
      (MSOPlusLFormula.exSetList (List.ofFn vars) (.and eqF (φ.shiftSO k))).Realize L
        (fun _ ↦ 0) (wordEnv Zs u)
    rw [MSOPlusLFormula.realize_exSetList_ofFn L hvars_inj]
    constructor
    · intro hreal
      let F : Fin (Fintype.card β) → Set ℕ := fun i ↦ wordEnv Zs u (Zs (eqv.symm i))
      refine ⟨F, ?_⟩
      rw [MSOPlusLFormula.realize_and, MSOPlusLFormula.realize_shiftSO]
      constructor
      · simp only [eqF, MSOPlusLFormula.realize_bigAnd, List.mem_ofFn, forall_exists_index,
          forall_apply_eq_imp_iff, MSOPlusLFormula.realize_all, MSOPlusLFormula.realize_iff,
          MSOPlusLFormula.realize_mem, Function.update_self]
        intro i a
        rw [updateFin_apply_of_injective _ hvars_inj F i,
          updateFin_apply_of_notMem _ F (fun j ↦ by have := hZlt (eqv.symm i); dsimp [vars]; omega)]
      · refine (φ.realize_congr (fun _ _ ↦ rfl) (fun X hX ↦ ?_)).1 hreal
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 (hso hX)
        have hv : updateFin (wordEnv Zs u) vars F (Ys b + k) = F (eqv b) := by
          have := updateFin_apply_of_injective (wordEnv Zs u) hvars_inj F (eqv b)
          simpa [vars] using this
        rw [hv]
        ext p
        simp only [F, Equiv.symm_apply_apply]
        rw [mem_wordEnv_iff hYs, mem_wordEnv_iff hZs]
    · rintro ⟨F, hF⟩
      rw [MSOPlusLFormula.realize_and, MSOPlusLFormula.realize_shiftSO] at hF
      obtain ⟨heqF, hreal⟩ := hF
      simp only [eqF, MSOPlusLFormula.realize_bigAnd, List.mem_ofFn, forall_exists_index,
        forall_apply_eq_imp_iff, MSOPlusLFormula.realize_all, MSOPlusLFormula.realize_iff,
        MSOPlusLFormula.realize_mem, Function.update_self] at heqF
      refine (φ.realize_congr (fun _ _ ↦ rfl) (fun X hX ↦ ?_)).1 hreal
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 (hso hX)
      ext p
      have h1 := heqF (eqv b) p
      rw [updateFin_apply_of_injective _ hvars_inj F (eqv b),
        updateFin_apply_of_notMem _ F
          (fun j ↦ by have := hZlt (eqv.symm (eqv b)); dsimp [vars]; omega)] at h1
      have hv : updateFin (wordEnv Zs u) vars F (Ys b + k) = F (eqv b) := by
        have := updateFin_apply_of_injective (wordEnv Zs u) hvars_inj F (eqv b)
        simpa [vars] using this
      rw [hv, h1, Equiv.symm_apply_apply, mem_wordEnv_iff hZs, mem_wordEnv_iff hYs]

/-- Equivalence between `MSO+L` definability and membership in `MSOPlusLClosure L`
(`main.tex` Section 1, pp. 2). -/
theorem msoPlusLDefinable_iff_closure {α β : Type} [Fintype α] [Fintype β]
    (L : ωLanguage α) (K : ωLanguage β) :
    MSOPlusLDefinable L K ↔ MSOPlusLClosure L K := by
  constructor
  · exact msoPlusLClosure_of_msoPlusLDefinable
  · intro hC
    induction hC with
    | base =>
      rw [msoPlusLDefinable_iff]
      let eqv := Fintype.equivFin α
      let Ys : α → ℕ := fun a ↦ (eqv a).1
      have hYs : Function.Injective Ys := fun a b h ↦ eqv.injective (Fin.ext h)
      refine ⟨.langPred Ys, Ys, hYs, by simp, by simp, fun u ↦ ?_⟩
      simp only [MSOPlusLFormula.realize_langPred]
      constructor
      · intro hu; exact ⟨u, fun i a ↦ mem_wordEnv_iff hYs u a i, hu⟩
      · rintro ⟨w, hw, hwL⟩
        have heq : w = u := by
          ext i
          exact ((hw i (u i)).1 ((mem_wordEnv_iff hYs u (u i) i).2 rfl))
        rwa [← heq]
    | regular hreg =>
      have hm := msoDefinable_iff_isRegular.2 hreg
      rw [msoDefinable_iff] at hm
      obtain ⟨φ, Ys, hYs, hfo, hso, hdef⟩ := hm
      rw [msoPlusLDefinable_iff]
      refine ⟨φ.toMSOPlusL, Ys, hYs, ?_, ?_, fun u ↦ ?_⟩
      · rwa [MSOFormula.freeFOVars_toMSOPlusL]
      · rwa [MSOFormula.freeSOVars_toMSOPlusL]
      · rw [hdef u, MSOFormula.realize_toMSOPlusL]
    | compl _ ih =>
      rw [msoPlusLDefinable_iff] at ih ⊢
      obtain ⟨φ, Ys, hYs, hfo, hso, hdef⟩ := ih
      refine ⟨φ.not, Ys, hYs, by simp [hfo], by simpa using hso, fun u ↦ ?_⟩
      rw [ωLanguage.mem_compl, hdef u, MSOPlusLFormula.realize_not]
    | @sup γ _ K₁ K₂ _ _ ih₁ ih₂ =>
      let eqv := Fintype.equivFin γ
      let Zs : γ → ℕ := fun c ↦ (eqv c).1
      have hZs : Function.Injective Zs := fun a b h ↦ eqv.injective (Fin.ext h)
      obtain ⟨φ₁, hfo₁, hso₁, hdef₁⟩ := msoPlusLDefinable_with_vars ih₁ hZs
      obtain ⟨φ₂, hfo₂, hso₂, hdef₂⟩ := msoPlusLDefinable_with_vars ih₂ hZs
      rw [msoPlusLDefinable_iff]
      refine ⟨.or φ₁ φ₂, Zs, hZs, by simp [hfo₁, hfo₂],
        by rw [MSOPlusLFormula.freeSOVars_or]; exact Finset.union_subset hso₁ hso₂, fun u ↦ ?_⟩
      rw [ωLanguage.mem_sup, hdef₁ u, hdef₂ u, MSOPlusLFormula.realize_or]
    | @map γ δ _ _ f K _ ih =>
      let eqvγ := Fintype.equivFin γ
      let eqvδ := Fintype.equivFin δ
      let Zs : δ → ℕ := fun d ↦ 2 * (eqvδ d).1
      let Xs : γ → ℕ := fun c ↦ 1 + 2 * (eqvγ c).1
      have hZs : Function.Injective Zs := fun a b h ↦
        eqvδ.injective (Fin.ext (by dsimp [Zs] at h; omega))
      have hXs : Function.Injective Xs := fun a b h ↦
        eqvγ.injective (Fin.ext (by dsimp [Xs] at h; omega))
      obtain ⟨φ, hfo, hso, hdef⟩ := msoPlusLDefinable_with_vars ih hXs
      let kγ := Fintype.card γ
      let vars : Fin kγ → ℕ := fun i ↦ Xs (eqvγ.symm i)
      have hvars_inj : Function.Injective vars := fun a b h ↦
        eqvγ.symm.injective (hXs h)
      let partF : MSOPlusLFormula α :=
        .all 0 (.and
          (.bigOr (List.ofFn fun i : Fin kγ ↦ .mem 0 (vars i)))
          (.bigAnd (List.ofFn fun i : Fin kγ ↦
            .bigAnd (List.ofFn fun j : Fin kγ ↦
              if i = j then .top
              else .imp (.mem 0 (vars i)) (.not (.mem 0 (vars j)))))))
      let mapF : MSOPlusLFormula α :=
        .all 0 (.bigAnd (List.ofFn fun i : Fin kγ ↦
          .imp (.mem 0 (vars i)) (.mem 0 (Zs (f (eqvγ.symm i))))))
      let ψ : MSOPlusLFormula α := .exSetList (List.ofFn vars) (.and partF (.and mapF φ))
      rw [msoPlusLDefinable_iff]
      refine ⟨ψ, Zs, hZs, ?_, ?_, ?_⟩
      · -- `ψ.freeFOVars = ∅`
        rw [MSOPlusLFormula.freeFOVars_exSetList, MSOPlusLFormula.freeFOVars_and,
          MSOPlusLFormula.freeFOVars_and, hfo, Finset.union_empty]
        ext w
        simp only [Finset.mem_union, Finset.notMem_empty, iff_false, not_or]
        constructor
        · intro hw
          simp only [partF, MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_and,
            Finset.mem_erase, Finset.mem_union] at hw
          rcases hw with ⟨h0, hor | hand⟩
          · obtain ⟨g, hg, hwg⟩ := MSOPlusLFormula.freeFOVars_bigOr _ w hor
            obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hg
            simp only [MSOPlusLFormula.freeFOVars_mem, Finset.mem_singleton] at hwg
            exact h0 hwg
          · obtain ⟨g, hg, hwg⟩ := MSOPlusLFormula.freeFOVars_bigAnd _ w hand
            obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hg
            obtain ⟨g', hg', hwg'⟩ := MSOPlusLFormula.freeFOVars_bigAnd _ w hwg
            obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hg'
            split_ifs at hwg'
            · simp at hwg'
            · simp only [MSOPlusLFormula.freeFOVars_imp, MSOPlusLFormula.freeFOVars_mem,
                MSOPlusLFormula.freeFOVars_not, Finset.union_idempotent,
                Finset.mem_singleton] at hwg'
              exact h0 hwg'
        · intro hw
          simp only [mapF, MSOPlusLFormula.freeFOVars_all, Finset.mem_erase] at hw
          obtain ⟨g, hg, hwg⟩ := MSOPlusLFormula.freeFOVars_bigAnd _ w hw.2
          obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hg
          simp only [MSOPlusLFormula.freeFOVars_imp, MSOPlusLFormula.freeFOVars_mem,
            Finset.union_idempotent, Finset.mem_singleton] at hwg
          exact hw.1 hwg
      · -- `ψ.freeSOVars ⊆ image Zs`
        intro Z hZ
        rw [MSOPlusLFormula.freeSOVars_exSetList, MSOPlusLFormula.freeSOVars_and,
          MSOPlusLFormula.freeSOVars_and, Finset.mem_union, Finset.mem_union] at hZ
        rcases hZ with ⟨hP | hM | hφ, hnotv⟩
        · simp only [partF, MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_and,
            Finset.mem_union] at hP
          rcases hP with hor | hand
          · obtain ⟨g, hg, hZg⟩ := MSOPlusLFormula.freeSOVars_bigOr _ Z hor
            obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hg
            simp only [MSOPlusLFormula.freeSOVars_mem, Finset.mem_singleton] at hZg; subst hZg
            exact False.elim (hnotv (List.mem_ofFn.2 ⟨i, rfl⟩))
          · obtain ⟨g, hg, hZg⟩ := MSOPlusLFormula.freeSOVars_bigAnd _ Z hand
            obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hg
            obtain ⟨g', hg', hZg'⟩ := MSOPlusLFormula.freeSOVars_bigAnd _ Z hZg
            obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hg'
            split_ifs at hZg'
            · simp at hZg'
            · simp only [MSOPlusLFormula.freeSOVars_imp, MSOPlusLFormula.freeSOVars_mem,
                MSOPlusLFormula.freeSOVars_not, Finset.mem_union, Finset.mem_singleton] at hZg'
              rcases hZg' with rfl | rfl
              · exact False.elim (hnotv (List.mem_ofFn.2 ⟨i, rfl⟩))
              · exact False.elim (hnotv (List.mem_ofFn.2 ⟨j, rfl⟩))
        · simp only [mapF, MSOPlusLFormula.freeSOVars_all] at hM
          obtain ⟨g, hg, hZg⟩ := MSOPlusLFormula.freeSOVars_bigAnd _ Z hM
          obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hg
          simp only [MSOPlusLFormula.freeSOVars_imp, MSOPlusLFormula.freeSOVars_mem,
            Finset.mem_union, Finset.mem_singleton] at hZg
          rcases hZg with rfl | rfl
          · exact False.elim (hnotv (List.mem_ofFn.2 ⟨i, rfl⟩))
          · exact Finset.mem_image.2 ⟨f (eqvγ.symm i), Finset.mem_univ _, rfl⟩
        · obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 (hso hφ)
          exact False.elim (hnotv (List.mem_ofFn.2 ⟨eqvγ c, by simp [vars]⟩))
      · -- Semantics
        intro v
        rw [mem_omegaMap_iff]
        change (∃ u ∈ K, u.map f = v) ↔
          (MSOPlusLFormula.exSetList (List.ofFn vars) (.and partF (.and mapF φ))).Realize L
            (fun _ ↦ 0) (wordEnv Zs v)
        rw [MSOPlusLFormula.realize_exSetList_ofFn L hvars_inj]
        have hV_X : ∀ (F : Fin kγ → Set ℕ) (i : Fin kγ),
            updateFin (wordEnv Zs v) vars F (vars i) = F i := fun F i ↦
          updateFin_apply_of_injective _ hvars_inj F i
        have hV_Z : ∀ (F : Fin kγ → Set ℕ) (d : δ),
            updateFin (wordEnv Zs v) vars F (Zs d) = wordEnv Zs v (Zs d) := fun F d ↦
          updateFin_apply_of_notMem _ F (fun i ↦ by dsimp [vars, Xs, Zs]; omega)
        constructor
        · rintro ⟨u, huK, rfl⟩
          let F : Fin kγ → Set ℕ := fun i ↦ wordEnv Xs u (Xs (eqvγ.symm i))
          refine ⟨F, ?_⟩
          rw [MSOPlusLFormula.realize_and, MSOPlusLFormula.realize_and]
          refine ⟨?_, ?_, ?_⟩
          · simp only [partF, MSOPlusLFormula.realize_all, MSOPlusLFormula.realize_and,
              MSOPlusLFormula.realize_bigOr, MSOPlusLFormula.realize_bigAnd, List.mem_ofFn,
              exists_exists_eq_and, forall_exists_index, forall_apply_eq_imp_iff,
              MSOPlusLFormula.realize_mem, Function.update_self, hV_X]
            intro p
            refine ⟨⟨eqvγ (u p), by simp [F, mem_wordEnv_iff hXs]⟩, fun i j ↦ ?_⟩
            split_ifs with hij
            · simp
            · simp only [MSOPlusLFormula.realize_imp, MSOPlusLFormula.realize_mem,
                MSOPlusLFormula.realize_not, Function.update_self, hV_X, F,
                mem_wordEnv_iff hXs]
              intro hi hj
              exact hij (eqvγ.symm.injective (hi.symm.trans hj))
          · simp only [mapF, MSOPlusLFormula.realize_all, MSOPlusLFormula.realize_bigAnd,
              List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
              MSOPlusLFormula.realize_imp, MSOPlusLFormula.realize_mem, Function.update_self,
              hV_X, hV_Z, F, mem_wordEnv_iff hXs, mem_wordEnv_iff hZs, ωSequence.get_map]
            intro p i hi; rw [hi]
          · refine (φ.realize_congr (fun _ _ ↦ rfl) (fun X hX ↦ ?_)).2 ((hdef u).1 huK)
            obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 (hso hX)
            have := hV_X F (eqvγ c)
            simpa [vars, F] using this
        · rintro ⟨F, hF⟩
          rw [MSOPlusLFormula.realize_and, MSOPlusLFormula.realize_and] at hF
          obtain ⟨hpart, hmapF, hφ⟩ := hF
          simp only [partF, MSOPlusLFormula.realize_all, MSOPlusLFormula.realize_and,
            MSOPlusLFormula.realize_bigOr, MSOPlusLFormula.realize_bigAnd, List.mem_ofFn,
            exists_exists_eq_and, forall_exists_index, forall_apply_eq_imp_iff,
            MSOPlusLFormula.realize_mem, Function.update_self, hV_X] at hpart
          have hu_ex : ∀ p, ∃ i : Fin kγ, p ∈ F i := fun p ↦ (hpart p).1
          have hu_uniq : ∀ p (i j : Fin kγ), p ∈ F i → p ∈ F j → i = j := by
            intro p i j hi hj
            by_contra hne
            have h1 := (hpart p).2 i j
            simp only [hne, ↓reduceIte, MSOPlusLFormula.realize_imp, MSOPlusLFormula.realize_mem,
              MSOPlusLFormula.realize_not, Function.update_self, hV_X] at h1
            exact h1 hi hj
          let u : ωSequence γ := ωSequence.mk fun p ↦ eqvγ.symm (Classical.choose (hu_ex p))
          have hu_mem : ∀ p i, p ∈ F i ↔ u p = eqvγ.symm i := fun p i ↦ by
            have hch := Classical.choose_spec (hu_ex p)
            constructor
            · intro hi; simp [u, hu_uniq p _ i hch hi]
            · intro heq; rwa [← eqvγ.symm.injective heq]
          refine ⟨u, (hdef u).2 ?_, ?_⟩
          · refine (φ.realize_congr (fun _ _ ↦ rfl) (fun X hX ↦ ?_)).1 hφ
            obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 (hso hX)
            have hv := hV_X F (eqvγ c)
            simp only [vars, Equiv.symm_apply_apply] at hv
            rw [hv]
            ext p
            rw [hu_mem p (eqvγ c), Equiv.symm_apply_apply, mem_wordEnv_iff hXs]
          · simp only [mapF, MSOPlusLFormula.realize_all, MSOPlusLFormula.realize_bigAnd,
              List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
              MSOPlusLFormula.realize_imp, MSOPlusLFormula.realize_mem, Function.update_self,
              hV_X, hV_Z, mem_wordEnv_iff hZs] at hmapF
            ext p
            rw [ωSequence.get_map]
            have hch := Classical.choose_spec (hu_ex p)
            exact (hmapF p (Classical.choose (hu_ex p)) hch).symm
    | @preimage γ δ _ _ f K _ ih =>
      classical
      let eqvγ := Fintype.equivFin γ
      let eqvδ := Fintype.equivFin δ
      let Zs : γ → ℕ := fun c ↦ 2 * (eqvγ c).1
      let Ys : δ → ℕ := fun d ↦ 1 + 2 * (eqvδ d).1
      have hZs : Function.Injective Zs := fun a b h ↦
        eqvγ.injective (Fin.ext (by dsimp [Zs] at h; omega))
      have hYs : Function.Injective Ys := fun a b h ↦
        eqvδ.injective (Fin.ext (by dsimp [Ys] at h; omega))
      obtain ⟨φ, hfo, hso, hdef⟩ := msoPlusLDefinable_with_vars ih hYs
      let kδ := Fintype.card δ
      let kγ := Fintype.card γ
      let vars : Fin kδ → ℕ := fun j ↦ Ys (eqvδ.symm j)
      have hvars_inj : Function.Injective vars := fun a b h ↦
        eqvδ.symm.injective (hYs h)
      let relF : MSOPlusLFormula α :=
        .all 0 (.bigAnd (List.ofFn fun j : Fin kδ ↦
          .iff (.mem 0 (vars j))
            (.bigOr (List.ofFn fun i : Fin kγ ↦
              if f (eqvγ.symm i) = eqvδ.symm j then .mem 0 (Zs (eqvγ.symm i)) else .falsum))))
      let ψ : MSOPlusLFormula α := .exSetList (List.ofFn vars) (.and relF φ)
      rw [msoPlusLDefinable_iff]
      refine ⟨ψ, Zs, hZs, ?_, ?_, ?_⟩
      · rw [MSOPlusLFormula.freeFOVars_exSetList, MSOPlusLFormula.freeFOVars_and, hfo,
          Finset.union_empty]
        ext w
        simp only [relF, MSOPlusLFormula.freeFOVars_all, Finset.mem_erase, Finset.notMem_empty,
          iff_false]
        rintro ⟨h0, hbig⟩
        obtain ⟨g, hg, hwg⟩ := MSOPlusLFormula.freeFOVars_bigAnd _ w hbig
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hg
        simp only [MSOPlusLFormula.freeFOVars_iff, MSOPlusLFormula.freeFOVars_mem,
          Finset.mem_union, Finset.mem_singleton] at hwg
        rcases hwg with rfl | hor
        · exact h0 rfl
        · obtain ⟨g', hg', hwg'⟩ := MSOPlusLFormula.freeFOVars_bigOr _ w hor
          obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hg'
          split_ifs at hwg'
          · simp only [MSOPlusLFormula.freeFOVars_mem, Finset.mem_singleton] at hwg'; exact h0 hwg'
          · simp at hwg'
      · intro Z hZ
        rw [MSOPlusLFormula.freeSOVars_exSetList, MSOPlusLFormula.freeSOVars_and,
          Finset.mem_union] at hZ
        rcases hZ with ⟨hrel | hφ, hnotv⟩
        · simp only [relF, MSOPlusLFormula.freeSOVars_all] at hrel
          obtain ⟨g, hg, hZg⟩ := MSOPlusLFormula.freeSOVars_bigAnd _ Z hrel
          obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hg
          simp only [MSOPlusLFormula.freeSOVars_iff, MSOPlusLFormula.freeSOVars_mem,
            Finset.mem_union, Finset.mem_singleton] at hZg
          rcases hZg with rfl | hor
          · exact False.elim (hnotv (List.mem_ofFn.2 ⟨j, rfl⟩))
          · obtain ⟨g', hg', hZg'⟩ := MSOPlusLFormula.freeSOVars_bigOr _ Z hor
            obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hg'
            split_ifs at hZg'
            · simp only [MSOPlusLFormula.freeSOVars_mem, Finset.mem_singleton] at hZg'; subst hZg'
              exact Finset.mem_image.2 ⟨eqvγ.symm i, Finset.mem_univ _, rfl⟩
            · simp at hZg'
        · obtain ⟨d, _, rfl⟩ := Finset.mem_image.1 (hso hφ)
          exact False.elim (hnotv (List.mem_ofFn.2 ⟨eqvδ d, by simp [vars]⟩))
      · intro u
        rw [mem_omegaPreimage, hdef (u.map f)]
        change φ.Realize L (fun _ ↦ 0) (wordEnv Ys (u.map f)) ↔
          (MSOPlusLFormula.exSetList (List.ofFn vars) (.and relF φ)).Realize L
            (fun _ ↦ 0) (wordEnv Zs u)
        rw [MSOPlusLFormula.realize_exSetList_ofFn L hvars_inj]
        have hV_Y : ∀ (F : Fin kδ → Set ℕ) (j : Fin kδ),
            updateFin (wordEnv Zs u) vars F (vars j) = F j := fun F j ↦
          updateFin_apply_of_injective _ hvars_inj F j
        have hV_Z : ∀ (F : Fin kδ → Set ℕ) (c : γ),
            updateFin (wordEnv Zs u) vars F (Zs c) = wordEnv Zs u (Zs c) := fun F c ↦
          updateFin_apply_of_notMem _ F (fun j ↦ by dsimp [vars, Ys, Zs]; omega)
        have hrel_iff : ∀ (F : Fin kδ → Set ℕ),
            relF.Realize L (fun _ ↦ 0) (updateFin (wordEnv Zs u) vars F) ↔
              ∀ j : Fin kδ, F j = wordEnv Ys (u.map f) (Ys (eqvδ.symm j)) := fun F ↦ by
          simp only [relF, MSOPlusLFormula.realize_all, MSOPlusLFormula.realize_bigAnd,
            List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
            MSOPlusLFormula.realize_iff, MSOPlusLFormula.realize_mem,
            MSOPlusLFormula.realize_bigOr, exists_exists_eq_and, Function.update_self, hV_Y]
          constructor
          · intro h j
            ext p
            rw [h p j, mem_wordEnv_iff hYs, ωSequence.get_map]
            constructor
            · rintro ⟨i, hi⟩
              split_ifs at hi with hfi
              · simp only [MSOPlusLFormula.realize_mem, Function.update_self, hV_Z,
                  mem_wordEnv_iff hZs] at hi
                rw [hi, hfi]
              · simp at hi
            · intro hfu
              refine ⟨eqvγ (u p), ?_⟩
              simp only [Equiv.symm_apply_apply, hfu, ↓reduceIte, MSOPlusLFormula.realize_mem,
                Function.update_self, hV_Z, mem_wordEnv_iff hZs]
          · intro h p j
            rw [h j, mem_wordEnv_iff hYs, ωSequence.get_map]
            constructor
            · intro hfu
              refine ⟨eqvγ (u p), ?_⟩
              simp only [Equiv.symm_apply_apply, hfu, ↓reduceIte, MSOPlusLFormula.realize_mem,
                Function.update_self, hV_Z, mem_wordEnv_iff hZs]
            · rintro ⟨i, hi⟩
              split_ifs at hi with hfi
              · simp only [MSOPlusLFormula.realize_mem, Function.update_self, hV_Z,
                  mem_wordEnv_iff hZs] at hi
                rw [hi, hfi]
              · simp at hi
        constructor
        · intro hreal
          let F : Fin kδ → Set ℕ := fun j ↦ wordEnv Ys (u.map f) (Ys (eqvδ.symm j))
          refine ⟨F, ?_⟩
          rw [MSOPlusLFormula.realize_and, hrel_iff F]
          refine ⟨fun _ ↦ rfl, (φ.realize_congr (fun _ _ ↦ rfl) (fun X hX ↦ ?_)).1 hreal⟩
          obtain ⟨d, _, rfl⟩ := Finset.mem_image.1 (hso hX)
          have := hV_Y F (eqvδ d)
          simpa [vars, F] using this.symm
        · rintro ⟨F, hF⟩
          rw [MSOPlusLFormula.realize_and, hrel_iff F] at hF
          obtain ⟨hFeq, hreal⟩ := hF
          refine (φ.realize_congr (fun _ _ ↦ rfl) (fun X hX ↦ ?_)).1 hreal
          obtain ⟨d, _, rfl⟩ := Finset.mem_image.1 (hso hX)
          have := hV_Y F (eqvδ d)
          simp only [vars, Equiv.symm_apply_apply] at this
          rw [this, hFeq (eqvδ d), Equiv.symm_apply_apply]

/-- Transitivity of `MSO+L` definability: if `M` is `MSO+L`-definable and `K` is `MSO+M`-definable,
then `K` is `MSO+L`-definable. -/
theorem msoPlusLDefinable_trans {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    {L : ωLanguage α} {M : ωLanguage β} {K : ωLanguage γ}
    (hM : MSOPlusLDefinable L M) (hK : MSOPlusLDefinable M K) :
    MSOPlusLDefinable L K := by
  rw [msoPlusLDefinable_iff_closure] at hM hK ⊢
  induction hK with
  | base => exact hM
  | regular h => exact .regular h
  | compl _ ih => exact .compl ih
  | sup _ _ ih₁ ih₂ => exact .sup ih₁ ih₂
  | map f _ ih => exact .map f ih
  | preimage f _ ih => exact .preimage f ih

/-! ### Example 1.1 (`ex:singleton`): singleton `L = {w}` vs. `MSO` with unary predicates -/

/-- `MSO` over `(ω, <)` extended with unary predicates `P_a(x)` for a fixed `ω`-word over `α`
(`main.tex` Example 1.1). -/
inductive MSOPlusUnaryFormula (α : Type) : Type where
  | lt (x y : ℕ)
  | mem (x X : ℕ)
  | pred (a : α) (x : ℕ)
  | falsum
  | imp (φ ψ : MSOPlusUnaryFormula α)
  | ex (x : ℕ) (φ : MSOPlusUnaryFormula α)
  | exSet (X : ℕ) (φ : MSOPlusUnaryFormula α)

/-- Semantics of `MSOPlusUnaryFormula α` relative to a fixed `ω`-word `w : ωSequence α`. -/
def MSOPlusUnaryFormula.Realize {α : Type} (w : ωSequence α) :
    MSOPlusUnaryFormula α → (ℕ → ℕ) → (ℕ → Set ℕ) → Prop
  | .lt x y, v, _ => v x < v y
  | .mem x X, v, V => v x ∈ V X
  | .pred a x, v, _ => w (v x) = a
  | .falsum, _, _ => False
  | .imp φ ψ, v, V => φ.Realize w v V → ψ.Realize w v V
  | .ex x φ, v, V => ∃ n : ℕ, φ.Realize w (Function.update v x n) V
  | .exSet X φ, v, V => ∃ S : Set ℕ, φ.Realize w v (Function.update V X S)

/-- Free first-order variables of an `MSOPlusUnaryFormula`. -/
def MSOPlusUnaryFormula.freeFOVars {α : Type} : MSOPlusUnaryFormula α → Finset ℕ
  | .lt x y => {x, y}
  | .mem x _ => {x}
  | .pred _ x => {x}
  | .falsum => ∅
  | .imp φ ψ => φ.freeFOVars ∪ ψ.freeFOVars
  | .ex x φ => φ.freeFOVars.erase x
  | .exSet _ φ => φ.freeFOVars

/-- Free second-order variables of an `MSOPlusUnaryFormula`. -/
def MSOPlusUnaryFormula.freeSOVars {α : Type} : MSOPlusUnaryFormula α → Finset ℕ
  | .lt _ _ => ∅
  | .mem _ X => {X}
  | .pred _ _ => ∅
  | .falsum => ∅
  | .imp φ ψ => φ.freeSOVars ∪ ψ.freeSOVars
  | .ex _ φ => φ.freeSOVars
  | .exSet X φ => φ.freeSOVars.erase X

/-- An `ω`-language `K` is definable in `MSO` extended with unary predicates `P_a` for `w`. -/
def MSOPlusUnaryDefinable {α β : Type} [Fintype β]
    (w : ωSequence α) (K : ωLanguage β) : Prop :=
  ∃ (φ : MSOPlusUnaryFormula α) (Ys : β → ℕ), Function.Injective Ys ∧
    φ.freeFOVars = ∅ ∧ φ.freeSOVars ⊆ Finset.univ.image Ys ∧
    ∀ u : ωSequence β, u ∈ K ↔ φ.Realize w (fun _ ↦ 0) (wordEnv Ys u)

private def unaryNot {α : Type} (φ : MSOPlusUnaryFormula α) : MSOPlusUnaryFormula α :=
  .imp φ .falsum
private def unaryTop {α : Type} : MSOPlusUnaryFormula α := unaryNot .falsum
private def unaryAnd {α : Type} (φ ψ : MSOPlusUnaryFormula α) : MSOPlusUnaryFormula α :=
  unaryNot (.imp φ (unaryNot ψ))
private def unaryIff {α : Type} (φ ψ : MSOPlusUnaryFormula α) : MSOPlusUnaryFormula α :=
  unaryAnd (.imp φ ψ) (.imp ψ φ)
private def unaryAll {α : Type} (x : ℕ) (φ : MSOPlusUnaryFormula α) : MSOPlusUnaryFormula α :=
  unaryNot (.ex x (unaryNot φ))
private def unaryBigAnd {α : Type} : List (MSOPlusUnaryFormula α) → MSOPlusUnaryFormula α
  | [] => unaryTop
  | φ :: rest => unaryAnd φ (unaryBigAnd rest)

private noncomputable def plusSingletonToUnary {α : Type} [Fintype α] :
    MSOPlusLFormula α → MSOPlusUnaryFormula α
  | .lt x y => .lt (2 * x) (2 * y)
  | .mem x X => .mem (2 * x) X
  | .falsum => .falsum
  | .imp φ ψ => .imp (plusSingletonToUnary φ) (plusSingletonToUnary ψ)
  | .ex x φ => .ex (2 * x) (plusSingletonToUnary φ)
  | .exSet X φ => .exSet X (plusSingletonToUnary φ)
  | .langPred Xs =>
      unaryAll 1 (unaryBigAnd (List.ofFn fun i : Fin (Fintype.card α) ↦
        let a := (Fintype.equivFin α).symm i
        unaryIff (.mem 1 (Xs a)) (.pred a 1)))

private noncomputable def unaryToPlusSingleton {α : Type} [Fintype α] :
    MSOPlusUnaryFormula α → MSOPlusLFormula α
  | .lt x y => .lt x y
  | .mem x X => .mem x (2 * X)
  | .pred a x => .mem x (1 + 2 * (Fintype.equivFin α a).1)
  | .falsum => .falsum
  | .imp φ ψ => .imp (unaryToPlusSingleton φ) (unaryToPlusSingleton ψ)
  | .ex x φ => .ex x (unaryToPlusSingleton φ)
  | .exSet X φ => .exSet (2 * X) (unaryToPlusSingleton φ)

/-- Example 1.1 (`ex:singleton`, `main.tex:154-160`): for a singleton `ω`-language `L = {w}`,
`MSO+L` has the exact same expressive power as `MSO` extended with unary predicates
`P_a = {n | w n = a}`. -/
theorem msoPlusSingleton_iff_msoPlusUnary {α β : Type} [Fintype α] [Fintype β]
    (w : ωSequence α) (K : ωLanguage β) :
    MSOPlusLDefinable (ωLanguage.ofSet {w}) K ↔ MSOPlusUnaryDefinable w K := by
  have hreal_and : ∀ (φ ψ : MSOPlusUnaryFormula α) (v : ℕ → ℕ) (V : ℕ → Set ℕ),
      (unaryAnd φ ψ).Realize w v V ↔ φ.Realize w v V ∧ ψ.Realize w v V := fun φ ψ v V ↦ by
    simp only [unaryAnd, unaryNot, MSOPlusUnaryFormula.Realize]; tauto
  have hreal_iff : ∀ (φ ψ : MSOPlusUnaryFormula α) (v : ℕ → ℕ) (V : ℕ → Set ℕ),
      (unaryIff φ ψ).Realize w v V ↔ (φ.Realize w v V ↔ ψ.Realize w v V) := fun φ ψ v V ↦ by
    simp only [unaryIff, hreal_and, MSOPlusUnaryFormula.Realize]; tauto
  have hreal_all : ∀ (x : ℕ) (φ : MSOPlusUnaryFormula α) (v : ℕ → ℕ) (V : ℕ → Set ℕ),
      (unaryAll x φ).Realize w v V ↔ ∀ n, φ.Realize w (Function.update v x n) V := fun x φ v V ↦ by
    simp only [unaryAll, unaryNot, MSOPlusUnaryFormula.Realize]
    exact ⟨fun h n ↦ by by_contra hn; exact h ⟨n, hn⟩, fun h ⟨n, hn⟩ ↦ hn (h n)⟩
  have hreal_bigAnd : ∀ (fs : List (MSOPlusUnaryFormula α)) (v : ℕ → ℕ) (V : ℕ → Set ℕ),
      (unaryBigAnd fs).Realize w v V ↔ ∀ φ ∈ fs, φ.Realize w v V := by
    intro fs v V
    induction fs with
    | nil => simp [unaryBigAnd, unaryTop, unaryNot, MSOPlusUnaryFormula.Realize]
    | cons φ rest ih => simp [unaryBigAnd, hreal_and, ih]
  have hfo_bigAnd : ∀ (fs : List (MSOPlusUnaryFormula α)) x,
      x ∈ (unaryBigAnd fs).freeFOVars → ∃ φ ∈ fs, x ∈ φ.freeFOVars := by
    intro fs
    induction fs with
    | nil => simp [unaryBigAnd, unaryTop, unaryNot, MSOPlusUnaryFormula.freeFOVars]
    | cons φ rest ih =>
      intro x hx
      simp only [unaryBigAnd, unaryAnd, unaryNot, MSOPlusUnaryFormula.freeFOVars,
        Finset.union_empty, Finset.mem_union] at hx
      rcases hx with h | h
      · exact ⟨φ, List.mem_cons_self, h⟩
      · obtain ⟨ψ, hψ, hxψ⟩ := ih x h; exact ⟨ψ, List.mem_cons_of_mem _ hψ, hxψ⟩
  have hso_bigAnd : ∀ (fs : List (MSOPlusUnaryFormula α)) X,
      X ∈ (unaryBigAnd fs).freeSOVars → ∃ φ ∈ fs, X ∈ φ.freeSOVars := by
    intro fs
    induction fs with
    | nil => simp [unaryBigAnd, unaryTop, unaryNot, MSOPlusUnaryFormula.freeSOVars]
    | cons φ rest ih =>
      intro X hX
      simp only [unaryBigAnd, unaryAnd, unaryNot, MSOPlusUnaryFormula.freeSOVars,
        Finset.union_empty, Finset.mem_union] at hX
      rcases hX with h | h
      · exact ⟨φ, List.mem_cons_self, h⟩
      · obtain ⟨ψ, hψ, hXψ⟩ := ih X h; exact ⟨ψ, List.mem_cons_of_mem _ hψ, hXψ⟩
  constructor
  · intro hK
    rw [msoPlusLDefinable_iff] at hK
    obtain ⟨φ, Ys, hYs, hfo, hso, hdef⟩ := hK
    have hreal : ∀ (ψ : MSOPlusLFormula α) (v : ℕ → ℕ) (V : ℕ → Set ℕ),
        (plusSingletonToUnary ψ).Realize w v V ↔ ψ.Realize (ωLanguage.ofSet {w})
          (fun x ↦ v (2 * x)) V := by
      intro ψ
      induction ψ with
      | lt _ _ => intro _ _; simp [plusSingletonToUnary, MSOPlusUnaryFormula.Realize]
      | mem _ _ => intro _ _; simp [plusSingletonToUnary, MSOPlusUnaryFormula.Realize]
      | falsum => intro _ _; simp [plusSingletonToUnary, MSOPlusUnaryFormula.Realize]
      | imp _ _ ih₁ ih₂ =>
        intro v V
        simp only [plusSingletonToUnary, MSOPlusUnaryFormula.Realize, MSOPlusLFormula.realize_imp]
        exact imp_congr (ih₁ v V) (ih₂ v V)
      | ex x ψ ih =>
        intro v V
        simp only [plusSingletonToUnary, MSOPlusUnaryFormula.Realize, MSOPlusLFormula.realize_ex]
        refine exists_congr fun n ↦ ?_
        rw [ih]
        have hv : (fun y ↦ Function.update v (2 * x) n (2 * y)) =
            Function.update (fun y ↦ v (2 * y)) x n := by
          funext y
          by_cases hyx : y = x
          · subst hyx; simp
          · simp [Function.update_of_ne hyx, Function.update_of_ne (by omega : 2 * y ≠ 2 * x)]
        rw [hv]
      | exSet X ψ ih =>
        intro v V
        simp only [plusSingletonToUnary, MSOPlusUnaryFormula.Realize, MSOPlusLFormula.realize_exSet]
        exact exists_congr fun S ↦ ih v _
      | langPred Xs =>
        intro v V
        simp only [plusSingletonToUnary, hreal_all, hreal_bigAnd, List.mem_ofFn,
          forall_exists_index, forall_apply_eq_imp_iff, hreal_iff, MSOPlusUnaryFormula.Realize,
          Function.update_self, MSOPlusLFormula.realize_langPred, ωLanguage.mem_def,
          Set.mem_singleton_iff]
        constructor
        · intro h
          refine ⟨w, fun n a ↦ ?_, rfl⟩
          simpa using h n (Fintype.equivFin α a)
        · rintro ⟨w', hw', rfl⟩ n i
          exact hw' n ((Fintype.equivFin α).symm i)
    have hfo_sub : ∀ (ψ : MSOPlusLFormula α),
        (plusSingletonToUnary ψ).freeFOVars ⊆ ψ.freeFOVars.image (2 * ·) := by
      intro ψ
      induction ψ with
      | lt x y =>
        intro z hz
        simp only [plusSingletonToUnary, MSOPlusUnaryFormula.freeFOVars,
          MSOPlusLFormula.freeFOVars_lt, Finset.image_insert, Finset.image_singleton,
          Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        exact hz
      | mem x X =>
        intro z hz
        simp only [plusSingletonToUnary, MSOPlusUnaryFormula.freeFOVars,
          MSOPlusLFormula.freeFOVars_mem, Finset.image_singleton, Finset.mem_singleton] at hz ⊢
        exact hz
      | falsum => simp [plusSingletonToUnary, MSOPlusUnaryFormula.freeFOVars]
      | imp ψ₁ ψ₂ ih₁ ih₂ =>
        intro z hz
        simp only [plusSingletonToUnary, MSOPlusUnaryFormula.freeFOVars, Finset.mem_union] at hz
        rw [MSOPlusLFormula.freeFOVars_imp, Finset.image_union, Finset.mem_union]
        rcases hz with h | h
        · exact Or.inl (ih₁ h)
        · exact Or.inr (ih₂ h)
      | ex x ψ ih =>
        intro z hz
        simp only [plusSingletonToUnary, MSOPlusUnaryFormula.freeFOVars, Finset.mem_erase] at hz
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (ih hz.2)
        rw [MSOPlusLFormula.freeFOVars_ex]
        exact Finset.mem_image.2 ⟨a, Finset.mem_erase.2 ⟨fun h ↦ hz.1 (by omega), ha⟩, rfl⟩
      | exSet X ψ ih => simpa [plusSingletonToUnary, MSOPlusUnaryFormula.freeFOVars] using ih
      | langPred Xs =>
        intro z hz
        simp only [plusSingletonToUnary, unaryAll, unaryNot, MSOPlusUnaryFormula.freeFOVars,
          Finset.union_empty, Finset.mem_erase] at hz
        obtain ⟨g, hg, hzg⟩ := hfo_bigAnd _ z hz.2
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hg
        simp only [unaryIff, unaryAnd, unaryNot, MSOPlusUnaryFormula.freeFOVars,
          Finset.union_empty, Finset.union_idempotent, Finset.mem_singleton] at hzg
        exact False.elim (hz.1 hzg)
    have hso_sub : ∀ (ψ : MSOPlusLFormula α),
        (plusSingletonToUnary ψ).freeSOVars ⊆ ψ.freeSOVars := by
      intro ψ
      induction ψ with
      | lt _ _ => simp [plusSingletonToUnary, MSOPlusUnaryFormula.freeSOVars]
      | mem _ _ => simp [plusSingletonToUnary, MSOPlusUnaryFormula.freeSOVars]
      | falsum => simp [plusSingletonToUnary, MSOPlusUnaryFormula.freeSOVars]
      | imp _ _ ih₁ ih₂ =>
        intro Z hZ
        simp only [plusSingletonToUnary, MSOPlusUnaryFormula.freeSOVars, Finset.mem_union] at hZ
        rw [MSOPlusLFormula.freeSOVars_imp, Finset.mem_union]
        rcases hZ with h | h
        · exact Or.inl (ih₁ h)
        · exact Or.inr (ih₂ h)
      | ex _ _ ih => simpa [plusSingletonToUnary, MSOPlusUnaryFormula.freeSOVars] using ih
      | exSet X ψ ih =>
        intro Z hZ
        simp only [plusSingletonToUnary, MSOPlusUnaryFormula.freeSOVars, Finset.mem_erase] at hZ
        rw [MSOPlusLFormula.freeSOVars_exSet]
        exact Finset.mem_erase.2 ⟨hZ.1, ih hZ.2⟩
      | langPred Xs =>
        intro Z hZ
        simp only [plusSingletonToUnary, unaryAll, unaryNot, MSOPlusUnaryFormula.freeSOVars,
          Finset.union_empty] at hZ
        obtain ⟨g, hg, hZg⟩ := hso_bigAnd _ Z hZ
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hg
        simp only [unaryIff, unaryAnd, unaryNot, MSOPlusUnaryFormula.freeSOVars,
          Finset.union_empty, Finset.empty_union, Finset.union_idempotent,
          Finset.mem_singleton] at hZg
        subst hZg
        rw [MSOPlusLFormula.freeSOVars_langPred]
        exact Finset.mem_image.2 ⟨(Fintype.equivFin α).symm i, Finset.mem_univ _, rfl⟩
    refine ⟨plusSingletonToUnary φ, Ys, hYs, ?_, Finset.Subset.trans (hso_sub φ) hso, fun u ↦ ?_⟩
    · have h := hfo_sub φ
      rw [hfo, Finset.image_empty] at h
      exact Finset.subset_empty.1 h
    · rw [hdef u, hreal φ]
  · rintro ⟨φ, Ys, hYs, hfo, hso, hdef⟩
    let eqv := Fintype.equivFin α
    let k := Fintype.card α
    let pVars : Fin k → ℕ := fun i ↦ 1 + 2 * i.1
    have hp_inj : Function.Injective pVars := fun a b h ↦ Fin.ext (by dsimp [pVars] at h; omega)
    let Zs : β → ℕ := fun b ↦ 2 * Ys b
    have hZs : Function.Injective Zs := fun a b h ↦ hYs (by dsimp [Zs] at h; omega)
    let ψ : MSOPlusLFormula α :=
      .exSetList (List.ofFn pVars)
        (.and (.langPred fun a ↦ pVars (eqv a)) (unaryToPlusSingleton φ))
    have hreal : ∀ (χ : MSOPlusUnaryFormula α) (v : ℕ → ℕ) (V : ℕ → Set ℕ),
        (∀ a : α, ∀ n : ℕ, n ∈ V (1 + 2 * (eqv a).1) ↔ w n = a) →
        ((unaryToPlusSingleton χ).Realize (ωLanguage.ofSet {w}) v V ↔
          χ.Realize w v (fun X ↦ V (2 * X))) := by
      intro χ
      induction χ with
      | lt _ _ => intro _ _ _; simp [unaryToPlusSingleton, MSOPlusUnaryFormula.Realize]
      | mem _ _ => intro _ _ _; simp [unaryToPlusSingleton, MSOPlusUnaryFormula.Realize]
      | pred a x =>
        intro v V hV
        simp only [unaryToPlusSingleton, MSOPlusLFormula.realize_mem, MSOPlusUnaryFormula.Realize]
        exact hV a (v x)
      | falsum => intro _ _ _; simp [unaryToPlusSingleton, MSOPlusUnaryFormula.Realize]
      | imp _ _ ih₁ ih₂ =>
        intro v V hV
        simp only [unaryToPlusSingleton, MSOPlusLFormula.realize_imp, MSOPlusUnaryFormula.Realize]
        exact imp_congr (ih₁ v V hV) (ih₂ v V hV)
      | ex x χ ih =>
        intro v V hV
        simp only [unaryToPlusSingleton, MSOPlusLFormula.realize_ex, MSOPlusUnaryFormula.Realize]
        exact exists_congr fun n ↦ ih _ V hV
      | exSet X χ ih =>
        intro v V hV
        simp only [unaryToPlusSingleton, MSOPlusLFormula.realize_exSet, MSOPlusUnaryFormula.Realize]
        refine exists_congr fun S ↦ ?_
        have hV' : ∀ a n, n ∈ Function.update V (2 * X) S (1 + 2 * (eqv a).1) ↔ w n = a := by
          intro a n
          rw [Function.update_of_ne (by omega)]
          exact hV a n
        rw [ih v _ hV']
        have hupd : (fun Y ↦ Function.update V (2 * X) S (2 * Y)) =
            Function.update (fun Y ↦ V (2 * Y)) X S := by
          funext Y
          by_cases hYX : Y = X
          · subst hYX; simp
          · simp [Function.update_of_ne hYX, Function.update_of_ne (by omega : 2 * Y ≠ 2 * X)]
        rw [hupd]
    have hfo_u : ∀ (χ : MSOPlusUnaryFormula α),
        (unaryToPlusSingleton χ).freeFOVars = χ.freeFOVars := by
      intro χ
      induction χ with
      | lt _ _ => simp [unaryToPlusSingleton, MSOPlusUnaryFormula.freeFOVars]
      | mem _ _ => simp [unaryToPlusSingleton, MSOPlusUnaryFormula.freeFOVars]
      | pred _ _ => simp [unaryToPlusSingleton, MSOPlusUnaryFormula.freeFOVars]
      | falsum => simp [unaryToPlusSingleton, MSOPlusUnaryFormula.freeFOVars]
      | imp _ _ ih₁ ih₂ =>
        simp [unaryToPlusSingleton, MSOPlusUnaryFormula.freeFOVars, ih₁, ih₂]
      | ex _ _ ih => simp [unaryToPlusSingleton, MSOPlusUnaryFormula.freeFOVars, ih]
      | exSet _ _ ih => simp [unaryToPlusSingleton, MSOPlusUnaryFormula.freeFOVars, ih]
    have hso_u : ∀ (χ : MSOPlusUnaryFormula α) Z,
        Z ∈ (unaryToPlusSingleton χ).freeSOVars →
        Z ∈ χ.freeSOVars.image (2 * ·) ∨ Z ∈ List.ofFn pVars := by
      intro χ
      induction χ with
      | lt _ _ => intro Z hZ; simp [unaryToPlusSingleton] at hZ
      | mem _ X =>
        intro Z hZ
        simp only [unaryToPlusSingleton, MSOPlusLFormula.freeSOVars_mem,
          Finset.mem_singleton] at hZ
        subst hZ
        exact Or.inl (Finset.mem_image.2 ⟨X, by simp [MSOPlusUnaryFormula.freeSOVars], rfl⟩)
      | pred a _ =>
        intro Z hZ
        simp only [unaryToPlusSingleton, MSOPlusLFormula.freeSOVars_mem,
          Finset.mem_singleton] at hZ
        subst hZ
        exact Or.inr (List.mem_ofFn.2 ⟨eqv a, rfl⟩)
      | falsum => intro Z hZ; simp [unaryToPlusSingleton] at hZ
      | imp χ₁ χ₂ ih₁ ih₂ =>
        intro Z hZ
        simp only [unaryToPlusSingleton, MSOPlusLFormula.freeSOVars_imp, Finset.mem_union] at hZ
        rcases hZ with h | h
        · rcases ih₁ Z h with h' | h'
          · left
            rw [MSOPlusUnaryFormula.freeSOVars, Finset.image_union]
            exact Finset.mem_union_left _ h'
          · exact Or.inr h'
        · rcases ih₂ Z h with h' | h'
          · left
            rw [MSOPlusUnaryFormula.freeSOVars, Finset.image_union]
            exact Finset.mem_union_right _ h'
          · exact Or.inr h'
      | ex _ _ ih =>
        intro Z hZ
        simpa [unaryToPlusSingleton,
          MSOPlusUnaryFormula.freeSOVars] using ih Z (by simpa [unaryToPlusSingleton] using hZ)
      | exSet X χ ih =>
        intro Z hZ
        simp only [unaryToPlusSingleton, MSOPlusLFormula.freeSOVars_exSet, Finset.mem_erase] at hZ
        rcases ih Z hZ.2 with h' | h'
        · obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 h'
          exact Or.inl (Finset.mem_image.2 ⟨Y,
            by simp only [MSOPlusUnaryFormula.freeSOVars, Finset.mem_erase]
               exact ⟨fun h ↦ hZ.1 (by omega), hY⟩, rfl⟩)
        · exact Or.inr h'
    rw [msoPlusLDefinable_iff]
    refine ⟨ψ, Zs, hZs, ?_, ?_, ?_⟩
    · rw [MSOPlusLFormula.freeFOVars_exSetList, MSOPlusLFormula.freeFOVars_and,
        MSOPlusLFormula.freeFOVars_langPred, hfo_u, hfo, Finset.union_empty]
    · intro Z hZ
      rw [MSOPlusLFormula.freeSOVars_exSetList, MSOPlusLFormula.freeSOVars_and,
        MSOPlusLFormula.freeSOVars_langPred, Finset.mem_union] at hZ
      rcases hZ with ⟨hlp | hu, hnotp⟩
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hlp
        exact False.elim (hnotp (List.mem_ofFn.2 ⟨eqv a, rfl⟩))
      · rcases hso_u φ Z hu with h1 | h2
        · obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 h1
          obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 (hso hY)
          exact Finset.mem_image.2 ⟨b, Finset.mem_univ _, rfl⟩
        · exact False.elim (hnotp h2)
    · intro u
      rw [hdef u]
      change φ.Realize w (fun _ ↦ 0) (wordEnv Ys u) ↔
        (MSOPlusLFormula.exSetList (List.ofFn pVars)
          (.and (.langPred fun a ↦ pVars (eqv a)) (unaryToPlusSingleton φ))).Realize
          (ωLanguage.ofSet {w}) (fun _ ↦ 0) (wordEnv Zs u)
      rw [MSOPlusLFormula.realize_exSetList_ofFn _ hp_inj]
      have hV_even : ∀ (F : Fin k → Set ℕ) (X : ℕ),
          updateFin (wordEnv Zs u) pVars F (2 * X) = wordEnv Ys u X := fun F X ↦ by
        rw [updateFin_apply_of_notMem _ F (fun i ↦ by dsimp [pVars]; omega)]
        ext n
        rw [mem_wordEnv_eq_iff, mem_wordEnv_eq_iff]
        dsimp [Zs]; omega
      constructor
      · intro hφ
        let F : Fin k → Set ℕ := fun i ↦ {n : ℕ | w n = eqv.symm i}
        refine ⟨F, ?_⟩
        rw [MSOPlusLFormula.realize_and, MSOPlusLFormula.realize_langPred]
        have hV_p : ∀ a n, n ∈ updateFin (wordEnv Zs u) pVars F (1 + 2 * (eqv a).1) ↔ w n = a := by
          intro a n
          have := updateFin_apply_of_injective (wordEnv Zs u) hp_inj F (eqv a)
          simpa [pVars, F] using congrArg (n ∈ ·) this
        refine ⟨⟨w, fun n a ↦ hV_p a n, rfl⟩, ?_⟩
        rw [hreal φ _ _ hV_p]
        simpa [hV_even] using hφ
      · rintro ⟨F, hF⟩
        rw [MSOPlusLFormula.realize_and, MSOPlusLFormula.realize_langPred] at hF
        obtain ⟨⟨w', hw', hw'eq⟩, hφ⟩ := hF
        have hweq : w' = w := hw'eq
        subst hweq
        have hV_p : ∀ a n, n ∈ updateFin (wordEnv Zs u) pVars F (1 + 2 * (eqv a).1) ↔ w' n = a :=
          fun a n ↦ hw' n a
        rw [hreal φ _ _ hV_p] at hφ
        simpa [hV_even] using hφ

/-! ### Example 1.3 (`ex:ultimately-periodic`): `langU` is definable in `MSO+P` -/

/-- `MSO+P` formula characterizing `langU` (`main.tex` Example 1.3):
a word `u` has arbitrarily long blocks of `true` iff every infinite ultimately periodic set `X`
contains two positions `x < y` such that all `z ∈ [x, y]` have `u z = true`. -/
private def langUInMSOPlusPFormula : MSOPlusLFormula Bool :=
  .allSet 1 (.allSet 3 (.imp
    (.bigAnd [
      boolPartitionFormula 1 3,
      .all 1 (.ex 3 (.and (.mem 3 1) (.lt 1 3))),
      .langPred (fun b ↦ if b then 1 else 3)
    ])
    (.ex 1 (.ex 3 (.bigAnd [
      .mem 1 1,
      .mem 3 1,
      .lt 1 3,
      .all 5 (.imp (.and (.le 1 5) (.le 5 3)) (.mem 5 0))
    ])))))

/-- Example 1.3 (`ex:ultimately-periodic`, `main.tex:170-176`): `langU` is definable in `MSO+P`. -/
theorem langU_definable_in_msoPlusP : MSOPlusLDefinable langP langU := by
  rw [msoPlusLDefinable_iff]
  let Ys : Bool → ℕ := fun b ↦ if b then 0 else 2
  have hYs : Function.Injective Ys := fun a b h ↦ by cases a <;> cases b <;> simp [Ys] at h ⊢
  refine ⟨langUInMSOPlusPFormula, Ys, hYs, ?_, ?_, ?_⟩
  · -- `freeFOVars = ∅`
    ext w
    simp only [langUInMSOPlusPFormula, MSOPlusLFormula.freeFOVars_allSet,
      MSOPlusLFormula.freeFOVars_imp, Finset.mem_union, Finset.notMem_empty, iff_false, not_or]
    constructor
    · intro hw
      obtain ⟨f, hf, hwf⟩ := MSOPlusLFormula.freeFOVars_bigAnd _ w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · rw [freeFOVars_boolPartitionFormula] at hwf; simp at hwf
      · simp at hwf; omega
      · simp at hwf
    · intro hw
      simp only [MSOPlusLFormula.freeFOVars_ex, Finset.mem_erase] at hw
      obtain ⟨f, hf, hwf⟩ := MSOPlusLFormula.freeFOVars_bigAnd _ w hw.2.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · simp only [MSOPlusLFormula.freeFOVars_mem, Finset.mem_singleton] at hwf
        exact hw.1 hwf
      · simp only [MSOPlusLFormula.freeFOVars_mem, Finset.mem_singleton] at hwf
        exact hw.2.1 hwf
      · simp only [MSOPlusLFormula.freeFOVars_lt, Finset.mem_insert, Finset.mem_singleton] at hwf
        rcases hwf with rfl | rfl
        · exact hw.1 rfl
        · exact hw.2.1 rfl
      · simp at hwf; omega
  · -- `freeSOVars ⊆ image Ys`
    intro Z hZ
    simp only [langUInMSOPlusPFormula, MSOPlusLFormula.freeSOVars_allSet,
      MSOPlusLFormula.freeSOVars_imp, Finset.mem_erase, Finset.mem_union] at hZ
    obtain ⟨hZ1, hZ3, hleft | hright⟩ := hZ
    · obtain ⟨f, hf, hZf⟩ := MSOPlusLFormula.freeSOVars_bigAnd _ Z hleft
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · have := freeSOVars_boolPartitionFormula 1 3 hZf
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> contradiction
      · simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_ex,
          MSOPlusLFormula.freeSOVars_and, MSOPlusLFormula.freeSOVars_mem,
          MSOPlusLFormula.freeSOVars_lt, Finset.union_empty, Finset.mem_singleton] at hZf
        exact False.elim (hZ1 hZf)
      · simp only [MSOPlusLFormula.freeSOVars_langPred, Finset.mem_image, Finset.mem_univ,
          true_and] at hZf
        obtain ⟨b, hb⟩ := hZf
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hb; exact False.elim (hZ3 hb.symm)
        · simp only [↓reduceIte] at hb; exact False.elim (hZ1 hb.symm)
    · simp only [MSOPlusLFormula.freeSOVars_ex] at hright
      obtain ⟨f, hf, hZf⟩ := MSOPlusLFormula.freeSOVars_bigAnd _ Z hright
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · simp only [MSOPlusLFormula.freeSOVars_mem, Finset.mem_singleton] at hZf
        exact False.elim (hZ1 hZf)
      · simp only [MSOPlusLFormula.freeSOVars_mem, Finset.mem_singleton] at hZf
        exact False.elim (hZ1 hZf)
      · simp at hZf
      · simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp,
          MSOPlusLFormula.freeSOVars_and, MSOPlusLFormula.freeSOVars_le,
          MSOPlusLFormula.freeSOVars_mem, Finset.empty_union, Finset.mem_singleton] at hZf
        subst hZf
        exact Finset.mem_image.2 ⟨true, Finset.mem_univ _, rfl⟩
  · -- Semantics
    intro u
    simp only [langUInMSOPlusPFormula, MSOPlusLFormula.realize_allSet, MSOPlusLFormula.realize_imp,
      MSOPlusLFormula.realize_bigAnd, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, realize_boolPartitionFormula, MSOPlusLFormula.realize_all,
      MSOPlusLFormula.realize_ex, MSOPlusLFormula.realize_and, MSOPlusLFormula.realize_mem,
      MSOPlusLFormula.realize_lt, MSOPlusLFormula.realize_langPred, MSOPlusLFormula.realize_le,
      Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 3),
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 5),
      Function.update_of_ne (by decide : (3 : ℕ) ≠ 5),
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 3),
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
    have h0 : wordEnv Ys u 0 = {i : ℕ | u i = true} := by
      ext i; exact mem_wordEnv_iff hYs u true i
    rw [h0]
    constructor
    · intro hu X Xc ⟨_, hunb, p, hp, hpP⟩
      rw [mem_langP_iff] at hpP
      obtain ⟨M, d, hdpos, hper⟩ := hpP
      have hper_mul : ∀ k n, M ≤ n → p (n + k * d) = p n := fun k ↦ by
        induction k with
        | zero => intro n _; simp
        | succ k ih =>
          intro n hn
          rw [Nat.add_mul, one_mul, ← Nat.add_assoc, hper _ (by omega), ih n hn]
      obtain ⟨m, hmX, hmM⟩ := hunb M
      have hpm : p m = true := (hp m true).1 (by simpa using hmX)
      let r := (m - M) % d
      have hr_lt : r < d := Nat.mod_lt _ hdpos
      have hpr : p (M + r) = true := by
        have hm_eq : M + r + (m - M) / d * d = m := by
          have := Nat.div_add_mod (m - M) d
          have hcomm : (m - M) / d * d = d * ((m - M) / d) := Nat.mul_comm _ _
          omega
        rw [← hper_mul ((m - M) / d) (M + r) (by omega), hm_eq, hpm]
      obtain ⟨l, hlM, hl_true⟩ := mem_langU_iff_forall_ge.1 hu M (3 * d)
      let q := (l - M) / d + 1
      let x := M + q * d + r
      let y := x + d
      have hpx : p x = true := by
        have hx_eq : x = M + r + q * d := by omega
        rw [hx_eq, hper_mul q (M + r) (by omega), hpr]
      have hpy : p y = true := by
        have hy_eq : y = M + r + (q + 1) * d := by
          have hqd : (q + 1) * d = q * d + d := by rw [Nat.add_mul, one_mul]
          dsimp [y, x]
          omega
        rw [hy_eq, hper_mul (q + 1) (M + r) (by omega), hpr]
      have hlx : l ≤ x := by
        have hmod := Nat.div_add_mod (l - M) d
        have hlt := Nat.mod_lt (l - M) hdpos
        have hcomm : (l - M) / d * d = d * ((l - M) / d) := Nat.mul_comm _ _
        have hmul : (l - M) / d * d + d = q * d := by dsimp [q]; rw [Nat.add_mul, one_mul]
        omega
      have hyl : y < l + 3 * d := by
        have hmod := Nat.div_add_mod (l - M) d
        have hcomm : (l - M) / d * d = d * ((l - M) / d) := Nat.mul_comm _ _
        have hmul : (l - M) / d * d + d = q * d := by dsimp [q]; rw [Nat.add_mul, one_mul]
        dsimp [y, x]
        omega
      refine ⟨x, y, (hp x true).2 hpx, (hp y true).2 hpy, by omega, fun z ⟨hxz, hzy⟩ ↦ ?_⟩
      change u z = true
      have hz := hl_true (z - l) (by omega)
      rwa [show l + (z - l) = z by omega] at hz
    · intro hall
      by_contra hnotU
      have hbd : ∃ B : ℕ, 0 < B ∧ ∀ l : ℕ, ∃ j < B, u (l + j) = false := by
        rw [mem_langU_iff_forall_ge] at hnotU
        push Not at hnotU
        obtain ⟨M, N, hMN⟩ := hnotU
        refine ⟨M + N + 1, by omega, fun l ↦ ?_⟩
        obtain ⟨j, hjN, hne⟩ := hMN (l + M) (by omega)
        exact ⟨M + j, by omega, Bool.eq_false_iff.2 (by rwa [← Nat.add_assoc])⟩
      obtain ⟨B, hBpos, hB⟩ := hbd
      let X : Set ℕ := {k : ℕ | k % B = 0}
      let p : ωSequence Bool := ωSequence.mk fun k ↦ decide (k % B = 0)
      have hpP : p ∈ langP := by
        rw [mem_langP_iff]
        exact ⟨0, B, hBpos, fun n _ ↦ by simp [p, Nat.add_mod_right]⟩
      have hpart : ∀ i : ℕ, i ∈ X ↔ i ∉ Xᶜ := fun i ↦ by simp
      have hunb : ∀ n : ℕ, ∃ x ∈ X, n < x := fun n ↦
        ⟨(n + 1) * B, by simp [X, Nat.mul_mod_left], by nlinarith⟩
      have hp_enc : ∀ (i : ℕ) (b : Bool),
          i ∈ Function.update (Function.update (wordEnv Ys u) 1 X) 3 Xᶜ
            (if b = true then 1 else 3) ↔ p i = b := fun i b ↦ by
        cases b <;> simp [p, X]
      obtain ⟨x, y, hxX, hyX, hxy, hallz⟩ := hall X Xᶜ ⟨hpart, hunb, p, hp_enc, hpP⟩
      have hxb : x % B = 0 := hxX
      have hyb : y % B = 0 := hyX
      have hstep : x + B ≤ y := by
        have hxdiv : x = x / B * B := by
          have := Nat.div_add_mod x B; have := Nat.mul_comm (x / B) B; omega
        have hydiv : y = y / B * B := by
          have := Nat.div_add_mod y B; have := Nat.mul_comm (y / B) B; omega
        have hlt : x / B < y / B := by
          by_contra hge; push Not at hge
          have : y / B * B ≤ x / B * B := Nat.mul_le_mul_right B hge
          omega
        have : (x / B + 1) * B ≤ y / B * B := Nat.mul_le_mul_right B hlt
        rw [Nat.add_mul, one_mul] at this
        omega
      obtain ⟨j, hjB, hjf⟩ := hB x
      have hzt : u (x + j) = true := hallz (x + j) ⟨by omega, by omega⟩
      rw [hjf] at hzt
      exact Bool.false_ne_true hzt

/-- Every `MSO+langU`-definable `ω`-language is definable in `MSO+P` (`main.tex` Example 1.3). -/
theorem msoPlusP_of_msoPlusLangU {β : Type} [Fintype β] {K : ωLanguage β}
    (hK : MSOPlusLDefinable langU K) :
    MSOPlusLDefinable langP K :=
  msoPlusLDefinable_trans langU_definable_in_msoPlusP hK

end Papers.arxiv_2002_09393
