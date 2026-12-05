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

public import Papers.arxiv_2002_09393.Undecidability

import Mathlib.Computability.Halting

/-!
# Undecidability of `MSO+U` (Bojańczyk–Parys–Toruńczyk 2016 Theorem 1.1)

Compiles `localGridSentence` into `MSOPlusUFormula` via `langUToMSOPlusU` on the constant skeleton
`gridFixedPart` paired with a primitive-recursive pure-MSO initial-row formula `initRowU`, proving
that truth of `MSO+U` sentences in `(ω, <)` is undecidable (`not_exists_decider_msoPlusU`,
`undecidable_msoPlusU`).

## Main results

* `Papers.arxiv_2002_09393.not_exists_decider_msoPlusU`: no computable Boolean decider decides
  truth of `MSO+U` sentences in `(ω, <)`.
* `Papers.arxiv_2002_09393.undecidable_msoPlusU`: the set of true `MSO+U` sentences is not a
  computable predicate.
-/

public section

namespace Papers.arxiv_2002_09393

open Cslib Turing

private def msoU_not (φ : MSOPlusUFormula) : MSOPlusUFormula := .imp φ .falsum
private def msoU_top : MSOPlusUFormula := msoU_not .falsum
private def msoU_and (φ ψ : MSOPlusUFormula) : MSOPlusUFormula := msoU_not (.imp φ (msoU_not ψ))
private def msoU_all (x : ℕ) (φ : MSOPlusUFormula) : MSOPlusUFormula :=
  msoU_not (.ex x (msoU_not φ))
private def msoU_le (x y : ℕ) : MSOPlusUFormula := msoU_not (.lt y x)
private def msoU_eq (x y : ℕ) : MSOPlusUFormula := msoU_and (msoU_le x y) (msoU_le y x)

private def msoU_bigAnd : List MSOPlusUFormula → MSOPlusUFormula
  | [] => msoU_top
  | φ :: rest => msoU_and φ (msoU_bigAnd rest)

private theorem realize_msoU_and (φ ψ : MSOPlusUFormula) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (msoU_and φ ψ).Realize v V ↔ φ.Realize v V ∧ ψ.Realize v V := by
  simp only [msoU_and, msoU_not, MSOPlusUFormula.realize_imp, MSOPlusUFormula.realize_falsum]
  tauto

private theorem realize_msoU_all (x : ℕ) (φ : MSOPlusUFormula) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (msoU_all x φ).Realize v V ↔ ∀ a : ℕ, φ.Realize (Function.update v x a) V := by
  simp only [msoU_all, msoU_not, MSOPlusUFormula.realize_imp, MSOPlusUFormula.realize_ex,
    MSOPlusUFormula.realize_falsum, imp_false, not_exists, not_not]

private theorem realize_msoU_le (x y : ℕ) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (msoU_le x y).Realize v V ↔ v x ≤ v y := by
  simp [msoU_le, msoU_not]

private theorem realize_msoU_eq (x y : ℕ) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (msoU_eq x y).Realize v V ↔ v x = v y := by
  simp only [msoU_eq, realize_msoU_and, realize_msoU_le]; omega

private theorem realize_msoU_bigAnd (fs : List MSOPlusUFormula) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (msoU_bigAnd fs).Realize v V ↔ ∀ φ ∈ fs, φ.Realize v V := by
  induction fs with
  | nil => simp [msoU_bigAnd, msoU_top, msoU_not]
  | cons φ rest ih => simp [msoU_bigAnd, realize_msoU_and, ih]

private theorem freeFOVars_msoU_not (φ : MSOPlusUFormula) :
    (msoU_not φ).freeFOVars = φ.freeFOVars := by simp [msoU_not]

private theorem freeFOVars_msoU_and (φ ψ : MSOPlusUFormula) :
    (msoU_and φ ψ).freeFOVars = φ.freeFOVars ∪ ψ.freeFOVars := by
  simp [msoU_and, freeFOVars_msoU_not]

private theorem freeFOVars_msoU_all (x : ℕ) (φ : MSOPlusUFormula) :
    (msoU_all x φ).freeFOVars = φ.freeFOVars.erase x := by simp [msoU_all, freeFOVars_msoU_not]

private theorem freeFOVars_msoU_le (x y : ℕ) : (msoU_le x y).freeFOVars = {y, x} := by
  simp [msoU_le, freeFOVars_msoU_not]

private theorem freeFOVars_msoU_eq (x y : ℕ) : (msoU_eq x y).freeFOVars = {x, y} := by
  ext z; simp [msoU_eq, freeFOVars_msoU_and, freeFOVars_msoU_le]; tauto

private theorem freeFOVars_msoU_bigAnd (fs : List MSOPlusUFormula) :
    ∀ x ∈ (msoU_bigAnd fs).freeFOVars, ∃ φ ∈ fs, x ∈ φ.freeFOVars := by
  induction fs with
  | nil => simp [msoU_bigAnd, msoU_top, msoU_not]
  | cons φ rest ih =>
    intro x hx
    rw [msoU_bigAnd, freeFOVars_msoU_and, Finset.mem_union] at hx
    rcases hx with h | h
    · exact ⟨φ, List.mem_cons_self, h⟩
    · obtain ⟨ψ, hψ, hxψ⟩ := ih x h
      exact ⟨ψ, List.mem_cons_of_mem _ hψ, hxψ⟩

private theorem freeSOVars_msoU_not (φ : MSOPlusUFormula) :
    (msoU_not φ).freeSOVars = φ.freeSOVars := by simp [msoU_not]

private theorem freeSOVars_msoU_and (φ ψ : MSOPlusUFormula) :
    (msoU_and φ ψ).freeSOVars = φ.freeSOVars ∪ ψ.freeSOVars := by
  simp [msoU_and, freeSOVars_msoU_not]

private theorem freeSOVars_msoU_all (x : ℕ) (φ : MSOPlusUFormula) :
    (msoU_all x φ).freeSOVars = φ.freeSOVars := by simp [msoU_all, freeSOVars_msoU_not]

private theorem freeSOVars_msoU_le (x y : ℕ) : (msoU_le x y).freeSOVars = ∅ := by
  simp [msoU_le, freeSOVars_msoU_not]

private theorem freeSOVars_msoU_eq (x y : ℕ) : (msoU_eq x y).freeSOVars = ∅ := by
  simp [msoU_eq, freeSOVars_msoU_and, freeSOVars_msoU_le]

private theorem freeSOVars_msoU_bigAnd (fs : List MSOPlusUFormula) :
    ∀ X ∈ (msoU_bigAnd fs).freeSOVars, ∃ φ ∈ fs, X ∈ φ.freeSOVars := by
  induction fs with
  | nil => simp [msoU_bigAnd, msoU_top, msoU_not]
  | cons φ rest ih =>
    intro X hX
    rw [msoU_bigAnd, freeSOVars_msoU_and, Finset.mem_union] at hX
    rcases hX with h | h
    · exact ⟨φ, List.mem_cons_self, h⟩
    · obtain ⟨ψ, hψ, hXψ⟩ := ih X h
      exact ⟨ψ, List.mem_cons_of_mem _ hψ, hXψ⟩

private theorem primrec_msoU_not : Primrec msoU_not :=
  MSOPlusUFormula.primrec_imp.comp Primrec.id (Primrec.const MSOPlusUFormula.falsum)

private theorem primrec_msoU_and : Primrec₂ msoU_and :=
  primrec_msoU_not.comp (MSOPlusUFormula.primrec_imp.comp .fst (primrec_msoU_not.comp .snd))

private theorem primrec_msoU_all : Primrec₂ msoU_all :=
  primrec_msoU_not.comp (MSOPlusUFormula.primrec_ex.comp .fst (primrec_msoU_not.comp .snd))

private theorem primrec_msoU_bigAnd : Primrec msoU_bigAnd := by
  have hfold : msoU_bigAnd = fun l ↦
      l.reverse.foldl (fun acc x ↦ msoU_and x acc) msoU_top := by
    funext l
    rw [List.foldl_reverse]
    induction l with
    | nil => rfl
    | cons φ rest ih => simp [msoU_bigAnd, ih]
  rw [hfold]
  have hstep : Primrec₂ fun (_ : List MSOPlusUFormula)
      (p : MSOPlusUFormula × MSOPlusUFormula) ↦ msoU_and p.2 p.1 := by
    rw [Primrec₂]
    exact primrec_msoU_and.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)
  exact Primrec.list_foldl Primrec.list_reverse (Primrec.const _) hstep

private def exSetRangeU (start : ℕ) : ℕ → MSOPlusUFormula → MSOPlusUFormula
  | 0, φ => φ
  | m + 1, φ => .exSet start (exSetRangeU (start + 1) m φ)

private theorem freeFOVars_exSetRangeU (start count : ℕ) (φ : MSOPlusUFormula) :
    (exSetRangeU start count φ).freeFOVars = φ.freeFOVars := by
  induction count generalizing start with
  | zero => rfl
  | succ m ih => simp [exSetRangeU, ih]

private theorem freeSOVars_exSetRangeU (start count : ℕ) (φ : MSOPlusUFormula) (Z : ℕ) :
    Z ∈ (exSetRangeU start count φ).freeSOVars ↔
      Z ∈ φ.freeSOVars ∧ ¬ (start ≤ Z ∧ Z < start + count) := by
  induction count generalizing start with
  | zero => simp [exSetRangeU]
  | succ m ih =>
    simp only [exSetRangeU, MSOPlusUFormula.freeSOVars_exSet, Finset.mem_erase, ih]
    constructor
    · rintro ⟨hne, hZ, hnot⟩; exact ⟨hZ, by omega⟩
    · rintro ⟨hZ, hnot⟩; exact ⟨by omega, hZ, by omega⟩

private theorem realize_exSetRangeU (start count : ℕ) (φ : MSOPlusUFormula) (v : ℕ → ℕ)
    (V : ℕ → Set ℕ) :
    (exSetRangeU start count φ).Realize v V ↔
      ∃ V' : ℕ → Set ℕ, (∀ W, ¬ (start ≤ W ∧ W < start + count) → V' W = V W) ∧
        φ.Realize v V' := by
  induction count generalizing start V with
  | zero =>
    simp only [exSetRangeU, Nat.add_zero, not_and, not_lt]
    exact ⟨fun h ↦ ⟨V, fun _ _ ↦ rfl, h⟩, fun ⟨V', hV', h⟩ ↦ by
      have : V' = V := funext fun W ↦ hV' W fun h1 ↦ h1
      rwa [← this]⟩
  | succ m ih =>
    simp only [exSetRangeU, MSOPlusUFormula.realize_exSet, ih]
    constructor
    · rintro ⟨S, V', hV', hφ⟩
      refine ⟨V', fun W hW ↦ ?_, hφ⟩
      rw [hV' W (by omega), Function.update_of_ne (by omega)]
    · rintro ⟨V', hV', hφ⟩
      refine ⟨V' start, V', fun W hW ↦ ?_, hφ⟩
      by_cases hWs : W = start
      · subst hWs; simp
      · rw [Function.update_of_ne hWs, hV' W (by omega)]

private theorem primrec_exSetRangeU (start count : ℕ) :
    Primrec fun φ : MSOPlusUFormula ↦ exSetRangeU start count φ := by
  induction count generalizing start with
  | zero => exact Primrec.id
  | succ m ih =>
    simpa only [exSetRangeU] using
      MSOPlusUFormula.primrec_exSet.comp (Primrec.const start) (ih (start + 1))

private def consecU (vS x y z : ℕ) : MSOPlusUFormula :=
  msoU_bigAnd [.mem x vS, .mem y vS, .lt x y,
    msoU_all z (.imp (msoU_bigAnd [.mem z vS, .lt x z]) (msoU_le y z))]

private theorem freeFOVars_consecU (vS x y z : ℕ) :
    (consecU vS x y z).freeFOVars ⊆ {x, y} := by
  intro a ha
  obtain ⟨ψ, hψ, haψ⟩ := freeFOVars_msoU_bigAnd _ a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
  rcases hψ with rfl | rfl | rfl | rfl
  · simp only [MSOPlusUFormula.freeFOVars_mem, Finset.mem_singleton] at haψ; simp [haψ]
  · simp only [MSOPlusUFormula.freeFOVars_mem, Finset.mem_singleton] at haψ; simp [haψ]
  · simp only [MSOPlusUFormula.freeFOVars_lt, Finset.mem_insert, Finset.mem_singleton] at haψ ⊢
    exact haψ
  · simp only [freeFOVars_msoU_all, MSOPlusUFormula.freeFOVars_imp, freeFOVars_msoU_le,
      Finset.mem_erase, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at haψ ⊢
    rcases haψ with ⟨haz, hpre | (rfl | rfl)⟩
    · obtain ⟨χ, hχ, haχ⟩ := freeFOVars_msoU_bigAnd _ a hpre
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
      rcases hχ with rfl | rfl
      · simp only [MSOPlusUFormula.freeFOVars_mem, Finset.mem_singleton] at haχ
        exact absurd haχ haz
      · simp only [MSOPlusUFormula.freeFOVars_lt, Finset.mem_insert, Finset.mem_singleton] at haχ
        rcases haχ with rfl | rfl
        · left; rfl
        · exact absurd rfl haz
    · exact absurd rfl haz
    · right; rfl

private theorem freeSOVars_consecU (vS x y z : ℕ) :
    (consecU vS x y z).freeSOVars ⊆ {vS} := by
  intro W hW
  obtain ⟨ψ, hψ, hWψ⟩ := freeSOVars_msoU_bigAnd _ W hW
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
  rcases hψ with rfl | rfl | rfl | rfl
  · simpa using hWψ
  · simpa using hWψ
  · simp at hWψ
  · simp only [freeSOVars_msoU_all, MSOPlusUFormula.freeSOVars_imp, freeSOVars_msoU_le,
      Finset.union_empty] at hWψ
    obtain ⟨χ, hχ, hWχ⟩ := freeSOVars_msoU_bigAnd _ W hWψ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
    rcases hχ with rfl | rfl
    · simpa using hWχ
    · simp at hWχ

private theorem realize_consecU {vS x y z : ℕ} (hxz : x ≠ z) (hyz : y ≠ z)
    (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (consecU vS x y z).Realize v V ↔ ConsecIn (V vS) (v x) (v y) := by
  rw [consecIn_iff]
  simp only [consecU, realize_msoU_bigAnd, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, MSOPlusUFormula.realize_mem, MSOPlusUFormula.realize_lt,
    realize_msoU_all, MSOPlusUFormula.realize_imp, realize_msoU_le,
    Function.update_self, Function.update_of_ne hxz, Function.update_of_ne hyz, and_imp]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h a ha1 ha2 haS ↦ not_le.2 ha2 (h a haS ha1),
     fun h a haS ha1 ↦ by_contra fun hgt ↦ h a ha1 (not_le.1 hgt) haS⟩

private def chainRightU {Γ Λ : Type} (vCell : ℕ) (lbl : TMGridSym Γ Λ → ℕ)
    (xCur xNext xEnd xAux : ℕ) : List Γ → MSOPlusUFormula
  | [] => msoU_eq xCur xEnd
  | a :: rest =>
      .ex xNext (msoU_bigAnd [
        consecU vCell xCur xNext xAux,
        .mem xNext (lbl (.right a)),
        .ex xCur (msoU_and (msoU_eq xCur xNext)
          (chainRightU vCell lbl xCur xNext xEnd xAux rest))])

private theorem freeFOVars_chainRightU {Γ Λ : Type} (vCell : ℕ) (lbl : TMGridSym Γ Λ → ℕ)
    (xCur xNext xEnd xAux : ℕ) (l : List Γ) :
    (chainRightU vCell lbl xCur xNext xEnd xAux l).freeFOVars ⊆ {xCur, xEnd} := by
  induction l with
  | nil => intro b hb; simpa [chainRightU, freeFOVars_msoU_eq] using hb
  | cons a rest ih =>
    intro b hb
    simp only [chainRightU, MSOPlusUFormula.freeFOVars_ex, Finset.mem_erase] at hb
    obtain ⟨hbN, hbig⟩ := hb
    obtain ⟨ψ, hψ, hbψ⟩ := freeFOVars_msoU_bigAnd _ b hbig
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl | rfl
    · have h := freeFOVars_consecU vCell xCur xNext xAux hbψ
      simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
      rcases h with rfl | rfl
      · left; rfl
      · exact absurd rfl hbN
    · simp only [MSOPlusUFormula.freeFOVars_mem, Finset.mem_singleton] at hbψ
      exact absurd hbψ hbN
    · simp only [MSOPlusUFormula.freeFOVars_ex, freeFOVars_msoU_and, freeFOVars_msoU_eq,
        Finset.mem_erase, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hbψ
      rcases hbψ with ⟨hbC, (rfl | rfl) | hrest⟩
      · exact absurd rfl hbC
      · exact absurd rfl hbN
      · have h := ih hrest
        simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
        rcases h with rfl | rfl
        · exact absurd rfl hbC
        · right; rfl

private theorem freeSOVars_chainRightU_lt {Γ Λ : Type} {vCell bound : ℕ}
    {lbl : TMGridSym Γ Λ → ℕ} (hvC : vCell < bound) (hlbl : ∀ s, lbl s < bound)
    (xCur xNext xEnd xAux : ℕ) (l : List Γ) :
    ∀ W ∈ (chainRightU vCell lbl xCur xNext xEnd xAux l).freeSOVars, W < bound := by
  induction l with
  | nil => intro W hW; simp [chainRightU, freeSOVars_msoU_eq] at hW
  | cons a rest ih =>
    intro W hW
    simp only [chainRightU, MSOPlusUFormula.freeSOVars_ex] at hW
    obtain ⟨ψ, hψ, hWψ⟩ := freeSOVars_msoU_bigAnd _ W hW
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl | rfl
    · rw [Finset.mem_singleton.1 (freeSOVars_consecU vCell xCur xNext xAux hWψ)]; exact hvC
    · simp only [MSOPlusUFormula.freeSOVars_mem, Finset.mem_singleton] at hWψ
      rw [hWψ]; exact hlbl _
    · simp only [MSOPlusUFormula.freeSOVars_ex, freeSOVars_msoU_and, freeSOVars_msoU_eq,
        Finset.empty_union] at hWψ
      exact ih W hWψ

private theorem realize_chainRightU {Γ Λ : Type} (vCell : ℕ) (lbl : TMGridSym Γ Λ → ℕ)
    {xCur xNext xEnd xAux : ℕ} (h1 : xCur ≠ xNext) (h2 : xCur ≠ xEnd) (h3 : xCur ≠ xAux)
    (h4 : xNext ≠ xEnd) (h5 : xNext ≠ xAux) (l : List Γ) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (chainRightU vCell lbl xCur xNext xEnd xAux l).Realize v V ↔
      IsRightChain (V vCell) (fun s ↦ V (lbl s)) (v xCur) (v xEnd) l := by
  induction l generalizing v with
  | nil => simp [chainRightU, realize_msoU_eq]
  | cons a rest ih =>
    rw [isRightChain_cons]
    simp only [chainRightU, MSOPlusUFormula.realize_ex, realize_msoU_bigAnd,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      realize_consecU h3 h5, MSOPlusUFormula.realize_mem, realize_msoU_and, realize_msoU_eq,
      Function.update_self, Function.update_of_ne h1, Function.update_of_ne h1.symm]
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

private theorem primrec_chainRightU {Γ Λ : Type} [Finite Γ] [Primcodable Γ]
    (vCell : ℕ) (lbl : TMGridSym Γ Λ → ℕ) (xCur xNext xEnd xAux : ℕ) :
    Primrec (chainRightU vCell lbl xCur xNext xEnd xAux) := by
  have hmem : Primrec fun a : Γ ↦ MSOPlusUFormula.mem xNext (lbl (.right a)) :=
    Primrec.dom_finite _
  have hstep : Primrec₂ (fun (_ : List Γ) (p : Γ × List Γ × MSOPlusUFormula) ↦
      MSOPlusUFormula.ex xNext (msoU_bigAnd [
        consecU vCell xCur xNext xAux,
        .mem xNext (lbl (.right p.1)),
        .ex xCur (msoU_and (msoU_eq xCur xNext) p.2.2)])) := by
    have hpa : Primrec fun q : List Γ × (Γ × List Γ × MSOPlusUFormula) ↦ q.2.1 :=
      Primrec.fst.comp Primrec.snd
    have hprec : Primrec fun q : List Γ × (Γ × List Γ × MSOPlusUFormula) ↦ q.2.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    have hinner : Primrec fun q : List Γ × (Γ × List Γ × MSOPlusUFormula) ↦
        MSOPlusUFormula.ex xCur (msoU_and (msoU_eq xCur xNext) q.2.2.2) :=
      MSOPlusUFormula.primrec_ex.comp (Primrec.const xCur)
        (primrec_msoU_and.comp (Primrec.const _) hprec)
    have hlist : Primrec fun q : List Γ × (Γ × List Γ × MSOPlusUFormula) ↦
        [consecU vCell xCur xNext xAux,
         .mem xNext (lbl (.right q.2.1)),
         .ex xCur (msoU_and (msoU_eq xCur xNext) q.2.2.2)] :=
      Primrec.list_cons.comp (Primrec.const _)
        (Primrec.list_cons.comp (hmem.comp hpa) (Primrec.list_cons.comp hinner (Primrec.const [])))
    exact MSOPlusUFormula.primrec_ex.comp (Primrec.const xNext) (primrec_msoU_bigAnd.comp hlist)
  refine (Primrec.list_rec Primrec.id (Primrec.const (msoU_eq xCur xEnd)) hstep).of_eq fun l ↦ ?_
  induction l with
  | nil => rfl
  | cons a rest ih =>
    exact congrArg (fun φ ↦ MSOPlusUFormula.ex xNext (msoU_bigAnd [
      consecU vCell xCur xNext xAux,
      .mem xNext (lbl (.right a)),
      .ex xCur (msoU_and (msoU_eq xCur xNext) φ)])) ih

private def initRowU {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    (vF vRow vCell : ℕ) (lbl : TMGridSym Γ Λ → ℕ) (w : List Γ) : MSOPlusUFormula :=
  msoU_all 0 (msoU_all 1 (.imp (msoU_and (.mem 0 vF) (consecU vRow 0 1 5))
    (.ex 3 (.ex 2 (msoU_bigAnd [
      .mem 3 vCell, .lt 0 3, .lt 3 1,
      msoU_all 4 (.imp (msoU_bigAnd [.mem 4 vCell, msoU_le 0 4, .lt 4 3])
        (.mem 4 (lbl (.left default)))),
      .mem 3 (lbl (.head default w.headI)),
      chainRightU vCell lbl 3 4 2 5 w.tail,
      .ex 4 (msoU_bigAnd [.mem 4 vCell, .lt 2 4, .lt 4 1]),
      msoU_all 4 (.imp (msoU_bigAnd [.mem 4 vCell, .lt 2 4, .lt 4 1])
        (.mem 4 (lbl (.right default))))])))))

private theorem freeFOVars_initRowU {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    (vF vRow vCell : ℕ) (lbl : TMGridSym Γ Λ → ℕ) (w : List Γ) :
    (initRowU vF vRow vCell lbl w).freeFOVars = ∅ := by
  ext a
  simp only [initRowU, freeFOVars_msoU_all, MSOPlusUFormula.freeFOVars_imp, freeFOVars_msoU_and,
    MSOPlusUFormula.freeFOVars_mem, MSOPlusUFormula.freeFOVars_ex, Finset.mem_erase,
    Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, iff_false]
  rintro ⟨ha0, ha1, (rfl | hcon) | ⟨ha3, ha2, hbig⟩⟩
  · exact ha0 rfl
  · have := freeFOVars_consecU vRow 0 1 5 hcon
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> omega
  · obtain ⟨ψ, hψ, haψ⟩ := freeFOVars_msoU_bigAnd _ a hbig
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [MSOPlusUFormula.freeFOVars_mem, Finset.mem_singleton] at haψ; exact ha3 haψ
    · simp only [MSOPlusUFormula.freeFOVars_lt, Finset.mem_insert, Finset.mem_singleton] at haψ
      rcases haψ with rfl | rfl <;> omega
    · simp only [MSOPlusUFormula.freeFOVars_lt, Finset.mem_insert, Finset.mem_singleton] at haψ
      rcases haψ with rfl | rfl <;> omega
    · simp only [freeFOVars_msoU_all, MSOPlusUFormula.freeFOVars_imp,
        MSOPlusUFormula.freeFOVars_mem, Finset.mem_erase, Finset.mem_union,
        Finset.mem_singleton] at haψ
      rcases haψ with ⟨ha4, hpre | rfl⟩
      · obtain ⟨χ, hχ, haχ⟩ := freeFOVars_msoU_bigAnd _ a hpre
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
        rcases hχ with rfl | rfl | rfl
        · simp only [MSOPlusUFormula.freeFOVars_mem, Finset.mem_singleton] at haχ; omega
        · simp only [freeFOVars_msoU_le, Finset.mem_insert, Finset.mem_singleton] at haχ
          rcases haχ with rfl | rfl <;> omega
        · simp only [MSOPlusUFormula.freeFOVars_lt, Finset.mem_insert, Finset.mem_singleton] at haχ
          rcases haχ with rfl | rfl <;> omega
      · exact ha4 rfl
    · simp only [MSOPlusUFormula.freeFOVars_mem, Finset.mem_singleton] at haψ; exact ha3 haψ
    · have := freeFOVars_chainRightU vCell lbl 3 4 2 5 w.tail haψ
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl <;> omega
    · simp only [MSOPlusUFormula.freeFOVars_ex, Finset.mem_erase] at haψ
      obtain ⟨χ, hχ, haχ⟩ := freeFOVars_msoU_bigAnd _ a haψ.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
      rcases hχ with rfl | rfl | rfl
      · simp only [MSOPlusUFormula.freeFOVars_mem, Finset.mem_singleton] at haχ; exact haψ.1 haχ
      · simp only [MSOPlusUFormula.freeFOVars_lt, Finset.mem_insert, Finset.mem_singleton] at haχ
        rcases haχ with rfl | rfl <;> omega
      · simp only [MSOPlusUFormula.freeFOVars_lt, Finset.mem_insert, Finset.mem_singleton] at haχ
        rcases haχ with rfl | rfl <;> omega
    · simp only [freeFOVars_msoU_all, MSOPlusUFormula.freeFOVars_imp,
        MSOPlusUFormula.freeFOVars_mem, Finset.mem_erase, Finset.mem_union,
        Finset.mem_singleton] at haψ
      rcases haψ with ⟨ha4, hpre | rfl⟩
      · obtain ⟨χ, hχ, haχ⟩ := freeFOVars_msoU_bigAnd _ a hpre
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
        rcases hχ with rfl | rfl | rfl
        · simp only [MSOPlusUFormula.freeFOVars_mem, Finset.mem_singleton] at haχ; omega
        · simp only [MSOPlusUFormula.freeFOVars_lt, Finset.mem_insert, Finset.mem_singleton] at haχ
          rcases haχ with rfl | rfl <;> omega
        · simp only [MSOPlusUFormula.freeFOVars_lt, Finset.mem_insert, Finset.mem_singleton] at haχ
          rcases haχ with rfl | rfl <;> omega
      · exact ha4 rfl

private theorem freeSOVars_initRowU_lt {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    {vF vRow vCell bound : ℕ} {lbl : TMGridSym Γ Λ → ℕ}
    (hvF : vF < bound) (hvR : vRow < bound) (hvC : vCell < bound) (hlbl : ∀ s, lbl s < bound)
    (w : List Γ) :
    ∀ W ∈ (initRowU vF vRow vCell lbl w).freeSOVars, W < bound := by
  intro W hW
  simp only [initRowU, freeSOVars_msoU_all, MSOPlusUFormula.freeSOVars_imp, freeSOVars_msoU_and,
    MSOPlusUFormula.freeSOVars_mem, MSOPlusUFormula.freeSOVars_ex,
    Finset.mem_union, Finset.mem_singleton] at hW
  rcases hW with (rfl | hcon) | hbig
  · exact hvF
  · rw [Finset.mem_singleton.1 (freeSOVars_consecU vRow 0 1 5 hcon)]; exact hvR
  · obtain ⟨ψ, hψ, hWψ⟩ := freeSOVars_msoU_bigAnd _ W hbig
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [MSOPlusUFormula.freeSOVars_mem, Finset.mem_singleton] at hWψ; rw [hWψ]; exact hvC
    · simp at hWψ
    · simp at hWψ
    · simp only [freeSOVars_msoU_all, MSOPlusUFormula.freeSOVars_imp,
        MSOPlusUFormula.freeSOVars_mem, Finset.mem_union, Finset.mem_singleton] at hWψ
      rcases hWψ with hpre | rfl
      · obtain ⟨χ, hχ, hWχ⟩ := freeSOVars_msoU_bigAnd _ W hpre
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
        rcases hχ with rfl | rfl | rfl
        · simp only [MSOPlusUFormula.freeSOVars_mem, Finset.mem_singleton] at hWχ
          rw [hWχ]; exact hvC
        · simp [freeSOVars_msoU_le] at hWχ
        · simp at hWχ
      · exact hlbl _
    · simp only [MSOPlusUFormula.freeSOVars_mem, Finset.mem_singleton] at hWψ
      rw [hWψ]; exact hlbl _
    · exact freeSOVars_chainRightU_lt hvC hlbl 3 4 2 5 w.tail W hWψ
    · simp only [MSOPlusUFormula.freeSOVars_ex] at hWψ
      obtain ⟨χ, hχ, hWχ⟩ := freeSOVars_msoU_bigAnd _ W hWψ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
      rcases hχ with rfl | rfl | rfl
      · simp only [MSOPlusUFormula.freeSOVars_mem, Finset.mem_singleton] at hWχ; rw [hWχ]; exact hvC
      · simp at hWχ
      · simp at hWχ
    · simp only [freeSOVars_msoU_all, MSOPlusUFormula.freeSOVars_imp,
        MSOPlusUFormula.freeSOVars_mem, Finset.mem_union, Finset.mem_singleton] at hWψ
      rcases hWψ with hpre | rfl
      · obtain ⟨χ, hχ, hWχ⟩ := freeSOVars_msoU_bigAnd _ W hpre
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
        rcases hχ with rfl | rfl | rfl
        · simp only [MSOPlusUFormula.freeSOVars_mem, Finset.mem_singleton] at hWχ
          rw [hWχ]; exact hvC
        · simp at hWχ
        · simp at hWχ
      · exact hlbl _

private theorem realize_initRowU {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    (vF vRow vCell : ℕ) (lbl : TMGridSym Γ Λ → ℕ) (w : List Γ) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (initRowU vF vRow vCell lbl w).Realize v V ↔
      ∀ f₁ r₁, f₁ ∈ V vF → ConsecIn (V vRow) f₁ r₁ →
        ∃ h₀ endW,
          h₀ ∈ V vCell ∧ f₁ < h₀ ∧ h₀ < r₁ ∧
          (∀ c, c ∈ V vCell → f₁ ≤ c → c < h₀ → c ∈ V (lbl (.left default))) ∧
          h₀ ∈ V (lbl (.head default w.headI)) ∧
          IsRightChain (V vCell) (fun s ↦ V (lbl s)) h₀ endW w.tail ∧
          (∃ c, c ∈ V vCell ∧ endW < c ∧ c < r₁) ∧
          (∀ c, c ∈ V vCell → endW < c → c < r₁ → c ∈ V (lbl (.right default))) := by
  simp only [initRowU, realize_msoU_all, MSOPlusUFormula.realize_imp, realize_msoU_and,
    MSOPlusUFormula.realize_mem, MSOPlusUFormula.realize_ex, realize_msoU_bigAnd,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    MSOPlusUFormula.realize_lt, realize_msoU_le,
    realize_consecU (by omega : (0 : ℕ) ≠ 5) (by omega : (1 : ℕ) ≠ 5),
    realize_chainRightU vCell lbl (by omega : (3 : ℕ) ≠ 4) (by omega : (3 : ℕ) ≠ 2)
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

private theorem primrec_initRowU {Γ Λ : Type} [Finite Γ] [Primcodable Γ]
    [Inhabited Γ] [Inhabited Λ] (vF vRow vCell : ℕ) (lbl : TMGridSym Γ Λ → ℕ) :
    Primrec (initRowU vF vRow vCell lbl) := by
  have hheadI : Primrec (List.headI : List Γ → Γ) := by
    have h := Primrec.list_casesOn (f := id) (g := fun _ : List Γ ↦ (default : Γ))
      (h := fun (_ : List Γ) (p : Γ × List Γ) ↦ p.1)
      Primrec.id (Primrec.const default) (Primrec.fst.comp Primrec.snd)
    refine h.of_eq fun w ↦ ?_
    cases w <;> rfl
  have hmemHead : Primrec fun w : List Γ ↦
      MSOPlusUFormula.mem 3 (lbl (.head default w.headI)) :=
    MSOPlusUFormula.primrec_mem.comp (Primrec.const 3)
      ((Primrec.dom_finite fun a : Γ ↦ lbl (.head default a)).comp hheadI)
  have hchain : Primrec fun w : List Γ ↦ chainRightU vCell lbl 3 4 2 5 w.tail :=
    (primrec_chainRightU vCell lbl 3 4 2 5).comp Primrec.list_tail
  have hlist : Primrec fun w : List Γ ↦ [
      MSOPlusUFormula.mem 3 vCell, .lt 0 3, .lt 3 1,
      msoU_all 4 (.imp (msoU_bigAnd [.mem 4 vCell, msoU_le 0 4, .lt 4 3])
        (.mem 4 (lbl (.left default)))),
      .mem 3 (lbl (.head default w.headI)),
      chainRightU vCell lbl 3 4 2 5 w.tail,
      .ex 4 (msoU_bigAnd [.mem 4 vCell, .lt 2 4, .lt 4 1]),
      msoU_all 4 (.imp (msoU_bigAnd [.mem 4 vCell, .lt 2 4, .lt 4 1])
        (.mem 4 (lbl (.right default))))] :=
    Primrec.list_cons.comp (Primrec.const _)
      (Primrec.list_cons.comp (Primrec.const _)
        (Primrec.list_cons.comp (Primrec.const _)
          (Primrec.list_cons.comp (Primrec.const _)
            (Primrec.list_cons.comp hmemHead
              (Primrec.list_cons.comp hchain
                (Primrec.list_cons.comp (Primrec.const _)
                  (Primrec.list_cons.comp (Primrec.const _) (Primrec.const []))))))))
  exact primrec_msoU_all.comp (Primrec.const 0)
    (primrec_msoU_all.comp (Primrec.const 1)
      (MSOPlusUFormula.primrec_imp.comp (Primrec.const _)
        (MSOPlusUFormula.primrec_ex.comp (Primrec.const 3)
          (MSOPlusUFormula.primrec_ex.comp (Primrec.const 2)
            (primrec_msoU_bigAnd.comp hlist)))))

private noncomputable def compiledGridSentenceU {Γ Λ : Type}
    [Fintype Γ] [Inhabited Γ] [Fintype Λ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (w : List Γ) : MSOPlusUFormula :=
  exSetRangeU 0 (3 + Fintype.card (TMGridSym Γ Λ))
    (msoU_and (langUToMSOPlusU (gridFixedPart M)) (initRowU 0 1 2 (gridLblVar Γ Λ) w))

private theorem isSentence_compiledGridSentenceU {Γ Λ : Type}
    [Fintype Γ] [Inhabited Γ] [Fintype Λ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (w : List Γ) :
    (compiledGridSentenceU M w).IsSentence := by
  rw [MSOPlusUFormula.isSentence_iff]
  constructor
  · rw [compiledGridSentenceU, freeFOVars_exSetRangeU, freeFOVars_msoU_and,
      freeFOVars_initRowU, Finset.union_empty]
    exact Finset.subset_empty.1
      (freeFOVars_gridFixedPart M ▸ freeFOVars_langUToMSOPlusU (gridFixedPart M))
  · ext Z
    rw [compiledGridSentenceU, freeSOVars_exSetRangeU, freeSOVars_msoU_and, Finset.mem_union]
    simp only [Finset.notMem_empty, iff_false]
    rintro ⟨h1 | h2, hnot⟩
    · exact hnot ⟨Nat.zero_le _, by
        have := freeSOVars_gridFixedPart_lt M Z (freeSOVars_langUToMSOPlusU _ h1); omega⟩
    · exact hnot ⟨Nat.zero_le _, by
        have := freeSOVars_initRowU_lt (by omega) (by omega) (by omega)
          (fun s ↦ gridLblVar_lt s) w Z h2
        omega⟩

private theorem holds_compiledGridSentenceU_iff {Γ Λ : Type}
    [Fintype Γ] [Inhabited Γ] [Fintype Λ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (w : List Γ) :
    (compiledGridSentenceU M w).Holds ↔ (localGridSentence M w).Holds langU := by
  rw [MSOPlusUFormula.holds_iff, MSOPlusLFormula.holds_iff, compiledGridSentenceU,
    localGridSentence_eq, realize_exSetRangeU,
    realize_exSetRange_zero (freeSOVars_localGridBody_lt M w)]
  simp only [realize_msoU_and, realize_langUToMSOPlusU, realize_initRowU,
    localGridBody_eq, gridFixedPart_eq, MSOPlusLFormula.realize_bigAnd,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, realize_initRowFormula]
  constructor
  · rintro ⟨V', _, ⟨h1, h2, h3, h4, h5, h6, h8, h9⟩, h7⟩
    exact ⟨V', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  · rintro ⟨V, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨fun W ↦ if W < 3 + Fintype.card (TMGridSym Γ Λ) then V W else ∅,
      fun W hW ↦ by simp [show ¬ W < 3 + Fintype.card (TMGridSym Γ Λ) by omega], ?_⟩
    have hV_agree : ∀ ψ : MSOPlusLFormula Bool,
        (∀ W ∈ ψ.freeSOVars, W < 3 + Fintype.card (TMGridSym Γ Λ)) →
        (ψ.Realize langU (fun _ ↦ 0)
          (fun W ↦ if W < 3 + Fintype.card (TMGridSym Γ Λ) then V W else ∅) ↔
          ψ.Realize langU (fun _ ↦ 0) V) := fun ψ hψ ↦
      MSOPlusLFormula.realize_congr (fun _ _ ↦ rfl) fun X hX ↦ by simp [hψ X hX]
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
    · have hlv : ∀ s : TMGridSym Γ Λ,
          (if gridLblVar Γ Λ s < 3 + Fintype.card (TMGridSym Γ Λ) then V (gridLblVar Γ Λ s)
            else ∅) = V (gridLblVar Γ Λ s) := fun s ↦ by simp only [gridLblVar_lt s, ↓reduceIte]
      simpa only [show (0 : ℕ) < 3 + Fintype.card (TMGridSym Γ Λ) by omega,
        show (1 : ℕ) < 3 + Fintype.card (TMGridSym Γ Λ) by omega,
        show (2 : ℕ) < 3 + Fintype.card (TMGridSym Γ Λ) by omega, ↓reduceIte, hlv] using h7

/-- **Bojańczyk–Parys–Toruńczyk (2016) Theorem 1.1**: No computable Boolean procedure decides truth
of `MSO+U` sentences in `(ω, <)`. -/
theorem not_exists_decider_msoPlusU :
    ¬ ∃ f : MSOPlusUFormula → Bool, Computable f ∧
        ∀ φ : MSOPlusUFormula, φ.IsSentence → (f φ = true ↔ φ.Holds) := by
  rintro ⟨f, hf_comp, hf_spec⟩
  apply ComputablePred.halting_problem 0
  have hcomp_sent : Primrec (compiledGridSentenceU TM0.Universal.M₀') :=
    (primrec_exSetRangeU 0 (3 + Fintype.card (TMGridSym TM0TapeΓ _))).comp
      (primrec_msoU_and.comp (Primrec.const _)
        (primrec_initRowU 0 1 2 (gridLblVar TM0TapeΓ _)))
  have hred : Primrec fun c : Nat.Partrec.Code ↦
      compiledGridSentenceU TM0.Universal.M₀' (TM0.Universal.input (Encodable.encode c)) :=
    hcomp_sent.comp (TM0.Universal.primrec_input.comp Primrec.encode)
  refine ComputablePred.computable_iff.2 ⟨_, hf_comp.comp hred.to_comp, funext fun c ↦ propext ?_⟩
  rw [hf_spec _ (isSentence_compiledGridSentenceU _ _), holds_compiledGridSentenceU_iff,
    holds_localGridSentence_iff, hasValidTMGrid_univ_iff, Denumerable.ofNat_encode]

/-- **Bojańczyk–Parys–Toruńczyk (2016) Theorem 1.1**: The set of true `MSO+U` sentences in `(ω, <)`
is undecidable (`¬ ComputablePred`). -/
theorem undecidable_msoPlusU :
    ¬ ComputablePred fun φ : MSOPlusUFormula ↦ φ.IsSentence ∧ φ.Holds := by
  intro h
  obtain ⟨f, hf_comp, hf_spec⟩ := ComputablePred.computable_iff.1 h
  refine not_exists_decider_msoPlusU ⟨f, hf_comp, fun φ hφ ↦ ?_⟩
  have hEq := congrFun hf_spec φ
  rw [← hEq]
  exact ⟨fun h1 ↦ h1.2, fun h2 ↦ ⟨hφ, h2⟩⟩

end Papers.arxiv_2002_09393
