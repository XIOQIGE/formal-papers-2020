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

public import Papers.arxiv_2002_09393.LocalGrid
public import Papers.arxiv_2002_09393.RowMatchFormula

/-!
# Core `MSO+langU` Building Blocks for `TM0` Computation Grids

This module defines the reusable `MSO+langU` building blocks shared by the halting-grid sentence
(`localGridSentence`) and the separator-marked loop representation formula (`markedLoopRepFormula`):
contiguous second-order existential quantification (`exSetRange`), constant-FO-variable chains
(`chainRightAux`), grid-symbol partitions (`lblPartitionFormula`), per-row local constraints
(`rowLocalFormula`), initial-row matching (`initRowFormula`), and halting last-row checking
(`haltingLastRowFormula`).

## Main definitions

* `Papers.arxiv_2002_09393.exSetRange`: existential quantification over a contiguous block of SO
  variables.
* `Papers.arxiv_2002_09393.chainRightAux`: alternating 4-FO-variable chain formula for `.right`
  tape symbols.
* `Papers.arxiv_2002_09393.lblPartitionFormula`, `Papers.arxiv_2002_09393.rowLocalFormula`,
  `Papers.arxiv_2002_09393.initRowFormula`, `Papers.arxiv_2002_09393.haltingLastRowFormula`.

## Main results

* `Papers.arxiv_2002_09393.realize_exSetRange_zero`,
  `Papers.arxiv_2002_09393.primrec_exSetRange`.
* `Papers.arxiv_2002_09393.realize_chainRightAux`,
  `Papers.arxiv_2002_09393.primrec_chainRightAux`.
* `Papers.arxiv_2002_09393.realize_initRowFormula`,
  `Papers.arxiv_2002_09393.primrec_initRowFormula`.
-/

public section

namespace Papers.arxiv_2002_09393

open Turing

/-! ### Contiguous second-order existential quantification -/

/-- Existential quantification over the contiguous block of SO variables
`start, start + 1, ..., start + count - 1`. -/
def exSetRange (start count : ℕ) (φ : MSOPlusLFormula Bool) : MSOPlusLFormula Bool :=
  match count with
  | 0 => φ
  | n + 1 => .exSet start (exSetRange (start + 1) n φ)

/-- Free FO variables of `exSetRange`. -/
theorem freeFOVars_exSetRange (start count : ℕ) (φ : MSOPlusLFormula Bool) :
    (exSetRange start count φ).freeFOVars = φ.freeFOVars := by
  induction count generalizing start with
  | zero => rfl
  | succ n ih =>
    simp only [exSetRange, MSOPlusLFormula.freeFOVars_exSet, ih]

/-- Free SO variables of `exSetRange`. -/
theorem freeSOVars_exSetRange (start count : ℕ) (φ : MSOPlusLFormula Bool) :
    (exSetRange start count φ).freeSOVars =
      φ.freeSOVars.filter (fun W ↦ ¬ (start ≤ W ∧ W < start + count)) := by
  induction count generalizing start with
  | zero =>
    ext W
    simp [exSetRange]
  | succ n ih =>
    ext W
    simp only [exSetRange, MSOPlusLFormula.freeSOVars_exSet, Finset.mem_erase, ih,
      Finset.mem_filter]
    constructor
    · rintro ⟨hne, hW, hnot⟩
      exact ⟨hW, fun h ↦ hnot ⟨by omega, by omega⟩⟩
    · rintro ⟨hW, hnot⟩
      refine ⟨?_, hW, fun h ↦ hnot ⟨by omega, by omega⟩⟩
      intro heq
      exact hnot ⟨by omega, by omega⟩

/-- Semantics of `exSetRange`. -/
theorem realize_exSetRange (start count : ℕ) (φ : MSOPlusLFormula Bool)
    (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (exSetRange start count φ).Realize langU v V ↔
      ∃ f : ℕ → Set ℕ,
        φ.Realize langU v (fun W ↦ if start ≤ W ∧ W < start + count then f W else V W) := by
  induction count generalizing start V with
  | zero =>
    simp only [exSetRange, Nat.add_zero]
    constructor
    · intro h
      refine ⟨V, ?_⟩
      convert h using 1
      funext W
      simp [show ¬ (start ≤ W ∧ W < start) by omega]
    · rintro ⟨f, h⟩
      convert h using 1
      funext W
      simp [show ¬ (start ≤ W ∧ W < start) by omega]
  | succ n ih =>
    simp only [exSetRange, MSOPlusLFormula.realize_exSet, ih]
    constructor
    · rintro ⟨S, f, h⟩
      refine ⟨Function.update f start S, ?_⟩
      convert h using 1
      funext W
      split_ifs with h1 h2 h3
      · exact Function.update_of_ne (by omega : W ≠ start) S f
      · rcases show start = W by omega with rfl
        simp
      · omega
      · exact (Function.update_of_ne (by omega : W ≠ start) S V).symm
    · rintro ⟨f, h⟩
      refine ⟨f start, f, ?_⟩
      convert h using 1
      funext W
      split_ifs with h1 h2 h3
      · rfl
      · omega
      · rcases show start = W by omega with rfl
        simp
      · exact Function.update_of_ne (by omega : W ≠ start) (f start) V

/-- Semantics of `exSetRange 0 count φ` when all free SO variables of `φ` lie below `count`. -/
theorem realize_exSetRange_zero {count : ℕ} {φ : MSOPlusLFormula Bool}
    (hSO : ∀ W ∈ φ.freeSOVars, W < count) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (exSetRange 0 count φ).Realize langU v V ↔ ∃ V' : ℕ → Set ℕ, φ.Realize langU v V' := by
  rw [realize_exSetRange]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f, (MSOPlusLFormula.realize_congr (fun _ _ ↦ rfl) fun W hW ↦ ?_).1 hf⟩
    have hlt := hSO W hW
    simp [hlt]
  · rintro ⟨V', hV'⟩
    refine ⟨V', (MSOPlusLFormula.realize_congr (fun _ _ ↦ rfl) fun W hW ↦ ?_).2 hV'⟩
    have hlt := hSO W hW
    simp [hlt]

/-- `exSetRange start count` is primitive recursive in its body formula. -/
theorem primrec_exSetRange (start count : ℕ) : Primrec (exSetRange start count) := by
  induction count generalizing start with
  | zero => exact Primrec.id
  | succ n ih =>
    exact (MSOPlusLFormula.primrec_exSet.comp (Primrec.const start) (ih (start + 1)))

/-! ### Constant-FO-variable chain formula for `w.tail` -/

/-- Semantic chain predicate matching `as : List Γ` as consecutive `.right`-labeled cells in `C`
starting strictly after `x` and ending at `y`. -/
def IsRightChain {Γ Λ : Type} (C : Set ℕ) (lbl : TMGridSym Γ Λ → Set ℕ) :
    ℕ → ℕ → List Γ → Prop
  | x, y, [] => x = y
  | x, y, a :: as =>
    ∃ x', ConsecIn C x x' ∧ x' ∈ lbl (.right a) ∧ IsRightChain C lbl x' y as

/-- Nil equation for `IsRightChain`. -/
@[simp] theorem isRightChain_nil {Γ Λ : Type} (C : Set ℕ) (lbl : TMGridSym Γ Λ → Set ℕ)
    (x y : ℕ) :
    IsRightChain C lbl x y [] ↔ x = y := by rfl

/-- Cons equation for `IsRightChain`. -/
theorem isRightChain_cons {Γ Λ : Type} (C : Set ℕ) (lbl : TMGridSym Γ Λ → Set ℕ)
    (x y : ℕ) (a : Γ) (as : List Γ) :
    IsRightChain C lbl x y (a :: as) ↔
      ∃ x', ConsecIn C x x' ∧ x' ∈ lbl (.right a) ∧ IsRightChain C lbl x' y as := by rfl

/-- Alternating-variable `MSO+langU` formula realizing `IsRightChain` using only the 4 FO variables
`{cur, next, endVar, tmp}`. -/
def chainRightAux {Γ Λ : Type} (vCell : ℕ) (lbl : TMGridSym Γ Λ → ℕ)
    (cur next endVar tmp : ℕ) : List Γ → MSOPlusLFormula Bool
  | [] => .eq cur endVar
  | a :: as =>
    .ex next (.bigAnd [
      consecInFormula vCell cur next tmp,
      .mem next (lbl (.right a)),
      chainRightAux vCell lbl next cur endVar tmp as])

/-- Free FO variables of `chainRightAux`. -/
theorem freeFOVars_chainRightAux {Γ Λ : Type} (vCell : ℕ) (lbl : TMGridSym Γ Λ → ℕ)
    (cur next endVar tmp : ℕ) (hce : cur ≠ endVar) (hne : next ≠ endVar) (as : List Γ) :
    (chainRightAux vCell lbl cur next endVar tmp as).freeFOVars ⊆ {cur, endVar} := by
  induction as generalizing cur next with
  | nil =>
    intro a ha
    simpa [chainRightAux] using ha
  | cons b bs ih =>
    intro a ha
    simp only [chainRightAux, MSOPlusLFormula.freeFOVars_ex, Finset.mem_erase] at ha
    obtain ⟨hnanext, hbig⟩ := ha
    have hsub := freeFOVars_bigAnd_subset (s := {cur, next, endVar}) (fun ψ hψ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl
      · intro c hc
        have := freeFOVars_consecInFormula vCell cur next tmp hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl <;> simp
      · intro c hc
        simp only [MSOPlusLFormula.freeFOVars_mem, Finset.mem_singleton] at hc
        simp [hc]
      · intro c hc
        have := ih next cur hne hce hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl <;> simp) hbig
    simp only [Finset.mem_insert, Finset.mem_singleton] at hsub ⊢
    rcases hsub with rfl | rfl | rfl
    · left; rfl
    · exact absurd rfl hnanext
    · right; rfl

/-- Free SO variables of `chainRightAux` lie below `bound` whenever `vCell` and all `lbl (.right a)`
do. -/
theorem freeSOVars_chainRightAux_lt {Γ Λ : Type} {vCell bound : ℕ} {lbl : TMGridSym Γ Λ → ℕ}
    (hvC : vCell < bound) (hlbl : ∀ s, lbl s < bound) (cur next endVar tmp : ℕ) (as : List Γ) :
    ∀ W ∈ (chainRightAux vCell lbl cur next endVar tmp as).freeSOVars, W < bound := by
  induction as generalizing cur next with
  | nil =>
    intro W hW
    simp [chainRightAux] at hW
  | cons b bs ih =>
    intro W hW
    simp only [chainRightAux, MSOPlusLFormula.freeSOVars_ex] at hW
    have hsub := freeSOVars_bigAnd_subset (s := Finset.range bound) (fun ψ hψ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl
      · intro U hU
        have := Finset.mem_singleton.1 (freeSOVars_consecInFormula vCell cur next tmp hU)
        rw [Finset.mem_range]; omega
      · intro U hU
        simp only [MSOPlusLFormula.freeSOVars_mem, Finset.mem_singleton] at hU
        rw [Finset.mem_range, hU]; exact hlbl (.right b)
      · intro U hU
        rw [Finset.mem_range]; exact ih next cur U hU) hW
    exact Finset.mem_range.1 hsub

/-- Semantics of `chainRightAux`. -/
theorem realize_chainRightAux {Γ Λ : Type} {vCell : ℕ} {lbl : TMGridSym Γ Λ → ℕ}
    {cur next endVar tmp : ℕ}
    (hcn : cur ≠ next) (hce : cur ≠ endVar) (hct : cur ≠ tmp)
    (hne : next ≠ endVar) (hnt : next ≠ tmp) (as : List Γ)
    (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (chainRightAux vCell lbl cur next endVar tmp as).Realize langU v V ↔
      IsRightChain (V vCell) (fun s ↦ V (lbl s)) (v cur) (v endVar) as := by
  induction as generalizing cur next v with
  | nil =>
    simp [chainRightAux, IsRightChain]
  | cons b bs ih =>
    simp only [chainRightAux, IsRightChain, MSOPlusLFormula.realize_ex,
      MSOPlusLFormula.realize_bigAnd, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, realize_consecInFormula hct hnt,
      MSOPlusLFormula.realize_mem, Function.update_self, Function.update_of_ne hcn]
    refine exists_congr fun x' ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    rw [ih hcn.symm hne hnt hce hct]
    simp [Function.update_self, Function.update_of_ne hne.symm]

/-- Pair of alternating `chainRightAux` formulas computed simultaneously by `List.rec`, enabling
a direct `Primrec.list_rec` proof. -/
private def chainRightPair {Γ Λ : Type} (vCell : ℕ) (lbl : TMGridSym Γ Λ → ℕ)
    (cur next endVar tmp : ℕ) : List Γ → MSOPlusLFormula Bool × MSOPlusLFormula Bool
  | [] => (.eq cur endVar, .eq next endVar)
  | a :: as =>
    let p := chainRightPair vCell lbl cur next endVar tmp as
    (.ex next (.bigAnd [consecInFormula vCell cur next tmp, .mem next (lbl (.right a)), p.2]),
     .ex cur (.bigAnd [consecInFormula vCell next cur tmp, .mem cur (lbl (.right a)), p.1]))

private theorem chainRightPair_eq {Γ Λ : Type} (vCell : ℕ) (lbl : TMGridSym Γ Λ → ℕ)
    (cur next endVar tmp : ℕ) (as : List Γ) :
    chainRightPair vCell lbl cur next endVar tmp as =
      (chainRightAux vCell lbl cur next endVar tmp as,
       chainRightAux vCell lbl next cur endVar tmp as) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [chainRightPair, chainRightAux, ih]

/-- `chainRightAux` is primitive recursive in the symbol list. -/
theorem primrec_chainRightAux {Γ Λ : Type} [Finite Γ] [Primcodable Γ]
    (vCell : ℕ) (lbl : TMGridSym Γ Λ → ℕ) (cur next endVar tmp : ℕ) :
    Primrec (chainRightAux vCell lbl cur next endVar tmp) := by
  have hlbl_prim : Primrec fun a : Γ ↦ lbl (.right a) := Primrec.dom_finite _
  have hmem1 : Primrec fun a : Γ ↦ MSOPlusLFormula.mem (α := Bool) next (lbl (.right a)) :=
    MSOPlusLFormula.primrec_mem.comp (Primrec.const next) hlbl_prim
  have hmem2 : Primrec fun a : Γ ↦ MSOPlusLFormula.mem (α := Bool) cur (lbl (.right a)) :=
    MSOPlusLFormula.primrec_mem.comp (Primrec.const cur) hlbl_prim
  have hstep1 :
      Primrec fun p : Γ × List Γ × (MSOPlusLFormula Bool × MSOPlusLFormula Bool) ↦
        MSOPlusLFormula.ex next (.bigAnd
          [consecInFormula vCell cur next tmp, .mem next (lbl (.right p.1)), p.2.2.2]) := by
    have hlist :
        Primrec fun p : Γ × List Γ × (MSOPlusLFormula Bool × MSOPlusLFormula Bool) ↦
          [consecInFormula vCell cur next tmp, .mem next (lbl (.right p.1)), p.2.2.2] :=
      Primrec.list_cons.comp (Primrec.const (consecInFormula vCell cur next tmp))
        (Primrec.list_cons.comp (hmem1.comp Primrec.fst)
          (Primrec.list_cons.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
            (Primrec.const [])))
    exact MSOPlusLFormula.primrec_ex.comp (Primrec.const next)
      (MSOPlusLFormula.primrec_bigAnd.comp hlist)
  have hstep2 :
      Primrec fun p : Γ × List Γ × (MSOPlusLFormula Bool × MSOPlusLFormula Bool) ↦
        MSOPlusLFormula.ex cur (.bigAnd
          [consecInFormula vCell next cur tmp, .mem cur (lbl (.right p.1)), p.2.2.1]) := by
    have hlist :
        Primrec fun p : Γ × List Γ × (MSOPlusLFormula Bool × MSOPlusLFormula Bool) ↦
          [consecInFormula vCell next cur tmp, .mem cur (lbl (.right p.1)), p.2.2.1] :=
      Primrec.list_cons.comp (Primrec.const (consecInFormula vCell next cur tmp))
        (Primrec.list_cons.comp (hmem2.comp Primrec.fst)
          (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
            (Primrec.const [])))
    exact MSOPlusLFormula.primrec_ex.comp (Primrec.const cur)
      (MSOPlusLFormula.primrec_bigAnd.comp hlist)
  have hpair : Primrec (chainRightPair vCell lbl cur next endVar tmp) := by
    have hrec := Primrec.list_rec (f := id)
      (g := fun _ : List Γ ↦ (MSOPlusLFormula.eq (α := Bool) cur endVar,
        MSOPlusLFormula.eq (α := Bool) next endVar))
      (h := fun (_ : List Γ)
          (p : Γ × List Γ × (MSOPlusLFormula Bool × MSOPlusLFormula Bool)) ↦
        (MSOPlusLFormula.ex next (.bigAnd
          [consecInFormula vCell cur next tmp, .mem next (lbl (.right p.1)), p.2.2.2]),
         MSOPlusLFormula.ex cur (.bigAnd
          [consecInFormula vCell next cur tmp, .mem cur (lbl (.right p.1)), p.2.2.1])))
      Primrec.id (Primrec.const _)
      (Primrec.pair (hstep1.comp Primrec.snd) (hstep2.comp Primrec.snd))
    refine hrec.of_eq fun as ↦ ?_
    induction as with
    | nil => rfl
    | cons a as ih =>
      simp only [chainRightPair, ← ih]
      rfl
  exact (Primrec.fst.comp hpair).of_eq fun as ↦ by rw [chainRightPair_eq]

/-- Soundness of `IsRightChain` inside a cell slice. -/
theorem isRightChain_slice {Γ Λ : Type} {C : Set ℕ} {lbl : TMGridSym Γ Λ → Set ℕ}
    {f₁ r₁ : ℕ} {as : List Γ} {k x y : ℕ}
    (hk : k < (sliceFinset C f₁ r₁).card)
    (hx : x = (sliceFinset C f₁ r₁).orderEmbOfFin rfl ⟨k, hk⟩)
    (hy : y < r₁)
    (hch : IsRightChain C lbl x y as) :
    ∃ hlen : k + as.length < (sliceFinset C f₁ r₁).card,
      y = (sliceFinset C f₁ r₁).orderEmbOfFin rfl ⟨k + as.length, hlen⟩ ∧
      ∀ i (hi : i < as.length) (hc : k + 1 + i < (sliceFinset C f₁ r₁).card),
        ((sliceFinset C f₁ r₁).orderEmbOfFin rfl ⟨k + 1 + i, hc⟩ : ℕ) ∈ lbl (.right as[i]) := by
  let S := sliceFinset C f₁ r₁
  induction as generalizing k x with
  | nil =>
    simp only [IsRightChain] at hch
    refine ⟨by simpa using hk, by rw [← hch]; exact hx, fun i hi _ ↦ by simp at hi⟩
  | cons a as ih =>
    obtain ⟨x', hcon, hx'lbl, hrest⟩ := hch
    have hcon' := (consecIn_iff C x x').1 hcon
    have hx_le : x < y := by
      have hge : ∀ (bs : List Γ) (u v : ℕ), IsRightChain C lbl u v bs → u ≤ v := by
        intro bs
        induction bs with
        | nil => intro u v h; exact le_of_eq h
        | cons b bs ihb =>
          intro u v ⟨u', hc, _, hr⟩
          exact le_trans (le_of_lt ((consecIn_iff C u u').1 hc).2.2.1) (ihb u' v hr)
      exact lt_of_lt_of_le hcon'.2.2.1 (hge as x' y hrest)
    have hx'lt : x' < r₁ := by
      have hge : ∀ (bs : List Γ) (u v : ℕ), IsRightChain C lbl u v bs → u ≤ v := by
        intro bs
        induction bs with
        | nil => intro u v h; exact le_of_eq h
        | cons b bs ihb =>
          intro u v ⟨u', hc, _, hr⟩
          exact le_trans (le_of_lt ((consecIn_iff C u u').1 hc).2.2.1) (ihb u' v hr)
      exact lt_of_le_of_lt (hge as x' y hrest) hy
    have hmx := mem_sliceFinset_iff.1 (S.orderEmbOfFin_mem rfl ⟨k, hk⟩)
    rw [← hx] at hmx
    have hx'S : x' ∈ S :=
      mem_sliceFinset_iff.2 ⟨le_trans hmx.1 (le_of_lt hcon'.2.2.1), hx'lt, hcon'.2.1⟩
    have hrange := S.range_orderEmbOfFin rfl
    obtain ⟨k', hk'eq⟩ := show x' ∈ Set.range (S.orderEmbOfFin rfl) by rw [hrange]; exact hx'S
    have hk_lt : k < k'.1 := by
      have hlt' : (S.orderEmbOfFin rfl ⟨k, hk⟩ : ℕ) < S.orderEmbOfFin rfl k' := by
        rw [← hx, hk'eq]; exact hcon'.2.2.1
      exact (S.orderEmbOfFin rfl).strictMono.lt_iff_lt.1 hlt'
    have hk'_eq : k'.1 = k + 1 := by
      by_contra hne
      have hlt1 : k + 1 < S.card := by have := k'.2; omega
      have hmid := mem_sliceFinset_iff.1 (S.orderEmbOfFin_mem rfl ⟨k + 1, hlt1⟩)
      have ha : x < S.orderEmbOfFin rfl ⟨k + 1, hlt1⟩ := by
        rw [hx]
        exact (S.orderEmbOfFin rfl).strictMono
          (show (⟨k, hk⟩ : Fin S.card) < ⟨k + 1, hlt1⟩ from Nat.lt_succ_self k)
      have hb : S.orderEmbOfFin rfl ⟨k + 1, hlt1⟩ < x' := by
        rw [← hk'eq]
        exact (S.orderEmbOfFin rfl).strictMono
          (show (⟨k + 1, hlt1⟩ : Fin S.card) < k' from by change k + 1 < k'.1; omega)
      exact hcon'.2.2.2 _ ha hb hmid.2.2
    have hk1 : k + 1 < S.card := by have := k'.2; omega
    have hx'eq : x' = S.orderEmbOfFin rfl ⟨k + 1, hk1⟩ := by
      rw [← hk'eq]; exact congrArg (S.orderEmbOfFin rfl) (Fin.ext hk'_eq)
    obtain ⟨hlen, hy_eq, htail⟩ := ih hk1 hx'eq hrest
    refine ⟨by simp only [List.length_cons]; omega, ?_, ?_⟩
    · rw [hy_eq]; congr 1; apply Fin.ext; simp only [List.length_cons]; omega
    · intro i hi hc
      cases i with
      | zero =>
        have : S.orderEmbOfFin rfl ⟨k + 1 + 0, hc⟩ = x' := hx'eq.symm
        rw [this]; exact hx'lbl
      | succ i =>
        have hi' : i < as.length := by simp only [List.length_cons] at hi; omega
        have hc' : k + 1 + 1 + i < (sliceFinset C f₁ r₁).card := by omega
        have hmem := htail i hi' hc'
        have heq_fin : (⟨k + 1 + (i + 1), hc⟩ : Fin (sliceFinset C f₁ r₁).card) =
            ⟨k + 1 + 1 + i, hc'⟩ := by
          apply Fin.ext; dsimp only; omega
        rw [heq_fin]
        exact hmem

/-- Completeness of `IsRightChain` along consecutive cell positions. -/
theorem isRightChain_of_consec {Γ Λ : Type} {C : Set ℕ} {lbl : TMGridSym Γ Λ → Set ℕ}
    {pos : ℕ → ℕ} {as : List Γ} {k : ℕ}
    (hcon : ∀ i < as.length, ConsecIn C (pos (k + i)) (pos (k + i + 1)))
    (hlbl : ∀ i (hi : i < as.length), pos (k + 1 + i) ∈ lbl (.right as[i])) :
    IsRightChain C lbl (pos k) (pos (k + as.length)) as := by
  induction as generalizing k with
  | nil => rfl
  | cons a as ih =>
    refine ⟨pos (k + 1), hcon 0 (by simp), hlbl 0 (by simp), ?_⟩
    have hrest := ih (k := k + 1)
      (fun i hi ↦ by
        have h := hcon (i + 1) (by simp only [List.length_cons]; omega)
        have h1 : k + (i + 1) = k + 1 + i := by omega
        rwa [h1] at h)
      (fun i hi ↦ by
        have h := hlbl (i + 1) (by simp only [List.length_cons]; omega)
        have h1 : k + 1 + (i + 1) = k + 1 + 1 + i := by omega
        rwa [h1] at h)
    have hend : k + 1 + as.length = k + (a :: as).length := by
      simp only [List.length_cons]; omega
    rwa [hend] at hrest

/-! ### Component formulas of `localGridSentence` -/

/-- Canonical list of all symbols in `TMGridSym Γ Λ`. -/
noncomputable def allGridSyms (Γ Λ : Type) [Fintype Γ] [Fintype Λ] :
    List (TMGridSym Γ Λ) :=
  (Finset.univ : Finset (TMGridSym Γ Λ)).toList

/-- Every grid symbol belongs to `allGridSyms`. -/
theorem mem_allGridSyms {Γ Λ : Type} [Fintype Γ] [Fintype Λ] (s : TMGridSym Γ Λ) :
    s ∈ allGridSyms Γ Λ :=
  Finset.mem_toList.2 (Finset.mem_univ s)

/-- `MSO+langU` formula stating that `lbl` assigns a unique symbol in `TMGridSym Γ Λ` to every
position in `vCell`. -/
noncomputable def lblPartitionFormula (Γ Λ : Type) [Fintype Γ] [Fintype Λ]
    (vCell : ℕ) (lbl : TMGridSym Γ Λ → ℕ) : MSOPlusLFormula Bool :=
  let syms := allGridSyms Γ Λ
  let nePairs := (syms.flatMap fun a ↦ syms.map fun b ↦ (a, b)).filter
    fun p ↦ @decide (p.1 ≠ p.2) (Classical.propDecidable _)
  .all 0 (.imp (.mem 0 vCell) (.and
    (.bigOr (syms.map fun s ↦ .mem 0 (lbl s)))
    (.bigAnd (nePairs.map fun p ↦ .not (.and (.mem 0 (lbl p.1)) (.mem 0 (lbl p.2)))))))

/-- Free FO variables of `lblPartitionFormula`. -/
theorem freeFOVars_lblPartitionFormula (Γ Λ : Type) [Fintype Γ] [Fintype Λ]
    (vCell : ℕ) (lbl : TMGridSym Γ Λ → ℕ) :
    (lblPartitionFormula Γ Λ vCell lbl).freeFOVars = ∅ := by
  ext a
  simp only [lblPartitionFormula, MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_imp,
    MSOPlusLFormula.freeFOVars_mem, MSOPlusLFormula.freeFOVars_and, Finset.mem_erase,
    Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, iff_false]
  rintro ⟨hne0, rfl | h1 | h2⟩
  · exact hne0 rfl
  · have := freeFOVars_bigOr_subset (s := {0}) (fun ψ hψ ↦ by
      obtain ⟨s, _, rfl⟩ := List.mem_map.1 hψ; intro c hc; simpa using hc) h1
    exact hne0 (Finset.mem_singleton.1 this)
  · have := freeFOVars_bigAnd_subset (s := {0}) (fun ψ hψ ↦ by
      obtain ⟨p, _, rfl⟩ := List.mem_map.1 hψ; intro c hc; simpa using hc) h2
    exact hne0 (Finset.mem_singleton.1 this)

/-- Free SO variables of `lblPartitionFormula`. -/
theorem freeSOVars_lblPartitionFormula_lt {Γ Λ : Type} [Fintype Γ] [Fintype Λ]
    {vCell bound : ℕ} {lbl : TMGridSym Γ Λ → ℕ}
    (hvC : vCell < bound) (hlbl : ∀ s, lbl s < bound) :
    ∀ W ∈ (lblPartitionFormula Γ Λ vCell lbl).freeSOVars, W < bound := by
  intro W hW
  simp only [lblPartitionFormula, MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp,
    MSOPlusLFormula.freeSOVars_mem, MSOPlusLFormula.freeSOVars_and, Finset.mem_union,
    Finset.mem_singleton] at hW
  rcases hW with rfl | h1 | h2
  · exact hvC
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

/-- Semantics of `lblPartitionFormula`. -/
theorem realize_lblPartitionFormula {Γ Λ : Type} [Fintype Γ] [Fintype Λ]
    (vCell : ℕ) (lbl : TMGridSym Γ Λ → ℕ) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (lblPartitionFormula Γ Λ vCell lbl).Realize langU v V ↔
      ∀ x ∈ V vCell,
        (∃ a : TMGridSym Γ Λ, x ∈ V (lbl a)) ∧
        (∀ a b : TMGridSym Γ Λ, x ∈ V (lbl a) → x ∈ V (lbl b) → a = b) := by
  simp only [lblPartitionFormula, MSOPlusLFormula.realize_all, MSOPlusLFormula.realize_imp,
    MSOPlusLFormula.realize_mem, MSOPlusLFormula.realize_and, MSOPlusLFormula.realize_bigOr,
    MSOPlusLFormula.realize_bigAnd, List.mem_map, List.mem_filter,
    List.mem_flatMap, decide_eq_true_eq, Function.update_self]
  refine forall_congr' fun x ↦ imp_congr_right fun _ ↦ and_congr ?_ ?_
  · constructor
    · rintro ⟨_, ⟨s, _, rfl⟩, hs⟩
      simp only [MSOPlusLFormula.realize_mem, Function.update_self] at hs
      exact ⟨s, hs⟩
    · rintro ⟨s, hs⟩
      refine ⟨_, ⟨s, mem_allGridSyms s, rfl⟩, ?_⟩
      simpa [MSOPlusLFormula.realize_mem] using hs
  · constructor
    · intro h a b ha hb
      by_contra hne
      have hnot := h _ ⟨(a, b), ⟨⟨a, mem_allGridSyms a, b, mem_allGridSyms b, rfl⟩, hne⟩, rfl⟩
      simp only [MSOPlusLFormula.realize_not, MSOPlusLFormula.realize_and,
        MSOPlusLFormula.realize_mem, Function.update_self] at hnot
      exact hnot ⟨ha, hb⟩
    · rintro h _ ⟨⟨a, b⟩, ⟨_, hne⟩, rfl⟩
      simp only [MSOPlusLFormula.realize_not, MSOPlusLFormula.realize_and,
        MSOPlusLFormula.realize_mem, Function.update_self]
      rintro ⟨ha, hb⟩
      exact hne (h a b ha hb)

/-- `MSO+langU` formula expressing the per-row local constraints: every row `[r₁, r₂)` has at least
2 cells, starts with a left-edge cell, ends with a right-edge cell, and satisfies `tmHoriz` on
every adjacent pair of cells. -/
noncomputable def rowLocalFormula (Γ Λ : Type) [Fintype Γ] [Fintype Λ]
    (vRow vCell : ℕ) (lbl : TMGridSym Γ Λ → ℕ) : MSOPlusLFormula Bool :=
  let syms := allGridSyms Γ Λ
  let leftSyms := syms.filter fun s ↦ @decide (tmIsLeftEdge s) (Classical.propDecidable _)
  let rightSyms := syms.filter fun s ↦ @decide (tmIsRightEdge s) (Classical.propDecidable _)
  let horizPairs := (syms.flatMap fun a ↦ syms.map fun b ↦ (a, b)).filter
    fun p ↦ @decide (tmHoriz p.1 p.2) (Classical.propDecidable _)
  .all 0 (.all 1 (.imp (consecInFormula vRow 0 1 4) (.bigAnd [
    .ex 2 (.bigAnd [.mem 2 vCell, .lt 0 2, .lt 2 1]),
    .bigOr (leftSyms.map fun s ↦ .mem 0 (lbl s)),
    .all 2 (.imp (isLastInFrameFormula vRow vCell 2 4)
      (.bigOr (rightSyms.map fun s ↦ .mem 2 (lbl s)))),
    .all 2 (.all 3 (.imp (.bigAnd [.le 0 2, .lt 3 1, consecInFormula vCell 2 3 4])
      (.bigOr (horizPairs.map fun p ↦ .and (.mem 2 (lbl p.1)) (.mem 3 (lbl p.2))))))])))

/-- Free FO variables of `rowLocalFormula`. -/
theorem freeFOVars_rowLocalFormula (Γ Λ : Type) [Fintype Γ] [Fintype Λ]
    (vRow vCell : ℕ) (lbl : TMGridSym Γ Λ → ℕ) :
    (rowLocalFormula Γ Λ vRow vCell lbl).freeFOVars = ∅ := by
  ext a
  simp only [rowLocalFormula, MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_imp,
    Finset.mem_erase, Finset.mem_union, Finset.notMem_empty, iff_false]
  rintro ⟨ha0, ha1, hcon | hbig⟩
  · have := freeFOVars_consecInFormula vRow 0 1 4 hcon
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> omega
  · have hsub := freeFOVars_bigAnd_subset (s := {0, 1}) (fun ψ hψ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl
      · intro b hb
        simp only [MSOPlusLFormula.freeFOVars_ex, Finset.mem_erase] at hb
        have := freeFOVars_bigAnd_subset (s := {0, 1, 2}) (fun χ hχ ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
          rcases hχ with rfl | rfl | rfl <;> intro c hc <;> simp at hc ⊢ <;> tauto) hb.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl
        · left; rfl
        · right; rfl
        · exact absurd rfl hb.1
      · refine freeFOVars_bigOr_subset fun χ hχ ↦ ?_
        obtain ⟨s, _, rfl⟩ := List.mem_map.1 hχ
        intro b hb; simp only [MSOPlusLFormula.freeFOVars_mem, Finset.mem_singleton] at hb
        simp [hb]
      · intro b hb
        simp only [MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_imp,
          Finset.mem_erase, Finset.mem_union] at hb
        rcases hb with ⟨hb2, hlast | hor⟩
        · have := freeFOVars_isLastInFrameFormula vRow vCell 2 4 hlast
          exact absurd (Finset.mem_singleton.1 this) hb2
        · have := freeFOVars_bigOr_subset (s := {2}) (fun χ hχ ↦ by
            obtain ⟨s, _, rfl⟩ := List.mem_map.1 hχ; intro c hc; simpa using hc) hor
          exact absurd (Finset.mem_singleton.1 this) hb2
      · intro b hb
        simp only [MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_imp,
          Finset.mem_erase, Finset.mem_union] at hb
        rcases hb with ⟨hb2, hb3, hpre | hor⟩
        · have := freeFOVars_bigAnd_subset (s := {0, 1, 2, 3}) (fun χ hχ ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
            rcases hχ with rfl | rfl | rfl
            · intro c hc; simp at hc ⊢; tauto
            · intro c hc; simp at hc ⊢; tauto
            · intro c hc
              have := freeFOVars_consecInFormula vCell 2 3 4 hc
              simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
              rcases this with rfl | rfl <;> simp) hpre
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl
          · left; rfl
          · right; rfl
          · exact absurd rfl hb2
          · exact absurd rfl hb3
        · have := freeFOVars_bigOr_subset (s := {2, 3}) (fun χ hχ ↦ by
            obtain ⟨p, _, rfl⟩ := List.mem_map.1 hχ; intro c hc; simpa using hc) hor
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl
          · exact absurd rfl hb2
          · exact absurd rfl hb3) hbig
    simp only [Finset.mem_insert, Finset.mem_singleton] at hsub
    rcases hsub with rfl | rfl <;> omega

/-- Free SO variables of `rowLocalFormula`. -/
theorem freeSOVars_rowLocalFormula_lt {Γ Λ : Type} [Fintype Γ] [Fintype Λ]
    {vRow vCell bound : ℕ} {lbl : TMGridSym Γ Λ → ℕ}
    (hvR : vRow < bound) (hvC : vCell < bound) (hlbl : ∀ s, lbl s < bound) :
    ∀ W ∈ (rowLocalFormula Γ Λ vRow vCell lbl).freeSOVars, W < bound := by
  intro W hW
  simp only [rowLocalFormula, MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp,
    Finset.mem_union] at hW
  rcases hW with hcon | hbig
  · have := Finset.mem_singleton.1 (freeSOVars_consecInFormula vRow 0 1 4 hcon)
    omega
  · have hsub := freeSOVars_bigAnd_subset (s := Finset.range bound) (fun ψ hψ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl
      · intro U hU
        simp only [MSOPlusLFormula.freeSOVars_ex] at hU
        have := freeSOVars_bigAnd_subset (s := {vCell}) (fun χ hχ ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
          rcases hχ with rfl | rfl | rfl <;> intro R hR <;> simp at hR; simp [hR]) hU
        rw [Finset.mem_range, Finset.mem_singleton.1 this]; exact hvC
      · refine freeSOVars_bigOr_subset fun χ hχ ↦ ?_
        obtain ⟨s, _, rfl⟩ := List.mem_map.1 hχ
        intro U hU; simp only [MSOPlusLFormula.freeSOVars_mem, Finset.mem_singleton] at hU
        rw [Finset.mem_range, hU]; exact hlbl s
      · intro U hU
        simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp,
          Finset.mem_union] at hU
        rcases hU with hlast | hor
        · have := freeSOVars_isLastInFrameFormula vRow vCell 2 4 hlast
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rw [Finset.mem_range]; rcases this with rfl | rfl <;> omega
        · exact freeSOVars_bigOr_subset (fun χ hχ ↦ by
            obtain ⟨s, _, rfl⟩ := List.mem_map.1 hχ
            intro R hR; simp only [MSOPlusLFormula.freeSOVars_mem, Finset.mem_singleton] at hR
            rw [Finset.mem_range, hR]; exact hlbl s) hor
      · intro U hU
        simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp,
          Finset.mem_union] at hU
        rcases hU with hpre | hor
        · have := freeSOVars_bigAnd_subset (s := {vCell}) (fun χ hχ ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
            rcases hχ with rfl | rfl | rfl
            · intro R hR; simp at hR
            · intro R hR; simp at hR
            · exact freeSOVars_consecInFormula vCell 2 3 4) hpre
          rw [Finset.mem_range, Finset.mem_singleton.1 this]; exact hvC
        · exact freeSOVars_bigOr_subset (fun χ hχ ↦ by
            obtain ⟨p, _, rfl⟩ := List.mem_map.1 hχ
            intro R hR
            simp only [MSOPlusLFormula.freeSOVars_and, MSOPlusLFormula.freeSOVars_mem,
              Finset.mem_union, Finset.mem_singleton] at hR
            rw [Finset.mem_range]
            rcases hR with rfl | rfl
            · exact hlbl p.1
            · exact hlbl p.2) hor) hbig
    exact Finset.mem_range.1 hsub

/-- Semantics of `rowLocalFormula`. -/
theorem realize_rowLocalFormula {Γ Λ : Type} [Fintype Γ] [Fintype Λ]
    (vRow vCell : ℕ) (lbl : TMGridSym Γ Λ → ℕ) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (rowLocalFormula Γ Λ vRow vCell lbl).Realize langU v V ↔
      ∀ r₁ r₂, ConsecIn (V vRow) r₁ r₂ →
        (∃ c ∈ V vCell, r₁ < c ∧ c < r₂) ∧
        (∃ s, r₁ ∈ V (lbl s) ∧ tmIsLeftEdge s) ∧
        (∀ c, IsLastInFrame (V vRow) (V vCell) c → ∃ s, c ∈ V (lbl s) ∧ tmIsRightEdge s) ∧
        (∀ x y, r₁ ≤ x → y < r₂ → ConsecIn (V vCell) x y →
          ∃ a b, x ∈ V (lbl a) ∧ y ∈ V (lbl b) ∧ tmHoriz a b) := by
  simp only [rowLocalFormula, MSOPlusLFormula.realize_all, MSOPlusLFormula.realize_imp,
    MSOPlusLFormula.realize_bigAnd, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, MSOPlusLFormula.realize_ex, MSOPlusLFormula.realize_mem,
    MSOPlusLFormula.realize_lt, MSOPlusLFormula.realize_le, MSOPlusLFormula.realize_bigOr,
    List.mem_map, List.mem_filter, List.mem_flatMap, decide_eq_true_eq,
    realize_consecInFormula (by omega : (0 : ℕ) ≠ 4) (by omega : (1 : ℕ) ≠ 4),
    realize_consecInFormula (by omega : (2 : ℕ) ≠ 4) (by omega : (3 : ℕ) ≠ 4),
    realize_isLastInFrameFormula (by omega : (2 : ℕ) < 4),
    Function.update_self,
    Function.update_of_ne (by omega : (0 : ℕ) ≠ 1),
    Function.update_of_ne (by omega : (0 : ℕ) ≠ 2),
    Function.update_of_ne (by omega : (0 : ℕ) ≠ 3),
    Function.update_of_ne (by omega : (1 : ℕ) ≠ 2),
    Function.update_of_ne (by omega : (1 : ℕ) ≠ 3),
    Function.update_of_ne (by omega : (2 : ℕ) ≠ 3), and_imp]
  refine forall_congr' fun r₁ ↦ forall_congr' fun r₂ ↦ imp_congr_right fun _ ↦
    and_congr Iff.rfl (and_congr ?_ (and_congr ?_ ?_))
  · constructor
    · rintro ⟨_, ⟨s, ⟨_, hs⟩, rfl⟩, hmem⟩
      simp only [MSOPlusLFormula.realize_mem, Function.update_of_ne (by omega : (0 : ℕ) ≠ 1),
        Function.update_self] at hmem
      exact ⟨s, hmem, hs⟩
    · rintro ⟨s, hmem, hs⟩
      refine ⟨_, ⟨s, ⟨mem_allGridSyms s, hs⟩, rfl⟩, ?_⟩
      simpa [MSOPlusLFormula.realize_mem, Function.update_of_ne (by omega : (0 : ℕ) ≠ 1)] using hmem
  · refine forall_congr' fun c ↦ imp_congr_right fun _ ↦ ?_
    constructor
    · rintro ⟨_, ⟨s, ⟨_, hs⟩, rfl⟩, hmem⟩
      simp only [MSOPlusLFormula.realize_mem, Function.update_self] at hmem
      exact ⟨s, hmem, hs⟩
    · rintro ⟨s, hmem, hs⟩
      refine ⟨_, ⟨s, ⟨mem_allGridSyms s, hs⟩, rfl⟩, ?_⟩
      simpa [MSOPlusLFormula.realize_mem] using hmem
  · refine forall_congr' fun x ↦ forall_congr' fun y ↦
      imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
    constructor
    · rintro ⟨_, ⟨⟨a, b⟩, ⟨_, hab⟩, rfl⟩, hxy⟩
      simp only [MSOPlusLFormula.realize_and, MSOPlusLFormula.realize_mem, Function.update_self,
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 3)] at hxy
      exact ⟨a, b, hxy.1, hxy.2, hab⟩
    · rintro ⟨a, b, hx, hy, hab⟩
      refine ⟨_, ⟨(a, b), ⟨⟨a, mem_allGridSyms a, b, mem_allGridSyms b, rfl⟩, hab⟩, rfl⟩, ?_⟩
      simp only [MSOPlusLFormula.realize_and, MSOPlusLFormula.realize_mem, Function.update_self,
        Function.update_of_ne (by omega : (2 : ℕ) ≠ 3)]
      exact ⟨hx, hy⟩

/-- `MSO+langU` formula enforcing `IsTMInitRow w` on the first row of every frame. -/
def initRowFormula {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    (vF vRow vCell : ℕ) (lbl : TMGridSym Γ Λ → ℕ) (w : List Γ) : MSOPlusLFormula Bool :=
  .all 0 (.all 1 (.imp (.and (.mem 0 vF) (consecInFormula vRow 0 1 5))
    (.ex 3 (.ex 2 (.bigAnd [
      .mem 3 vCell, .lt 0 3, .lt 3 1,
      .all 4 (.imp (.bigAnd [.mem 4 vCell, .le 0 4, .lt 4 3]) (.mem 4 (lbl (.left default)))),
      .mem 3 (lbl (.head default w.headI)),
      chainRightAux vCell lbl 3 4 2 5 w.tail,
      .ex 4 (.bigAnd [.mem 4 vCell, .lt 2 4, .lt 4 1]),
      .all 4 (.imp (.bigAnd [.mem 4 vCell, .lt 2 4, .lt 4 1]) (.mem 4 (lbl (.right default))))])))))

/-- Free FO variables of `initRowFormula`. -/
theorem freeFOVars_initRowFormula {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    (vF vRow vCell : ℕ) (lbl : TMGridSym Γ Λ → ℕ) (w : List Γ) :
    (initRowFormula vF vRow vCell lbl w).freeFOVars = ∅ := by
  ext a
  simp only [initRowFormula, MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_imp,
    MSOPlusLFormula.freeFOVars_and, MSOPlusLFormula.freeFOVars_mem, MSOPlusLFormula.freeFOVars_ex,
    Finset.mem_erase, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, iff_false]
  rintro ⟨ha0, ha1, (rfl | hcon) | ⟨ha3, ha2, hbig⟩⟩
  · exact ha0 rfl
  · have := freeFOVars_consecInFormula vRow 0 1 5 hcon
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> omega
  · have hsub := freeFOVars_bigAnd_subset (s := {0, 1, 2, 3}) (fun ψ hψ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · intro b hb
        simp only [MSOPlusLFormula.freeFOVars_mem, Finset.mem_singleton] at hb; simp [hb]
      · intro b hb
        simp only [MSOPlusLFormula.freeFOVars_lt, Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl <;> simp
      · intro b hb
        simp only [MSOPlusLFormula.freeFOVars_lt, Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl <;> simp
      · intro b hb
        simp only [MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_imp,
          MSOPlusLFormula.freeFOVars_mem, Finset.mem_erase, Finset.mem_union,
          Finset.mem_singleton] at hb
        rcases hb with ⟨hb4, hpre | rfl⟩
        · have := freeFOVars_bigAnd_subset (s := {0, 3, 4}) (fun χ hχ ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
            rcases hχ with rfl | rfl | rfl <;> intro c hc <;> simp at hc ⊢ <;> tauto) hpre
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl
          · left; rfl
          · right; right; right; rfl
          · exact absurd rfl hb4
        · exact absurd rfl hb4
      · intro b hb
        simp only [MSOPlusLFormula.freeFOVars_mem, Finset.mem_singleton] at hb; simp [hb]
      · intro b hb
        have := freeFOVars_chainRightAux vCell lbl 3 4 2 5 (by omega) (by omega) w.tail hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl <;> simp
      · intro b hb
        simp only [MSOPlusLFormula.freeFOVars_ex, Finset.mem_erase] at hb
        have := freeFOVars_bigAnd_subset (s := {1, 2, 4}) (fun χ hχ ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
          rcases hχ with rfl | rfl | rfl <;> intro c hc <;> simp at hc ⊢ <;> tauto) hb.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl
        · right; left; rfl
        · right; right; left; rfl
        · exact absurd rfl hb.1
      · intro b hb
        simp only [MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_imp,
          MSOPlusLFormula.freeFOVars_mem, Finset.mem_erase, Finset.mem_union,
          Finset.mem_singleton] at hb
        rcases hb with ⟨hb4, hpre | rfl⟩
        · have := freeFOVars_bigAnd_subset (s := {1, 2, 4}) (fun χ hχ ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
            rcases hχ with rfl | rfl | rfl <;> intro c hc <;> simp at hc ⊢ <;> tauto) hpre
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl
          · right; left; rfl
          · right; right; left; rfl
          · exact absurd rfl hb4
        · exact absurd rfl hb4) hbig
    simp only [Finset.mem_insert, Finset.mem_singleton] at hsub
    rcases hsub with rfl | rfl | rfl | rfl <;> omega

/-- Free SO variables of `initRowFormula`. -/
theorem freeSOVars_initRowFormula_lt {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    {vF vRow vCell bound : ℕ} {lbl : TMGridSym Γ Λ → ℕ}
    (hvF : vF < bound) (hvR : vRow < bound) (hvC : vCell < bound) (hlbl : ∀ s, lbl s < bound)
    (w : List Γ) :
    ∀ W ∈ (initRowFormula vF vRow vCell lbl w).freeSOVars, W < bound := by
  intro W hW
  simp only [initRowFormula, MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp,
    MSOPlusLFormula.freeSOVars_and, MSOPlusLFormula.freeSOVars_mem, MSOPlusLFormula.freeSOVars_ex,
    Finset.mem_union, Finset.mem_singleton] at hW
  rcases hW with (rfl | hcon) | hbig
  · exact hvF
  · have := Finset.mem_singleton.1 (freeSOVars_consecInFormula vRow 0 1 5 hcon); omega
  · have hsub := freeSOVars_bigAnd_subset (s := Finset.range bound) (fun ψ hψ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · intro U hU; simp only [MSOPlusLFormula.freeSOVars_mem, Finset.mem_singleton] at hU
        rw [Finset.mem_range, hU]; exact hvC
      · intro U hU; simp at hU
      · intro U hU; simp at hU
      · intro U hU
        simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp,
          MSOPlusLFormula.freeSOVars_mem, Finset.mem_union, Finset.mem_singleton] at hU
        rcases hU with hpre | rfl
        · have := freeSOVars_bigAnd_subset (s := {vCell}) (fun χ hχ ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
            rcases hχ with rfl | rfl | rfl <;> intro R hR <;> simp at hR; simp [hR]) hpre
          rw [Finset.mem_range, Finset.mem_singleton.1 this]; exact hvC
        · rw [Finset.mem_range]; exact hlbl _
      · intro U hU; simp only [MSOPlusLFormula.freeSOVars_mem, Finset.mem_singleton] at hU
        rw [Finset.mem_range, hU]; exact hlbl _
      · intro U hU
        rw [Finset.mem_range]
        exact freeSOVars_chainRightAux_lt hvC hlbl 3 4 2 5 w.tail U hU
      · intro U hU
        simp only [MSOPlusLFormula.freeSOVars_ex] at hU
        have := freeSOVars_bigAnd_subset (s := {vCell}) (fun χ hχ ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
          rcases hχ with rfl | rfl | rfl <;> intro R hR <;> simp at hR; simp [hR]) hU
        rw [Finset.mem_range, Finset.mem_singleton.1 this]; exact hvC
      · intro U hU
        simp only [MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp,
          MSOPlusLFormula.freeSOVars_mem, Finset.mem_union, Finset.mem_singleton] at hU
        rcases hU with hpre | rfl
        · have := freeSOVars_bigAnd_subset (s := {vCell}) (fun χ hχ ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
            rcases hχ with rfl | rfl | rfl <;> intro R hR <;> simp at hR; simp [hR]) hpre
          rw [Finset.mem_range, Finset.mem_singleton.1 this]; exact hvC
        · rw [Finset.mem_range]; exact hlbl _) hbig
    exact Finset.mem_range.1 hsub

/-- Semantics of `initRowFormula`. -/
theorem realize_initRowFormula {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    (vF vRow vCell : ℕ) (lbl : TMGridSym Γ Λ → ℕ) (w : List Γ) (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (initRowFormula vF vRow vCell lbl w).Realize langU v V ↔
      ∀ f₁ r₁, f₁ ∈ V vF → ConsecIn (V vRow) f₁ r₁ →
        ∃ h₀ endW,
          h₀ ∈ V vCell ∧ f₁ < h₀ ∧ h₀ < r₁ ∧
          (∀ c, c ∈ V vCell → f₁ ≤ c → c < h₀ → c ∈ V (lbl (.left default))) ∧
          h₀ ∈ V (lbl (.head default w.headI)) ∧
          IsRightChain (V vCell) (fun s ↦ V (lbl s)) h₀ endW w.tail ∧
          (∃ c, c ∈ V vCell ∧ endW < c ∧ c < r₁) ∧
          (∀ c, c ∈ V vCell → endW < c → c < r₁ → c ∈ V (lbl (.right default))) := by
  simp only [initRowFormula, MSOPlusLFormula.realize_all, MSOPlusLFormula.realize_imp,
    MSOPlusLFormula.realize_and, MSOPlusLFormula.realize_mem, MSOPlusLFormula.realize_ex,
    MSOPlusLFormula.realize_bigAnd, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, MSOPlusLFormula.realize_lt, MSOPlusLFormula.realize_le,
    realize_consecInFormula (by omega : (0 : ℕ) ≠ 5) (by omega : (1 : ℕ) ≠ 5),
    realize_chainRightAux (by omega : (3 : ℕ) ≠ 4) (by omega : (3 : ℕ) ≠ 2)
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

/-- `initRowFormula` is primitive recursive in the input word `w`. -/
theorem primrec_initRowFormula {Γ Λ : Type} [Finite Γ] [Primcodable Γ]
    [Inhabited Γ] [Inhabited Λ]
    (vF vRow vCell : ℕ) (lbl : TMGridSym Γ Λ → ℕ) :
    Primrec (initRowFormula vF vRow vCell lbl) := by
  have hheadI : Primrec (List.headI : List Γ → Γ) := by
    have h := Primrec.list_casesOn (f := id)
      (g := fun _ : List Γ ↦ (default : Γ))
      (h := fun (_ : List Γ) (p : Γ × List Γ) ↦ p.1)
      Primrec.id (Primrec.const default) (Primrec.fst.comp Primrec.snd)
    refine h.of_eq fun w ↦ ?_
    cases w <;> rfl
  have hmemHead : Primrec fun w : List Γ ↦
      MSOPlusLFormula.mem (α := Bool) 3 (lbl (.head default w.headI)) :=
    MSOPlusLFormula.primrec_mem.comp (Primrec.const 3)
      ((Primrec.dom_finite fun a : Γ ↦ lbl (.head default a)).comp hheadI)
  have hchain : Primrec fun w : List Γ ↦ chainRightAux vCell lbl 3 4 2 5 w.tail :=
    (primrec_chainRightAux vCell lbl 3 4 2 5).comp Primrec.list_tail
  have hlist : Primrec fun w : List Γ ↦ [
      MSOPlusLFormula.mem (α := Bool) 3 vCell, .lt 0 3, .lt 3 1,
      .all 4 (.imp (.bigAnd [.mem 4 vCell, .le 0 4, .lt 4 3]) (.mem 4 (lbl (.left default)))),
      .mem 3 (lbl (.head default w.headI)),
      chainRightAux vCell lbl 3 4 2 5 w.tail,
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

/-- `MSO+langU` formula stating that the last row of every frame contains a halting head cell. -/
noncomputable def haltingLastRowFormula {Γ Λ : Type} [Fintype Γ] [Fintype Λ]
    [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (vF vRow vCell : ℕ) (lbl : TMGridSym Γ Λ → ℕ) : MSOPlusLFormula Bool :=
  let haltSyms := (allGridSyms Γ Λ).filter fun s ↦
    @decide (tmIsHalting M s) (Classical.propDecidable _)
  .all 0 (.all 1 (.imp (consecInFormula vF 0 1 4)
    (.all 2 (.imp (.bigAnd [.le 0 2, .lt 2 1, consecInFormula vRow 2 1 4])
      (.ex 3 (.bigAnd [.mem 3 vCell, .le 2 3, .lt 3 1,
        .bigOr (haltSyms.map fun s ↦ .mem 3 (lbl s))]))))))

/-- Free FO variables of `haltingLastRowFormula`. -/
theorem freeFOVars_haltingLastRowFormula {Γ Λ : Type} [Fintype Γ] [Fintype Λ]
    [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (vF vRow vCell : ℕ) (lbl : TMGridSym Γ Λ → ℕ) :
    (haltingLastRowFormula M vF vRow vCell lbl).freeFOVars = ∅ := by
  ext a
  simp only [haltingLastRowFormula, MSOPlusLFormula.freeFOVars_all, MSOPlusLFormula.freeFOVars_imp,
    MSOPlusLFormula.freeFOVars_ex, Finset.mem_erase, Finset.mem_union, Finset.notMem_empty,
    iff_false]
  rintro ⟨ha0, ha1, hcon | ⟨ha2, hpre | ⟨ha3, hbody⟩⟩⟩
  · have := freeFOVars_consecInFormula vF 0 1 4 hcon
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> omega
  · have := freeFOVars_bigAnd_subset (s := {0, 1, 2}) (fun ψ hψ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl
      · intro c hc; simp at hc ⊢; tauto
      · intro c hc; simp at hc ⊢; tauto
      · intro c hc
        have := freeFOVars_consecInFormula vRow 2 1 4 hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl <;> simp) hpre
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl <;> omega
  · have := freeFOVars_bigAnd_subset (s := {1, 2, 3}) (fun ψ hψ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl
      · intro c hc
        simp only [MSOPlusLFormula.freeFOVars_mem, Finset.mem_singleton] at hc; simp [hc]
      · intro c hc; simp at hc ⊢; tauto
      · intro c hc; simp at hc ⊢; tauto
      · refine freeFOVars_bigOr_subset fun χ hχ ↦ ?_
        obtain ⟨s, _, rfl⟩ := List.mem_map.1 hχ
        intro c hc
        simp only [MSOPlusLFormula.freeFOVars_mem, Finset.mem_singleton] at hc
        simp [hc]) hbody
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl <;> omega

/-- Free SO variables of `haltingLastRowFormula`. -/
theorem freeSOVars_haltingLastRowFormula_lt {Γ Λ : Type} [Fintype Γ] [Fintype Λ]
    [Inhabited Λ] {vF vRow vCell bound : ℕ} {lbl : TMGridSym Γ Λ → ℕ}
    (M : TM0.Machine Γ Λ) (hvF : vF < bound) (hvR : vRow < bound) (hvC : vCell < bound)
    (hlbl : ∀ s, lbl s < bound) :
    ∀ W ∈ (haltingLastRowFormula M vF vRow vCell lbl).freeSOVars, W < bound := by
  intro W hW
  simp only [haltingLastRowFormula, MSOPlusLFormula.freeSOVars_all, MSOPlusLFormula.freeSOVars_imp,
    MSOPlusLFormula.freeSOVars_ex, Finset.mem_union] at hW
  rcases hW with hcon | hpre | hbody
  · have := Finset.mem_singleton.1 (freeSOVars_consecInFormula vF 0 1 4 hcon); omega
  · have := freeSOVars_bigAnd_subset (s := {vRow}) (fun ψ hψ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl
      · intro U hU; simp at hU
      · intro U hU; simp at hU
      · exact freeSOVars_consecInFormula vRow 2 1 4) hpre
    rw [Finset.mem_singleton.1 this]; exact hvR
  · have := freeSOVars_bigAnd_subset (s := Finset.range bound) (fun ψ hψ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl | rfl
      · intro U hU; simp only [MSOPlusLFormula.freeSOVars_mem, Finset.mem_singleton] at hU
        rw [Finset.mem_range, hU]; exact hvC
      · intro U hU; simp at hU
      · intro U hU; simp at hU
      · refine freeSOVars_bigOr_subset fun χ hχ ↦ ?_
        obtain ⟨s, _, rfl⟩ := List.mem_map.1 hχ
        intro U hU; simp only [MSOPlusLFormula.freeSOVars_mem, Finset.mem_singleton] at hU
        rw [Finset.mem_range, hU]; exact hlbl s) hbody
    exact Finset.mem_range.1 this

/-- Semantics of `haltingLastRowFormula`. -/
theorem realize_haltingLastRowFormula {Γ Λ : Type} [Fintype Γ] [Fintype Λ]
    [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (vF vRow vCell : ℕ) (lbl : TMGridSym Γ Λ → ℕ)
    (v : ℕ → ℕ) (V : ℕ → Set ℕ) :
    (haltingLastRowFormula M vF vRow vCell lbl).Realize langU v V ↔
      ∀ f₁ f₂, ConsecIn (V vF) f₁ f₂ →
        ∀ rL, f₁ ≤ rL → rL < f₂ → ConsecIn (V vRow) rL f₂ →
          ∃ c ∈ V vCell, rL ≤ c ∧ c < f₂ ∧ ∃ s, c ∈ V (lbl s) ∧ tmIsHalting M s := by
  simp only [haltingLastRowFormula, MSOPlusLFormula.realize_all, MSOPlusLFormula.realize_imp,
    MSOPlusLFormula.realize_bigAnd, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, MSOPlusLFormula.realize_le, MSOPlusLFormula.realize_lt,
    MSOPlusLFormula.realize_ex, MSOPlusLFormula.realize_mem, MSOPlusLFormula.realize_bigOr,
    List.mem_map, List.mem_filter, decide_eq_true_eq,
    realize_consecInFormula (by omega : (0 : ℕ) ≠ 4) (by omega : (1 : ℕ) ≠ 4),
    realize_consecInFormula (by omega : (2 : ℕ) ≠ 4) (by omega : (1 : ℕ) ≠ 4),
    Function.update_self,
    Function.update_of_ne (by omega : (0 : ℕ) ≠ 1),
    Function.update_of_ne (by omega : (0 : ℕ) ≠ 2),
    Function.update_of_ne (by omega : (1 : ℕ) ≠ 2),
    Function.update_of_ne (by omega : (1 : ℕ) ≠ 3),
    Function.update_of_ne (by omega : (2 : ℕ) ≠ 3), and_imp]
  refine forall_congr' fun f₁ ↦ forall_congr' fun f₂ ↦ imp_congr_right fun _ ↦
    forall_congr' fun rL ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ exists_congr fun c ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨_, ⟨s, ⟨_, hs⟩, rfl⟩, hmem⟩
    simp only [MSOPlusLFormula.realize_mem, Function.update_self] at hmem
    exact ⟨s, hmem, hs⟩
  · rintro ⟨s, hmem, hs⟩
    refine ⟨_, ⟨s, ⟨mem_allGridSyms s, hs⟩, rfl⟩, ?_⟩
    simpa [MSOPlusLFormula.realize_mem] using hmem

end Papers.arxiv_2002_09393
