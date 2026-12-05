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

public import CslibFrontier.Computability.Machines.Turing.SingleTape.TM0Restrict
public import CslibFrontier.Computability.Machines.Turing.SingleTape.TM0Universal
public import Mathlib.Computability.Language
public import Mathlib.Computability.RE
public import Mathlib.Data.Fintype.Basic
import CslibFrontier.Computability.Machines.Turing.TM2.PartrecToTM2
import CslibFrontier.Foundations.Data.Nat.Bits
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Relation

/-!
# Local `2 × 2` Computation Grids for Post–Turing Machines

This module compiles any `Turing.TM0.Machine Γ Λ` into a local `2 × 2` tiling system over the
finite cell alphabet `TMGridSym Γ Λ`, and connects it both to the universal single-tape machine
`Turing.TM0.Universal.M₀'` (for undecidability of `MSO+L` in Theorem 1.4) and to arbitrary
recursively enumerable finite-word languages `L : Language Σ` (for BPT Lemma 3.2 and Theorem 2.1).

## Main definitions

* `Papers.arxiv_2002_09393.TMGridSym`: tape-cell alphabet tracking left-of-head, head+state, and
  right-of-head cells.
* `Papers.arxiv_2002_09393.tmHoriz`, `Papers.arxiv_2002_09393.tmTile`: local horizontal and
  `2 × 2` transition constraints.
* `Papers.arxiv_2002_09393.IsTMInitRow`, `Papers.arxiv_2002_09393.IsValidTMGrid`,
  `Papers.arxiv_2002_09393.HasValidTMGrid`: valid finite computation grids for a `TM0` machine.
* `Papers.arxiv_2002_09393.TM0TapeΓ`, `Papers.arxiv_2002_09393.tm0Hdr0`,
  `Papers.arxiv_2002_09393.tm0Hdr1`, `Papers.arxiv_2002_09393.tm0LetterBlock`: fixed-width
  input-word encoding compatible with `Turing.TM0.Universal.input`.

## Main results

* `Papers.arxiv_2002_09393.hasValidTMGrid_iff_eval_dom`: a `TM0` machine halts on `w` if and
  only if it admits a valid finite `2 × 2` computation grid on input `w`.
* `Papers.arxiv_2002_09393.hasValidTMGrid_univ_iff`: halting of the `n`-th partial recursive code
  at `0` is equivalent to `HasValidTMGrid Turing.TM0.Universal.M₀' (Turing.TM0.Universal.input n)`.
* `Papers.arxiv_2002_09393.exists_tm0_of_rePred`: every recursively enumerable language over a
  finite nonempty `Primcodable` alphabet is accepted via `HasValidTMGrid` by a finite-state `TM0`
  machine using fixed-width letter blocks.
-/

public section

namespace Papers.arxiv_2002_09393

open Turing

/-! ### Cell alphabet and `2 × 2` local transition system -/

/-- A cell in a `TM0` computation grid, recording whether the tape head is strictly to the right
(`left`), at this cell (`head`), or strictly to the left (`right`). -/
inductive TMGridSym (Γ Λ : Type) : Type
  | left (a : Γ)
  | head (q : Λ) (a : Γ)
  | right (a : Γ)
  deriving DecidableEq

/-- The underlying tape symbol stored in a `TMGridSym` cell. -/
def TMGridSym.sym {Γ Λ : Type} : TMGridSym Γ Λ → Γ
  | .left a => a
  | .head _ a => a
  | .right a => a

/-- Simplification of `TMGridSym.sym` on `.left`. -/
@[simp] theorem TMGridSym.sym_left {Γ Λ : Type} (a : Γ) :
    (TMGridSym.left a : TMGridSym Γ Λ).sym = a := by rfl

/-- Simplification of `TMGridSym.sym` on `.head`. -/
@[simp] theorem TMGridSym.sym_head {Γ Λ : Type} (q : Λ) (a : Γ) :
    (TMGridSym.head q a : TMGridSym Γ Λ).sym = a := by rfl

/-- Simplification of `TMGridSym.sym` on `.right`. -/
@[simp] theorem TMGridSym.sym_right {Γ Λ : Type} (a : Γ) :
    (TMGridSym.right a : TMGridSym Γ Λ).sym = a := by rfl

/-- Explicit equivalence `TMGridSym Γ Λ ≃ Γ ⊕ (Λ × Γ) ⊕ Γ`. -/
def tmGridSymEquiv (Γ Λ : Type) : TMGridSym Γ Λ ≃ Γ ⊕ (Λ × Γ) ⊕ Γ where
  toFun
    | .left a => .inl a
    | .head q a => .inr (.inl (q, a))
    | .right a => .inr (.inr a)
  invFun
    | .inl a => .left a
    | .inr (.inl (q, a)) => .head q a
    | .inr (.inr a) => .right a
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | ⟨_, _⟩ | _) <;> rfl

/-- `TMGridSym Γ Λ` is finite whenever `Γ` and `Λ` are finite. -/
instance instFintypeTMGridSym {Γ Λ : Type} [Fintype Γ] [Fintype Λ] : Fintype (TMGridSym Γ Λ) :=
  Fintype.ofEquiv _ (tmGridSymEquiv Γ Λ).symm

/-- Predicate recognizing a left-edge cell (strictly to the left of the tape head). -/
def tmIsLeftEdge {Γ Λ : Type} : TMGridSym Γ Λ → Prop
  | .left _ => True
  | _ => False

/-- Predicate recognizing a right-edge cell (strictly to the right of the tape head). -/
def tmIsRightEdge {Γ Λ : Type} : TMGridSym Γ Λ → Prop
  | .right _ => True
  | _ => False

/-- Predicate recognizing a halting head cell of `M`. -/
def tmIsHalting {Γ Λ : Type} [Inhabited Λ] (M : TM0.Machine Γ Λ) :
    TMGridSym Γ Λ → Prop
  | .head q a => M q a = none
  | _ => False

/-- Horizontal adjacency constraint ensuring each row has at most one head, with `.left` to its
left and `.right` to its right. -/
def tmHoriz {Γ Λ : Type} : TMGridSym Γ Λ → TMGridSym Γ Λ → Prop
  | .left _, .left _ => True
  | .left _, .head _ _ => True
  | .head _ _, .right _ => True
  | .right _, .right _ => True
  | _, _ => False

/-- Local `2 × 2` vertical transition constraint between adjacent cells `(tl, tr)` in row `t` and
`(bl, br)` in row `t + 1`. -/
def tmTile {Γ Λ : Type} [Inhabited Λ] (M : TM0.Machine Γ Λ)
    (tl tr bl br : TMGridSym Γ Λ) : Prop :=
  tmHoriz tl tr ∧ tmHoriz bl br ∧
    match tl, tr with
    | .head q a, .right r =>
      match M q a with
      | none => False
      | some (q', .write b) => bl = .head q' b ∧ br = .right r
      | some (q', .move .right) => bl = .left a ∧ br = .head q' r
      | some (_, .move .left) => bl = .right a ∧ br = .right r
    | .left l, .head q a =>
      match M q a with
      | none => False
      | some (q', .write b) => bl = .left l ∧ br = .head q' b
      | some (_, .move .right) => bl = .left l ∧ br = .left a
      | some (q', .move .left) => bl = .head q' l ∧ br = .right a
    | .left l, .left l2 => bl.sym = l ∧ br.sym = l2
    | .right r1, .right r2 => bl.sym = r1 ∧ br.sym = r2
    | _, _ => False

/-- Unfolding lemma for `tmIsLeftEdge`. -/
theorem tmIsLeftEdge_iff {Γ Λ : Type} (x : TMGridSym Γ Λ) :
    tmIsLeftEdge x ↔ ∃ a, x = .left a := by
  cases x <;> simp [tmIsLeftEdge]

/-- Unfolding lemma for `tmIsRightEdge`. -/
theorem tmIsRightEdge_iff {Γ Λ : Type} (x : TMGridSym Γ Λ) :
    tmIsRightEdge x ↔ ∃ a, x = .right a := by
  cases x <;> simp [tmIsRightEdge]

/-- Unfolding lemma for `tmIsHalting`. -/
theorem tmIsHalting_iff {Γ Λ : Type} [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (x : TMGridSym Γ Λ) :
    tmIsHalting M x ↔ ∃ q a, x = .head q a ∧ M q a = none := by
  cases x <;> simp [tmIsHalting]

/-- Initial row specification for input `w : List Γ`: at least one left blank, the initial head
cell reading `w.headI`, the remaining input symbols `w.tail`, and at least one right blank. -/
def IsTMInitRow {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    (w : List Γ) {W : ℕ} (row : Fin W → TMGridSym Γ Λ) : Prop :=
  ∃ h₀ : ℕ, 1 ≤ h₀ ∧ h₀ + 1 + w.tail.length < W ∧
    (∀ c : Fin W, c.1 < h₀ → row c = .left default) ∧
    (∀ hh : h₀ < W, row ⟨h₀, hh⟩ = .head default w.headI) ∧
    (∀ i (hi : i < w.tail.length) (hc : h₀ + 1 + i < W),
      row ⟨h₀ + 1 + i, hc⟩ = .right w.tail[i]) ∧
    (∀ c : Fin W, h₀ + 1 + w.tail.length ≤ c.1 → row c = .right default)

/-- Unfolding lemma for `IsTMInitRow`. -/
theorem isTMInitRow_iff {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    (w : List Γ) {W : ℕ} (row : Fin W → TMGridSym Γ Λ) :
    IsTMInitRow w row ↔
      ∃ h₀ : ℕ, 1 ≤ h₀ ∧ h₀ + 1 + w.tail.length < W ∧
        (∀ c : Fin W, c.1 < h₀ → row c = .left default) ∧
        (∀ hh : h₀ < W, row ⟨h₀, hh⟩ = .head default w.headI) ∧
        (∀ i (hi : i < w.tail.length) (hc : h₀ + 1 + i < W),
          row ⟨h₀ + 1 + i, hc⟩ = .right w.tail[i]) ∧
        (∀ c : Fin W, h₀ + 1 + w.tail.length ≤ c.1 → row c = .right default) :=
  Iff.rfl

/-- A `T × W` grid `g` is a valid halting computation of `M` on input `w`. -/
def IsValidTMGrid {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (w : List Γ) {T W : ℕ} (g : Fin T → Fin W → TMGridSym Γ Λ) : Prop :=
  1 ≤ T ∧ 2 ≤ W ∧
    (∀ hT : 0 < T, IsTMInitRow w (g ⟨0, hT⟩)) ∧
    (∀ t : Fin T, ∀ h0 : 0 < W, tmIsLeftEdge (g t ⟨0, h0⟩)) ∧
    (∀ t : Fin T, ∀ hW : W - 1 < W, tmIsRightEdge (g t ⟨W - 1, hW⟩)) ∧
    (∀ t : Fin T, ∀ c : Fin W, ∀ hc : c.1 + 1 < W, tmHoriz (g t c) (g t ⟨c.1 + 1, hc⟩)) ∧
    (∀ t : Fin T, ∀ ht : t.1 + 1 < T, ∀ c : Fin W, ∀ hc : c.1 + 1 < W,
      tmTile M (g t c) (g t ⟨c.1 + 1, hc⟩)
        (g ⟨t.1 + 1, ht⟩ c) (g ⟨t.1 + 1, ht⟩ ⟨c.1 + 1, hc⟩)) ∧
    (∀ hT : T - 1 < T, ∃ c : Fin W, tmIsHalting M (g ⟨T - 1, hT⟩ c))

/-- Unfolding lemma for `IsValidTMGrid`. -/
theorem isValidTMGrid_iff {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (w : List Γ) {T W : ℕ} (g : Fin T → Fin W → TMGridSym Γ Λ) :
    IsValidTMGrid M w g ↔
      1 ≤ T ∧ 2 ≤ W ∧
        (∀ hT : 0 < T, IsTMInitRow w (g ⟨0, hT⟩)) ∧
        (∀ t : Fin T, ∀ h0 : 0 < W, tmIsLeftEdge (g t ⟨0, h0⟩)) ∧
        (∀ t : Fin T, ∀ hW : W - 1 < W, tmIsRightEdge (g t ⟨W - 1, hW⟩)) ∧
        (∀ t : Fin T, ∀ c : Fin W, ∀ hc : c.1 + 1 < W, tmHoriz (g t c) (g t ⟨c.1 + 1, hc⟩)) ∧
        (∀ t : Fin T, ∀ ht : t.1 + 1 < T, ∀ c : Fin W, ∀ hc : c.1 + 1 < W,
          tmTile M (g t c) (g t ⟨c.1 + 1, hc⟩)
            (g ⟨t.1 + 1, ht⟩ c) (g ⟨t.1 + 1, ht⟩ ⟨c.1 + 1, hc⟩)) ∧
        (∀ hT : T - 1 < T, ∃ c : Fin W, tmIsHalting M (g ⟨T - 1, hT⟩ c)) :=
  Iff.rfl

/-- `M` admits a valid finite halting computation grid on input `w`. -/
def HasValidTMGrid {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (w : List Γ) : Prop :=
  ∃ (T W : ℕ) (g : Fin T → Fin W → TMGridSym Γ Λ), IsValidTMGrid M w g

/-- Unfolding lemma for `HasValidTMGrid`. -/
theorem hasValidTMGrid_iff {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (w : List Γ) :
    HasValidTMGrid M w ↔
      ∃ (T W : ℕ) (g : Fin T → Fin W → TMGridSym Γ Λ), IsValidTMGrid M w g :=
  Iff.rfl

/-! ### Row decoding and step correspondence -/

/-- A row of `W ≥ 2` cells satisfying the left-edge, right-edge, and horizontal adjacency
conditions has a unique head position `0 < h < W - 1`, with `.left` cells strictly to its left and
`.right` cells strictly to its right. -/
private theorem row_unique_head {Γ Λ : Type} {W : ℕ} (hW : 2 ≤ W)
    (row : Fin W → TMGridSym Γ Λ)
    (hL : tmIsLeftEdge (row ⟨0, by omega⟩))
    (hR : tmIsRightEdge (row ⟨W - 1, by omega⟩))
    (hH : ∀ c : Fin W, ∀ hc : c.1 + 1 < W, tmHoriz (row c) (row ⟨c.1 + 1, hc⟩)) :
    ∃ (h : ℕ) (hh : 0 < h ∧ h + 1 < W) (q : Λ) (a : Γ),
      row ⟨h, by omega⟩ = .head q a ∧
      (∀ c : Fin W, c.1 < h → row c = .left (row c).sym) ∧
      (∀ c : Fin W, h < c.1 → row c = .right (row c).sym) := by
  have hright_prop : ∀ k : ℕ, (hk : k < W) →
      (∃ a, row ⟨k, hk⟩ = .right a) →
      ∀ j : ℕ, (hj : j < W) → k ≤ j → ∃ b, row ⟨j, hj⟩ = .right b := by
    intro k hk hkr j hj hkj
    induction j with
    | zero =>
      have hk0 : k = 0 := by omega
      subst hk0; exact hkr
    | succ j ih =>
      by_cases hkj' : k ≤ j
      · obtain ⟨b, hb⟩ := ih (by omega) hkj'
        have hstep := hH ⟨j, by omega⟩ hj
        rw [hb] at hstep
        cases hnext : row ⟨j + 1, hj⟩ with
        | right c => exact ⟨c, rfl⟩
        | left _ => rw [hnext] at hstep; exact False.elim hstep
        | head _ _ => rw [hnext] at hstep; exact False.elim hstep
      · have hkeq : k = j + 1 := by omega
        subst hkeq; exact hkr
  have hhead_exists : ∃ h : ℕ, ∃ hh : h < W, ∃ q a, row ⟨h, hh⟩ = .head q a := by
    by_contra hno
    have hall_left : ∀ j : ℕ, (hj : j < W) → ∃ a, row ⟨j, hj⟩ = .left a := by
      intro j hj
      induction j with
      | zero => exact (tmIsLeftEdge_iff _).1 hL
      | succ j ih =>
        obtain ⟨a, ha⟩ := ih (by omega)
        have hstep := hH ⟨j, by omega⟩ hj
        rw [ha] at hstep
        cases hnext : row ⟨j + 1, hj⟩ with
        | left b => exact ⟨b, rfl⟩
        | head q b => exact absurd ⟨j + 1, hj, q, b, hnext⟩ hno
        | right _ => rw [hnext] at hstep; exact False.elim hstep
    obtain ⟨a, ha⟩ := hall_left (W - 1) (by omega)
    obtain ⟨b, hb⟩ := (tmIsRightEdge_iff _).1 hR
    rw [ha] at hb
    cases hb
  obtain ⟨h, hh, q, a, hrowh⟩ := hhead_exists
  have hh0 : 0 < h := by
    by_contra hle
    have h0 : h = 0 := by omega
    subst h0
    obtain ⟨b, hb⟩ := (tmIsLeftEdge_iff _).1 hL
    rw [hrowh] at hb
    cases hb
  have hh1 : h + 1 < W := by
    by_contra hge
    have hlast : h = W - 1 := by omega
    have h1 : row ⟨W - 1, by omega⟩ = .head q a := by
      have : (⟨W - 1, by omega⟩ : Fin W) = ⟨h, hh⟩ := Fin.ext hlast.symm
      rw [this, hrowh]
    obtain ⟨b, hb⟩ := (tmIsRightEdge_iff _).1 hR
    rw [h1] at hb
    cases hb
  have hnext_right : ∃ b, row ⟨h + 1, hh1⟩ = .right b := by
    have hstep := hH ⟨h, hh⟩ hh1
    rw [hrowh] at hstep
    cases hnext : row ⟨h + 1, hh1⟩ with
    | right b => exact ⟨b, rfl⟩
    | left _ => rw [hnext] at hstep; exact False.elim hstep
    | head _ _ => rw [hnext] at hstep; exact False.elim hstep
  have hgt : ∀ c : Fin W, h < c.1 → row c = .right (row c).sym := by
    intro c hc
    obtain ⟨b, hb⟩ := hright_prop (h + 1) hh1 hnext_right c.1 c.2 (by omega)
    have hceq : (⟨c.1, c.2⟩ : Fin W) = c := rfl
    rw [hceq] at hb
    rw [hb]; rfl
  have hlt : ∀ c : Fin W, c.1 < h → row c = .left (row c).sym := by
    intro c hc
    cases hrc : row c with
    | left b => rfl
    | right b =>
      obtain ⟨b', hb'⟩ := hright_prop c.1 c.2 ⟨b, hrc⟩ h hh (by omega)
      rw [hrowh] at hb'; cases hb'
    | head q' b =>
      have hc1 : c.1 + 1 < W := by omega
      have hstep := hH c hc1
      rw [hrc] at hstep
      have hcr : ∃ r, row ⟨c.1 + 1, hc1⟩ = .right r := by
        cases hnext : row ⟨c.1 + 1, hc1⟩ with
        | right r => exact ⟨r, rfl⟩
        | left _ => rw [hnext] at hstep; exact False.elim hstep
        | head _ _ => rw [hnext] at hstep; exact False.elim hstep
      obtain ⟨b', hb'⟩ := hright_prop (c.1 + 1) hc1 hcr h hh (by omega)
      rw [hrowh] at hb'; cases hb'
  exact ⟨h, ⟨hh0, hh1⟩, q, a, hrowh, hlt, hgt⟩

/-- The finite left-tape list (nearest-to-head first) read from `row` at head position `h`. -/
private def rowLeftList {Γ Λ : Type} {W : ℕ} (row : Fin W → TMGridSym Γ Λ)
    (h : ℕ) (hh : h < W) : List Γ :=
  List.ofFn fun i : Fin h ↦ (row ⟨h - 1 - i.1, by omega⟩).sym

/-- The finite right-tape list (nearest-to-head first) read from `row` at head position `h`. -/
private def rowRightList {Γ Λ : Type} {W : ℕ} (row : Fin W → TMGridSym Γ Λ)
    (h : ℕ) (hh : h < W) : List Γ :=
  List.ofFn fun i : Fin (W - 1 - h) ↦ (row ⟨h + 1 + i.1, by omega⟩).sym

/-- The `TM0` configuration decoded from `row` with head at `h` in state `q`. -/
private def rowCfg {Γ Λ : Type} [Inhabited Γ] {W : ℕ} (row : Fin W → TMGridSym Γ Λ)
    (h : ℕ) (hh : h < W) (q : Λ) : TM0.Cfg Γ Λ :=
  TM0.cfgOf q (row ⟨h, hh⟩).sym (rowLeftList row h hh) (rowRightList row h hh)

private theorem rowLeftList_nth {Γ Λ : Type} [Inhabited Γ] {W : ℕ}
    (row : Fin W → TMGridSym Γ Λ) (h : ℕ) (hh : h < W) (i : ℕ) :
    (ListBlank.mk (rowLeftList row h hh)).nth i =
      if hi : i < h then (row ⟨h - 1 - i, by omega⟩).sym else default := by
  rw [ListBlank.nth_mk]
  by_cases hi : i < h
  · have hlen : i < (rowLeftList row h hh).length := by simp [rowLeftList, hi]
    simp only [hi, ↓reduceDIte]
    rw [List.getI_eq_getElem _ hlen]
    simp [rowLeftList]
  · have hge : (rowLeftList row h hh).length ≤ i := by simp [rowLeftList]; omega
    simp only [hi, ↓reduceDIte]
    rw [List.getI_eq_default _ hge]

private theorem rowRightList_nth {Γ Λ : Type} [Inhabited Γ] {W : ℕ}
    (row : Fin W → TMGridSym Γ Λ) (h : ℕ) (hh : h < W) (i : ℕ) :
    (ListBlank.mk (rowRightList row h hh)).nth i =
      if hi : i < W - 1 - h then (row ⟨h + 1 + i, by omega⟩).sym else default := by
  rw [ListBlank.nth_mk]
  by_cases hi : i < W - 1 - h
  · have hlen : i < (rowRightList row h hh).length := by simp [rowRightList, hi]
    simp only [hi, ↓reduceDIte]
    rw [List.getI_eq_getElem _ hlen]
    simp [rowRightList]
  · have hge : (rowRightList row h hh).length ≤ i := by simp [rowRightList]; omega
    simp only [hi, ↓reduceDIte]
    rw [List.getI_eq_default _ hge]

private theorem rowCfg_init {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] {W : ℕ}
    {w : List Γ} {row : Fin W → TMGridSym Γ Λ} (hinit : IsTMInitRow w row) :
    ∃ (h₀ : ℕ) (hh₀ : h₀ < W),
      row ⟨h₀, hh₀⟩ = .head default w.headI ∧
      rowCfg row h₀ hh₀ default = TM0.init w := by
  obtain ⟨h₀, h1, h2, hL, hH, hW, hR⟩ := hinit
  have hh₀ : h₀ < W := by omega
  refine ⟨h₀, hh₀, hH hh₀, ?_⟩
  rw [rowCfg, TM0.init_eq, hH hh₀, TMGridSym.sym_head]
  unfold TM0.cfgOf
  congr 2
  · apply ListBlank.ext
    intro i
    rw [rowLeftList_nth, ListBlank.nth_mk, List.getI_nil]
    split_ifs with hi
    · rw [hL ⟨h₀ - 1 - i, by omega⟩ (show h₀ - 1 - i < h₀ by omega), TMGridSym.sym_left]
    · rfl
  · apply ListBlank.ext
    intro i
    rw [rowRightList_nth, ListBlank.nth_mk]
    by_cases hi : i < w.tail.length
    · have hi' : i < W - 1 - h₀ := by omega
      simp only [hi', ↓reduceDIte]
      rw [List.getI_eq_getElem _ hi, hW i hi (by omega), TMGridSym.sym_right]
    · rw [List.getI_eq_default _ (by omega)]
      split_ifs with hi'
      · rw [hR ⟨h₀ + 1 + i, by omega⟩ (show h₀ + 1 + w.tail.length ≤ h₀ + 1 + i by omega),
          TMGridSym.sym_right]
      · rfl

private theorem rowCfg_step {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] {W : ℕ} (_hW : 2 ≤ W)
    (M : TM0.Machine Γ Λ) (row₁ row₂ : Fin W → TMGridSym Γ Λ)
    {h₁ : ℕ} (hh₁ : 0 < h₁ ∧ h₁ + 1 < W) {q₁ : Λ} {a₁ : Γ}
    (hhead₁ : row₁ ⟨h₁, by omega⟩ = .head q₁ a₁)
    (hlt₁ : ∀ c : Fin W, c.1 < h₁ → row₁ c = .left (row₁ c).sym)
    (hgt₁ : ∀ c : Fin W, h₁ < c.1 → row₁ c = .right (row₁ c).sym)
    {h₂ : ℕ} (hh₂ : 0 < h₂ ∧ h₂ + 1 < W) {q₂ : Λ} {a₂ : Γ}
    (hhead₂ : row₂ ⟨h₂, by omega⟩ = .head q₂ a₂)
    (hlt₂ : ∀ c : Fin W, c.1 < h₂ → row₂ c = .left (row₂ c).sym)
    (hgt₂ : ∀ c : Fin W, h₂ < c.1 → row₂ c = .right (row₂ c).sym)
    (htile : ∀ c : Fin W, ∀ hc : c.1 + 1 < W,
      tmTile M (row₁ c) (row₁ ⟨c.1 + 1, hc⟩) (row₂ c) (row₂ ⟨c.1 + 1, hc⟩)) :
    TM0.step M (rowCfg row₁ h₁ (by omega) q₁) = some (rowCfg row₂ h₂ (by omega) q₂) := by
  have hsym_ne : ∀ c : Fin W, c.1 ≠ h₁ → (row₂ c).sym = (row₁ c).sym := by
    intro c hc
    by_cases hlt : c.1 < h₁
    · by_cases hprec : c.1 + 1 = h₁
      · have ht := htile c (by omega)
        have hrc : row₁ c = .left (row₁ c).sym := hlt₁ c hlt
        have hrn : row₁ ⟨c.1 + 1, by omega⟩ = .head q₁ a₁ := by
          have : (⟨c.1 + 1, by omega⟩ : Fin W) = ⟨h₁, by omega⟩ := Fin.ext hprec
          rw [this, hhead₁]
        dsimp only [tmTile] at ht
        rw [hrc, hrn] at ht
        dsimp only at ht
        rcases hm : M q₁ a₁ with _ | ⟨q', stmt⟩
        · rw [hm] at ht; exact False.elim ht.2.2
        · cases stmt with
          | write b => rw [hm] at ht; rw [ht.2.2.1]; rfl
          | move d =>
            cases d with
            | left => rw [hm] at ht; rw [ht.2.2.1]; rfl
            | right => rw [hm] at ht; rw [ht.2.2.1]; rfl
      · have ht := htile c (by omega)
        have hrc : row₁ c = .left (row₁ c).sym := hlt₁ c hlt
        have hrn : row₁ ⟨c.1 + 1, by omega⟩ = .left (row₁ ⟨c.1 + 1, by omega⟩).sym :=
          hlt₁ ⟨c.1 + 1, by omega⟩ (show c.1 + 1 < h₁ by omega)
        dsimp only [tmTile] at ht
        rw [hrc, hrn] at ht
        exact ht.2.2.1
    · have hgt : h₁ < c.1 := by omega
      by_cases hsucc : h₁ + 1 = c.1
      · have ht := htile ⟨h₁, by omega⟩ (show h₁ + 1 < W by omega)
        have hrc : row₁ ⟨h₁ + 1, by omega⟩ = .right (row₁ ⟨h₁ + 1, by omega⟩).sym :=
          hgt₁ ⟨h₁ + 1, by omega⟩ (show h₁ < h₁ + 1 by omega)
        have hceq : (⟨h₁ + 1, by omega⟩ : Fin W) = c := Fin.ext hsucc
        dsimp only [tmTile] at ht
        rw [hhead₁, hrc] at ht
        dsimp only at ht
        rcases hm : M q₁ a₁ with _ | ⟨q', stmt⟩
        · rw [hm] at ht; exact False.elim ht.2.2
        · cases stmt with
          | write b => rw [hm] at ht; rw [← hceq, ht.2.2.2]; rfl
          | move d =>
            cases d with
            | left => rw [hm] at ht; rw [← hceq, ht.2.2.2]; rfl
            | right => rw [hm] at ht; rw [← hceq, ht.2.2.2]; rfl
      · have ht := htile ⟨c.1 - 1, by omega⟩ (show c.1 - 1 + 1 < W by omega)
        have hce : (⟨c.1 - 1 + 1, show c.1 - 1 + 1 < W by omega⟩ : Fin W) = c :=
          Fin.ext (show c.1 - 1 + 1 = c.1 by omega)
        have hrp : row₁ ⟨c.1 - 1, by omega⟩ = .right (row₁ ⟨c.1 - 1, by omega⟩).sym :=
          hgt₁ ⟨c.1 - 1, by omega⟩ (show h₁ < c.1 - 1 by omega)
        have hrc : row₁ c = .right (row₁ c).sym := hgt₁ c hgt
        dsimp only [tmTile] at ht
        rw [hce, hrp, hrc] at ht
        exact ht.2.2.2
  have hhead_uniq₂ : ∀ (j : ℕ) (hj : j < W) (q : Λ) (a : Γ),
      row₂ ⟨j, hj⟩ = .head q a → j = h₂ ∧ q = q₂ ∧ a = a₂ := by
    intro j hj q a hjh
    have hj_eq : j = h₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hlt₂ ⟨j, hj⟩ hlt; rw [hjh] at this; cases this
      · have := hgt₂ ⟨j, hj⟩ hgt; rw [hjh] at this; cases this
    subst hj_eq
    rw [hhead₂] at hjh
    cases hjh
    exact ⟨rfl, rfl, rfl⟩
  have htR := htile ⟨h₁, by omega⟩ hh₁.2
  have hrR : row₁ ⟨h₁ + 1, hh₁.2⟩ = .right (row₁ ⟨h₁ + 1, hh₁.2⟩).sym :=
    hgt₁ ⟨h₁ + 1, hh₁.2⟩ (show h₁ < h₁ + 1 by omega)
  dsimp only [tmTile] at htR
  rw [hhead₁, hrR] at htR
  dsimp only at htR
  have htL := htile ⟨h₁ - 1, by omega⟩ (show h₁ - 1 + 1 < W by omega)
  have h1eq : (⟨h₁ - 1 + 1, show h₁ - 1 + 1 < W by omega⟩ : Fin W) = ⟨h₁, by omega⟩ :=
    Fin.ext (show h₁ - 1 + 1 = h₁ by omega)
  have hrL : row₁ ⟨h₁ - 1, by omega⟩ = .left (row₁ ⟨h₁ - 1, by omega⟩).sym :=
    hlt₁ ⟨h₁ - 1, by omega⟩ (show h₁ - 1 < h₁ by omega)
  dsimp only [tmTile] at htL
  rw [h1eq, hrL, hhead₁] at htL
  dsimp only at htL
  rcases hm : M q₁ a₁ with _ | ⟨q', stmt⟩
  · rw [hm] at htR; exact False.elim htR.2.2
  · cases stmt with
    | write b =>
      rw [hm] at htR
      obtain ⟨hh_eq, hq_eq, ha_eq⟩ := hhead_uniq₂ h₁ (by omega) q' b htR.2.2.1
      subst hh_eq hq_eq
      rw [rowCfg, hhead₁, TMGridSym.sym_head, TM0.step_of_eq_write hm, rowCfg, hhead₂,
        TMGridSym.sym_head, ← ha_eq]
      congr 1
      unfold TM0.cfgOf
      congr 2
      · apply ListBlank.ext
        intro i
        rw [rowLeftList_nth, rowLeftList_nth]
        split_ifs with hi
        · exact (hsym_ne ⟨h₁ - 1 - i, by omega⟩ (show h₁ - 1 - i ≠ h₁ by omega)).symm
        · rfl
      · apply ListBlank.ext
        intro i
        rw [rowRightList_nth, rowRightList_nth]
        split_ifs with hi
        · exact (hsym_ne ⟨h₁ + 1 + i, by omega⟩ (show h₁ + 1 + i ≠ h₁ by omega)).symm
        · rfl
    | move d =>
      cases d with
      | right =>
        rw [hm] at htR
        obtain ⟨hh_eq, hq_eq, ha_eq⟩ :=
          hhead_uniq₂ (h₁ + 1) hh₁.2 q' (row₁ ⟨h₁ + 1, hh₁.2⟩).sym htR.2.2.2
        subst hh_eq hq_eq
        rw [rowCfg, hhead₁, TMGridSym.sym_head, TM0.step_of_eq_right hm, rowCfg, hhead₂,
          TMGridSym.sym_head]
        congr 1
        have hheadR : (rowRightList row₁ h₁ (by omega)).headI = a₂ := by
          rw [← ListBlank.head_mk, ← ListBlank.nth_zero, rowRightList_nth]
          simp only [show 0 < W - 1 - h₁ by omega, ↓reduceDIte]
          simpa [Nat.add_zero] using ha_eq
        rw [hheadR]
        unfold TM0.cfgOf
        congr 2
        · apply ListBlank.ext
          intro i
          cases i with
          | zero =>
            rw [ListBlank.nth_mk, List.getI_cons_zero, rowLeftList_nth]
            simp only [show 0 < h₁ + 1 by omega, ↓reduceDIte]
            have hidx : (⟨h₁ + 1 - 1 - 0, by omega⟩ : Fin W) = ⟨h₁, by omega⟩ :=
              Fin.ext (show h₁ + 1 - 1 - 0 = h₁ by omega)
            rw [hidx, htR.2.2.1, TMGridSym.sym_left]
          | succ i =>
            rw [ListBlank.nth_mk, List.getI_cons_succ, ← ListBlank.nth_mk,
              rowLeftList_nth, rowLeftList_nth]
            by_cases hi : i < h₁
            · simp only [hi, show i + 1 < h₁ + 1 by omega, ↓reduceDIte]
              have hidx : (⟨h₁ + 1 - 1 - (i + 1), by omega⟩ : Fin W) =
                  ⟨h₁ - 1 - i, by omega⟩ :=
                Fin.ext (show h₁ + 1 - 1 - (i + 1) = h₁ - 1 - i by omega)
              rw [hidx]
              exact (hsym_ne ⟨h₁ - 1 - i, by omega⟩ (show h₁ - 1 - i ≠ h₁ by omega)).symm
            · simp only [hi, show ¬ i + 1 < h₁ + 1 by omega, ↓reduceDIte]
        · apply ListBlank.ext
          intro i
          rw [← ListBlank.tail_mk, ← ListBlank.nth_succ, rowRightList_nth, rowRightList_nth]
          by_cases hi : i < W - 1 - (h₁ + 1)
          · simp only [show i + 1 < W - 1 - h₁ by omega, hi, ↓reduceDIte]
            have hidx : (⟨h₁ + 1 + (i + 1), by omega⟩ : Fin W) =
                ⟨h₁ + 1 + 1 + i, by omega⟩ :=
              Fin.ext (show h₁ + 1 + (i + 1) = h₁ + 1 + 1 + i by omega)
            rw [hidx]
            exact (hsym_ne ⟨h₁ + 1 + 1 + i, by omega⟩ (show h₁ + 1 + 1 + i ≠ h₁ by omega)).symm
          · simp only [show ¬ i + 1 < W - 1 - h₁ by omega, hi, ↓reduceDIte]
      | left =>
        rw [hm] at htL
        obtain ⟨hh_eq, hq_eq, ha_eq⟩ :=
          hhead_uniq₂ (h₁ - 1) (by omega) q' (row₁ ⟨h₁ - 1, by omega⟩).sym htL.2.2.1
        subst hh_eq hq_eq
        rw [rowCfg, hhead₁, TMGridSym.sym_head, TM0.step_of_eq_left hm, rowCfg, hhead₂,
          TMGridSym.sym_head]
        congr 1
        have hheadL : (rowLeftList row₁ h₁ (by omega)).headI = a₂ := by
          rw [← ListBlank.head_mk, ← ListBlank.nth_zero, rowLeftList_nth]
          simp only [show 0 < h₁ by omega, ↓reduceDIte]
          simpa [Nat.sub_zero] using ha_eq
        rw [hheadL]
        unfold TM0.cfgOf
        congr 2
        · apply ListBlank.ext
          intro i
          rw [← ListBlank.tail_mk, ← ListBlank.nth_succ, rowLeftList_nth, rowLeftList_nth]
          by_cases hi : i < h₁ - 1
          · simp only [show i + 1 < h₁ by omega, hi, ↓reduceDIte]
            have hidx : (⟨h₁ - 1 - (i + 1), by omega⟩ : Fin W) =
                ⟨h₁ - 1 - 1 - i, by omega⟩ :=
              Fin.ext (show h₁ - 1 - (i + 1) = h₁ - 1 - 1 - i by omega)
            rw [hidx]
            exact (hsym_ne ⟨h₁ - 1 - 1 - i, by omega⟩ (show h₁ - 1 - 1 - i ≠ h₁ by omega)).symm
          · simp only [show ¬ i + 1 < h₁ by omega, hi, ↓reduceDIte]
        · apply ListBlank.ext
          intro i
          cases i with
          | zero =>
            rw [ListBlank.nth_mk, List.getI_cons_zero, rowRightList_nth]
            simp only [show 0 < W - 1 - (h₁ - 1) by omega, ↓reduceDIte]
            have hidx : (⟨h₁ - 1 + 1 + 0, by omega⟩ : Fin W) = ⟨h₁, by omega⟩ :=
              Fin.ext (show h₁ - 1 + 1 + 0 = h₁ by omega)
            rw [hidx, htL.2.2.2, TMGridSym.sym_right]
          | succ i =>
            rw [ListBlank.nth_mk, List.getI_cons_succ, ← ListBlank.nth_mk,
              rowRightList_nth, rowRightList_nth]
            by_cases hi : i < W - 1 - h₁
            · simp only [hi, show i + 1 < W - 1 - (h₁ - 1) by omega, ↓reduceDIte]
              have hidx : (⟨h₁ - 1 + 1 + (i + 1), by omega⟩ : Fin W) =
                  ⟨h₁ + 1 + i, by omega⟩ :=
                Fin.ext (show h₁ - 1 + 1 + (i + 1) = h₁ + 1 + i by omega)
              rw [hidx]
              exact (hsym_ne ⟨h₁ + 1 + i, by omega⟩ (show h₁ + 1 + i ≠ h₁ by omega)).symm
            · simp only [hi, show ¬ i + 1 < W - 1 - (h₁ - 1) by omega, ↓reduceDIte]

private theorem reaches_iff_exists_seq {σ : Type*} (f : σ → Option σ) (a b : σ) :
    StateTransition.Reaches f a b ↔
      ∃ (n : ℕ) (seq : Fin (n + 1) → σ),
        seq 0 = a ∧ seq ⟨n, Nat.lt_succ_self n⟩ = b ∧
        ∀ i : ℕ, (hi : i < n) → f (seq ⟨i, by omega⟩) = some (seq ⟨i + 1, by omega⟩) := by
  constructor
  · intro h
    induction h with
    | refl =>
      exact ⟨0, fun _ ↦ a, rfl, rfl, fun i hi ↦ by omega⟩
    | @tail b c _ hbc ih =>
      obtain ⟨n, seq, h0, hn, hstep⟩ := ih
      refine ⟨n + 1, fun i ↦ if hi : i.1 ≤ n then seq ⟨i.1, by omega⟩ else c, ?_, ?_, ?_⟩
      · simp [h0]
      · simp
      · intro i hi
        by_cases hin : i < n
        · simp only [show i ≤ n by omega, show i + 1 ≤ n by omega, ↓reduceDIte]
          exact hstep i hin
        · have hieq : i = n := by omega
          simp only [show i ≤ n by omega, show ¬ i + 1 ≤ n by omega, ↓reduceDIte]
          have hfin : (⟨i, by omega⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hieq
          rw [hfin, hn]
          exact hbc
  · rintro ⟨n, seq, h0, hn, hstep⟩
    have hrec : ∀ k : ℕ, (hk : k ≤ n) → StateTransition.Reaches f a (seq ⟨k, by omega⟩) := by
      intro k hk
      induction k with
      | zero => rw [show (⟨0, by omega⟩ : Fin (n + 1)) = 0 from rfl, h0]; exact .refl
      | succ k ih =>
        exact .tail (ih (by omega)) (hstep k (by omega))
    rw [← hn]
    exact hrec n le_rfl

/-- Encode a tape array `tape : Fin W → Γ`, head index `h`, and state `q` into a grid row. -/
private def mkTMRow {Γ Λ : Type} {W : ℕ} (tape : Fin W → Γ) (h : ℕ) (q : Λ) :
    Fin W → TMGridSym Γ Λ :=
  fun c ↦ if c.1 < h then .left (tape c) else if c.1 = h then .head q (tape c) else .right (tape c)

private theorem mkTMRow_sym {Γ Λ : Type} {W : ℕ} (tape : Fin W → Γ) (h : ℕ) (q : Λ) (c : Fin W) :
    (mkTMRow tape h q c).sym = tape c := by
  unfold mkTMRow
  split_ifs <;> rfl

private theorem mkTMRow_horiz {Γ Λ : Type} {W : ℕ} (tape : Fin W → Γ) (h : ℕ) (q : Λ)
    (c : Fin W) (hc : c.1 + 1 < W) :
    tmHoriz (mkTMRow tape h q c) (mkTMRow tape h q ⟨c.1 + 1, hc⟩) := by
  unfold mkTMRow
  dsimp only
  split_ifs <;> first | exact trivial | omega

/-- Main `TM0`-to-grid equivalence: `M` halts on `w` if and only if it admits a valid finite
`2 × 2` computation grid on `w`. -/
theorem hasValidTMGrid_iff_eval_dom {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (w : List Γ) :
    HasValidTMGrid M w ↔ (TM0.eval M w).Dom := by
  rw [TM0.eval_dom_iff]
  constructor
  · rintro ⟨T, W, g, hT, hW, hinit, hL, hR, hH, htile, hhalt⟩
    have hrow : ∀ t : Fin T,
        ∃ (h : ℕ) (hh : 0 < h ∧ h + 1 < W) (q : Λ) (a : Γ),
          g t ⟨h, by omega⟩ = .head q a ∧
          (∀ c : Fin W, c.1 < h → g t c = .left (g t c).sym) ∧
          (∀ c : Fin W, h < c.1 → g t c = .right (g t c).sym) :=
      fun t ↦ row_unique_head hW (g t) (hL t (by omega)) (hR t (by omega)) (hH t)
    choose h hh q a hhead hlt hgt using hrow
    have hltW : ∀ t : Fin T, h t < W := fun t ↦ by have := (hh t).2; omega
    have h0 : rowCfg (g ⟨0, by omega⟩) (h ⟨0, by omega⟩) (hltW ⟨0, by omega⟩) (q ⟨0, by omega⟩) =
        TM0.init w := by
      obtain ⟨h₀, hh₀, hrow₀, hcfg₀⟩ := rowCfg_init (hinit (by omega))
      have heq : h₀ = h ⟨0, by omega⟩ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h1 | h2
        · have := hlt ⟨0, by omega⟩ ⟨h₀, hh₀⟩ h1; rw [hrow₀] at this; cases this
        · have := hgt ⟨0, by omega⟩ ⟨h₀, hh₀⟩ h2; rw [hrow₀] at this; cases this
      have hqeq : q ⟨0, by omega⟩ = default := by
        have h1 := hhead ⟨0, by omega⟩
        have h2 : (⟨h ⟨0, by omega⟩, hltW ⟨0, by omega⟩⟩ : Fin W) = ⟨h₀, hh₀⟩ :=
          Fin.ext heq.symm
        rw [h2, hrow₀] at h1
        exact (TMGridSym.head.inj h1).1.symm
      rw [hqeq]
      simpa [heq] using hcfg₀
    have hreach : ∀ k : ℕ, (hk : k < T) →
        StateTransition.Reaches (TM0.step M) (TM0.init w)
          (rowCfg (g ⟨k, hk⟩) (h ⟨k, hk⟩) (hltW ⟨k, hk⟩) (q ⟨k, hk⟩)) := by
      intro k hk
      induction k with
      | zero => rw [h0]; exact .refl
      | succ k ih =>
        have hstep := rowCfg_step hW M (g ⟨k, by omega⟩) (g ⟨k + 1, hk⟩)
          (hh ⟨k, by omega⟩) (hhead ⟨k, by omega⟩) (hlt ⟨k, by omega⟩) (hgt ⟨k, by omega⟩)
          (hh ⟨k + 1, hk⟩) (hhead ⟨k + 1, hk⟩) (hlt ⟨k + 1, hk⟩) (hgt ⟨k + 1, hk⟩)
          (htile ⟨k, by omega⟩ hk)
        exact .tail (ih (by omega)) hstep
    refine ⟨rowCfg (g ⟨T - 1, by omega⟩) (h ⟨T - 1, by omega⟩) (hltW ⟨T - 1, by omega⟩)
        (q ⟨T - 1, by omega⟩),
      hreach (T - 1) (by omega), ?_⟩
    obtain ⟨c, hc⟩ := hhalt (by omega)
    obtain ⟨q', a', hcq, hMnone⟩ := (tmIsHalting_iff M _).1 hc
    have hceq : c.1 = h ⟨T - 1, by omega⟩ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h2
      · have := hlt ⟨T - 1, by omega⟩ c h1; rw [hcq] at this; cases this
      · have := hgt ⟨T - 1, by omega⟩ c h2; rw [hcq] at this; cases this
    have h1 := hhead ⟨T - 1, by omega⟩
    have h2 : (⟨h ⟨T - 1, by omega⟩, hltW ⟨T - 1, by omega⟩⟩ : Fin W) = c := Fin.ext hceq.symm
    rw [h2, hcq] at h1
    have hqq' : q ⟨T - 1, by omega⟩ = q' := (TMGridSym.head.inj h1).1.symm
    rw [rowCfg, h2, hcq, hqq', TMGridSym.sym_head]
    exact TM0.step_of_eq_none hMnone _ _
  · rintro ⟨cf, hreach, hnone⟩
    rw [reaches_iff_exists_seq] at hreach
    obtain ⟨n, seq, hseq0, hseqn, hstep⟩ := hreach
    let W := (n + 1) + 1 + w.tail.length + (n + 1)
    let tape0 : Fin W → Γ := fun c ↦
      if c.1 < n + 1 then default
      else if c.1 = n + 1 then w.headI
      else if hi : c.1 - (n + 2) < w.tail.length then w.tail[c.1 - (n + 2)]
      else default
    let stateStep : (Fin W → Γ) × ℕ × Λ → (Fin W → Γ) × ℕ × Λ := fun ⟨tape, h, q⟩ ↦
      if hh : h < W then
        match M q (tape ⟨h, hh⟩) with
        | none => (tape, h, q)
        | some (q', .write b) => (Function.update tape ⟨h, hh⟩ b, h, q')
        | some (q', .move .right) => (tape, h + 1, q')
        | some (q', .move .left) => (tape, h - 1, q')
      else (tape, h, q)
    let run : ℕ → (Fin W → Γ) × ℕ × Λ := fun t ↦ stateStep^[t] (tape0, n + 1, default)
    have hrun_succ : ∀ t, run (t + 1) = stateStep (run t) := fun t ↦ by
      simp [run, Function.iterate_succ_apply']
    have hbound : ∀ t : ℕ, t ≤ n → n + 1 - t ≤ (run t).2.1 ∧ (run t).2.1 ≤ n + 1 + t := by
      intro t ht
      induction t with
      | zero => simp [run]
      | succ t ih =>
        obtain ⟨hlo, hhi⟩ := ih (by omega)
        rw [hrun_succ]
        rcases hrt : run t with ⟨tape, h, q⟩
        simp only [hrt] at hlo hhi ⊢
        dsimp only [stateStep]
        have hhW : h < W := by omega
        simp only [hhW, ↓reduceDIte]
        rcases M q (tape ⟨h, hhW⟩) with _ | ⟨q', stmt⟩
        · dsimp only; omega
        · cases stmt with
          | write b => dsimp only; omega
          | move d =>
            cases d <;> dsimp only <;> omega
    have hcfg : ∀ t : ℕ, (ht : t ≤ n) →
        rowCfg (mkTMRow (run t).1 (run t).2.1 (run t).2.2) (run t).2.1
          (by have := (hbound t ht).2; omega) (run t).2.2 = seq ⟨t, by omega⟩ := by
      intro t ht
      induction t with
      | zero =>
        rw [show (⟨0, by omega⟩ : Fin (n + 1)) = 0 from rfl, hseq0]
        have hinit0 : IsTMInitRow w (mkTMRow tape0 (n + 1) (default : Λ)) := by
          refine ⟨n + 1, by omega, by omega, ?_, ?_, ?_, ?_⟩
          · intro c hc; simp [mkTMRow, tape0, hc]
          · intro hh; simp [mkTMRow, tape0]
          · intro i hi hc
            simp only [mkTMRow, tape0, show ¬ n + 1 + 1 + i < n + 1 by omega,
              show ¬ n + 1 + 1 + i = n + 1 by omega, ↓reduceIte]
            have hsub : n + 1 + 1 + i - (n + 2) = i := by omega
            simp only [hsub, hi, ↓reduceDIte]
          · intro c hc
            simp only [mkTMRow, tape0, show ¬ c.1 < n + 1 by omega,
              show ¬ c.1 = n + 1 by omega, ↓reduceIte]
            simp only [show ¬ c.1 - (n + 2) < w.tail.length by omega, ↓reduceDIte]
        obtain ⟨h₀, hh₀, hrow₀, hcfg₀⟩ := rowCfg_init hinit0
        have heq : h₀ = n + 1 := by
          by_contra hne
          simp only [mkTMRow] at hrow₀
          split_ifs at hrow₀
        subst heq
        simpa [run] using hcfg₀
      | succ t ih =>
        have hprev := ih (by omega)
        have hstep_t := hstep t (by omega)
        rw [← hprev] at hstep_t
        obtain ⟨hlo, hhi⟩ := hbound t (by omega)
        have hhW : (run t).2.1 < W := by omega
        have hhpos : 0 < (run t).2.1 := by omega
        have hrow_head : mkTMRow (run t).1 (run t).2.1 (run t).2.2 ⟨(run t).2.1, hhW⟩ =
            .head (run t).2.2 ((run t).1 ⟨(run t).2.1, hhW⟩) := by
          simp [mkTMRow]
        have hMstep : TM0.step M
            (TM0.cfgOf (run t).2.2 ((run t).1 ⟨(run t).2.1, hhW⟩)
              (rowLeftList (mkTMRow (run t).1 (run t).2.1 (run t).2.2) (run t).2.1 hhW)
              (rowRightList (mkTMRow (run t).1 (run t).2.1 (run t).2.2) (run t).2.1 hhW)) =
            some (seq ⟨t + 1, by omega⟩) := by
          simpa [rowCfg, hrow_head] using hstep_t
        rcases hrt : run t with ⟨tape, h, q⟩
        simp only [hrt] at hlo hhi hhW hhpos hMstep
        have hsucc_eq : run (t + 1) = stateStep (tape, h, q) := by rw [hrun_succ, hrt]
        rcases hm : M q (tape ⟨h, hhW⟩) with _ | ⟨q', stmt⟩
        · rw [TM0.step_of_eq_none hm] at hMstep; cases hMstep
        · cases stmt with
          | write b =>
            rw [TM0.step_of_eq_write hm] at hMstep
            rw [← Option.some.inj hMstep]
            have hrun1 : run (t + 1) = (Function.update tape ⟨h, hhW⟩ b, h, q') := by
              rw [hsucc_eq]; simp [stateStep, hhW, hm]
            simp only [hrun1, rowCfg, mkTMRow_sym, Function.update_self]
            unfold TM0.cfgOf
            congr 2
            · apply ListBlank.ext; intro i
              rw [rowLeftList_nth, rowLeftList_nth]
              split_ifs with hi
              · simp [mkTMRow_sym, Function.update_of_ne (show (⟨h - 1 - i, by omega⟩ : Fin W) ≠
                  ⟨h, hhW⟩ from fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega)]
              · rfl
            · apply ListBlank.ext; intro i
              rw [rowRightList_nth, rowRightList_nth]
              split_ifs with hi
              · simp [mkTMRow_sym, Function.update_of_ne (show (⟨h + 1 + i, by omega⟩ : Fin W) ≠
                  ⟨h, hhW⟩ from fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega)]
              · rfl
          | move d =>
            cases d with
            | right =>
              rw [TM0.step_of_eq_right hm] at hMstep
              rw [← Option.some.inj hMstep]
              have hrun1 : run (t + 1) = (tape, h + 1, q') := by
                rw [hsucc_eq]; simp [stateStep, hhW, hm]
              have hh1W : h + 1 < W := by omega
              have hheadR :
                  (rowRightList (mkTMRow tape h q) h hhW).headI = tape ⟨h + 1, hh1W⟩ := by
                rw [← ListBlank.head_mk, ← ListBlank.nth_zero, rowRightList_nth]
                simp only [show 0 < W - 1 - h by omega, ↓reduceDIte, mkTMRow_sym]
              simp only [hrun1, rowCfg, mkTMRow_sym, hheadR]
              unfold TM0.cfgOf
              congr 2
              · apply ListBlank.ext; intro i
                cases i with
                | zero =>
                  rw [rowLeftList_nth, ListBlank.nth_mk, List.getI_cons_zero]
                  simp only [show 0 < h + 1 by omega, ↓reduceDIte, mkTMRow_sym]
                  rfl
                | succ i =>
                  rw [rowLeftList_nth, ListBlank.nth_mk, List.getI_cons_succ, ← ListBlank.nth_mk,
                    rowLeftList_nth]
                  by_cases hi : i < h
                  · simp only [show i + 1 < h + 1 by omega, hi, ↓reduceDIte, mkTMRow_sym]
                    congr 1; exact Fin.ext (by dsimp; omega)
                  · simp only [show ¬ i + 1 < h + 1 by omega, hi, ↓reduceDIte]
              · apply ListBlank.ext; intro i
                rw [rowRightList_nth, ← ListBlank.tail_mk, ← ListBlank.nth_succ, rowRightList_nth]
                by_cases hi : i < W - 1 - (h + 1)
                · simp only [hi, show i + 1 < W - 1 - h by omega, ↓reduceDIte, mkTMRow_sym]
                  congr 1; exact Fin.ext (by dsimp; omega)
                · simp only [hi, show ¬ i + 1 < W - 1 - h by omega, ↓reduceDIte]
            | left =>
              rw [TM0.step_of_eq_left hm] at hMstep
              rw [← Option.some.inj hMstep]
              have hrun1 : run (t + 1) = (tape, h - 1, q') := by
                rw [hsucc_eq]; simp [stateStep, hhW, hm]
              have hheadL :
                  (rowLeftList (mkTMRow tape h q) h hhW).headI = tape ⟨h - 1, by omega⟩ := by
                rw [← ListBlank.head_mk, ← ListBlank.nth_zero, rowLeftList_nth]
                simp only [show 0 < h by omega, ↓reduceDIte, mkTMRow_sym]
                rfl
              simp only [hrun1, rowCfg, mkTMRow_sym, hheadL]
              unfold TM0.cfgOf
              congr 2
              · apply ListBlank.ext; intro i
                rw [rowLeftList_nth, ← ListBlank.tail_mk, ← ListBlank.nth_succ, rowLeftList_nth]
                by_cases hi : i < h - 1
                · simp only [hi, show i + 1 < h by omega, ↓reduceDIte, mkTMRow_sym]
                  congr 1; exact Fin.ext (by dsimp; omega)
                · simp only [hi, show ¬ i + 1 < h by omega, ↓reduceDIte]
              · apply ListBlank.ext; intro i
                cases i with
                | zero =>
                  rw [rowRightList_nth, ListBlank.nth_mk, List.getI_cons_zero]
                  simp only [show 0 < W - 1 - (h - 1) by omega, ↓reduceDIte, mkTMRow_sym]
                  congr 1; exact Fin.ext (by dsimp; omega)
                | succ i =>
                  rw [rowRightList_nth, ListBlank.nth_mk, List.getI_cons_succ, ← ListBlank.nth_mk,
                    rowRightList_nth]
                  by_cases hi : i < W - 1 - h
                  · simp only [show i + 1 < W - 1 - (h - 1) by omega, hi, ↓reduceDIte, mkTMRow_sym]
                    congr 1; exact Fin.ext (by dsimp; omega)
                  · simp only [show ¬ i + 1 < W - 1 - (h - 1) by omega, hi, ↓reduceDIte]
    let g : Fin (n + 1) → Fin W → TMGridSym Γ Λ :=
      fun t ↦ mkTMRow (run t.1).1 (run t.1).2.1 (run t.1).2.2
    refine ⟨n + 1, W, g, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _
      refine ⟨n + 1, by omega, by omega, ?_, ?_, ?_, ?_⟩
      · intro c hc; simp [g, run, mkTMRow, tape0, hc]
      · intro hh; simp [g, run, mkTMRow, tape0]
      · intro i hi hc
        simp only [g, run, Function.iterate_zero, id_eq, mkTMRow, tape0,
          show ¬ n + 1 + 1 + i < n + 1 by omega, show ¬ n + 1 + 1 + i = n + 1 by omega, ↓reduceIte]
        have hsub : n + 1 + 1 + i - (n + 2) = i := by omega
        simp only [hsub, hi, ↓reduceDIte]
      · intro c hc
        simp only [g, run, Function.iterate_zero, id_eq, mkTMRow, tape0,
          show ¬ c.1 < n + 1 by omega, show ¬ c.1 = n + 1 by omega, ↓reduceIte]
        simp only [show ¬ c.1 - (n + 2) < w.tail.length by omega, ↓reduceDIte]
    · intro t _
      have hlo := (hbound t.1 (by omega)).1
      simp [g, mkTMRow, show (0 : ℕ) < (run t.1).2.1 by omega, tmIsLeftEdge]
    · intro t _
      have hhi := (hbound t.1 (by omega)).2
      simp only [g, mkTMRow, show ¬ W - 1 < (run t.1).2.1 by omega,
        show ¬ W - 1 = (run t.1).2.1 by omega, ↓reduceIte, tmIsRightEdge]
    · intro t c hc
      exact mkTMRow_horiz _ _ _ c hc
    · intro t ht c hc
      refine ⟨mkTMRow_horiz _ _ _ c hc, mkTMRow_horiz _ _ _ c hc, ?_⟩
      have hstep_t := hstep t.1 (by omega)
      have hcfg_t := hcfg t.1 (by omega)
      rw [← hcfg_t] at hstep_t
      obtain ⟨hlo, hhi⟩ := hbound t.1 (by omega)
      have hhW : (run t.1).2.1 < W := by omega
      have hsucc_eq : run (t.1 + 1) = stateStep (run t.1) := hrun_succ t.1
      rcases hrt : run t.1 with ⟨tape, h, q⟩
      simp only [hrt] at hlo hhi hhW hstep_t hsucc_eq
      have hrow_h : mkTMRow tape h q ⟨h, hhW⟩ = .head q (tape ⟨h, hhW⟩) := by simp [mkTMRow]
      have hMne : M q (tape ⟨h, hhW⟩) ≠ none := by
        intro hmn
        have h0 : TM0.step M (rowCfg (mkTMRow tape h q) h hhW q) = none := by
          rw [rowCfg, hrow_h, TMGridSym.sym_head]
          exact TM0.step_of_eq_none hmn _ _
        rw [h0] at hstep_t
        cases hstep_t
      rcases hm : M q (tape ⟨h, hhW⟩) with _ | ⟨q', stmt⟩
      · exact absurd hm hMne
      · cases stmt with
        | write b =>
          have hrun1 : run (t.1 + 1) = (Function.update tape ⟨h, hhW⟩ b, h, q') := by
            rw [hsucc_eq]; simp [stateStep, hhW, hm]
          dsimp only [g]
          rw [hrt, hrun1]
          by_cases hch : c.1 = h
          · have hceq : c = ⟨h, hhW⟩ := Fin.ext hch
            subst hceq
            have hne : (⟨h + 1, hc⟩ : Fin W) ≠ ⟨h, hhW⟩ := fun heq ↦ by
              have := congrArg Fin.val heq; dsimp at this; omega
            have htl : mkTMRow tape h q ⟨h, hhW⟩ = .head q (tape ⟨h, hhW⟩) := by simp [mkTMRow]
            have htr : mkTMRow tape h q ⟨h + 1, hc⟩ = .right (tape ⟨h + 1, hc⟩) := by
              simp [mkTMRow]
            have hbl : mkTMRow (Function.update tape ⟨h, hhW⟩ b) h q' ⟨h, hhW⟩ = .head q' b := by
              simp [mkTMRow]
            have hbr : mkTMRow (Function.update tape ⟨h, hhW⟩ b) h q' ⟨h + 1, hc⟩ =
                .right (tape ⟨h + 1, hc⟩) := by
              simp [mkTMRow]
            rw [htl, htr, hbl, hbr]; dsimp only; rw [hm]; exact ⟨rfl, rfl⟩
          · by_cases hch1 : c.1 + 1 = h
            · have hceq : (⟨c.1 + 1, hc⟩ : Fin W) = ⟨h, hhW⟩ := Fin.ext hch1
              have hne : c ≠ ⟨h, hhW⟩ := fun heq ↦ hch (congrArg Fin.val heq)
              have htl : mkTMRow tape h q c = .left (tape c) := by
                simp [mkTMRow, show c.1 < h by omega]
              have htr : mkTMRow tape h q ⟨c.1 + 1, hc⟩ = .head q (tape ⟨h, hhW⟩) := by
                rw [hceq]; simp [mkTMRow]
              have hbl : mkTMRow (Function.update tape ⟨h, hhW⟩ b) h q' c = .left (tape c) := by
                simp [mkTMRow, show c.1 < h by omega, Function.update_of_ne hne]
              have hbr : mkTMRow (Function.update tape ⟨h, hhW⟩ b) h q' ⟨c.1 + 1, hc⟩ =
                  .head q' b := by
                rw [hceq]; simp [mkTMRow]
              rw [htl, htr, hbl, hbr]; dsimp only; rw [hm]; exact ⟨rfl, rfl⟩
            · have hne1 : c ≠ ⟨h, hhW⟩ := fun heq ↦ hch (congrArg Fin.val heq)
              have hne2 : (⟨c.1 + 1, hc⟩ : Fin W) ≠ ⟨h, hhW⟩ := fun heq ↦
                hch1 (congrArg Fin.val heq)
              by_cases hlt : c.1 < h
              · have htl : mkTMRow tape h q c = .left (tape c) := by simp [mkTMRow, hlt]
                have htr : mkTMRow tape h q ⟨c.1 + 1, hc⟩ = .left (tape ⟨c.1 + 1, hc⟩) := by
                  simp [mkTMRow, show c.1 + 1 < h by omega]
                rw [htl, htr]; dsimp only
                rw [mkTMRow_sym, mkTMRow_sym,
                  Function.update_of_ne hne1, Function.update_of_ne hne2]
                exact ⟨rfl, rfl⟩
              · have htl : mkTMRow tape h q c = .right (tape c) := by
                  simp [mkTMRow, show ¬ c.1 < h by omega, hch]
                have htr : mkTMRow tape h q ⟨c.1 + 1, hc⟩ = .right (tape ⟨c.1 + 1, hc⟩) := by
                  simp [mkTMRow, show ¬ c.1 + 1 < h by omega, hch1]
                rw [htl, htr]; dsimp only
                rw [mkTMRow_sym, mkTMRow_sym,
                  Function.update_of_ne hne1, Function.update_of_ne hne2]
                exact ⟨rfl, rfl⟩
        | move d =>
          cases d with
          | right =>
            have hrun1 : run (t.1 + 1) = (tape, h + 1, q') := by
              rw [hsucc_eq]; simp [stateStep, hhW, hm]
            dsimp only [g]
            rw [hrt, hrun1]
            by_cases hch : c.1 = h
            · have hceq : c = ⟨h, hhW⟩ := Fin.ext hch
              subst hceq
              have htl : mkTMRow tape h q ⟨h, hhW⟩ = .head q (tape ⟨h, hhW⟩) := by simp [mkTMRow]
              have htr : mkTMRow tape h q ⟨h + 1, hc⟩ = .right (tape ⟨h + 1, hc⟩) := by
                simp [mkTMRow]
              have hbl : mkTMRow tape (h + 1) q' ⟨h, hhW⟩ = .left (tape ⟨h, hhW⟩) := by
                simp [mkTMRow]
              have hbr : mkTMRow tape (h + 1) q' ⟨h + 1, hc⟩ = .head q' (tape ⟨h + 1, hc⟩) := by
                simp [mkTMRow]
              rw [htl, htr, hbl, hbr]; dsimp only; rw [hm]; exact ⟨rfl, rfl⟩
            · by_cases hch1 : c.1 + 1 = h
              · have hceq : (⟨c.1 + 1, hc⟩ : Fin W) = ⟨h, hhW⟩ := Fin.ext hch1
                have htl : mkTMRow tape h q c = .left (tape c) := by
                  simp [mkTMRow, show c.1 < h by omega]
                have htr : mkTMRow tape h q ⟨c.1 + 1, hc⟩ = .head q (tape ⟨h, hhW⟩) := by
                  rw [hceq]; simp [mkTMRow]
                have hbl : mkTMRow tape (h + 1) q' c = .left (tape c) := by
                  simp [mkTMRow, show c.1 < h + 1 by omega]
                have hbr : mkTMRow tape (h + 1) q' ⟨c.1 + 1, hc⟩ = .left (tape ⟨h, hhW⟩) := by
                  rw [hceq]; simp [mkTMRow]
                rw [htl, htr, hbl, hbr]; dsimp only; rw [hm]; exact ⟨rfl, rfl⟩
              · by_cases hlt : c.1 < h
                · have htl : mkTMRow tape h q c = .left (tape c) := by simp [mkTMRow, hlt]
                  have htr : mkTMRow tape h q ⟨c.1 + 1, hc⟩ = .left (tape ⟨c.1 + 1, hc⟩) := by
                    simp [mkTMRow, show c.1 + 1 < h by omega]
                  rw [htl, htr]; dsimp only
                  rw [mkTMRow_sym, mkTMRow_sym]; exact ⟨rfl, rfl⟩
                · have htl : mkTMRow tape h q c = .right (tape c) := by
                    simp [mkTMRow, show ¬ c.1 < h by omega, hch]
                  have htr : mkTMRow tape h q ⟨c.1 + 1, hc⟩ = .right (tape ⟨c.1 + 1, hc⟩) := by
                    simp [mkTMRow, show ¬ c.1 + 1 < h by omega, hch1]
                  rw [htl, htr]; dsimp only
                  rw [mkTMRow_sym, mkTMRow_sym]; exact ⟨rfl, rfl⟩
          | left =>
            have hrun1 : run (t.1 + 1) = (tape, h - 1, q') := by
              rw [hsucc_eq]; simp [stateStep, hhW, hm]
            dsimp only [g]
            rw [hrt, hrun1]
            by_cases hch : c.1 = h
            · have hceq : c = ⟨h, hhW⟩ := Fin.ext hch
              subst hceq
              have htl : mkTMRow tape h q ⟨h, hhW⟩ = .head q (tape ⟨h, hhW⟩) := by simp [mkTMRow]
              have htr : mkTMRow tape h q ⟨h + 1, hc⟩ = .right (tape ⟨h + 1, hc⟩) := by
                simp [mkTMRow]
              have hbl : mkTMRow tape (h - 1) q' ⟨h, hhW⟩ = .right (tape ⟨h, hhW⟩) := by
                simp [mkTMRow, show ¬ h < h - 1 by omega, show ¬ h = h - 1 by omega]
              have hbr : mkTMRow tape (h - 1) q' ⟨h + 1, hc⟩ = .right (tape ⟨h + 1, hc⟩) := by
                simp [mkTMRow, show ¬ h + 1 < h - 1 by omega, show ¬ h + 1 = h - 1 by omega]
              rw [htl, htr, hbl, hbr]; dsimp only; rw [hm]; exact ⟨rfl, rfl⟩
            · by_cases hch1 : c.1 + 1 = h
              · have hceq : (⟨c.1 + 1, hc⟩ : Fin W) = ⟨h, hhW⟩ := Fin.ext hch1
                have htl : mkTMRow tape h q c = .left (tape c) := by
                  simp [mkTMRow, show c.1 < h by omega]
                have htr : mkTMRow tape h q ⟨c.1 + 1, hc⟩ = .head q (tape ⟨h, hhW⟩) := by
                  rw [hceq]; simp [mkTMRow]
                have hbl : mkTMRow tape (h - 1) q' c = .head q' (tape c) := by
                  simp [mkTMRow, show c.1 = h - 1 by omega]
                have hbr : mkTMRow tape (h - 1) q' ⟨c.1 + 1, hc⟩ = .right (tape ⟨h, hhW⟩) := by
                  rw [hceq]
                  simp [mkTMRow, show ¬ h < h - 1 by omega, show ¬ h = h - 1 by omega]
                rw [htl, htr, hbl, hbr]; dsimp only; rw [hm]; exact ⟨rfl, rfl⟩
              · by_cases hlt : c.1 < h
                · have htl : mkTMRow tape h q c = .left (tape c) := by simp [mkTMRow, hlt]
                  have htr : mkTMRow tape h q ⟨c.1 + 1, hc⟩ = .left (tape ⟨c.1 + 1, hc⟩) := by
                    simp [mkTMRow, show c.1 + 1 < h by omega]
                  rw [htl, htr]; dsimp only
                  rw [mkTMRow_sym, mkTMRow_sym]; exact ⟨rfl, rfl⟩
                · have htl : mkTMRow tape h q c = .right (tape c) := by
                    simp [mkTMRow, show ¬ c.1 < h by omega, hch]
                  have htr : mkTMRow tape h q ⟨c.1 + 1, hc⟩ = .right (tape ⟨c.1 + 1, hc⟩) := by
                    simp [mkTMRow, show ¬ c.1 + 1 < h by omega, hch1]
                  rw [htl, htr]; dsimp only
                  rw [mkTMRow_sym, mkTMRow_sym]; exact ⟨rfl, rfl⟩
    · intro _
      have hcfgn := hcfg n le_rfl
      rw [hseqn] at hcfgn
      have hhi := (hbound n le_rfl).2
      have hhW : (run n).2.1 < W := by omega
      refine ⟨⟨(run n).2.1, hhW⟩, ?_⟩
      have hrow_h : g ⟨n + 1 - 1, by omega⟩ ⟨(run n).2.1, hhW⟩ =
          .head (run n).2.2 ((run n).1 ⟨(run n).2.1, hhW⟩) := by
        simp [g, mkTMRow]
      rw [hrow_h, tmIsHalting]
      rw [← hcfgn] at hnone
      have hrow_h' : mkTMRow (run n).1 (run n).2.1 (run n).2.2 ⟨(run n).2.1, hhW⟩ =
          .head (run n).2.2 ((run n).1 ⟨(run n).2.1, hhW⟩) := by simp [mkTMRow]
      rw [rowCfg, hrow_h', TMGridSym.sym_head] at hnone
      rcases hm : M (run n).2.2 ((run n).1 ⟨(run n).2.1, hhW⟩) with _ | ⟨q', stmt⟩
      · rfl
      · cases stmt with
        | write b => rw [TM0.step_of_eq_write hm] at hnone; cases hnone
        | move d =>
          cases d with
          | right => rw [TM0.step_of_eq_right hm] at hnone; cases hnone
          | left => rw [TM0.step_of_eq_left hm] at hnone; cases hnone

/-! ### Universal `TM0` machine and fixed-width encoding for arbitrary RE languages -/

/-- The fixed finite tape alphabet of `Turing.TM0.Universal.M₀'` and all compiled `ToPartrec`
machines. -/
abbrev TM0TapeΓ : Type := TM2to1.Γ' PartrecToTM2.K' fun _ ↦ PartrecToTM2.Γ'

/-- Halting of the `n`-th partial recursive code at `0` is equivalent to the existence of a valid
`2 × 2` computation grid for `Turing.TM0.Universal.M₀'` on `Turing.TM0.Universal.input n`. -/
theorem hasValidTMGrid_univ_iff (n : ℕ) :
    HasValidTMGrid TM0.Universal.M₀' (TM0.Universal.input n) ↔
      ((Denumerable.ofNat Nat.Partrec.Code n).eval 0).Dom := by
  rw [hasValidTMGrid_iff_eval_dom, TM0.Universal.eval_dom_iff]

/-- Embed a `PartrecToTM2.Γ'` stack symbol into `TM0TapeΓ` with bottom-mark bit `b`. -/
def tm0TapeOfΓ (b : Bool) (a : PartrecToTM2.Γ') : TM0TapeΓ :=
  (b, Function.update (fun _ ↦ none) PartrecToTM2.K'.main (some a))

/-- First header tape symbol of `TM0.Universal.input (wordToNat e v)`. -/
def tm0Hdr0 : TM0TapeΓ := tm0TapeOfΓ true PartrecToTM2.Γ'.cons

/-- Second header tape symbol of `TM0.Universal.input (wordToNat e v)`. -/
def tm0Hdr1 : TM0TapeΓ := tm0TapeOfΓ false PartrecToTM2.Γ'.bit1

/-- Fixed-width one-hot bit encoding of `i : Fin k`. -/
def oneHotBits {k : ℕ} (i : Fin k) : List Bool :=
  List.ofFn fun j : Fin k ↦ decide (j = i)

/-- Length of `oneHotBits i` is `k`. -/
@[simp] theorem length_oneHotBits {k : ℕ} (i : Fin k) : (oneHotBits i).length = k := by
  simp [oneHotBits]

/-- `oneHotBits` is injective on `Fin k`. -/
theorem oneHotBits_injective {k : ℕ} : Function.Injective (@oneHotBits k) := by
  intro i j hij
  have hget : (oneHotBits i)[i.1]'(by simp) = (oneHotBits j)[i.1]'(by simp) := by
    congr 1
  simp only [oneHotBits, List.getElem_ofFn, decide_true] at hget
  exact Fin.ext (congrArg Fin.val (of_decide_eq_true hget.symm))

/-- Fixed-width tape-symbol block encoding a letter `a : α` via `e : α ≃ Fin k`. -/
def tm0LetterBlock {α : Type} {k : ℕ} (e : α ≃ Fin k) (a : α) : List TM0TapeΓ :=
  (oneHotBits (e a)).map fun b ↦
    tm0TapeOfΓ false (if b then PartrecToTM2.Γ'.bit1 else PartrecToTM2.Γ'.bit0)

/-- Length of `tm0LetterBlock e a` is `k`. -/
@[simp] theorem length_tm0LetterBlock {α : Type} {k : ℕ} (e : α ≃ Fin k) (a : α) :
    (tm0LetterBlock e a).length = k := by
  simp [tm0LetterBlock]

/-- Natural-number encoding of a finite word `v : List α` whose compiled `TM0` input tape is
exactly `[tm0Hdr0, tm0Hdr1] ++ v.flatMap (tm0LetterBlock e)`. -/
def wordToNat {α : Type} {k : ℕ} (e : α ≃ Fin k) (v : List α) : ℕ :=
  (v.flatMap fun a ↦ oneHotBits (e a)).reverse.foldr Nat.bit 1

/-- Standard input tape encoding a natural number `n` for compiled `ToPartrec` machines. -/
private def tm0Input (n : ℕ) : List TM0TapeΓ :=
  TM2to1.trInit (Γ := fun _ : PartrecToTM2.K' ↦ PartrecToTM2.Γ')
    PartrecToTM2.K'.main (PartrecToTM2.trList [n])

/-- `tm0Input (wordToNat e v)` expands to the fixed header followed by the concatenation of
`tm0LetterBlock e a` over `a ∈ v`. -/
private theorem tm0Input_wordToNat {α : Type} {k : ℕ} (e : α ≃ Fin k) (v : List α) :
    tm0Input (wordToNat e v) =
      [tm0Hdr0, tm0Hdr1] ++ v.flatMap (tm0LetterBlock e) := by
  unfold tm0Input
  rw [PartrecToTM2.trList, PartrecToTM2.trList, PartrecToTM2.trNat_eq_map_bits, wordToNat,
    Nat.bits_foldr_bit_one]
  unfold TM2to1.trInit
  have hrev :
      (List.map (fun b ↦ if b = true then PartrecToTM2.Γ'.bit1 else PartrecToTM2.Γ'.bit0)
        ((List.flatMap (fun a ↦ oneHotBits (e a)) v).reverse ++ [true]) ++
        [PartrecToTM2.Γ'.cons]).reverse =
      PartrecToTM2.Γ'.cons :: PartrecToTM2.Γ'.bit1 ::
        (List.flatMap (fun a ↦ oneHotBits (e a)) v).map
          (fun b ↦ if b = true then PartrecToTM2.Γ'.bit1 else PartrecToTM2.Γ'.bit0) := by
    simp [List.map_reverse]
  dsimp only
  rw [hrev]
  change tm0Hdr0 :: tm0Hdr1 ::
      ((List.flatMap (fun a ↦ oneHotBits (e a)) v).map
        (fun b ↦ if b = true then PartrecToTM2.Γ'.bit1 else PartrecToTM2.Γ'.bit0)).map
        (tm0TapeOfΓ false) =
    [tm0Hdr0, tm0Hdr1] ++ List.flatMap (tm0LetterBlock e) v
  simp only [List.map_map, List.map_flatMap, List.cons_append, Function.comp_def]
  rfl

private theorem flatMap_fixed_length_injective {α β : Type} {k : ℕ} (hk : 1 ≤ k)
    {f : α → List β} (hlen : ∀ a, (f a).length = k) (hinj : Function.Injective f) :
    Function.Injective (List.flatMap f) := by
  intro u v huv
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b bs =>
      have hlen0 : (List.flatMap f (b :: bs)).length = 0 := by rw [← huv]; rfl
      simp only [List.flatMap_cons, List.length_append, hlen] at hlen0
      omega
  | cons a as ih =>
    cases v with
    | nil =>
      have hlen0 : (List.flatMap f (a :: as)).length = 0 := by rw [huv]; rfl
      simp only [List.flatMap_cons, List.length_append, hlen] at hlen0
      omega
    | cons b bs =>
      simp only [List.flatMap_cons] at huv
      have htake := congrArg (List.take k) huv
      have hdrop := congrArg (List.drop k) huv
      rw [List.take_left' (hlen a), List.take_left' (hlen b)] at htake
      rw [List.drop_left' (hlen a), List.drop_left' (hlen b)] at hdrop
      rw [hinj htake, ih hdrop]

/-- `wordToNat e` is injective whenever `1 ≤ k`. -/
theorem wordToNat_injective {α : Type} {k : ℕ} (hk : 1 ≤ k) (e : α ≃ Fin k) :
    Function.Injective (wordToNat e) := by
  intro u v huv
  have hbits := congrArg Nat.bits huv
  simp only [wordToNat, Nat.bits_foldr_bit_one] at hbits
  have hrev := List.append_inj_left' hbits rfl
  have hflat : u.flatMap (fun a ↦ oneHotBits (e a)) = v.flatMap (fun a ↦ oneHotBits (e a)) :=
    List.reverse_injective hrev
  exact flatMap_fixed_length_injective hk (fun a ↦ length_oneHotBits (e a))
    (oneHotBits_injective.comp e.injective) hflat

private theorem primrec_foldr_bit_one :
    Primrec fun w : List Bool ↦ w.foldr Nat.bit 1 := by
  have hbit : Primrec₂ Nat.bit := by
    have h : Primrec fun p : Bool × ℕ ↦ 2 * p.2 + if p.1 then 1 else 0 :=
      Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
        (Primrec.ite (PrimrecPred.comp (Primrec.eq.comp Primrec.id (Primrec.const true))
          Primrec.fst) (Primrec.const 1) (Primrec.const 0))
    refine h.of_eq ?_
    rintro ⟨b, n⟩
    cases b <;> simp [Nat.bit]
  have hrec := Primrec.list_rec (f := id) (g := fun _ ↦ (1 : ℕ))
    (h := fun (_ : List Bool) (p : Bool × List Bool × ℕ) ↦ Nat.bit p.1 p.2.2)
    Primrec.id (Primrec.const 1)
    (hbit.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  refine hrec.of_eq fun w ↦ ?_
  induction w with
  | nil => rfl
  | cons b bs ih => exact congrArg (Nat.bit b) ih

/-- `wordToNat e` is primitive recursive. -/
theorem primrec_wordToNat {α : Type} [Primcodable α] {k : ℕ} (e : α ≃ Fin k) :
    Primrec (wordToNat e) := by
  have henc : Primrec fun a : α ↦ oneHotBits (e a) :=
    @Primrec.dom_finite α (List Bool) _ _ (Finite.of_equiv (Fin k) e.symm) _
  have hflat : Primrec fun v : List α ↦ v.flatMap (fun a ↦ oneHotBits (e a)) := by
    have hrec := Primrec.list_rec (f := id) (g := fun _ ↦ ([] : List Bool))
      (h := fun (_ : List α) (p : α × List α × List Bool) ↦ oneHotBits (e p.1) ++ p.2.2)
      Primrec.id (Primrec.const [])
      (Primrec.list_append.comp (henc.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    refine hrec.of_eq fun v ↦ ?_
    induction v with
    | nil => rfl
    | cons a as ih => exact congrArg (oneHotBits (e a) ++ ·) ih
  exact (primrec_foldr_bit_one.comp (Primrec.list_reverse.comp hflat)).of_eq fun _ ↦ rfl

private def CodeUΛ (_c : ToPartrec.Code) : Type := PartrecToTM2.Λ'

private local instance instInhabitedCodeUΛ (c : ToPartrec.Code) : Inhabited (CodeUΛ c) :=
  ⟨PartrecToTM2.trNormal c PartrecToTM2.Cont'.halt⟩

private def codeM₂ (c : ToPartrec.Code) :
    CodeUΛ c → TM2.Stmt (fun _ : PartrecToTM2.K' ↦ PartrecToTM2.Γ') (CodeUΛ c)
      (Option PartrecToTM2.Γ') :=
  PartrecToTM2.tr

private noncomputable def codeM₁ (c : ToPartrec.Code) := TM2to1.tr (codeM₂ c)

private noncomputable def codeM₀ (c : ToPartrec.Code) := TM1to0.tr (codeM₁ c)

private theorem codeSupports₂ (c : ToPartrec.Code) :
    TM2.Supports (codeM₂ c)
      (PartrecToTM2.codeSupp c PartrecToTM2.Cont'.halt : Finset (CodeUΛ c)) :=
  PartrecToTM2.tr_supports c PartrecToTM2.Cont'.halt

private noncomputable def codeS₁ (c : ToPartrec.Code) :=
  TM2to1.trSupp (codeM₂ c)
    (PartrecToTM2.codeSupp c PartrecToTM2.Cont'.halt : Finset (CodeUΛ c))

private theorem codeSupports₁ (c : ToPartrec.Code) :
    TM1.Supports (codeM₁ c) (codeS₁ c) :=
  TM2to1.tr_supports (codeM₂ c) (codeSupports₂ c)

private noncomputable def codeS₀ (c : ToPartrec.Code) :=
  TM1to0.trStmts (codeM₁ c) (codeS₁ c)

private theorem codeSupports₀ (c : ToPartrec.Code) :
    TM0.Supports (codeM₀ c) (codeS₀ c : Set (TM1to0.Λ' (codeM₁ c))) :=
  TM1to0.tr_supports (codeM₁ c) (codeSupports₁ c)

private noncomputable local instance instInhabitedCodeS₀ (c : ToPartrec.Code) :
    Inhabited (codeS₀ c : Set (TM1to0.Λ' (codeM₁ c))) :=
  ⟨⟨default, (codeSupports₀ c).1⟩⟩

private noncomputable def codeM₀' (c : ToPartrec.Code) :
    TM0.Machine TM0TapeΓ (codeS₀ c : Set (TM1to0.Λ' (codeM₁ c))) :=
  TM0.restrict (codeM₀ c) (codeSupports₀ c)

private theorem exists_tm0_of_code (c : ToPartrec.Code) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : Inhabited Λ) (M : TM0.Machine TM0TapeΓ Λ),
      ∀ n : ℕ, (TM0.eval M (tm0Input n)).Dom ↔ (c.eval [n]).Dom := by
  refine ⟨(codeS₀ c : Set (TM1to0.Λ' (codeM₁ c))), inferInstance, inferInstance, codeM₀' c,
    fun n ↦ ?_⟩
  have htm2_init :
      (TM2.init PartrecToTM2.K'.main (PartrecToTM2.trList [n]) :
        TM2.Cfg (fun _ : PartrecToTM2.K' ↦ PartrecToTM2.Γ') (CodeUΛ c)
          (Option PartrecToTM2.Γ')) =
        PartrecToTM2.init c [n] := by
    simp only [TM2.init, PartrecToTM2.init]
    congr 1 with k : 1
    cases k <;> rfl
  have hdom₂ : (TM2.eval (codeM₂ c) PartrecToTM2.K'.main (PartrecToTM2.trList [n])).Dom ↔
      (c.eval [n]).Dom := by
    rw [TM2.eval, Part.map_Dom, htm2_init]
    have htr := PartrecToTM2.tr_eval c [n]
    change StateTransition.eval (TM2.step (codeM₂ c)) _ = _ at htr
    rw [htr]
    rfl
  rw [tm0Input, codeM₀', TM0.eval_restrict_dom (codeM₀ c) (codeSupports₀ c),
    codeM₀, TM1to0.tr_eval, codeM₁, TM2to1.tr_eval_dom, hdom₂]

/-- Every recursively enumerable finite-word language `L : Language α` over a finite `Primcodable`
alphabet (equipped with `e : α ≃ Fin k`, `1 ≤ k`) is accepted by a finite-state `TM0` machine via
valid `2 × 2` computation grids on the fixed-width input encoding
`[tm0Hdr0, tm0Hdr1] ++ v.flatMap (tm0LetterBlock e)`. -/
theorem exists_tm0_of_rePred {α : Type} [Primcodable α]
    {k : ℕ} (hk : 1 ≤ k) (e : α ≃ Fin k)
    {L : Language α} (hL : REPred fun v : List α ↦ v ∈ L) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : Inhabited Λ) (M : TM0.Machine TM0TapeΓ Λ),
      ∀ v : List α,
        v ∈ L ↔ HasValidTMGrid M ([tm0Hdr0, tm0Hdr1] ++ v.flatMap (tm0LetterBlock e)) := by
  let pFind : ℕ → ℕ → Bool := fun n m ↦
    decide ((Encodable.decode (α := List α) m).map (wordToNat e) = some n)
  have hpFind : Primrec₂ pFind := by
    have hmap : Primrec fun m : ℕ ↦ (Encodable.decode (α := List α) m).map (wordToNat e) :=
      Primrec.option_map Primrec.decode ((primrec_wordToNat e).comp Primrec.snd)
    have hdec : PrimrecRel (fun n m : ℕ ↦
        (Encodable.decode (α := List α) m).map (wordToNat e) = some n) :=
      Primrec.eq.comp (hmap.comp Primrec.snd) (Primrec.option_some.comp Primrec.fst)
    exact PrimrecPred.decide hdec
  let findCode : ℕ →. ℕ := fun n ↦ Nat.rfind fun m ↦ Part.some (pFind n m)
  have hfind : Partrec findCode := Partrec.rfind hpFind.to_comp.partrec
  let decWord : ℕ →. List α := fun n ↦
    (findCode n).bind fun m ↦ Part.ofOption (Encodable.decode (α := List α) m)
  have hdecWord : Partrec decWord :=
    hfind.bind (Computable.ofOption (Primrec.decode.to_comp.comp Computable.snd))
  let testL : ℕ →. ℕ := fun n ↦
    (decWord n).bind fun v ↦ (Part.assert (v ∈ L) fun _ ↦ Part.some ()).map fun _ ↦ 0
  have htestL : Partrec testL :=
    hdecWord.bind ((hL.map (Computable.const 0).to₂).comp Computable.snd.partrec)
  obtain ⟨c, hc⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.mpr htestL)
  obtain ⟨Λ, hFin, hInh, M, hM⟩ := exists_tm0_of_code c
  refine ⟨Λ, hFin, hInh, M, fun v ↦ ?_⟩
  rw [← tm0Input_wordToNat e v, hasValidTMGrid_iff_eval_dom, hM]
  have hev : c.eval [wordToNat e v] = pure <$> testL (wordToNat e v) := hc ⟨[wordToNat e v], rfl⟩
  rw [hev]
  change v ∈ L ↔ (testL (wordToNat e v)).Dom
  constructor
  · intro hvL
    have hex : ∃ m, pFind (wordToNat e v) m = true := by
      refine ⟨Encodable.encode v, ?_⟩
      simp [pFind, Encodable.encodek]
    have hdom_find : (findCode (wordToNat e v)).Dom := by
      obtain ⟨m, hm⟩ := hex
      exact Nat.rfind_dom.2 ⟨m, by simp [hm], fun _ ↦ trivial⟩
    let m₀ := (findCode (wordToNat e v)).get hdom_find
    have hm₀_mem : m₀ ∈ findCode (wordToNat e v) := Part.get_mem hdom_find
    have hp_m₀ : pFind (wordToNat e v) m₀ = true :=
      (Part.mem_some_iff.1 (Nat.mem_rfind.1 hm₀_mem).1).symm
    simp only [pFind, decide_eq_true_eq, Option.map_eq_some_iff] at hp_m₀
    obtain ⟨v', hv'dec, hv'eq⟩ := hp_m₀
    have hv'v : v' = v := wordToNat_injective hk e hv'eq
    subst hv'v
    rw [Part.dom_iff_mem]
    refine ⟨0, ?_⟩
    simp only [testL, decWord, Part.mem_bind_iff, Part.mem_map_iff, Part.mem_ofOption,
      Part.mem_assert_iff, Part.mem_some_iff]
    exact ⟨v', ⟨m₀, hm₀_mem, hv'dec⟩, (), ⟨hvL, trivial⟩, trivial⟩
  · intro hdom
    rw [Part.dom_iff_mem] at hdom
    obtain ⟨_, hmem⟩ := hdom
    simp only [testL, decWord, Part.mem_bind_iff, Part.mem_map_iff, Part.mem_ofOption,
      Part.mem_assert_iff, Part.mem_some_iff] at hmem
    obtain ⟨v', ⟨m₀, hm₀_mem, hv'dec⟩, _, ⟨hv'L, _⟩, _⟩ := hmem
    have hp_m₀ : pFind (wordToNat e v) m₀ = true :=
      (Part.mem_some_iff.1 (Nat.mem_rfind.1 hm₀_mem).1).symm
    simp only [pFind, decide_eq_true_eq] at hp_m₀
    rw [hv'dec] at hp_m₀
    simp only [Option.map_some, Option.some.injEq] at hp_m₀
    have hv'v : v' = v := wordToNat_injective hk e hp_m₀
    rwa [← hv'v]

end Papers.arxiv_2002_09393
