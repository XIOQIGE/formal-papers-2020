module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juvet K. Sadié, Leonel Moyou Metcheka, René
   Ndoundam, "Two high capacity text steganography schemes based on color coding",
   arXiv:2004.00948, https://arxiv.org/abs/2004.00948. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Mathlib.Data.Fin.Basic
public import Mathlib.Logic.Embedding.Basic
public import Mathlib.Logic.Equiv.Defs

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith

/-!
# Shared Carriers for Color-Coding Text Steganography (`arXiv:2004.00948`)

This module defines the shared data structures and canonical binary-conversion operations used by
the color-coding text steganography schemes of Sadié, Moyou Metcheka, and Ndoundam
(`arXiv:2004.00948`, Sections 2–4).

## Main definitions

- `ColoredChar`: a cover-text character paired with an assigned display color.
- `ColorPalette`: an injective table of `n` palette colors together with a distinguished
  delimiter color lying outside the palette range (used to mark the end of embedded payload).
- `rgb24Palette`: canonical palette of `n < 2 ^ 24` colors inside the 24-bit RGB space
  `Fin (2 ^ 24)`.
- `bitsToNat` and `natToBits`: big-endian (MSB-first) bijection between `Cslib.BitString t` and
  `Fin (2 ^ t)` matching Section 3.3.2 (`main.tex:317-352`).
- `charToBits`, `charsToBits`, and `stringToBits`: 8-bit MSB-first ASCII binary encoding.
- `chunkExact` and `flattenBlocks`: fixed-width block partitioning and flattening.

## Main results

- `exists_rgb24Palette_iff`: a 24-bit RGB palette with a distinct delimiter exists iff `n < 2 ^ 24`.
- `bitStringEquivFin`: equivalence `Cslib.BitString t ≃ Fin (2 ^ t)` via `bitsToNat`/`natToBits`.
- `chunkExact_flattenBlocks`: chunking flattened `n`-blocks (`n > 0`) recovers the block list.
-/

public section

namespace Papers.arxiv_2004_00948

/-- A character of a cover text paired with a display color. -/
@[ext]
structure ColoredChar (α : Type*) (Color : Type*) where
  /-- The underlying cover-text character. -/
  char : α
  /-- The display color assigned to `char`. -/
  color : Color
  deriving DecidableEq

/-- An injective table of `n` distinct palette colors together with a shared delimiter color
outside the palette, used by both steganography schemes (`main.tex:194, 408, 465`). -/
@[ext]
structure ColorPalette (n : ℕ) (Color : Type*) where
  /-- Injective map assigning each index `i : Fin n` its palette color. -/
  table : Fin n ↪ Color
  /-- Delimiter color marking the end of the embedded message when cover text remains. -/
  delim : Color
  /-- The delimiter color is distinct from every palette color. -/
  delim_not_mem : delim ∉ Set.range table

namespace ColorPalette

variable {n : ℕ} {Color : Type*}

/-- Look up the unique index of a color in `palette.table`, returning `none` if the color is not
in the palette. -/
@[expose]
def indexOf [DecidableEq Color] (palette : ColorPalette n Color) (c : Color) : Option (Fin n) :=
  (List.finRange n).find? (fun i ↦ palette.table i == c)

/-- Test whether a color belongs to `palette.table`. -/
@[expose]
def isPaletteColor [DecidableEq Color] (palette : ColorPalette n Color) (c : Color) : Bool :=
  (palette.indexOf c).isSome

/-- Looking up `palette.table i` returns `some i`. -/
@[simp]
theorem indexOf_table [DecidableEq Color] (palette : ColorPalette n Color) (i : Fin n) :
    palette.indexOf (palette.table i) = some i := by
  simp only [indexOf]
  rw [List.find?_eq_some_iff_append]
  refine ⟨by simp, ?_⟩
  refine ⟨(List.finRange n).take i.val, (List.finRange n).drop (i.val + 1), ?_, ?_⟩
  · have hi : i.val < (List.finRange n).length := by simp
    have hget : (List.finRange n)[i.val]'hi = i := by simp
    conv_lhs => rw [← List.take_append_drop i.val (List.finRange n)]
    rw [List.drop_eq_getElem_cons hi, hget]
  · intro j hj
    have hmem : j ∈ (List.finRange n).take i.val := hj
    rw [List.mem_iff_getElem] at hmem
    obtain ⟨k, hk, hkj⟩ := hmem
    have hklt : k < i.val := by
      simp only [List.length_take, List.length_finRange, lt_min_iff] at hk
      exact hk.1
    have hval : j.val = k := by
      rw [← hkj, List.getElem_take, List.getElem_finRange]
      rfl
    have hne_idx : j ≠ i := fun h ↦ by
      have : j.val = i.val := congrArg Fin.val h
      omega
    have hne_col : palette.table j ≠ palette.table i :=
      fun h ↦ hne_idx (palette.table.injective h)
    simpa [beq_iff_eq] using hne_col

/-- Looking up `palette.delim` returns `none`. -/
@[simp]
theorem indexOf_delim [DecidableEq Color] (palette : ColorPalette n Color) :
    palette.indexOf palette.delim = none := by
  simp only [indexOf]
  rw [List.find?_eq_none]
  intro i _
  simp only [beq_iff_eq]
  intro h
  exact palette.delim_not_mem ⟨i, h⟩

/-- `palette.indexOf c = some i` if and only if `palette.table i = c`. -/
theorem indexOf_eq_some_iff [DecidableEq Color] (palette : ColorPalette n Color)
    {c : Color} {i : Fin n} :
    palette.indexOf c = some i ↔ palette.table i = c := by
  constructor
  · intro h
    simp only [indexOf] at h
    have hpred := List.find?_some h
    simpa only [beq_iff_eq] using hpred
  · rintro rfl
    exact palette.indexOf_table i

/-- Every table entry satisfies `isPaletteColor`. -/
@[simp]
theorem isPaletteColor_table [DecidableEq Color] (palette : ColorPalette n Color) (i : Fin n) :
    palette.isPaletteColor (palette.table i) = true := by
  simp [isPaletteColor]

/-- The delimiter color does not satisfy `isPaletteColor`. -/
@[simp]
theorem isPaletteColor_delim [DecidableEq Color] (palette : ColorPalette n Color) :
    palette.isPaletteColor palette.delim = false := by
  simp [isPaletteColor]

end ColorPalette

/-- Canonical `n`-color palette inside the 24-bit RGB color space `Fin (2 ^ 24)` using colors
`0, ..., n - 1` and delimiter color `n` (`main.tex:407-408`). -/
@[expose]
def rgb24Palette (n : ℕ) (hn : n < 2 ^ 24) : ColorPalette n (Fin (2 ^ 24)) where
  table :=
    ⟨fun i ↦ ⟨i.val, Nat.lt_trans i.isLt hn⟩, fun _ _ h ↦ by
      ext
      simpa using congrArg Fin.val h⟩
  delim := ⟨n, hn⟩
  delim_not_mem := by
    rintro ⟨i, hi⟩
    have hval : i.val = n := congrArg Fin.val hi
    exact Nat.ne_of_lt i.isLt hval

/-- A `ColorPalette n (Fin (2 ^ 24))` with a distinct delimiter color exists iff `n < 2 ^ 24`. -/
theorem exists_rgb24Palette_iff (n : ℕ) :
    Nonempty (ColorPalette n (Fin (2 ^ 24))) ↔ n < 2 ^ 24 := by
  constructor
  · rintro ⟨P⟩
    have hcard : Fintype.card (Option (Fin n)) ≤ Fintype.card (Fin (2 ^ 24)) := by
      refine Fintype.card_le_of_injective
        (fun x : Option (Fin n) ↦ x.elim P.delim P.table) ?_
      intro a b hab
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some j => exact absurd hab.symm (fun h ↦ P.delim_not_mem ⟨j, h⟩)
      | some i =>
        cases b with
        | none => exact absurd hab (fun h ↦ P.delim_not_mem ⟨i, h⟩)
        | some j => exact congrArg some (P.table.injective hab)
    simp only [Fintype.card_option, Fintype.card_fin] at hcard
    omega
  · intro hn
    exact ⟨rgb24Palette n hn⟩

/-- Big-endian (MSB-first) natural number value of a `t`-bit string `Cslib.BitString t`. -/
@[expose]
def bitsToNat : {t : ℕ} → Cslib.BitString t → ℕ
  | 0, _ => 0
  | t + 1, b => (if b 0 then 2 ^ t else 0) + bitsToNat (fun i : Fin t ↦ b i.succ)

/-- Big-endian (MSB-first) `t`-bit representation of a natural number `r` (modulo `2 ^ t`). -/
@[expose]
def natToBits (t : ℕ) (r : ℕ) : Cslib.BitString t :=
  fun i ↦ r.testBit (t - 1 - i.val)

/-- The empty bit string evaluates to `0`. -/
theorem bitsToNat_zero (b : Cslib.BitString 0) : bitsToNat b = 0 := rfl

/-- Splitting off the most significant bit of a `(t + 1)`-bit string. -/
theorem bitsToNat_succ {t : ℕ} (b : Cslib.BitString (t + 1)) :
    bitsToNat b = (if b 0 then 2 ^ t else 0) + bitsToNat (fun i : Fin t ↦ b i.succ) := rfl

/-- Every `t`-bit string evaluates to a natural number strictly less than `2 ^ t`. -/
theorem bitsToNat_lt {t : ℕ} (b : Cslib.BitString t) : bitsToNat b < 2 ^ t := by
  induction t with
  | zero =>
    rw [bitsToNat_zero]
    simp
  | succ t ih =>
    rw [bitsToNat_succ]
    have htail := ih (fun i : Fin t ↦ b i.succ)
    cases h0 : b 0 <;> simp [pow_succ] <;> omega

private theorem testBit_two_pow_add_of_lt {t k m : ℕ} (hk : k < t) :
    (2 ^ t + m).testBit k = m.testBit k := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ t = 2 ^ k * 2 ^ (t - k) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hk)]
  have hdiv : (2 ^ t + m) / 2 ^ k = 2 ^ (t - k) + m / 2 ^ k := by
    rw [hpow, Nat.mul_add_div (Nat.two_pow_pos k)]
  have heven : 2 ^ (t - k) % 2 = 0 := by
    have hge : 1 ≤ t - k := by omega
    rw [← Nat.sub_add_cancel hge, pow_succ]
    omega
  have hmod : (2 ^ (t - k) + m / 2 ^ k) % 2 = (m / 2 ^ k) % 2 := by
    rw [Nat.add_mod, heven, Nat.zero_add, Nat.mod_mod]
  rw [hdiv, Nat.one_and_eq_mod_two, Nat.one_and_eq_mod_two, hmod]

private theorem testBit_bitsToNat {t : ℕ} (b : Cslib.BitString t) (k : ℕ) (hk : k < t) :
    (bitsToNat b).testBit k = b ⟨t - 1 - k, by omega⟩ := by
  induction t generalizing k with
  | zero => omega
  | succ t ih =>
    rw [bitsToNat_succ]
    have htail_lt : bitsToNat (fun i : Fin t ↦ b i.succ) < 2 ^ t := bitsToNat_lt _
    by_cases hkt : k < t
    · have hdiv : ((if b 0 then 2 ^ t else 0) +
          bitsToNat (fun i : Fin t ↦ b i.succ)).testBit k =
          (bitsToNat (fun i : Fin t ↦ b i.succ)).testBit k := by
        cases h0 : b 0
        · simp
        · simp only [↓reduceIte]
          exact testBit_two_pow_add_of_lt hkt
      rw [hdiv, ih _ k hkt]
      congr 1
      ext
      simp only [Fin.val_succ]
      omega
    · have hkeq : k = t := by omega
      subst k
      have hhi : (bitsToNat (fun i : Fin t ↦ b i.succ)).testBit t = false :=
        Nat.testBit_lt_two_pow htail_lt
      have hidx : (⟨t + 1 - 1 - t, by omega⟩ : Fin (t + 1)) = 0 := by ext; simp
      rw [hidx]
      cases h0 : b 0
      · simp [hhi]
      · simp only [↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hq : (2 ^ t + bitsToNat (fun i : Fin t ↦ b i.succ)) / 2 ^ t = 1 := by
          have hpos : 0 < 2 ^ t := Nat.two_pow_pos t
          rw [Nat.add_div_left _ hpos, Nat.div_eq_of_lt htail_lt]
        rw [hq]
        rfl

/-- Converting a `t`-bit string to `ℕ` and back to `t` bits is the identity. -/
@[simp]
theorem natToBits_bitsToNat {t : ℕ} (b : Cslib.BitString t) :
    natToBits t (bitsToNat b) = b := by
  funext i
  simp only [natToBits]
  have hk : t - 1 - i.val < t := by omega
  rw [testBit_bitsToNat b (t - 1 - i.val) hk]
  have hfin : (⟨t - 1 - (t - 1 - i.val), by omega⟩ : Fin t) = i :=
    Fin.ext (by dsimp only; omega)
  exact congrArg b hfin

/-- Converting any natural number `r < 2 ^ t` to `t` bits and back recovers `r`. -/
@[simp]
theorem bitsToNat_natToBits {t r : ℕ} (hr : r < 2 ^ t) :
    bitsToNat (natToBits t r) = r := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < t
  · rw [testBit_bitsToNat _ k hk]
    simp only [natToBits]
    have hidx : t - 1 - (t - 1 - k) = k := by omega
    simp [hidx]
  · have h1 : (bitsToNat (natToBits t r)).testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitsToNat_lt _)
        (Nat.pow_le_pow_right (by omega) (by omega)))
    have h2 : r.testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hr
        (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [h1, h2]

/-- Canonical MSB-first bijection between `Cslib.BitString t` and `Fin (2 ^ t)`. -/
def bitStringEquivFin (t : ℕ) : Cslib.BitString t ≃ Fin (2 ^ t) where
  toFun b := ⟨bitsToNat b, bitsToNat_lt b⟩
  invFun r := natToBits t r.val
  left_inv b := natToBits_bitsToNat b
  right_inv r := by
    ext
    exact bitsToNat_natToBits r.isLt

/-- MSB-first 8-bit ASCII binary encoding of a single character (`main.tex:317-319`). -/
@[expose]
def charToBits (c : Char) : List Bool :=
  List.ofFn (natToBits 8 c.toNat)

/-- MSB-first 8-bit ASCII binary encoding of a character list (`main.tex:179, 315-319`). -/
@[expose]
def charsToBits (s : List Char) : List Bool :=
  s.flatMap charToBits

/-- MSB-first 8-bit ASCII binary encoding of a `String`. -/
@[expose]
def stringToBits (s : String) : List Bool :=
  charsToBits s.toList

/-- Every character encodes to exactly 8 bits. -/
theorem length_charToBits (c : Char) : (charToBits c).length = 8 := by
  simp [charToBits]

/-- Encoding a list of `k` characters yields `8 * k` bits. -/
theorem length_charsToBits (s : List Char) : (charsToBits s).length = 8 * s.length := by
  induction s with
  | nil => simp [charsToBits]
  | cons c cs ih =>
    simp only [charsToBits, List.flatMap_cons, List.length_append, List.length_cons,
      length_charToBits]
    change 8 + (charsToBits cs).length = 8 * (cs.length + 1)
    omega

/-- Partition a list into consecutive blocks of exact length `n` (returning `none` if the list
length is not a multiple of `n`, or if `n = 0` and the list is nonempty). -/
@[expose]
def chunkExact {α : Type*} (n : ℕ) : List α → Option (List (Fin n → α))
  | [] => some []
  | a :: as =>
    if n = 0 then
      none
    else
      if hlen : n ≤ (a :: as).length then
        let hd : Fin n → α := fun i ↦ (a :: as)[i.val]'(Nat.lt_of_lt_of_le i.isLt hlen)
        match chunkExact n ((a :: as).drop n) with
        | some rest => some (hd :: rest)
        | none => none
      else
        none
termination_by l => l.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  omega

/-- Flatten a list of `n`-tuples back into a list. -/
@[expose]
def flattenBlocks {α : Type*} {n : ℕ} (blocks : List (Fin n → α)) : List α :=
  blocks.flatMap List.ofFn

/-- Flattening `p` blocks of length `n` yields a list of length `p * n`. -/
theorem length_flattenBlocks {α : Type*} {n : ℕ} (blocks : List (Fin n → α)) :
    (flattenBlocks blocks).length = blocks.length * n := by
  induction blocks with
  | nil => simp [flattenBlocks]
  | cons b bs ih =>
    simp only [flattenBlocks, List.flatMap_cons, List.length_append, List.length_ofFn,
      List.length_cons] at ih ⊢
    linarith

/-- Chunking the flattened output of `n`-element blocks (for `n > 0`) recovers the blocks. -/
theorem chunkExact_flattenBlocks {α : Type*} {n : ℕ} (hn : 0 < n)
    (blocks : List (Fin n → α)) :
    chunkExact n (flattenBlocks blocks) = some blocks := by
  induction blocks with
  | nil => simp [flattenBlocks, chunkExact]
  | cons b bs ih =>
    have hne : (List.ofFn b ++ flattenBlocks bs) ≠ [] := by
      intro h
      have hlen := congrArg List.length h
      simp only [List.length_append, List.length_ofFn, List.length_nil] at hlen
      omega
    have hfl : flattenBlocks (b :: bs) = List.ofFn b ++ flattenBlocks bs := rfl
    rw [hfl]
    obtain ⟨a, as, heq⟩ := List.exists_cons_of_ne_nil hne
    rw [heq]
    unfold chunkExact
    have hn0 : n ≠ 0 := Nat.ne_of_gt hn
    have hlen : n ≤ (a :: as).length := by
      rw [← heq, List.length_append, List.length_ofFn]
      omega
    simp only [hn0, ↓reduceIte, hlen, ↓reduceDIte]
    have hdrop : (a :: as).drop n = flattenBlocks bs := by
      rw [← heq, List.drop_append]
      simp
    rw [hdrop, ih]
    dsimp only
    congr 2
    funext i
    have hi : i.val < (a :: as).length := Nat.lt_of_lt_of_le i.isLt hlen
    have hget : (a :: as)[i.val]'hi = (List.ofFn b ++ flattenBlocks bs)[i.val]'(by
      rw [heq]; exact hi) := by
      congr 1
      exact heq.symm
    rw [hget, List.getElem_append_left (by simp), List.getElem_ofFn]

/-- Partition a bit list into `t`-bit blocks (`Cslib.BitString t`). -/
abbrev chunkBits (t : ℕ) (bits : List Bool) : Option (List (Cslib.BitString t)) :=
  chunkExact t bits

/-- Flatten a list of `t`-bit blocks (`Cslib.BitString t`) back into a bit list. -/
abbrev flattenBits {t : ℕ} (blocks : List (Cslib.BitString t)) : List Bool :=
  flattenBlocks blocks

end Papers.arxiv_2004_00948
