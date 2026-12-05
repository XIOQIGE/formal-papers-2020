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

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2004_00948.Defs
public import Papers.arxiv_2004_00948.LZW
public import Papers.arxiv_2004_00948.MyrvoldRuskey

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Permutation-Based Color-Coding Steganography Scheme (`arXiv:2004.00948`, Section 3)

This module formalizes the first text steganography scheme of Sadié, Moyou Metcheka, and Ndoundam
(`arXiv:2004.00948`, Section 3, `main.tex:167-400`), based on color coding and Myrvold–Ruskey
permutation unranking/ranking.

## Main definitions

- `permBlockBits`: block payload size `t = ⌊log₂(n!)⌋ = Nat.log 2 (n !)` (`main.tex:180`).
- `permOfFn`: computable reconstruction of `Equiv.Perm (Fin n)` from a function `Fin n → Fin n`.
- `scheme1Embed`, `scheme1Retrieve`: the Section 3.1 embedding algorithm (`main.tex:170-198`) and
  Section 3.2 retrieval algorithm (`main.tex:200-214`).
- `scheme1ExactCapacityPct`, `scheme1StirlingBits`, `scheme1StirlingCapacityPct`,
  `scheme1PaperBits`, `scheme1PaperCapacityPct`: exact and Stirling-estimated embedding capacity
  formulas (Section 3.3.1, Proposition, `main.tex:251-281`).

## Main results

- `pow_permBlockBits_le_factorial`, `factorial_lt_pow_permBlockBits_succ`,
  `permBlockBits_maximal`: `t = ⌊log₂(n!)⌋` is the largest bit-block width safely encodable by
  permutations of `n` colors.
- `scheme1Embed_chars`, `scheme1Retrieve_embed`: cover-text preservation and lossless round-trip
  retrieval for any `n ≥ 1`, palette, key permutation, message blocks, sufficient cover text, and
  arbitrary suffix coloring.
- `perm_color_count`, `stirling_factorial_isEquivalent`, `stirling_base2_identity`,
  `scheme1StirlingBits_le_logb_factorial`, `tendsto_logb_factorial_sub_stirlingBits`,
  `tendsto_scheme1ExactCapacityPct_sub_stirling`, `logb_two_exp_one_bounds`,
  `abs_scheme1PaperCapacityPct_sub_stirling_lt`: full formalization of Section 3.3.1's Stirling
  derivation and Proposition (`main.tex:253-281`).
- `table4_permBlockBits`, `table4_exactCapacityPct`: exact verification of Table 4
  (`main.tex:283-303`).
- `space_skipping_reduces_capacity`: formalization of the Remark (`main.tex:305`).
- `experiment1_block1_val`, `experiment1_block2_val`, `experiment1_twoBlock_roundtrip`: exact
  verification of Experimentation 1 (`main.tex:307-356`).
-/

public section

namespace Papers.arxiv_2004_00948

open Asymptotics
open scoped Nat

section BlockBitCapacity

/-- Number of secret bits embedded per block of `n` characters in Scheme 1:
`t = ⌊log₂(n!)⌋ = Nat.log 2 (n !)` (`main.tex:180`). -/
@[expose]
def permBlockBits (n : ℕ) : ℕ :=
  Nat.log 2 (n !)

/-- `2 ^ permBlockBits n ≤ n !`, ensuring every `t`-bit block is a valid permutation rank. -/
theorem pow_permBlockBits_le_factorial (n : ℕ) : 2 ^ permBlockBits n ≤ n ! :=
  Nat.pow_log_le_self 2 (Nat.factorial_ne_zero n)

/-- `n ! < 2 ^ (permBlockBits n + 1)`. -/
theorem factorial_lt_pow_permBlockBits_succ (n : ℕ) : n ! < 2 ^ (permBlockBits n + 1) :=
  Nat.lt_pow_succ_log_self (by norm_num) (n !)

/-- For `n ≥ 2` colors, each block embeds at least 1 secret bit. -/
theorem permBlockBits_pos {n : ℕ} (hn : 2 ≤ n) : 0 < permBlockBits n :=
  Nat.log_pos (by norm_num) (by simpa using Nat.factorial_le hn)

/-- `permBlockBits n` is the maximal integer `t` satisfying `2 ^ t ≤ n !`. -/
theorem permBlockBits_maximal {n t : ℕ} (ht : 2 ^ t ≤ n !) : t ≤ permBlockBits n :=
  Nat.le_log_of_pow_le (by norm_num) ht

/-- Every `permBlockBits n`-bit string evaluates to a valid rank strictly less than `n !`. -/
theorem bitsToNat_lt_factorial {n : ℕ} (b : Cslib.BitString (permBlockBits n)) :
    bitsToNat b < n ! :=
  lt_of_lt_of_le (bitsToNat_lt b) (pow_permBlockBits_le_factorial n)

end BlockBitCapacity

section ComputablePermReconstruction

/-- Search `Fin n` for a preimage of `y` under `f`. -/
@[expose]
def findPreimage {n : ℕ} (f : Fin n → Fin n) (y : Fin n) : Option (Fin n) :=
  (List.finRange n).find? (fun x ↦ f x == y)

private theorem findPreimage_spec {n : ℕ} (f : Fin n → Fin n) {x y : Fin n}
    (h : findPreimage f y = some x) : f x = y := by
  simp only [findPreimage] at h
  have hp := List.find?_some h
  exact beq_iff_eq.mp hp

private theorem findPreimage_isSome_of_bijective {n : ℕ} (f : Fin n → Fin n)
    (hf : Function.Surjective f) (y : Fin n) : (findPreimage f y).isSome = true := by
  obtain ⟨x, rfl⟩ := hf y
  simp only [findPreimage, List.isSome_find?]
  exact List.any_eq_true.mpr ⟨x, List.mem_finRange x, by simp⟩

/-- Computably reconstruct `Equiv.Perm (Fin n)` from a function `f : Fin n → Fin n`, returning
`none` if `f` is not surjective (equivalently, not bijective on `Fin n`). -/
def permOfFn {n : ℕ} (f : Fin n → Fin n) : Option (Equiv.Perm (Fin n)) :=
  if h : ∀ y : Fin n, (findPreimage f y).isSome = true then
    let inv : Fin n → Fin n := fun y ↦ (findPreimage f y).get (h y)
    have hright : Function.RightInverse inv f := fun y ↦
      findPreimage_spec f (Option.some_get (h y)).symm
    have hsurj : Function.Surjective f := hright.surjective
    have hinj : Function.Injective f := (Finite.injective_iff_surjective).mpr hsurj
    have hleft : Function.LeftInverse inv f := fun x ↦ hinj (hright (f x))
    some ⟨f, inv, hleft, hright⟩
  else
    none

/-- Reconstructing a permutation from its underlying function recovers the permutation. -/
@[simp]
theorem permOfFn_perm {n : ℕ} (π : Equiv.Perm (Fin n)) : permOfFn ⇑π = some π := by
  unfold permOfFn
  have h : ∀ y : Fin n, (findPreimage ⇑π y).isSome = true :=
    findPreimage_isSome_of_bijective ⇑π π.surjective
  split_ifs
  dsimp only
  congr 1
  ext x
  rfl

end ComputablePermReconstruction

section Scheme1Codec

variable {n : ℕ} {α Color : Type*}

/-- Embed a single `permBlockBits n`-bit block `b` into an `n`-character cover block `chars` by
coloring position `j` with `palette.table (unrank(n, bitsToNat b, key) j)` (`main.tex:184-187`). -/
@[expose]
def scheme1EmbedBlock (palette : ColorPalette n Color) (key : Equiv.Perm (Fin n))
    (b : Cslib.BitString (permBlockBits n)) (chars : Fin n → α) : List (ColoredChar α Color) :=
  let π' := myrvoldRuskeyUnrankWithKey n (bitsToNat b) key
  List.ofFn fun j : Fin n ↦ ⟨chars j, palette.table (π' j)⟩

/-- Embed a sequence of `permBlockBits n`-bit blocks into consecutive `n`-character blocks of
`cover` (`main.tex:182-187`). -/
@[expose]
def scheme1EmbedPayload (palette : ColorPalette n Color) (key : Equiv.Perm (Fin n)) :
    List (Cslib.BitString (permBlockBits n)) → List α → List (ColoredChar α Color)
  | [], _ => []
  | b :: bs, cover =>
    if hlen : n ≤ cover.length then
      let chars : Fin n → α := fun j ↦ cover[j.val]'(Nat.lt_of_lt_of_le j.isLt hlen)
      scheme1EmbedBlock palette key b chars ++ scheme1EmbedPayload palette key bs (cover.drop n)
    else
      []

/-- Full Scheme 1 Embedding Algorithm (Section 3.1, `main.tex:170-198`): embeds `blocks` into the
first `blocks.length * n` characters of `cover`; if further cover characters remain (not EOF),
colors the next character with `palette.delim` and colors all remaining characters with palette
colors determined by `randSuffix`. -/
@[expose]
def scheme1Embed (palette : ColorPalette n Color) (key : Equiv.Perm (Fin n))
    (blocks : List (Cslib.BitString (permBlockBits n))) (cover : List α)
    (randSuffix : ℕ → Fin n) : List (ColoredChar α Color) :=
  let payload := scheme1EmbedPayload palette key blocks cover
  match cover.drop (blocks.length * n) with
  | [] => payload
  | c :: rest =>
    payload ++
      ⟨c, palette.delim⟩ :: rest.mapIdx (fun idx a ↦ ⟨a, palette.table (randSuffix idx)⟩)

/-- Decode a single `n`-character colored block back into a `permBlockBits n`-bit block
(`main.tex:209-213`). -/
def scheme1RetrieveBlock [DecidableEq Color] (palette : ColorPalette n Color)
    (key : Equiv.Perm (Fin n)) (blk : Fin n → ColoredChar α Color) :
    Option (Cslib.BitString (permBlockBits n)) :=
  if h : ∀ j : Fin n, (palette.indexOf (blk j).color).isSome = true then
    let f : Fin n → Fin n := fun j ↦ (palette.indexOf (blk j).color).get (h j)
    match permOfFn f with
    | none => none
    | some π' =>
      let rel := key⁻¹ * π'
      some (natToBits (permBlockBits n) (myrvoldRuskeyRank n rel))
  else
    none

/-- Full Scheme 1 Retrieval Algorithm (Section 3.2, `main.tex:200-214`): reads all leading
characters colored with palette colors until the delimiter or EOF, partitions into `n`-character
blocks, computes each relative permutation `key⁻¹ * π'`, ranks it via Myrvold–Ruskey, and converts
the rank back to `permBlockBits n` bits. Requires zero proofs from the sender. -/
def scheme1Retrieve [DecidableEq Color] (palette : ColorPalette n Color)
    (key : Equiv.Perm (Fin n)) (stego : List (ColoredChar α Color)) :
    Option (List (Cslib.BitString (permBlockBits n))) :=
  let payload := stego.takeWhile (fun cc ↦ palette.isPaletteColor cc.color)
  match chunkExact n payload with
  | none => none
  | some blks => blks.mapM (scheme1RetrieveBlock palette key)

private theorem scheme1EmbedPayload_chars (palette : ColorPalette n Color)
    (key : Equiv.Perm (Fin n)) (blocks : List (Cslib.BitString (permBlockBits n)))
    (cover : List α) (hlen : blocks.length * n ≤ cover.length) :
    (scheme1EmbedPayload palette key blocks cover).map ColoredChar.char =
      cover.take (blocks.length * n) := by
  induction blocks generalizing cover with
  | nil => simp [scheme1EmbedPayload]
  | cons b bs ih =>
    have hn_le : n ≤ cover.length := by
      simp only [List.length_cons] at hlen
      nlinarith
    have hrem : bs.length * n ≤ (cover.drop n).length := by
      simp only [List.length_drop, List.length_cons] at hlen ⊢
      have hmul : (bs.length + 1) * n = bs.length * n + n := by ring
      omega
    simp only [scheme1EmbedPayload, hn_le, ↓reduceDIte, List.map_append, List.length_cons]
    rw [ih (cover.drop n) hrem]
    have hhead : (scheme1EmbedBlock palette key b
        (fun j ↦ cover[j.val]'(Nat.lt_of_lt_of_le j.isLt hn_le))).map ColoredChar.char =
        cover.take n := by
      apply List.ext_getElem
      · simp [scheme1EmbedBlock, hn_le]
      · intro i h1 h2
        simp [scheme1EmbedBlock]
    rw [hhead]
    have hmul : (bs.length + 1) * n = n + bs.length * n := by ring
    rw [hmul, ← List.take_append_drop n (cover.take (n + bs.length * n)),
      List.take_take, Nat.min_eq_left (Nat.le_add_right n _), List.drop_take]
    simp

/-- Cover-text preservation for Scheme 1: stripping colors from `scheme1Embed` recovers the exact
original cover text `cover` whenever `blocks.length * n ≤ cover.length`. -/
theorem scheme1Embed_chars (palette : ColorPalette n Color) (key : Equiv.Perm (Fin n))
    (blocks : List (Cslib.BitString (permBlockBits n))) (cover : List α)
    (randSuffix : ℕ → Fin n) (hlen : blocks.length * n ≤ cover.length) :
    (scheme1Embed palette key blocks cover randSuffix).map ColoredChar.char = cover := by
  unfold scheme1Embed
  rcases hdrop : cover.drop (blocks.length * n) with _ | ⟨c, rest⟩
  · simp only [scheme1EmbedPayload_chars palette key blocks cover hlen]
    have hsplit := List.take_append_drop (blocks.length * n) cover
    rw [hdrop, List.append_nil] at hsplit
    exact hsplit
  · simp only [List.map_append, List.map_cons,
      scheme1EmbedPayload_chars palette key blocks cover hlen]
    have hrest :
        (rest.mapIdx fun idx a ↦ (⟨a, palette.table (randSuffix idx)⟩ : ColoredChar α Color)).map
            ColoredChar.char = rest := by
      apply List.ext_getElem <;> simp
    rw [hrest, ← hdrop, List.take_append_drop]

private theorem scheme1EmbedPayload_all_palette [DecidableEq Color]
    (palette : ColorPalette n Color) (key : Equiv.Perm (Fin n))
    (blocks : List (Cslib.BitString (permBlockBits n))) (cover : List α) :
    ∀ cc ∈ scheme1EmbedPayload palette key blocks cover,
      palette.isPaletteColor cc.color = true := by
  induction blocks generalizing cover with
  | nil => simp [scheme1EmbedPayload]
  | cons b bs ih =>
    intro cc hcc
    unfold scheme1EmbedPayload at hcc
    split_ifs at hcc with hlen
    · rcases List.mem_append.mp hcc with h1 | h2
      · simp only [scheme1EmbedBlock, List.mem_ofFn] at h1
        obtain ⟨j, rfl⟩ := h1
        simp
      · exact ih (cover.drop n) cc h2
    · simp at hcc

private theorem scheme1EmbedPayload_eq_flattenBlocks (palette : ColorPalette n Color)
    (key : Equiv.Perm (Fin n)) (blocks : List (Cslib.BitString (permBlockBits n)))
    (cover : List α) (hlen : blocks.length * n ≤ cover.length) :
    ∃ cblks : List (Fin n → ColoredChar α Color),
      scheme1EmbedPayload palette key blocks cover = flattenBlocks cblks ∧
      ∃ (hlen_eq : cblks.length = blocks.length),
        ∀ (i : ℕ) (hi : i < blocks.length),
          ∀ j : Fin n,
            ((cblks[i]'(hlen_eq ▸ hi)) j).color =
              palette.table (myrvoldRuskeyUnrankWithKey n (bitsToNat blocks[i]) key j) := by
  induction blocks generalizing cover with
  | nil =>
    exact ⟨[], rfl, rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  | cons b bs ih =>
    have hn_le : n ≤ cover.length := by
      simp only [List.length_cons] at hlen
      nlinarith
    have hrem : bs.length * n ≤ (cover.drop n).length := by
      simp only [List.length_drop, List.length_cons] at hlen ⊢
      have hmul : (bs.length + 1) * n = bs.length * n + n := by ring
      omega
    obtain ⟨restBlks, hflat, hlen_r, hcol_r⟩ := ih (cover.drop n) hrem
    let hdBlk : Fin n → ColoredChar α Color := fun j ↦
      ⟨cover[j.val]'(Nat.lt_of_lt_of_le j.isLt hn_le),
        palette.table (myrvoldRuskeyUnrankWithKey n (bitsToNat b) key j)⟩
    refine ⟨hdBlk :: restBlks, ?_, by simp [hlen_r], ?_⟩
    · simp only [scheme1EmbedPayload, hn_le, ↓reduceDIte, hflat]
      rfl
    · intro i hi j
      cases i with
      | zero => rfl
      | succ i' =>
        exact hcol_r i' (Nat.lt_of_succ_lt_succ hi) j

private theorem scheme1RetrieveBlock_of_color [DecidableEq Color]
    (palette : ColorPalette n Color) (key : Equiv.Perm (Fin n))
    (b : Cslib.BitString (permBlockBits n)) (blk : Fin n → ColoredChar α Color)
    (hcol : ∀ j : Fin n,
      (blk j).color = palette.table (myrvoldRuskeyUnrankWithKey n (bitsToNat b) key j)) :
    scheme1RetrieveBlock palette key blk = some b := by
  unfold scheme1RetrieveBlock
  have hsome : ∀ j : Fin n, (palette.indexOf (blk j).color).isSome = true := by
    intro j
    rw [hcol j, palette.indexOf_table]
    rfl
  split_ifs
  have hfn :
      (fun j : Fin n ↦ (palette.indexOf (blk j).color).get (hsome j)) =
        ⇑(myrvoldRuskeyUnrankWithKey n (bitsToNat b) key) := by
    funext j
    have hidx : palette.indexOf (blk j).color =
        some (myrvoldRuskeyUnrankWithKey n (bitsToNat b) key j) := by
      rw [hcol j, palette.indexOf_table]
    exact Option.some.inj ((Option.some_get (hsome j)).trans hidx)
  rw [hfn]
  dsimp only
  rw [permOfFn_perm]
  dsimp only
  rw [myrvoldRuskeyRank_key_relative n (bitsToNat b) key (bitsToNat_lt_factorial b),
    natToBits_bitsToNat]

private theorem takeWhile_of_forall {β : Type*} (p : β → Bool) :
    ∀ (l : List β), (∀ x ∈ l, p x = true) → l.takeWhile p = l
  | [], _ => rfl
  | a :: as, hall => by
    have ha : p a = true := hall a List.mem_cons_self
    simp only [List.takeWhile_cons, ha, ↓reduceIte]
    rw [takeWhile_of_forall p as (fun x hx ↦ hall x (List.mem_cons_of_mem a hx))]

private theorem mapM_eq_some_of_forall {β γ : Type*} (f : β → Option γ) :
    ∀ (xs : List β) (ys : List γ) (hlen : xs.length = ys.length),
      (∀ (i : ℕ) (hi : i < xs.length), f xs[i] = some (ys[i]'(hlen ▸ hi))) →
      xs.mapM f = some ys
  | [], [], _, _ => rfl
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | x :: xs, y :: ys, hlen, hf => by
    have h0 : f x = some y := hf 0 (Nat.succ_pos _)
    have hrest : xs.mapM f = some ys :=
      mapM_eq_some_of_forall f xs ys (Nat.succ.inj hlen) fun i hi ↦
        hf (i + 1) (Nat.succ_lt_succ hi)
    simp only [List.mapM_cons, h0, hrest]
    rfl

/-- Main lossless round-trip correctness theorem for Scheme 1 (Sections 3.1–3.2,
`main.tex:170-214`): for any `n ≥ 1`, any color palette `palette`, any key permutation `key`,
any list of `permBlockBits n`-bit blocks `blocks`, any cover text `cover` of length at least
`blocks.length * n`, and any arbitrary suffix coloring `randSuffix`, the retrieval algorithm
recovers `blocks` verbatim. -/
theorem scheme1Retrieve_embed [DecidableEq Color] (hn : 0 < n)
    (palette : ColorPalette n Color) (key : Equiv.Perm (Fin n))
    (blocks : List (Cslib.BitString (permBlockBits n))) (cover : List α)
    (randSuffix : ℕ → Fin n) (hlen : blocks.length * n ≤ cover.length) :
    scheme1Retrieve palette key (scheme1Embed palette key blocks cover randSuffix) =
      some blocks := by
  unfold scheme1Retrieve
  have htake :
      (scheme1Embed palette key blocks cover randSuffix).takeWhile
          (fun cc ↦ palette.isPaletteColor cc.color) =
        scheme1EmbedPayload palette key blocks cover := by
    unfold scheme1Embed
    have hall := scheme1EmbedPayload_all_palette palette key blocks cover
    rcases cover.drop (blocks.length * n) with _ | ⟨c, rest⟩
    · exact takeWhile_of_forall _ _ hall
    · rw [List.takeWhile_append_of_pos hall]
      simp
  rw [htake]
  obtain ⟨cblks, hflat, hlen_c, hcol_c⟩ :=
    scheme1EmbedPayload_eq_flattenBlocks palette key blocks cover hlen
  rw [hflat]
  dsimp only
  rw [chunkExact_flattenBlocks hn cblks]
  dsimp only
  exact mapM_eq_some_of_forall (scheme1RetrieveBlock palette key) cblks blocks hlen_c
    fun i hi ↦ scheme1RetrieveBlock_of_color palette key (blocks[i]'(hlen_c ▸ hi)) cblks[i]
      (hcol_c i (hlen_c ▸ hi))

/-- Bitstream round-trip wrapper for Scheme 1: any bitstream partitioned cleanly into
`permBlockBits n`-bit blocks round-trips through Scheme 1 embedding and retrieval. -/
theorem scheme1BitStream_roundtrip [DecidableEq Color] (hn : 0 < n)
    (palette : ColorPalette n Color) (key : Equiv.Perm (Fin n))
    (blocks : List (Cslib.BitString (permBlockBits n))) (cover : List α)
    (randSuffix : ℕ → Fin n) (hlen : blocks.length * n ≤ cover.length) :
    (scheme1Retrieve palette key
        (scheme1Embed palette key blocks cover randSuffix)).map flattenBits =
      some (flattenBits blocks) := by
  rw [scheme1Retrieve_embed hn palette key blocks cover randSuffix hlen]
  rfl

end Scheme1Codec

section TheoreticalEstimations

/-- Number of permutations of `n` distinct colors is `n !` (`main.tex:253`). -/
theorem perm_color_count (n : ℕ) : Fintype.card (Equiv.Perm (Fin n)) = n ! := by
  rw [Fintype.card_perm, Fintype.card_fin]

/-- Equation (1) (`main.tex:255`): Stirling's asymptotic equivalence
`n! ~ (n / e)^n * √(2 π n)` as `n → ∞`. -/
theorem stirling_factorial_isEquivalent :
    (fun n : ℕ ↦ (n ! : ℝ)) ~[Filter.atTop]
      fun n : ℕ ↦ ((n : ℝ) / Real.exp 1) ^ n * Real.sqrt (2 * Real.pi * n) := by
  have heq :
      (fun n : ℕ ↦ Real.sqrt (2 * (n : ℝ) * Real.pi) * ((n : ℝ) / Real.exp 1) ^ n) =
        fun n : ℕ ↦ ((n : ℝ) / Real.exp 1) ^ n * Real.sqrt (2 * Real.pi * n) := by
    funext n
    ring_nf
  rw [← heq]
  exact Stirling.factorial_isEquivalent_stirling

/-- Exact base-2 algebraic rewriting of Stirling's approximation (`main.tex:261-273`):
for every `n > 0`,
`(n / e)^n * √(2 π n) = 2 ^ (n * (log₂ n - log₂ e) + (1 / 2) * log₂ (2 π n))`. -/
theorem stirling_base2_identity {n : ℕ} (hn : 0 < n) :
    ((n : ℝ) / Real.exp 1) ^ n * Real.sqrt (2 * Real.pi * n) =
      (2 : ℝ) ^ ((n : ℝ) * (Real.logb 2 n - Real.logb 2 (Real.exp 1)) +
        (1 / 2 : ℝ) * Real.logb 2 (2 * Real.pi * n)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have h2_pos : (0 : ℝ) < 2 := by positivity
  have h2_gt : (1 : ℝ) < 2 := by norm_num
  have hlhs_pos : 0 < ((n : ℝ) / Real.exp 1) ^ n * Real.sqrt (2 * Real.pi * n) := by positivity
  symm
  rw [← Real.logb_eq_iff_rpow_eq h2_pos (by norm_num) hlhs_pos]
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
    Real.logb_div (ne_of_gt hn_pos) (ne_of_gt hexp_pos),
    Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]

/-- Exact Scheme 1 embedding capacity percentage `⌊log₂(n!)⌋ * 100 / (n * 8)`
(Table 4, `main.tex:286`). -/
noncomputable def scheme1ExactCapacityPct (n : ℕ) : ℝ :=
  (permBlockBits n : ℝ) * 100 / ((n : ℝ) * 8)

/-- Exact Stirling bit-capacity approximation
`M_Stirling(n) = n * (log₂ n - log₂ e) + (1 / 2) * log₂(2 π n)` (`main.tex:272, 279`). -/
noncomputable def scheme1StirlingBits (n : ℕ) : ℝ :=
  (n : ℝ) * (Real.logb 2 n - Real.logb 2 (Real.exp 1)) +
    (1 / 2 : ℝ) * Real.logb 2 (2 * Real.pi * n)

/-- Stirling-estimated Scheme 1 embedding capacity percentage using exact `log₂ e`
(Proposition, `main.tex:276-281`). -/
noncomputable def scheme1StirlingCapacityPct (n : ℕ) : ℝ :=
  scheme1StirlingBits n * 100 / ((n : ℝ) * 8)

/-- Paper's decimal-constant bit-capacity expression using `1.442695 ≈ log₂ e`
(Proposition, `main.tex:279`). -/
noncomputable def scheme1PaperBits (n : ℕ) : ℝ :=
  (n : ℝ) * (Real.logb 2 n - 1.442695) +
    (1 / 2 : ℝ) * Real.logb 2 (2 * Real.pi * n)

/-- Paper's decimal-constant Proposition capacity formula `E = M * 100 / (n * 8)`
(`main.tex:278-279`). -/
noncomputable def scheme1PaperCapacityPct (n : ℕ) : ℝ :=
  scheme1PaperBits n * 100 / ((n : ℝ) * 8)

/-- Upper bound on the exact Scheme 1 capacity percentage in terms of `Real.logb 2 (n !)`. -/
theorem scheme1ExactCapacityPct_le_logb_factorial {n : ℕ} (hn : 0 < n) :
    scheme1ExactCapacityPct n ≤ Real.logb 2 (n !) / ((n : ℝ) * 8) * 100 := by
  unfold scheme1ExactCapacityPct
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfloor : (permBlockBits n : ℝ) ≤ Real.logb 2 (n !) := by
    simpa [permBlockBits] using Real.natLog_le_logb (n !) 2
  have hrew : Real.logb 2 (n !) / ((n : ℝ) * 8) * 100 =
      Real.logb 2 (n !) * 100 / ((n : ℝ) * 8) := by
    ring
  rw [hrew]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Algebraic expansion of `scheme1StirlingCapacityPct n` for `n > 0`. -/
theorem scheme1StirlingCapacityPct_eq {n : ℕ} (hn : 0 < n) :
    scheme1StirlingCapacityPct n =
      (Real.logb 2 n - Real.logb 2 (Real.exp 1)) / 8 * 100 +
        (1 / 2 : ℝ) * (Real.logb 2 (2 * Real.pi * n) / n) * (100 / 8) := by
  unfold scheme1StirlingCapacityPct scheme1StirlingBits
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  field_simp

/-- Lower bound from Stirling's inequality: for all `n > 0`,
`scheme1StirlingBits n ≤ Real.logb 2 (n !)`. -/
theorem scheme1StirlingBits_le_logb_factorial {n : ℕ} (hn : 0 < n) :
    scheme1StirlingBits n ≤ Real.logb 2 (n !) := by
  have h2_gt : (1 : ℝ) < 2 := by norm_num
  have hle : ((n : ℝ) / Real.exp 1) ^ n * Real.sqrt (2 * Real.pi * n) ≤ (n ! : ℝ) := by
    simpa [mul_comm] using Stirling.le_factorial_stirling n
  rw [stirling_base2_identity hn] at hle
  exact (Real.le_logb_iff_rpow_le h2_gt (Nat.cast_pos.mpr (Nat.factorial_pos n))).mpr hle

/-- Asymptotic exactness of Stirling's bit-capacity formula (`main.tex:272-279`):
`Real.logb 2 (n !) - scheme1StirlingBits n → 0` as `n → ∞`. -/
theorem tendsto_logb_factorial_sub_stirlingBits :
    Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 (n !) - scheme1StirlingBits n)
      Filter.atTop (nhds 0) := by
  have hlog_seq :
      Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 (Stirling.stirlingSeq n / Real.sqrt Real.pi))
        Filter.atTop (nhds 0) := by
    have hratio :
        Filter.Tendsto (fun n : ℕ ↦ Stirling.stirlingSeq n / Real.sqrt Real.pi)
          Filter.atTop (nhds (Real.sqrt Real.pi / Real.sqrt Real.pi)) :=
      Stirling.tendsto_stirlingSeq_sqrt_pi.div_const (Real.sqrt Real.pi)
    rw [div_self (ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos))] at hratio
    simpa [Real.logb_one] using hratio.logb (b := 2) (by norm_num)
  refine hlog_seq.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hseq_pos : 0 < Stirling.stirlingSeq n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    exact Stirling.stirlingSeq'_pos m
  have hstirling_eq :
      Stirling.stirlingSeq n / Real.sqrt Real.pi =
        (n ! : ℝ) / (((n : ℝ) / Real.exp 1) ^ n * Real.sqrt (2 * Real.pi * n)) := by
    rw [Stirling.stirlingSeq, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
    have h2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hn_ne : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_pos)
    have hpow_ne : ((n : ℝ) / Real.exp 1) ^ n ≠ 0 := by positivity
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
  rw [hstirling_eq,
    Real.logb_div (ne_of_gt (Nat.cast_pos.mpr (Nat.factorial_pos n))) (by positivity),
    stirling_base2_identity hn, Real.logb_rpow (by norm_num) (by norm_num)]
  rfl

/-- Asymptotic convergence of the exact Scheme 1 capacity percentage to the Stirling estimation
formula (`main.tex:276-286`):
`scheme1ExactCapacityPct n - scheme1StirlingCapacityPct n → 0` as `n → ∞`. -/
theorem tendsto_scheme1ExactCapacityPct_sub_stirling :
    Filter.Tendsto (fun n : ℕ ↦ scheme1ExactCapacityPct n - scheme1StirlingCapacityPct n)
      Filter.atTop (nhds 0) := by
  have hdiff_bdd :
      ∀ᶠ n : ℕ in Filter.atTop,
        |scheme1ExactCapacityPct n - scheme1StirlingCapacityPct n| ≤
          (1 + |Real.logb 2 (n !) - scheme1StirlingBits n|) * (100 / ((n : ℝ) * 8)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hfloor_le : (permBlockBits n : ℝ) ≤ Real.logb 2 (n !) := by
      simpa [permBlockBits] using Real.natLog_le_logb (n !) 2
    have hlt_succ : Real.logb 2 (n !) < (permBlockBits n : ℝ) + 1 := by
      have h2_gt : (1 : ℝ) < 2 := by norm_num
      have hcast : ((n ! : ℕ) : ℝ) < (2 : ℝ) ^ ((permBlockBits n : ℝ) + 1) := by
        have hnat : n ! < 2 ^ (permBlockBits n + 1) := factorial_lt_pow_permBlockBits_succ n
        have hr : ((n ! : ℕ) : ℝ) < ((2 ^ (permBlockBits n + 1) : ℕ) : ℝ) :=
          Nat.cast_lt.mpr hnat
        simpa [Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0), pow_succ,
          Real.rpow_natCast] using hr
      exact (Real.logb_lt_iff_lt_rpow h2_gt (Nat.cast_pos.mpr (Nat.factorial_pos n))).mpr hcast
    have hfloor_err : |(permBlockBits n : ℝ) - Real.logb 2 (n !)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    have hfac :
        scheme1ExactCapacityPct n - scheme1StirlingCapacityPct n =
          ((permBlockBits n : ℝ) - scheme1StirlingBits n) * (100 / ((n : ℝ) * 8)) := by
      unfold scheme1ExactCapacityPct scheme1StirlingCapacityPct
      ring
    rw [hfac, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 100 / ((n : ℝ) * 8))]
    have htri : |(permBlockBits n : ℝ) - scheme1StirlingBits n| ≤
        1 + |Real.logb 2 (n !) - scheme1StirlingBits n| := by
      have hsplit : (permBlockBits n : ℝ) - scheme1StirlingBits n =
          ((permBlockBits n : ℝ) - Real.logb 2 (n !)) +
            (Real.logb 2 (n !) - scheme1StirlingBits n) := by ring
      rw [hsplit]
      exact le_trans (abs_add_le _ _) (by linarith)
    exact mul_le_mul_of_nonneg_right htri (by positivity)
  have hrhs_tendsto :
      Filter.Tendsto
        (fun n : ℕ ↦ (1 + |Real.logb 2 (n !) - scheme1StirlingBits n|) * (100 / ((n : ℝ) * 8)))
        Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 + |Real.logb 2 (n !) - scheme1StirlingBits n|)
        Filter.atTop (nhds (1 + |0|)) :=
      (tendsto_logb_factorial_sub_stirlingBits.abs).const_add 1
    have h2 : Filter.Tendsto (fun n : ℕ ↦ (100 : ℝ) / ((n : ℝ) * 8))
        Filter.atTop (nhds 0) := by
      have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hinv.const_mul (100 / 8 : ℝ)
    simpa using h1.mul h2
  refine squeeze_zero_norm' hdiff_bdd hrhs_tendsto

/-- Rigorous verification of the decimal constant `1.442695 ≈ log₂ e` used in Section 3.3.1
(`main.tex:267, 279`). -/
theorem logb_two_exp_one_bounds :
    (1.442695 : ℝ) < Real.logb 2 (Real.exp 1) ∧ Real.logb 2 (Real.exp 1) < (1.44269505 : ℝ) := by
  have hlog : Real.logb 2 (Real.exp 1) = (Real.log 2)⁻¹ := by
    rw [Real.logb, Real.log_exp, one_div]
  rw [hlog]
  have hlo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hhi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hpos : 0 < Real.log 2 := by linarith
  constructor
  · rw [lt_inv_comm₀ (by norm_num) hpos]
    linarith
  · rw [inv_lt_comm₀ hpos (by norm_num)]
    linarith

/-- Uniform error bound between the paper's Proposition formula (`1.442695`) and the exact
Stirling capacity formula (`log₂ e`): the difference is a constant `< 10⁻⁶` percentage points,
independent of `n ≥ 1` (`main.tex:278-279`). -/
theorem abs_scheme1PaperCapacityPct_sub_stirling_lt {n : ℕ} (hn : 0 < n) :
    |scheme1PaperCapacityPct n - scheme1StirlingCapacityPct n| < 1e-6 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hdiff :
      scheme1PaperCapacityPct n - scheme1StirlingCapacityPct n =
        (Real.logb 2 (Real.exp 1) - 1.442695) * (100 / 8) := by
    unfold scheme1PaperCapacityPct scheme1StirlingCapacityPct scheme1PaperBits scheme1StirlingBits
    field_simp
    ring
  rw [hdiff]
  have ⟨hlo, hhi⟩ := logb_two_exp_one_bounds
  rw [abs_of_pos (by linarith)]
  linarith

end TheoreticalEstimations

section Table4AndExperiment1

private theorem permBlockBits_60 : permBlockBits 60 = 272 := by
  unfold permBlockBits
  have hge : 150 ≤ Nat.log 2 (60 !) :=
    Nat.le_log_of_pow_le (by norm_num) (by decide : 2 ^ 150 ≤ 60 !)
  have hdiv : Nat.log 2 (60 ! / 2 ^ 150) = 122 := by
    apply Nat.log_eq_of_pow_le_of_lt_pow <;> decide
  rw [Nat.log_div_base_pow] at hdiv
  omega

private theorem permBlockBits_64 : permBlockBits 64 = 295 := by
  unfold permBlockBits
  have hge : 150 ≤ Nat.log 2 (64 !) :=
    Nat.le_log_of_pow_le (by norm_num) (by decide : 2 ^ 150 ≤ 64 !)
  have hdiv : Nat.log 2 (64 ! / 2 ^ 150) = 145 := by
    apply Nat.log_eq_of_pow_le_of_lt_pow <;> decide
  rw [Nat.log_div_base_pow] at hdiv
  omega

/-- Exact verification of the `M = ⌊log₂(n!)⌋` column of Table 4 (`main.tex:283-303`) for
`n ∈ {10, 16, 20, 32, 60, 64}`. -/
theorem table4_permBlockBits :
    permBlockBits 10 = 21 ∧
    permBlockBits 16 = 44 ∧
    permBlockBits 20 = 61 ∧
    permBlockBits 32 = 117 ∧
    permBlockBits 60 = 272 ∧
    permBlockBits 64 = 295 := by
  refine ⟨by decide, by decide, by decide, by decide, permBlockBits_60, permBlockBits_64⟩

/-- Exact rational values of the Scheme 1 embedding capacity `100 * ⌊log₂(n!)⌋ / (8 * n)` for all
six rows of Table 4 (`main.tex:283-303`). -/
theorem table4_exactCapacityPct :
    scheme1ExactCapacityPct 10 = 26.25 ∧
    scheme1ExactCapacityPct 16 = 34.375 ∧
    scheme1ExactCapacityPct 20 = 38.125 ∧
    scheme1ExactCapacityPct 32 = 45.703125 ∧
    scheme1ExactCapacityPct 60 = 170 / 3 ∧
    scheme1ExactCapacityPct 64 = 57.6171875 := by
  obtain ⟨h10, h16, h20, h32, h60, h64⟩ := table4_permBlockBits
  unfold scheme1ExactCapacityPct
  rw [h10, h16, h20, h32, h60, h64]
  norm_num

/-- Formalization of the Remark (`main.tex:305`): leaving `spaceChars > 0` space characters
uncolored strictly decreases the effective embedding capacity compared to coloring all cover
characters. -/
theorem space_skipping_reduces_capacity {secretBits nonSpaceChars spaceChars : ℕ}
    (hsec : 0 < secretBits) (hnon : 0 < nonSpaceChars) (hsp : 0 < spaceChars) :
    (secretBits : ℝ) * 100 / (((nonSpaceChars + spaceChars : ℕ) : ℝ) * 8) <
      (secretBits : ℝ) * 100 / ((nonSpaceChars : ℝ) * 8) := by
  have hnum : (0 : ℝ) < (secretBits : ℝ) * 100 := by positivity
  have hd1 : (0 : ℝ) < (nonSpaceChars : ℝ) * 8 := by positivity
  have hd2 : (nonSpaceChars : ℝ) * 8 < ((nonSpaceChars + spaceChars : ℕ) : ℝ) * 8 := by
    have hsp' : (0 : ℝ) < spaceChars := Nat.cast_pos.mpr hsp
    push_cast
    linarith
  exact div_lt_div_of_pos_left hnum hd1 hd2

/-- First 21-bit block of `"underlying physiological mechanisms"` (`main.tex:323`). -/
@[expose]
def experiment1Block1 : Cslib.BitString (permBlockBits 10) :=
  fun i ↦ (charsToBits secretMessage1).getD i.val false

/-- Second 21-bit block of `"underlying physiological mechanisms"` (`main.tex:323`). -/
@[expose]
def experiment1Block2 : Cslib.BitString (permBlockBits 10) :=
  fun i ↦ (charsToBits secretMessage1).getD (21 + i.val) false

/-- Exact verification of Experimentation 1 (`main.tex:330, 347`): the first two 21-bit blocks
of `"underlying physiological mechanisms"` evaluate to `961996` and `1152457`. -/
theorem experiment1_block_values :
    bitsToNat experiment1Block1 = 961996 ∧
    bitsToNat experiment1Block2 = 1152457 := by
  refine ⟨by decide, by decide⟩

/-- The cover text from Experimentation 1 (`main.tex:311`). -/
@[expose]
def coverText1 : List Char :=
  "Only boats catch connotes of the islands sober wines ".toList ++
    "only ships wrap the slips on the cleats of twining lines ".toList ++
    "only flags flap in tags with color that assigns only passage on vessels".toList

/-- `coverText1` has 181 characters (`main.tex:311`). -/
theorem coverText1_length : coverText1.length = 181 := by
  simp only [coverText1, List.length_append]
  have h1 : ("Only boats catch connotes of the islands sober wines ".toList).length = 53 := by
    decide
  have h2 : ("only ships wrap the slips on the cleats of twining lines ".toList).length = 57 := by
    decide
  have h3 :
      ("only flags flap in tags with color that assigns only passage on vessels".toList).length =
        71 := by
    decide
  omega

/-- End-to-end concrete verification of Scheme 1 on Experimentation 1 (`main.tex:307-356`):
embedding the first two 21-bit blocks of `secretMessage1` into `coverText1` using a 10-color
24-bit RGB palette preserves `coverText1` verbatim and retrieves both blocks identically. -/
theorem experiment1_twoBlock_roundtrip (key : Equiv.Perm (Fin 10))
    (randSuffix : ℕ → Fin 10) :
    let pal := rgb24Palette 10 (by norm_num)
    let blks := [experiment1Block1, experiment1Block2]
    let stego := scheme1Embed pal key blks coverText1 randSuffix
    stego.map ColoredChar.char = coverText1 ∧
    scheme1Retrieve pal key stego = some blks := by
  have hlen : ([experiment1Block1, experiment1Block2].length) * 10 ≤ coverText1.length := by
    rw [coverText1_length]
    norm_num
  exact ⟨scheme1Embed_chars _ key _ coverText1 randSuffix hlen,
    scheme1Retrieve_embed (by norm_num) _ key _ coverText1 randSuffix hlen⟩

end Table4AndExperiment1

end Papers.arxiv_2004_00948
