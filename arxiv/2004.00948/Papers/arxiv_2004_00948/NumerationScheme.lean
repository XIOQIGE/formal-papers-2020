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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Digits.Defs
public import Papers.arxiv_2004_00948.Defs
public import Papers.arxiv_2004_00948.PermutationScheme

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numeration-System Color-Coding Steganography Scheme (`arXiv:2004.00948`, Section 4)

This module formalizes the second text steganography scheme of Sadié, Moyou Metcheka, and
Ndoundam (`arXiv:2004.00948`, Section 4, `main.tex:401-604`), which allows color repetition across
character positions by encoding the secret message in base `B` (`2 ≤ B ≤ 2 ^ 24`).

## Main definitions

- `scheme2EmbedDigits`, `scheme2Embed`, `scheme2FixedEmbed`: the Section 4.1–4.2 embedding
  algorithms (`main.tex:404-471`) in both canonical variable-length (`Nat.digits B M`) and
  fixed-width (`Nat.digitsAppend B q M`) forms.
- `scheme2Retrieve`: the Section 4.3 retrieving algorithm (`main.tex:473-500`), requiring zero
  proofs from the sender.
- `scheme2Capacity`, `scheme2CapacityPct`: theoretical embedding capacity formulas (Section 4.4.1,
  Equations 2–4, `main.tex:505-544`).

## Main results

- `scheme2Embed_chars`, `scheme2FixedEmbed_chars`: cover-text preservation.
- `scheme2Retrieve_embed`, `scheme2Retrieve_fixedEmbed`: lossless round-trip retrieval for any
  base `B ≥ 2`, palette, secret message, sufficient cover text, and arbitrary suffix coloring.
- `scheme2_coloring_count`, `scheme2_bit_count`, `scheme2Capacity_eq`: exact derivation of
  `Capacity = log₂(B^η) / (8 η) = log₂(B) / 8` (`main.tex:507-516`).
- `table5_scheme2CapacityPct_powers_of_two`, `table5_scheme2CapacityPct_ten`,
  `scheme2CapacityPct_rgb24_max`: exact verification of the Section 4.4.1 capacity table
  (`main.tex:520-544`) and the 24-bit RGB ceiling (`300%`).
- `factorial_lt_pow_self`, `scheme1ExactCapacityPct_lt_scheme2`,
  `tendsto_scheme2_sub_scheme1_capacityPct`: strict theoretical capacity dominance of Scheme 2
  over Scheme 1 for all `n ≥ 2` and convergence of their percentage gap to `(100 / 8) * log₂ e`.
- `scheme1_and_scheme2_joint_nonvacuity`: concrete intended-domain joint non-vacuity witness on
  24-bit RGB palettes (`n = B = 10`), nontrivial key permutation, and `coverText1`.
-/

public section

namespace Papers.arxiv_2004_00948

open scoped Nat

section Scheme2Codec

variable {B : ℕ} {α Color : Type*}

/-- Embed a list of base-`B` digits (`List (Fin B)`) into the leading characters of `cover`,
followed by `palette.delim` and arbitrary palette colors from `randSuffix` if cover characters
remain (`main.tex:456-468`). -/
@[expose]
def scheme2EmbedDigits (palette : ColorPalette B Color) (digits : List (Fin B))
    (cover : List α) (randSuffix : ℕ → Fin B) : List (ColoredChar α Color) :=
  let payload := digits.zipWith (fun d c ↦ ⟨c, palette.table d⟩) (cover.take digits.length)
  match cover.drop digits.length with
  | [] => payload
  | c :: rest =>
    payload ++
      ⟨c, palette.delim⟩ :: rest.mapIdx (fun idx a ↦ ⟨a, palette.table (randSuffix idx)⟩)

/-- Convert `M : ℕ` into its MSB-first base-`B` digits in `Fin B` (`main.tex:454-456`). -/
def digitsOfNatFin (B : ℕ) (hB : 2 ≤ B) (M : ℕ) : List (Fin B) :=
  (Nat.digits B M).reverse.attach.map fun ⟨d, hd⟩ ↦
    ⟨d, Nat.digits_lt_base (by omega) (List.mem_reverse.mp hd)⟩

/-- Convert `M : ℕ` into its fixed-width `q`-digit MSB-first base-`B` representation in `Fin B`
(`main.tex:409-415`). -/
def fixedDigitsOfNatFin (B : ℕ) (hB : 2 ≤ B) (q M : ℕ) : List (Fin B) :=
  (Nat.digitsAppend B q M).reverse.attach.map fun ⟨d, hd⟩ ↦
    ⟨d, Nat.lt_of_mem_digitsAppend (by omega) q d (List.mem_reverse.mp hd)⟩

/-- Scheme 2 Embedding Algorithm (Section 4.2, `main.tex:433-471`): converts `M` to MSB-first
base-`B` digits and embeds them into `cover` using `palette`. -/
def scheme2Embed (palette : ColorPalette B Color) (hB : 2 ≤ B) (M : ℕ)
    (cover : List α) (randSuffix : ℕ → Fin B) : List (ColoredChar α Color) :=
  scheme2EmbedDigits palette (digitsOfNatFin B hB M) cover randSuffix

/-- Fixed-width `q`-digit variant of Scheme 2 Embedding (Section 4.1, `main.tex:404-419`). -/
def scheme2FixedEmbed (palette : ColorPalette B Color) (hB : 2 ≤ B) (q M : ℕ)
    (cover : List α) (randSuffix : ℕ → Fin B) : List (ColoredChar α Color) :=
  scheme2EmbedDigits palette (fixedDigitsOfNatFin B hB q M) cover randSuffix

/-- Scheme 2 Retrieving Algorithm (Section 4.3, `main.tex:473-500`): scans all leading characters
colored from `palette.table` until the delimiter color or EOF, maps each color back to its base-`B`
digit via `palette.indexOf`, and evaluates the base-`B` numeral. Requires zero proofs from the
sender. -/
def scheme2Retrieve [DecidableEq Color] (palette : ColorPalette B Color)
    (stego : List (ColoredChar α Color)) : Option ℕ :=
  let payload := stego.takeWhile (fun cc ↦ palette.isPaletteColor cc.color)
  match payload.mapM (fun cc ↦ palette.indexOf cc.color) with
  | none => none
  | some digits => some (Nat.ofDigits B (digits.reverse.map Fin.val))

private theorem length_digitsOfNatFin (B : ℕ) (hB : 2 ≤ B) (M : ℕ) :
    (digitsOfNatFin B hB M).length = (Nat.digits B M).length := by
  simp [digitsOfNatFin]

private theorem length_fixedDigitsOfNatFin (B : ℕ) (hB : 2 ≤ B) (q M : ℕ) (hM : M < B ^ q) :
    (fixedDigitsOfNatFin B hB q M).length = q := by
  simp [fixedDigitsOfNatFin, Nat.length_digitsAppend (by omega) q hM]

private theorem map_val_reverse_digitsOfNatFin (B : ℕ) (hB : 2 ≤ B) (M : ℕ) :
    (digitsOfNatFin B hB M).reverse.map Fin.val = Nat.digits B M := by
  unfold digitsOfNatFin
  rw [← List.map_reverse, List.map_map]
  have hfn : (Fin.val ∘ fun x : { d // d ∈ (Nat.digits B M).reverse } ↦
      (⟨x.1, Nat.digits_lt_base (by omega) (List.mem_reverse.mp x.2)⟩ : Fin B)) = Subtype.val :=
    rfl
  rw [hfn, List.map_reverse]
  simp

private theorem map_val_reverse_fixedDigitsOfNatFin (B : ℕ) (hB : 2 ≤ B) (q M : ℕ) :
    (fixedDigitsOfNatFin B hB q M).reverse.map Fin.val = Nat.digitsAppend B q M := by
  unfold fixedDigitsOfNatFin
  rw [← List.map_reverse, List.map_map]
  have hfn : (Fin.val ∘ fun x : { d // d ∈ (Nat.digitsAppend B q M).reverse } ↦
      (⟨x.1, Nat.lt_of_mem_digitsAppend (by omega) q x.1 (List.mem_reverse.mp x.2)⟩ : Fin B)) =
      Subtype.val := rfl
  rw [hfn, List.map_reverse]
  simp

private theorem scheme2EmbedDigits_chars (palette : ColorPalette B Color)
    (digits : List (Fin B)) (cover : List α) (randSuffix : ℕ → Fin B)
    (hlen : digits.length ≤ cover.length) :
    (scheme2EmbedDigits palette digits cover randSuffix).map ColoredChar.char = cover := by
  unfold scheme2EmbedDigits
  have hpay_chars :
      (digits.zipWith (fun d c ↦ (⟨c, palette.table d⟩ : ColoredChar α Color))
          (cover.take digits.length)).map ColoredChar.char =
        cover.take digits.length := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      simp
  rcases hdrop : cover.drop digits.length with _ | ⟨c, rest⟩
  · rw [hpay_chars]
    have hsplit := List.take_append_drop digits.length cover
    rw [hdrop, List.append_nil] at hsplit
    exact hsplit
  · simp only [List.map_append, List.map_cons, hpay_chars]
    have hrest :
        (rest.mapIdx fun idx a ↦ (⟨a, palette.table (randSuffix idx)⟩ : ColoredChar α Color)).map
            ColoredChar.char = rest := by
      apply List.ext_getElem <;> simp
    rw [hrest, ← hdrop, List.take_append_drop]

private theorem takeWhile_of_all_true {β : Type*} (p : β → Bool) :
    ∀ (l : List β), (∀ x ∈ l, p x = true) → l.takeWhile p = l
  | [], _ => rfl
  | a :: as, hall => by
    have ha : p a = true := hall a List.mem_cons_self
    simp only [List.takeWhile_cons, ha, ↓reduceIte]
    rw [takeWhile_of_all_true p as (fun x hx ↦ hall x (List.mem_cons_of_mem a hx))]

private theorem mapM_zipWith_indexOf [DecidableEq Color] (palette : ColorPalette B Color) :
    ∀ (digits : List (Fin B)) (chars : List α),
      digits.length = chars.length →
      (digits.zipWith (fun d c ↦ (⟨c, palette.table d⟩ : ColoredChar α Color)) chars).mapM
          (fun cc ↦ palette.indexOf cc.color) =
        some digits
  | [], [], _ => rfl
  | [], _ :: _, hlen => by simp at hlen
  | _ :: _, [], hlen => by simp at hlen
  | d :: ds, c :: cs, hlen => by
    have hrec := mapM_zipWith_indexOf palette ds cs (Nat.succ.inj hlen)
    simp only [List.zipWith_cons_cons, List.mapM_cons, palette.indexOf_table, hrec]
    rfl

private theorem scheme2Retrieve_embedDigits [DecidableEq Color] (palette : ColorPalette B Color)
    (digits : List (Fin B)) (cover : List α) (randSuffix : ℕ → Fin B)
    (hlen : digits.length ≤ cover.length) :
    scheme2Retrieve palette (scheme2EmbedDigits palette digits cover randSuffix) =
      some (Nat.ofDigits B (digits.reverse.map Fin.val)) := by
  unfold scheme2Retrieve
  have hall :
      ∀ cc ∈ digits.zipWith (fun d c ↦ (⟨c, palette.table d⟩ : ColoredChar α Color))
          (cover.take digits.length),
        palette.isPaletteColor cc.color = true := by
    intro cc hcc
    rw [List.mem_iff_getElem] at hcc
    obtain ⟨i, hi, rfl⟩ := hcc
    simp
  have htake :
      (scheme2EmbedDigits palette digits cover randSuffix).takeWhile
          (fun cc ↦ palette.isPaletteColor cc.color) =
        digits.zipWith (fun d c ↦ ⟨c, palette.table d⟩) (cover.take digits.length) := by
    unfold scheme2EmbedDigits
    rcases cover.drop digits.length with _ | ⟨c, rest⟩
    · exact takeWhile_of_all_true _ _ hall
    · rw [List.takeWhile_append_of_pos hall]
      simp
  rw [htake]
  dsimp only
  have htake_len : digits.length = (cover.take digits.length).length := by simp [hlen]
  rw [mapM_zipWith_indexOf palette digits (cover.take digits.length) htake_len]

/-- Cover-text preservation for Scheme 2: stripping colors from `scheme2Embed` recovers `cover`
verbatim whenever `(Nat.digits B M).length ≤ cover.length`. -/
theorem scheme2Embed_chars (palette : ColorPalette B Color) (hB : 2 ≤ B) (M : ℕ)
    (cover : List α) (randSuffix : ℕ → Fin B)
    (hlen : (Nat.digits B M).length ≤ cover.length) :
    (scheme2Embed palette hB M cover randSuffix).map ColoredChar.char = cover :=
  scheme2EmbedDigits_chars palette (digitsOfNatFin B hB M) cover randSuffix
    (by simpa [length_digitsOfNatFin] using hlen)

/-- Cover-text preservation for fixed-width Scheme 2 embedding whenever `M < B ^ q` and
`q ≤ cover.length`. -/
theorem scheme2FixedEmbed_chars (palette : ColorPalette B Color) (hB : 2 ≤ B) (q M : ℕ)
    (hM : M < B ^ q) (cover : List α) (randSuffix : ℕ → Fin B) (hlen : q ≤ cover.length) :
    (scheme2FixedEmbed palette hB q M cover randSuffix).map ColoredChar.char = cover :=
  scheme2EmbedDigits_chars palette (fixedDigitsOfNatFin B hB q M) cover randSuffix
    (by simpa [length_fixedDigitsOfNatFin B hB q M hM] using hlen)

/-- Main lossless round-trip correctness theorem for Scheme 2 (Sections 4.2–4.3,
`main.tex:433-500`): for any base `B ≥ 2`, any color palette `palette`, any secret message
`M : ℕ`, any cover text `cover` with `(Nat.digits B M).length ≤ cover.length`, and any arbitrary
suffix coloring `randSuffix`, `scheme2Retrieve` recovers `M` verbatim. -/
theorem scheme2Retrieve_embed [DecidableEq Color] (palette : ColorPalette B Color) (hB : 2 ≤ B)
    (M : ℕ) (cover : List α) (randSuffix : ℕ → Fin B)
    (hlen : (Nat.digits B M).length ≤ cover.length) :
    scheme2Retrieve palette (scheme2Embed palette hB M cover randSuffix) = some M := by
  unfold scheme2Embed
  rw [scheme2Retrieve_embedDigits palette (digitsOfNatFin B hB M) cover randSuffix
    (by simpa [length_digitsOfNatFin] using hlen),
    map_val_reverse_digitsOfNatFin, Nat.ofDigits_digits]

/-- Fixed-width lossless round-trip correctness theorem for Scheme 2 (Section 4.1,
`main.tex:404-430`): for any `B ≥ 2`, `M < B ^ q`, and `q ≤ cover.length`, `scheme2Retrieve`
recovers `M` verbatim from `scheme2FixedEmbed`. -/
theorem scheme2Retrieve_fixedEmbed [DecidableEq Color] (palette : ColorPalette B Color)
    (hB : 2 ≤ B) (q M : ℕ) (hM : M < B ^ q) (cover : List α) (randSuffix : ℕ → Fin B)
    (hlen : q ≤ cover.length) :
    scheme2Retrieve palette (scheme2FixedEmbed palette hB q M cover randSuffix) = some M := by
  unfold scheme2FixedEmbed
  rw [scheme2Retrieve_embedDigits palette (fixedDigitsOfNatFin B hB q M) cover randSuffix
    (by simpa [length_fixedDigitsOfNatFin B hB q M hM] using hlen),
    map_val_reverse_fixedDigitsOfNatFin]
  have hinv := (Nat.setInvOn_digitsAppend_ofDigits (b := B) (by omega) q).2 hM
  rw [hinv]

end Scheme2Codec

section Scheme2Capacity

/-- Total number of `B`-colorings of `η` characters with repetition allowed is `B ^ η`
(`main.tex:507`). -/
theorem scheme2_coloring_count (B η : ℕ) : Fintype.card (Fin η → Fin B) = B ^ η := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Number of bits represented by `B ^ η` colorings (`main.tex:509`):
`log₂(B ^ η) = η * log₂(B)`. -/
theorem scheme2_bit_count (B η : ℕ) :
    Real.logb 2 ((B : ℝ) ^ η) = (η : ℝ) * Real.logb 2 B :=
  Real.logb_pow 2 (B : ℝ) η

/-- Embedding capacity ratio of Scheme 2 for `η` characters and `B` colors
(Equation 3, `main.tex:514`). -/
noncomputable def scheme2Capacity (B η : ℕ) : ℝ :=
  Real.logb 2 ((B : ℝ) ^ η) / ((η : ℝ) * 8)

/-- Equation (4) (`main.tex:515`): for any positive text length `η > 0`, the theoretical
embedding capacity of Scheme 2 simplifies to `log₂(B) / 8`, independent of `η`. -/
theorem scheme2Capacity_eq {B η : ℕ} (hη : 0 < η) :
    scheme2Capacity B η = Real.logb 2 B / 8 := by
  unfold scheme2Capacity
  rw [Real.logb_pow]
  have hη_ne : (η : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hη)
  field_simp

/-- Theoretical embedding capacity percentage of Scheme 2 as a function of base `B`
(`main.tex:527`): `(log₂ B / 8) * 100`. -/
noncomputable def scheme2CapacityPct (B : ℕ) : ℝ :=
  Real.logb 2 B / 8 * 100

/-- Scheme 2 capacity percentage is strictly increasing in the number of colors `B ≥ 1`. -/
theorem scheme2CapacityPct_strictMono {B₁ B₂ : ℕ} (h₁ : 0 < B₁) (h : B₁ < B₂) :
    scheme2CapacityPct B₁ < scheme2CapacityPct B₂ := by
  unfold scheme2CapacityPct
  have hlog : Real.logb 2 (B₁ : ℝ) < Real.logb 2 (B₂ : ℝ) :=
    Real.logb_lt_logb (by norm_num) (Nat.cast_pos.mpr h₁) (Nat.cast_lt.mpr h)
  linarith

/-- Closed form at powers of two: `scheme2CapacityPct (2 ^ k) = 12.5 * k`. -/
theorem scheme2CapacityPct_two_pow (k : ℕ) :
    scheme2CapacityPct (2 ^ k) = (k : ℝ) * 12.5 := by
  unfold scheme2CapacityPct
  push_cast
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  ring

/-- Exact verification of all power-of-two rows of the Section 4.4.1 capacity table
(`main.tex:520-544`): `B ∈ {2, 4, 8, 16, 32, 64}` yield `12.5%, 25%, 37.5%, 50%, 62.5%, 75%`. -/
theorem table5_scheme2CapacityPct_powers_of_two :
    scheme2CapacityPct 2 = 12.5 ∧
    scheme2CapacityPct 4 = 25 ∧
    scheme2CapacityPct 8 = 37.5 ∧
    scheme2CapacityPct 16 = 50 ∧
    scheme2CapacityPct 32 = 62.5 ∧
    scheme2CapacityPct 64 = 75 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using scheme2CapacityPct_two_pow 1
  · have h := scheme2CapacityPct_two_pow 2
    norm_num at h ⊢
    exact h
  · have h := scheme2CapacityPct_two_pow 3
    norm_num at h ⊢
    exact h
  · have h := scheme2CapacityPct_two_pow 4
    norm_num at h ⊢
    exact h
  · have h := scheme2CapacityPct_two_pow 5
    norm_num at h ⊢
    exact h
  · have h := scheme2CapacityPct_two_pow 6
    norm_num at h ⊢
    exact h

/-- Rigorous verification of the `B = 10` row of the Section 4.4.1 capacity table
(`main.tex:535`, tabulated as `41.5%`): `41.5 < scheme2CapacityPct 10 < 41.53`. -/
theorem table5_scheme2CapacityPct_ten :
    (41.5 : ℝ) < scheme2CapacityPct 10 ∧ scheme2CapacityPct 10 < (41.53 : ℝ) := by
  unfold scheme2CapacityPct
  have h2_gt : (1 : ℝ) < 2 := by norm_num
  have hlo_pow : (2 : ℝ) ^ (83 : ℕ) < (10 : ℝ) ^ (25 : ℕ) := by norm_num
  have hhi_pow : (10 : ℝ) ^ (59 : ℕ) < (2 : ℝ) ^ (196 : ℕ) := by norm_num
  have hlo_log : (83 : ℝ) < (25 : ℝ) * Real.logb 2 (10 : ℝ) := by
    have h := Real.logb_lt_logb h2_gt (by positivity : (0 : ℝ) < (2 : ℝ) ^ (83 : ℕ)) hlo_pow
    rw [Real.logb_pow, Real.logb_self_eq_one h2_gt, Real.logb_pow] at h
    norm_num at h
    linarith
  have hhi_log : (59 : ℝ) * Real.logb 2 (10 : ℝ) < (196 : ℝ) := by
    have h := Real.logb_lt_logb h2_gt (by positivity : (0 : ℝ) < (10 : ℝ) ^ (59 : ℕ)) hhi_pow
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one h2_gt] at h
    norm_num at h
    linarith
  constructor <;> norm_num <;> linarith

/-- Maximum theoretical Scheme 2 embedding capacity at the full 24-bit RGB palette size
`B = 2 ^ 24` (`main.tex:407`): `300%` (3 secret bytes per cover character). -/
theorem scheme2CapacityPct_rgb24_max : scheme2CapacityPct (2 ^ 24) = 300 := by
  rw [scheme2CapacityPct_two_pow]
  norm_num

end Scheme2Capacity

section ComparisonAndNonVacuity

/-- Combinatorial dominance: for every `n ≥ 2`, allowing color repetitions produces strictly more
colorings (`n ^ n`) than permutations (`n !`) (`main.tex:402`). -/
theorem factorial_lt_pow_self {n : ℕ} (hn : 2 ≤ n) : n ! < n ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.factorial_succ, pow_succ']
    have hpow : k ^ k ≤ (k + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ k) k
    have hlt : (k + 1) * k ! < (k + 1) * k ^ k := Nat.mul_lt_mul_of_pos_left ih (Nat.succ_pos k)
    have hle : (k + 1) * k ^ k ≤ (k + 1) * (k + 1) ^ k := Nat.mul_le_mul_left (k + 1) hpow
    exact lt_of_lt_of_le hlt hle

/-- Strict theoretical capacity superiority of Scheme 2 over Scheme 1 (`main.tex:402, 600-603`):
for every palette size `n ≥ 2`, `scheme1ExactCapacityPct n < scheme2CapacityPct n`. -/
theorem scheme1ExactCapacityPct_lt_scheme2 {n : ℕ} (hn : 2 ≤ n) :
    scheme1ExactCapacityPct n < scheme2CapacityPct n := by
  have hn_pos_nat : 0 < n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos_nat
  have hle := scheme1ExactCapacityPct_le_logb_factorial hn_pos_nat
  have hstrict : Real.logb 2 (n ! : ℝ) < (n : ℝ) * Real.logb 2 (n : ℝ) := by
    rw [← Real.logb_pow]
    have hcast : ((n ! : ℕ) : ℝ) < (n : ℝ) ^ n := by
      exact_mod_cast factorial_lt_pow_self hn
    exact Real.logb_lt_logb (by norm_num) (Nat.cast_pos.mpr (Nat.factorial_pos n)) hcast
  have hdiv : Real.logb 2 (n ! : ℝ) / ((n : ℝ) * 8) * 100 < scheme2CapacityPct n := by
    unfold scheme2CapacityPct
    have h1 : Real.logb 2 (n ! : ℝ) / ((n : ℝ) * 8) < Real.logb 2 (n : ℝ) / 8 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  exact lt_of_le_of_lt hle hdiv

/-- Asymptotic capacity gap between Scheme 2 and Scheme 1: as the number of colors `n → ∞`,
`scheme2CapacityPct n - scheme1ExactCapacityPct n → (log₂ e / 8) * 100 ≈ 18.03%`. -/
theorem tendsto_scheme2_sub_scheme1_capacityPct :
    Filter.Tendsto (fun n : ℕ ↦ scheme2CapacityPct n - scheme1ExactCapacityPct n)
      Filter.atTop (nhds (Real.logb 2 (Real.exp 1) / 8 * 100)) := by
  have hstirling_gap :
      Filter.Tendsto (fun n : ℕ ↦ scheme2CapacityPct n - scheme1StirlingCapacityPct n)
        Filter.atTop (nhds (Real.logb 2 (Real.exp 1) / 8 * 100)) := by
    have hlog_div :
        Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 (2 * Real.pi * (n : ℝ)) / (n : ℝ))
          Filter.atTop (nhds 0) := by
      have hconst : Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 (2 * Real.pi) / (n : ℝ))
          Filter.atTop (nhds 0) := by
        have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        simpa [div_eq_mul_inv] using hinv.const_mul (Real.logb 2 (2 * Real.pi))
      have hlogn : Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ) / (n : ℝ))
          Filter.atTop (nhds 0) := by
        have h := Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1 (by norm_num)
        have h' : Filter.Tendsto (fun x : ℝ ↦ Real.logb 2 x / x) Filter.atTop (nhds 0) := by
          simpa using h
        exact h'.comp tendsto_natCast_atTop_atTop
      have hsum :
          Filter.Tendsto
            (fun n : ℕ ↦ Real.logb 2 (2 * Real.pi) / (n : ℝ) + Real.logb 2 (n : ℝ) / (n : ℝ))
            Filter.atTop (nhds (0 + 0)) := hconst.add hlogn
      rw [zero_add] at hsum
      refine hsum.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
      have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      rw [Real.logb_mul h2pi_ne hn_ne, add_div]
    have htarget :
        Filter.Tendsto
          (fun n : ℕ ↦ Real.logb 2 (Real.exp 1) / 8 * 100 -
            (1 / 2 : ℝ) * (Real.logb 2 (2 * Real.pi * (n : ℝ)) / (n : ℝ)) * (100 / 8))
          Filter.atTop (nhds (Real.logb 2 (Real.exp 1) / 8 * 100 - (1 / 2 : ℝ) * 0 * (100 / 8))) :=
      tendsto_const_nhds.sub ((hlog_div.const_mul (1 / 2 : ℝ)).mul_const (100 / 8 : ℝ))
    simp only [mul_zero, zero_mul, sub_zero] at htarget
    refine htarget.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    unfold scheme2CapacityPct
    rw [scheme1StirlingCapacityPct_eq hn]
    ring
  have hcombine := hstirling_gap.sub tendsto_scheme1ExactCapacityPct_sub_stirling
  simpa [sub_zero, sub_sub_sub_cancel_right] using hcombine

/-- Concrete intended-domain joint non-vacuity witness for both schemes on a 10-color 24-bit RGB
palette (`rgb24Palette 10`), nontrivial key permutation `Equiv.swap 0 1 * Equiv.swap 3 7`,
cover text `coverText1`, real message payloads, and strict capacity comparison. -/
theorem scheme1_and_scheme2_joint_nonvacuity :
    let pal := rgb24Palette 10 (by norm_num)
    let key : Equiv.Perm (Fin 10) := Equiv.swap 0 1 * Equiv.swap 3 7
    let randSuffix : ℕ → Fin 10 := fun i ↦ ⟨(3 * i + 1) % 10, Nat.mod_lt _ (by norm_num)⟩
    let s1Blocks := [experiment1Block1, experiment1Block2]
    let s1Stego := scheme1Embed pal key s1Blocks coverText1 randSuffix
    let s2Secret := 961996
    let s2Stego := scheme2Embed pal (by norm_num) s2Secret coverText1 randSuffix
    let s2FixedStego := scheme2FixedEmbed pal (by norm_num) 8 s2Secret coverText1 randSuffix
    key ≠ 1 ∧
    s1Stego.map ColoredChar.char = coverText1 ∧
    scheme1Retrieve pal key s1Stego = some s1Blocks ∧
    s2Stego.map ColoredChar.char = coverText1 ∧
    scheme2Retrieve pal s2Stego = some s2Secret ∧
    s2FixedStego.map ColoredChar.char = coverText1 ∧
    scheme2Retrieve pal s2FixedStego = some s2Secret ∧
    scheme1ExactCapacityPct 10 < scheme2CapacityPct 10 := by
  dsimp only
  have hkey_ne : (Equiv.swap (0 : Fin 10) 1 * Equiv.swap 3 7 : Equiv.Perm (Fin 10)) ≠ 1 := by
    intro h
    have h0 := congrArg (fun π : Equiv.Perm (Fin 10) ↦ π 0) h
    have hval : ((Equiv.swap (0 : Fin 10) 1 * Equiv.swap (3 : Fin 10) 7 :
        Equiv.Perm (Fin 10)) 0).val = 1 := by decide
    have hval1 : ((1 : Equiv.Perm (Fin 10)) 0).val = 0 := rfl
    rw [congrArg Fin.val h0, hval1] at hval
    omega
  have hs1 := experiment1_twoBlock_roundtrip
    (Equiv.swap (0 : Fin 10) 1 * Equiv.swap 3 7)
    (fun i ↦ ⟨(3 * i + 1) % 10, Nat.mod_lt _ (by norm_num)⟩)
  have hdig_len : (Nat.digits 10 961996).length ≤ coverText1.length := by
    have hd : (Nat.digits 10 961996).length = 6 := by decide
    rw [hd, coverText1_length]
    norm_num
  have hfixed_lt : 961996 < 10 ^ 8 := by norm_num
  have hfixed_len : 8 ≤ coverText1.length := by
    rw [coverText1_length]
    norm_num
  refine ⟨hkey_ne, hs1.1, hs1.2,
    scheme2Embed_chars _ (by norm_num) 961996 coverText1 _ hdig_len,
    scheme2Retrieve_embed _ (by norm_num) 961996 coverText1 _ hdig_len,
    scheme2FixedEmbed_chars _ (by norm_num) 8 961996 hfixed_lt coverText1 _ hfixed_len,
    scheme2Retrieve_fixedEmbed _ (by norm_num) 8 961996 hfixed_lt coverText1 _ hfixed_len,
    scheme1ExactCapacityPct_lt_scheme2 (by norm_num)⟩

end ComparisonAndNonVacuity

end Papers.arxiv_2004_00948
