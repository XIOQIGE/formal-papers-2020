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

public import Mathlib.Data.List.Nodup

import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Linarith

/-!
# LZW Compression Analysis and Counterexample (`arXiv:2004.00948`, Section 2.2)

This module formalizes the LZW compression algorithms analyzed in Section 2.2 ("Critic and limits",
`main.tex:52-126`) of Sadié, Moyou Metcheka, and Ndoundam (`arXiv:2004.00948`), including:

1. Generic greedy longest-match LZW encoding (`lzwEncode`) and decoding (`lzwDecode`) over an
   arbitrary alphabet with a single-symbol initial dictionary.
2. General lossless round-trip correctness (`lzwDecode_lzwEncode`), including the `KwKwK` corner
   case.
3. General no-compression theorem (`lzwEncode_of_distinct_digrams`): any string whose adjacent
   digrams are pairwise distinct triggers zero multi-character dictionary hits and emits one code
   per character.
4. Exact verification of Section 2.2.1 (fixed 256-entry ASCII dictionary, Table 1, 315 bits vs.
   280 bits) and Section 2.2.2 (shared initial dictionary, Table 2, 416 bits vs. 280 bits) on the
   benchmark secret message `"underlying physiological mechanisms"` (Table 3).

## Main definitions

- `lzwEncode`, `lzwDecode`: generic LZW encoder and decoder over a single-symbol initial alphabet.
- `asciiAlphabet`, `lzwFixedEncode`, `lzwFixedBitSize`: Section 2.2.1 fixed-dictionary LZW.
- `dedupFirst`, `lzwSharedEncode`, `lzwSharedBitSize`: Section 2.2.2 shared-dictionary LZW.
- `secretMessage1`: the 35-character benchmark secret `"underlying physiological mechanisms"`.

## Main results

- `lzwDecode_lzwEncode`: lossless round-trip correctness of LZW compression.
- `lzwEncode_of_distinct_digrams`: exact single-character output characterization on strings with
  pairwise distinct adjacent digrams.
- `lzwFixed_no_compression` and `lzwShared_no_compression`: general expansion theorems showing
  that LZW strictly expands nonempty distinct-digram messages.
- `table1_lzwFixed_codes`, `table1_lzwFixed_bitSize`, `table2_initialDict`,
  `table2_lzwShared_codes`, `table2_lzwShared_bitSize`, `table3_lzw_expansion`: exact
  verification of Tables 1–3.
-/

public section

namespace Papers.arxiv_2004_00948

section GenericLZW

variable {α : Type*} [DecidableEq α]

/-- Adjacent 2-character digrams `(s[i], s[i + 1])` of a list `s`. -/
@[expose]
def digrams (s : List α) : List (α × α) :=
  s.zip s.tail

/-- Inner loop of greedy longest-match LZW encoding, maintaining the current dictionary `dict`
and nonempty active buffer `buf`. Returns the list of emitted dictionary indices and the final
dictionary. -/
@[expose]
def lzwEncodeAux (dict : List (List α)) (buf : List α) :
    List α → List ℕ × List (List α)
  | [] =>
    match dict.idxOf? buf with
    | some idx => ([idx], dict)
    | none => ([], dict)
  | c :: cs =>
    if (buf ++ [c]) ∈ dict then
      lzwEncodeAux dict (buf ++ [c]) cs
    else
      match dict.idxOf? buf with
      | some idx =>
        let res := lzwEncodeAux (dict ++ [buf ++ [c]]) [c] cs
        (idx :: res.1, res.2)
      | none => ([], dict)

/-- Greedy longest-match LZW encoder initialized with single-symbol entries from `alphabet`. -/
@[expose]
def lzwEncode (alphabet : List α) : List α → List ℕ
  | [] => []
  | c :: cs => (lzwEncodeAux (alphabet.map fun a ↦ [a]) [c] cs).1

/-- Look up the dictionary phrase for a received LZW code `idx`, handling the `KwKwK` corner case
where `idx = dict.length` yields `prev ++ [prev.head]`. -/
@[expose]
def lzwDecodeEntry (dict : List (List α)) (prev : List α) (idx : ℕ) : Option (List α) :=
  if h : idx < dict.length then
    some dict[idx]
  else if idx = dict.length then
    match prev with
    | p :: _ => some (prev ++ [p])
    | [] => none
  else
    none

/-- Inner loop of LZW decoding, tracking the current dictionary `dict` and the previously decoded
phrase `prev`. -/
@[expose]
def lzwDecodeAux (dict : List (List α)) (prev : List α) : List ℕ → Option (List α)
  | [] => some prev
  | idx :: rest =>
    match lzwDecodeEntry dict prev idx with
    | none => none
    | some entry =>
      match entry with
      | [] => none
      | c :: _ =>
        match lzwDecodeAux (dict ++ [prev ++ [c]]) entry rest with
        | none => none
        | some tail => some (prev ++ tail)

/-- LZW decoder paired with `lzwEncode`, initialized with single-symbol entries from `alphabet`. -/
@[expose]
def lzwDecode (alphabet : List α) : List ℕ → Option (List α)
  | [] => some []
  | idx :: rest =>
    let dict := alphabet.map fun a ↦ [a]
    if h : idx < dict.length then
      lzwDecodeAux dict dict[idx] rest
    else
      none

private theorem idxOf?_eq_some_idxOf {β : Type*} [BEq β] [LawfulBEq β] {l : List β} {x : β}
    (hx : x ∈ l) : l.idxOf? x = some (l.idxOf x) := by
  induction l with
  | nil => simp at hx
  | cons a as ih =>
    by_cases hxa : a == x
    · have ha : a = x := beq_iff_eq.mp hxa
      subst ha
      simp [List.idxOf?, List.findIdx?_cons, List.idxOf_cons_self]
    · have hne : a ≠ x := fun h ↦ hxa (beq_iff_eq.mpr h)
      have hxs : x ∈ as := by
        rcases List.mem_cons.mp hx with rfl | h'
        · exact absurd rfl hne
        · exact h'
      have hne_beq : (a == x) = false := beq_eq_false_iff_ne.mpr hne
      have hrec := ih hxs
      simp only [List.idxOf?, List.findIdx?_cons, hne_beq, Bool.false_eq_true, ↓reduceIte,
        List.idxOf_cons_ne _ hne] at hrec ⊢
      rw [hrec]
      rfl

private theorem lzwEncodeAux_spec (dict : List (List α)) (buf rest : List α)
    (hbuf_ne : buf ≠ []) (hbuf_mem : buf ∈ dict)
    (hrest_mem : ∀ x ∈ rest, [x] ∈ dict) :
    ∃ idx more,
      (lzwEncodeAux dict buf rest).1 = idx :: more ∧
      ∃ (hlt : idx < dict.length),
        (∃ ext, dict[idx] = buf ++ ext) ∧
        lzwDecodeAux dict dict[idx] more = some (buf ++ rest) := by
  induction rest generalizing dict buf with
  | nil =>
    have hidx_lt : dict.idxOf buf < dict.length := List.idxOf_lt_length_of_mem hbuf_mem
    have hidx_some : dict.idxOf? buf = some (dict.idxOf buf) := idxOf?_eq_some_idxOf hbuf_mem
    refine ⟨dict.idxOf buf, [], ?_, hidx_lt, ⟨[], by simp [List.getElem_idxOf hidx_lt]⟩, ?_⟩
    · simp [lzwEncodeAux, hidx_some]
    · simp [lzwDecodeAux, List.getElem_idxOf hidx_lt]
  | cons c cs ih =>
    by_cases hmem : buf ++ [c] ∈ dict
    · have hne' : buf ++ [c] ≠ [] := by simp
      have hcs : ∀ x ∈ cs, [x] ∈ dict := fun x hx ↦ hrest_mem x (List.mem_cons_of_mem c hx)
      obtain ⟨idx, more, henc, hlt, ⟨ext, hdict⟩, hdec⟩ := ih dict (buf ++ [c]) hne' hmem hcs
      refine ⟨idx, more, ?_, hlt, ⟨c :: ext, ?_⟩, ?_⟩
      · simpa [lzwEncodeAux, hmem] using henc
      · simpa [List.append_assoc] using hdict
      · simpa [List.append_assoc] using hdec
    · have hidx_lt : dict.idxOf buf < dict.length := List.idxOf_lt_length_of_mem hbuf_mem
      have hidx_some : dict.idxOf? buf = some (dict.idxOf buf) := idxOf?_eq_some_idxOf hbuf_mem
      have hget : dict[dict.idxOf buf]'hidx_lt = buf := List.getElem_idxOf hidx_lt
      let dict' := dict ++ [buf ++ [c]]
      have hc_mem : [c] ∈ dict' :=
        List.mem_append_left _ (hrest_mem c List.mem_cons_self)
      have hcs' : ∀ x ∈ cs, [x] ∈ dict' := fun x hx ↦
        List.mem_append_left _ (hrest_mem x (List.mem_cons_of_mem c hx))
      obtain ⟨idx₁, more₁, henc₁, hlt₁, ⟨ext₁, hdict₁⟩, hdec₁⟩ :=
        ih dict' [c] (by simp) hc_mem hcs'
      refine ⟨dict.idxOf buf, idx₁ :: more₁, ?_, hidx_lt, ⟨[], by simp [hget]⟩, ?_⟩
      · simp [lzwEncodeAux, hmem, hidx_some, dict', henc₁]
      · rw [hget]
        unfold lzwDecodeAux
        have hentry : lzwDecodeEntry dict buf idx₁ = some dict'[idx₁] := by
          unfold lzwDecodeEntry
          by_cases h1 : idx₁ < dict.length
          · simp only [h1, ↓reduceDIte]
            congr 1
            exact (List.getElem_append_left h1).symm
          · have hlen' : dict'.length = dict.length + 1 := by simp [dict']
            have hEq : idx₁ = dict.length := by omega
            rw [dite_eq_right_iff.mpr (fun h ↦ absurd h h1),
              ite_eq_left_iff.mpr (fun h ↦ absurd hEq h)]
            have hdict_last : dict'[idx₁]'hlt₁ = buf ++ [c] := by
              have hge : dict.length ≤ idx₁ := by omega
              rw [List.getElem_append_right hge]
              simp [hEq]
            rcases hbuf : buf with _ | ⟨p, ps⟩
            · exact absurd hbuf hbuf_ne
            · have hp_eq : p = c := by
                have heq2 : (p :: ps) ++ [c] = [c] ++ ext₁ := by
                  rw [← hbuf]
                  exact hdict_last.symm.trans hdict₁
                have hhd := congrArg List.head? heq2
                simpa using hhd
              subst hp_eq
              rw [hdict_last, hbuf]
        rw [hentry]
        have hhd_eq : dict'[idx₁]'hlt₁ = c :: ext₁ := by simpa using hdict₁
        rw [hhd_eq]
        dsimp only
        have hdec₁' : lzwDecodeAux dict' (c :: ext₁) more₁ = some (c :: cs) := by
          simpa [hhd_eq] using hdec₁
        simp only [dict'] at hdec₁'
        rw [hdec₁']

/-- General lossless round-trip correctness of LZW compression (`main.tex:54`): decoding the LZW
encoding of any string whose characters belong to `alphabet` recovers the original string. -/
theorem lzwDecode_lzwEncode (alphabet s : List α) (hs : ∀ c ∈ s, c ∈ alphabet) :
    lzwDecode alphabet (lzwEncode alphabet s) = some s := by
  cases s with
  | nil => simp [lzwEncode, lzwDecode]
  | cons c cs =>
    let dict := alphabet.map fun a ↦ [a]
    have hc_mem : [c] ∈ dict := List.mem_map.mpr ⟨c, hs c List.mem_cons_self, rfl⟩
    have hcs_mem : ∀ x ∈ cs, [x] ∈ dict := fun x hx ↦
      List.mem_map.mpr ⟨x, hs x (List.mem_cons_of_mem c hx), rfl⟩
    obtain ⟨idx, more, henc, hlt, _, hdec⟩ :=
      lzwEncodeAux_spec dict [c] cs (by simp) hc_mem hcs_mem
    simp only [lzwEncode, dict] at henc ⊢
    rw [henc]
    simp only [lzwDecode, dict, hlt, ↓reduceDIte]
    simpa [dict] using hdec

private theorem lzwEncodeAux_of_distinct_digrams
    (alphabet : List α) (dict : List (List α)) (a : α) (cs : List α)
    (hinit : ∀ x ∈ alphabet, dict.idxOf? [x] = some (alphabet.idxOf x))
    (hdisj : ∀ p ∈ digrams (a :: cs), [p.1, p.2] ∉ dict)
    (hnodup : (digrams (a :: cs)).Nodup)
    (hmem_a : a ∈ alphabet) (hmem_cs : ∀ x ∈ cs, x ∈ alphabet) :
    (lzwEncodeAux dict [a] cs).1 = (a :: cs).map (fun x ↦ alphabet.idxOf x) := by
  induction cs generalizing dict a with
  | nil =>
    simp [lzwEncodeAux, hinit a hmem_a]
  | cons b bs ih =>
    have hab_mem : (a, b) ∈ digrams (a :: b :: bs) := by
      simp [digrams]
    have hab_not_in : [a, b] ∉ dict := hdisj (a, b) hab_mem
    have hnodup_split : (a, b) ∉ digrams (b :: bs) ∧ (digrams (b :: bs)).Nodup := by
      simpa [digrams] using hnodup
    have hinit' : ∀ x ∈ alphabet, (dict ++ [[a, b]]).idxOf? [x] = some (alphabet.idxOf x) := by
      intro x hx
      have hx_old := hinit x hx
      rw [List.idxOf?_eq_some_iff] at hx_old ⊢
      obtain ⟨hlt, hget, hmin⟩ := hx_old
      refine ⟨Nat.lt_trans hlt (by simp), ?_, fun j hj ↦ ?_⟩
      · rw [List.getElem_append_left hlt]
        exact hget
      · rw [List.getElem_append_left (Nat.lt_trans hj hlt)]
        exact hmin j hj
    have hdisj' : ∀ p ∈ digrams (b :: bs), [p.1, p.2] ∉ dict ++ [[a, b]] := by
      intro p hp
      rw [List.mem_append]
      push Not
      refine ⟨hdisj p (List.mem_cons_of_mem (a, b) hp), ?_⟩
      simp only [List.mem_singleton]
      intro heq
      have hp_eq : p = (a, b) := by
        cases p with
        | mk p1 p2 =>
          simp only [List.cons.injEq, and_true] at heq
          exact Prod.ext heq.1 heq.2
      exact hnodup_split.1 (hp_eq ▸ hp)
    have hrec := ih (dict ++ [[a, b]]) b hinit' hdisj' hnodup_split.2
      (hmem_cs b List.mem_cons_self) (fun x hx ↦ hmem_cs x (List.mem_cons_of_mem b hx))
    have hcons : [a] ++ [b] = [a, b] := rfl
    simp only [lzwEncodeAux, hcons, hab_not_in, ↓reduceIte, hinit a hmem_a]
    simpa using hrec

private theorem idxOf?_map_singleton (alphabet : List α) {x : α} (hx : x ∈ alphabet) :
    (alphabet.map fun a ↦ [a]).idxOf? [x] = some (alphabet.idxOf x) := by
  induction alphabet with
  | nil => simp at hx
  | cons a as ih =>
    by_cases hxa : a == x
    · have ha : a = x := beq_iff_eq.mp hxa
      subst ha
      simp [List.idxOf?, List.findIdx?_cons, List.idxOf_cons_self]
    · have hne : a ≠ x := fun h ↦ hxa (beq_iff_eq.mpr h)
      have hxs : x ∈ as := by
        rcases List.mem_cons.mp hx with rfl | h'
        · exact absurd rfl hne
        · exact h'
      have hne_beq : (a == x) = false := beq_eq_false_iff_ne.mpr hne
      have hne_s : ([a] == [x]) = false := by
        simp [beq_eq_false_iff_ne, hne]
      have hrec := ih hxs
      simp only [List.map_cons, List.idxOf?, List.findIdx?_cons, hne_s, Bool.false_eq_true,
        ↓reduceIte, List.idxOf_cons_ne _ hne] at hrec ⊢
      rw [hrec]
      rfl

/-- General LZW no-compression theorem: if `s` has pairwise distinct adjacent digrams and every
symbol of `s` lies in the initial alphabet `alphabet`, then LZW makes zero multi-character matches
and emits exactly the initial index of each character of `s`. -/
theorem lzwEncode_of_distinct_digrams (alphabet s : List α)
    (hs : ∀ c ∈ s, c ∈ alphabet) (hdig : (digrams s).Nodup) :
    lzwEncode alphabet s = s.map (fun c ↦ alphabet.idxOf c) := by
  cases s with
  | nil => rfl
  | cons a cs =>
    refine lzwEncodeAux_of_distinct_digrams alphabet (alphabet.map fun x ↦ [x]) a cs
      (fun x hx ↦ idxOf?_map_singleton alphabet hx) ?_ hdig
      (hs a List.mem_cons_self) (fun x hx ↦ hs x (List.mem_cons_of_mem a hx))
    intro p _ hmem
    obtain ⟨x, _, hx⟩ := List.mem_map.mp hmem
    have hlen := congrArg List.length hx
    simp at hlen

/-- Length of the LZW code stream on a distinct-digram string equals the input length. -/
theorem length_lzwEncode_of_distinct_digrams (alphabet s : List α)
    (hs : ∀ c ∈ s, c ∈ alphabet) (hdig : (digrams s).Nodup) :
    (lzwEncode alphabet s).length = s.length := by
  rw [lzwEncode_of_distinct_digrams alphabet s hs hdig, List.length_map]

end GenericLZW

section Section22Models

/-- Fixed initial dictionary of the 256 ASCII codes `0..255` (Section 2.2.1, `main.tex:57`). -/
@[expose]
def asciiAlphabet : List Char :=
  (List.range 256).map Char.ofNat

/-- LZW encoding with the fixed 256-entry ASCII initial dictionary (Section 2.2.1). -/
@[expose]
def lzwFixedEncode (s : List Char) : List ℕ :=
  lzwEncode asciiAlphabet s

/-- Variable-width bit count of the Section 2.2.1 LZW encoder (`main.tex:57`): starts at 9 bits
and widens from `k` to `k + 1` bits (emitting a `k`-bit sentinel `1...1`) whenever the next
assigned dictionary index reaches `2 ^ k - 1`. -/
@[expose]
def lzwVariableBitCountAux (width nextIdx : ℕ) : List ℕ → ℕ
  | [] => 0
  | _ :: rest =>
    if nextIdx + 1 < 2 ^ width - 1 then
      width + lzwVariableBitCountAux width (nextIdx + 1) rest
    else
      width + width + lzwVariableBitCountAux (width + 1) (nextIdx + 1) rest

/-- Output bit size for the Section 2.2.1 fixed-dictionary LZW algorithm (`main.tex:57-58`). -/
@[expose]
def lzwFixedBitSize (s : List Char) : ℕ :=
  lzwVariableBitCountAux 9 256 (lzwFixedEncode s)

private theorem lzwVariableBitCountAux_fixed (width nextIdx : ℕ) (codes : List ℕ)
    (hbound : nextIdx + codes.length < 2 ^ width - 1) :
    lzwVariableBitCountAux width nextIdx codes = width * codes.length := by
  induction codes generalizing nextIdx with
  | nil => simp [lzwVariableBitCountAux]
  | cons _ cs ih =>
    have hstep : nextIdx + 1 < 2 ^ width - 1 := by simp only [List.length_cons] at hbound; omega
    have hrest : nextIdx + 1 + cs.length < 2 ^ width - 1 := by
      simp only [List.length_cons] at hbound; omega
    simp only [lzwVariableBitCountAux, hstep, ↓reduceIte, List.length_cons]
    rw [ih (nextIdx + 1) hrest]
    linarith

private theorem toNat_ofNat_of_lt_256 {a : ℕ} (ha : a < 256) : (Char.ofNat a).toNat = a := by
  have hvalid : a.isValidChar := Or.inl (by omega)
  simp [Char.ofNat, hvalid, Char.toNat, Char.ofNatAux]

private theorem mem_asciiAlphabet_of_lt {c : Char} (hc : c.toNat < 256) :
    c ∈ asciiAlphabet := by
  unfold asciiAlphabet
  exact List.mem_map.mpr ⟨c.toNat, List.mem_range.mpr hc, Char.ofNat_toNat c⟩

private theorem asciiAlphabet_idxOf {c : Char} (hc : c.toNat < 256) :
    asciiAlphabet.idxOf c = c.toNat := by
  have hmem : c ∈ asciiAlphabet := mem_asciiAlphabet_of_lt hc
  have hopt : asciiAlphabet.idxOf? c = some c.toNat := by
    rw [List.idxOf?_eq_some_iff]
    refine ⟨by simp [asciiAlphabet, hc], ?_, fun j hj ↦ ?_⟩
    · simp [asciiAlphabet, Char.ofNat_toNat]
    · simp only [asciiAlphabet, List.getElem_map, List.getElem_range]
      intro hEq
      have hval := congrArg Char.toNat hEq
      rw [toNat_ofNat_of_lt_256 (by omega)] at hval
      omega
  have h2 := idxOf?_eq_some_idxOf hmem
  rw [hopt] at h2
  exact (Option.some.inj h2).symm

/-- General expansion theorem for Section 2.2.1: any nonempty ASCII string of length `< 255`
with pairwise distinct adjacent digrams is strictly expanded from `8 * s.length` bits to
`9 * s.length` bits by fixed-dictionary LZW (`main.tex:54-58`). -/
theorem lzwFixed_no_compression (s : List Char)
    (hne : s ≠ []) (hlen : s.length < 255)
    (hascii : ∀ c ∈ s, c.toNat < 256) (hdig : (digrams s).Nodup) :
    lzwFixedBitSize s = 9 * s.length ∧ 8 * s.length < lzwFixedBitSize s := by
  have hlen_codes : (lzwFixedEncode s).length = s.length :=
    length_lzwEncode_of_distinct_digrams asciiAlphabet s
      (fun c hc ↦ mem_asciiAlphabet_of_lt (hascii c hc)) hdig
  have hbits : lzwFixedBitSize s = 9 * s.length := by
    unfold lzwFixedBitSize
    rw [lzwVariableBitCountAux_fixed 9 256 (lzwFixedEncode s) (by omega), hlen_codes]
  have hpos : 0 < s.length := List.length_pos_iff.mpr hne
  exact ⟨hbits, by omega⟩

/-- Deduplicate a list preserving the order of first appearance (matching Table 2,
`main.tex:98-107`). -/
@[expose]
def dedupFirst {α : Type*} [DecidableEq α] (s : List α) : List α :=
  s.foldl (fun acc x ↦ if x ∈ acc then acc else acc ++ [x]) []

private theorem dedupFirst_aux_spec {α : Type*} [DecidableEq α] (init rest : List α)
    (hinit : init.Nodup) :
    let res := rest.foldl (fun acc x ↦ if x ∈ acc then acc else acc ++ [x]) init
    res.Nodup ∧ ∀ x, x ∈ res ↔ x ∈ init ∨ x ∈ rest := by
  induction rest generalizing init with
  | nil =>
    simp [hinit]
  | cons c cs ih =>
    dsimp only [List.foldl_cons]
    by_cases hc : c ∈ init
    · simp only [hc, ↓reduceIte]
      have ⟨hnd, hmem⟩ := ih init hinit
      refine ⟨hnd, fun x ↦ ?_⟩
      rw [hmem x]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem c h)
      · rintro (h | h)
        · exact Or.inl h
        · rcases List.mem_cons.mp h with rfl | h'
          · exact Or.inl hc
          · exact Or.inr h'
    · simp only [hc, ↓reduceIte]
      have hnd' : (init ++ [c]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hinit, List.nodup_singleton c, fun a ha b hb ↦ by
          simp only [List.mem_singleton] at hb
          subst hb
          exact fun h ↦ hc (h ▸ ha)⟩
      have ⟨hnd, hmem⟩ := ih (init ++ [c]) hnd'
      refine ⟨hnd, fun x ↦ ?_⟩
      rw [hmem x]
      simp only [List.mem_append, List.mem_cons]
      tauto

/-- `dedupFirst s` has no duplicates. -/
theorem dedupFirst_nodup {α : Type*} [DecidableEq α] (s : List α) : (dedupFirst s).Nodup :=
  (dedupFirst_aux_spec [] s List.nodup_nil).1

/-- `x ∈ dedupFirst s` iff `x ∈ s`. -/
theorem mem_dedupFirst {α : Type*} [DecidableEq α] {s : List α} {x : α} :
    x ∈ dedupFirst s ↔ x ∈ s := by
  simpa [dedupFirst] using (dedupFirst_aux_spec [] s List.nodup_nil).2 x

/-- 1-indexed LZW encoding with shared initial dictionary `dedupFirst s` (Section 2.2.2,
`main.tex:90-107`). -/
@[expose]
def lzwSharedEncode (s : List Char) : List ℕ :=
  (lzwEncode (dedupFirst s) s).map (· + 1)

/-- Output bit size for the Section 2.2.2 shared-dictionary LZW algorithm (`main.tex:95`):
8 bits per initial-dictionary character plus 8 bits per output code. -/
@[expose]
def lzwSharedBitSize (s : List Char) : ℕ :=
  8 * ((dedupFirst s).length + (lzwSharedEncode s).length)

/-- General expansion theorem for Section 2.2.2: any nonempty message with pairwise distinct
adjacent digrams has shared-dictionary LZW output size `8 * ((dedupFirst s).length + s.length)`,
strictly larger than the original `8 * s.length` bits (`main.tex:92-95`). -/
theorem lzwShared_no_compression (s : List Char)
    (hne : s ≠ []) (hdig : (digrams s).Nodup) :
    lzwSharedBitSize s = 8 * ((dedupFirst s).length + s.length) ∧
    8 * s.length < lzwSharedBitSize s := by
  have hlen_codes : (lzwSharedEncode s).length = s.length := by
    unfold lzwSharedEncode
    rw [List.length_map]
    exact length_lzwEncode_of_distinct_digrams (dedupFirst s) s
      (fun _ hx ↦ mem_dedupFirst.mpr hx) hdig
  have hbits : lzwSharedBitSize s = 8 * ((dedupFirst s).length + s.length) := by
    unfold lzwSharedBitSize
    rw [hlen_codes]
  obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hdict_pos : 0 < (dedupFirst (c :: cs)).length :=
    List.length_pos_iff.mpr (List.ne_nil_of_mem (mem_dedupFirst.mpr List.mem_cons_self))
  exact ⟨hbits, by omega⟩

end Section22Models

section BenchmarkVerification

/-- The 35-character benchmark secret message from Section 2.2 and Section 3.3.2
(`main.tex:57, 309`). -/
@[expose]
def secretMessage1 : List Char :=
  "underlying physiological mechanisms".toList

/-- `secretMessage1` has 35 characters (`280` ASCII bits; Table 3, `main.tex:118`). -/
theorem secretMessage1_length : secretMessage1.length = 35 := by
  decide

/-- Every character of `secretMessage1` is an 8-bit ASCII character (`c.toNat < 256`). -/
theorem secretMessage1_ascii : ∀ c ∈ secretMessage1, c.toNat < 256 := by
  have hall : secretMessage1.all (fun c ↦ decide (c.toNat < 256)) = true := by decide
  intro c hc
  exact of_decide_eq_true (List.all_eq_true.mp hall c hc)

/-- All 34 adjacent digrams of `secretMessage1` are pairwise distinct. -/
theorem secretMessage1_digrams_nodup : (digrams secretMessage1).Nodup := by
  decide

/-- Exact verification of Table 1 (`main.tex:60-88`): fixed-dictionary LZW emits the exact 35
ASCII code points `[117, 110, 100, ..., 115]`. -/
theorem table1_lzwFixed_codes :
    lzwFixedEncode secretMessage1 =
      [117, 110, 100, 101, 114, 108, 121, 105, 110, 103, 32,
       112, 104, 121, 115, 105, 111, 108, 111, 103, 105, 99, 97, 108, 32,
       109, 101, 99, 104, 97, 110, 105, 115, 109, 115] := by
  unfold lzwFixedEncode
  rw [lzwEncode_of_distinct_digrams asciiAlphabet secretMessage1
    (fun c hc ↦ mem_asciiAlphabet_of_lt (secretMessage1_ascii c hc))
    secretMessage1_digrams_nodup]
  have hmap : secretMessage1.map (fun c ↦ asciiAlphabet.idxOf c) =
      secretMessage1.map Char.toNat :=
    List.map_congr_left fun c hc ↦ asciiAlphabet_idxOf (secretMessage1_ascii c hc)
  rw [hmap]
  decide

/-- Exact verification of Section 2.2.1 (`main.tex:58`): fixed-dictionary LZW produces 315 bits,
strictly exceeding the 280-bit original message. -/
theorem table1_lzwFixed_bitSize :
    lzwFixedBitSize secretMessage1 = 315 ∧
    8 * secretMessage1.length < lzwFixedBitSize secretMessage1 := by
  have h := lzwFixed_no_compression secretMessage1 (by decide) (by decide) secretMessage1_ascii
    secretMessage1_digrams_nodup
  rw [secretMessage1_length] at h
  exact h

/-- Exact verification of Table 2 (`main.tex:98-107`): the shared initial dictionary consists of
the 17 distinct characters of `secretMessage1` in order of first appearance. -/
theorem table2_initialDict :
    dedupFirst secretMessage1 =
      ['u', 'n', 'd', 'e', 'r', 'l', 'y', 'i', 'g', ' ', 'p', 'h', 's', 'o', 'c', 'a', 'm'] := by
  decide

/-- Exact verification of Section 2.2.2 (`main.tex:93`): shared-dictionary LZW emits the exact
35 1-indexed codes `[1, 2, 3, ..., 13]`. -/
theorem table2_lzwShared_codes :
    lzwSharedEncode secretMessage1 =
      [1, 2, 3, 4, 5, 6, 7, 8, 2, 9, 10, 11, 12, 7, 13, 8, 14, 6,
       14, 9, 8, 15, 16, 6, 10, 17, 4, 15, 12, 16, 2, 8, 13, 17, 13] := by
  unfold lzwSharedEncode
  rw [lzwEncode_of_distinct_digrams (dedupFirst secretMessage1) secretMessage1
    (fun _ hx ↦ mem_dedupFirst.mpr hx) secretMessage1_digrams_nodup]
  decide

/-- Exact verification of Section 2.2.2 (`main.tex:95`): shared-dictionary LZW produces
`(17 + 35) * 8 = 416` bits, strictly exceeding the 280-bit original message. -/
theorem table2_lzwShared_bitSize :
    lzwSharedBitSize secretMessage1 = 416 ∧
    8 * secretMessage1.length < lzwSharedBitSize secretMessage1 := by
  have h := lzwShared_no_compression secretMessage1 (by decide) secretMessage1_digrams_nodup
  have hdict : (dedupFirst secretMessage1).length = 17 := by
    rw [table2_initialDict]
    rfl
  rw [hdict, secretMessage1_length] at h
  exact h

/-- Verification of Table 3 (`main.tex:113-123`): both formalized LZW implementations expand the
280-bit message (`280 < 315` and `280 < 416`, matching Table 3 alongside the empirical 352-bit
Unix `compress` output). -/
theorem table3_lzw_expansion :
    8 * secretMessage1.length = 280 ∧
    lzwFixedBitSize secretMessage1 = 315 ∧
    lzwSharedBitSize secretMessage1 = 416 ∧
    8 * secretMessage1.length < lzwFixedBitSize secretMessage1 ∧
    8 * secretMessage1.length < lzwSharedBitSize secretMessage1 := by
  refine ⟨by rw [secretMessage1_length], table1_lzwFixed_bitSize.1, table2_lzwShared_bitSize.1,
    table1_lzwFixed_bitSize.2, table2_lzwShared_bitSize.2⟩

end BenchmarkVerification

end Papers.arxiv_2004_00948
