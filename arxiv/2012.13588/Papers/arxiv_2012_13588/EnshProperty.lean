module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lu Liu, "The combinatorial equivalence of a
   computability theoretic question", arXiv:2012.13588, https://arxiv.org/abs/2012.13588.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2012_13588.VariableWord

/-!
# The Sectionally Homogeneous $\mathrm{Ensh}_k^d$ Property and Monotonicity

This module formalizes the finite combinatorial property $\mathrm{Ensh}_k^d(n_0 \cdots n_{r-1})$
and its infinite counterpart $\mathrm{Ensh}_k^d$ on $\omega$-sequences of positive integers,
together with decidability and monotonicity under subsequences, coordinate dominance, and
alphabet/color enlargement, all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_13588.sectionTotal`, `Papers.arxiv_2012_13588.sectionOffset`,
  `Papers.arxiv_2012_13588.sectionInterval`: total length $N = \sum_{s < r} n_s$, partial
  sums, and section intervals $N_s$.
* `Papers.arxiv_2012_13588.CubeColoring`, `Papers.arxiv_2012_13588.IsSectionallyHomogeneous`,
  `Papers.arxiv_2012_13588.EnshFin`, `Papers.arxiv_2012_13588.Ensh`: sectionally
  homogeneous colorings and the finite and infinite $\mathrm{Ensh}_k^d$ properties.
* `Papers.arxiv_2012_13588.IsSubseq`: subsequence relation on lists.
* `Papers.arxiv_2012_13588.enshFin_of_isSubseq`, `Papers.arxiv_2012_13588.enshFin_of_le`,
  `Papers.arxiv_2012_13588.enshFin_of_le_alphabet_color`: monotonicity properties.

## Source correspondence

* Section 3, Definition 3.0: `sectionInterval`,
  `IsSectionallyHomogeneous`, `EnshFin`, `Ensh`.
* Section 3, Proposition 3.1: `enshFin_of_isSubseq`, `enshFin_of_le`.
* Section 3, Proposition (lines 663–673): `enshFin_of_le_alphabet_color`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_13588

/-! ### Sections of finite length sequences -/

/-- Total length $N = \sum_{s < r} n_s$ of a finite sequence `seq : List ℕ`. -/
def sectionTotal (seq : List ℕ) : ℕ := seq.sum

theorem sectionTotal_def (seq : List ℕ) : sectionTotal seq = seq.sum := by rfl

@[simp] theorem sectionTotal_nil : sectionTotal [] = 0 := by simp [sectionTotal]

@[simp] theorem sectionTotal_cons (n : ℕ) (seq : List ℕ) :
    sectionTotal (n :: seq) = n + sectionTotal seq := by simp [sectionTotal]

/-- Starting index $n_0 + \dots + n_{s - 1}$ of section $s$ in `seq`. -/
def sectionOffset (seq : List ℕ) (s : ℕ) : ℕ := (seq.take s).sum

theorem sectionOffset_def (seq : List ℕ) (s : ℕ) :
    sectionOffset seq s = (seq.take s).sum := by rfl

@[simp] theorem sectionOffset_zero (seq : List ℕ) : sectionOffset seq 0 = 0 := by
  simp [sectionOffset]

@[simp] theorem sectionOffset_cons_succ (n : ℕ) (seq : List ℕ) (s : ℕ) :
    sectionOffset (n :: seq) (s + 1) = n + sectionOffset seq s := by
  simp [sectionOffset]

@[simp] theorem sectionOffset_nil (s : ℕ) : sectionOffset [] s = 0 := by
  simp [sectionOffset]

theorem sectionOffset_one_cons (n : ℕ) (seq : List ℕ) :
    sectionOffset (n :: seq) 1 = n := by
  simp [sectionOffset]

theorem sectionTotal_singleton (n : ℕ) : sectionTotal [n] = n := by
  simp [sectionTotal]

theorem sectionOffset_le_sectionTotal (seq : List ℕ) (s : ℕ) :
    sectionOffset seq s ≤ sectionTotal seq := by
  rw [sectionOffset_def, sectionTotal_def]
  calc (seq.take s).sum ≤ (seq.take s).sum + (seq.drop s).sum := Nat.le_add_right _ _
    _ = seq.sum := by rw [← List.sum_append, List.take_append_drop]

theorem sectionOffset_succ_of_lt (seq : List ℕ) {s : ℕ} (hs : s < seq.length) :
    sectionOffset seq (s + 1) = sectionOffset seq s + seq[s] := by
  rw [sectionOffset_def, sectionOffset_def, List.take_add_one, List.getElem?_eq_getElem hs,
    Option.toList_some, List.sum_append, List.sum_singleton]

theorem sectionOffset_le_of_le (seq : List ℕ) {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    sectionOffset seq s₁ ≤ sectionOffset seq s₂ := by
  rw [sectionOffset_def, sectionOffset_def]
  have htake : (seq.take s₂).take s₁ = seq.take s₁ := by
    rw [List.take_take, min_eq_left h]
  rw [← htake]
  calc ((seq.take s₂).take s₁).sum
      ≤ ((seq.take s₂).take s₁).sum + ((seq.take s₂).drop s₁).sum := Nat.le_add_right _ _
    _ = (seq.take s₂).sum := by rw [← List.sum_append, List.take_append_drop]

theorem sectionTotal_replicate (r n : ℕ) : sectionTotal (List.replicate r n) = r * n := by
  rw [sectionTotal_def, List.sum_replicate]; simp

theorem sectionOffset_replicate {r n s : ℕ} (hs : s ≤ r) :
    sectionOffset (List.replicate r n) s = s * n := by
  rw [sectionOffset_def, List.take_replicate, min_eq_left hs, List.sum_replicate]; simp

/-- The $s$-th coordinate section interval
$N_s = \{n_0 + \dots + n_{s - 1}, \dots, n_0 + \dots + n_s - 1\}$. -/
def sectionInterval (seq : List ℕ) (s : ℕ) : Finset ℕ :=
  Finset.Ico (sectionOffset seq s) (sectionOffset seq (s + 1))

theorem sectionInterval_def (seq : List ℕ) (s : ℕ) :
    sectionInterval seq s = Finset.Ico (sectionOffset seq s) (sectionOffset seq (s + 1)) := by rfl

@[simp] theorem mem_sectionInterval {seq : List ℕ} {s t : ℕ} :
    t ∈ sectionInterval seq s ↔ sectionOffset seq s ≤ t ∧ t < sectionOffset seq (s + 1) :=
  Finset.mem_Ico

theorem sectionInterval_card (seq : List ℕ) {s : ℕ} (hs : s < seq.length) :
    (sectionInterval seq s).card = seq[s] := by
  rw [sectionInterval_def, Nat.card_Ico, sectionOffset_succ_of_lt seq hs, Nat.add_sub_cancel_left]

theorem sectionInterval_disjoint {seq : List ℕ} {s₁ s₂ : ℕ} (hne : s₁ ≠ s₂) :
    Disjoint (sectionInterval seq s₁) (sectionInterval seq s₂) := by
  wlog hlt : s₁ < s₂
  · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  rw [Finset.disjoint_left]
  intro t ht₁ ht₂
  rw [mem_sectionInterval] at ht₁ ht₂
  exact (ht₁.2.trans_le ((sectionOffset_le_of_le seq (Nat.succ_le_of_lt hlt)).trans ht₂.1)).false

theorem sectionInterval_subset_range (seq : List ℕ) (s : ℕ) :
    sectionInterval seq s ⊆ Finset.range (sectionTotal seq) := by
  intro t ht
  rw [mem_sectionInterval] at ht
  rw [Finset.mem_range]
  exact ht.2.trans_le (sectionOffset_le_sectionTotal seq (s + 1))

theorem mem_range_sectionTotal_iff_exists {seq : List ℕ} {t : ℕ} :
    t < sectionTotal seq ↔ ∃ s < seq.length, t ∈ sectionInterval seq s := by
  induction seq generalizing t with
  | nil => simp [sectionTotal]
  | cons n seq ih =>
    constructor
    · intro ht
      by_cases htn : t < n
      · refine ⟨0, Nat.succ_pos _, mem_sectionInterval.mpr ?_⟩
        simp [htn, sectionOffset_succ_of_lt]
      · have hlt : t - n < sectionTotal seq := by
          simp only [sectionTotal_cons] at ht; omega
        obtain ⟨s, hs, hmem⟩ := ih.mp hlt
        refine ⟨s + 1, Nat.succ_lt_succ hs, mem_sectionInterval.mpr ?_⟩
        rw [mem_sectionInterval] at hmem
        simp only [sectionOffset_cons_succ]
        omega
    · rintro ⟨s, hs, hmem⟩
      exact Finset.mem_range.mp (sectionInterval_subset_range _ s hmem)

/-! ### Sectionally homogeneous colorings and $\mathrm{Ensh}_k^d$ -/

/-- A `k`-coloring of fixed-length vectors `Fin N → Fin d` over alphabet `Fin d`. -/
abbrev CubeColoring (d k N : ℕ) : Type := (Fin N → Fin d) → Fin k

/-- Set of first-occurrence indices of occurring variables in a finite variable word `v`. -/
def firstOccSetFin {d : ℕ} (v : FinVarWord d) : Finset ℕ :=
  (occurringVarsFin v).image (firstOccFin v)

theorem firstOccSetFin_def {d : ℕ} (v : FinVarWord d) :
    firstOccSetFin v = (occurringVarsFin v).image (firstOccFin v) := by rfl

@[simp] theorem mem_firstOccSetFin {d : ℕ} {v : FinVarWord d} {t : ℕ} :
    t ∈ firstOccSetFin v ↔ ∃ m, varOccursFin v m ∧ firstOccFin v m = t := by
  simp [firstOccSetFin]

theorem card_firstOccSetFin {d : ℕ} (v : FinVarWord d) :
    (firstOccSetFin v).card = (occurringVarsFin v).card := by
  rw [firstOccSetFin_def, Finset.card_image_of_injOn]
  intro m₁ hm₁ m₂ hm₂ h
  exact firstOccFin_injOn v (mem_occurringVarsFin.mp hm₁) (mem_occurringVarsFin.mp hm₂) h

/-- Evaluation of a `FinVarWord d` of length `N` at `a : Fin n → Fin d`, producing a fixed-length
tuple `Fin N → Fin d`. When `IsNVarWord d n v`, this agrees coordinatewise with `evalFin v`. -/
def evalFinToCube {d n N : ℕ} (hd : 0 < d) (v : FinVarWord d) (a : Fin n → Fin d) :
    Fin N → Fin d :=
  fun i => (evalFin v (List.ofFn a))[i.val]?.getD ⟨0, hd⟩

theorem evalFinToCube_def {d n N : ℕ} (hd : 0 < d) (v : FinVarWord d) (a : Fin n → Fin d)
    (i : Fin N) :
    evalFinToCube hd v a i = (evalFin v (List.ofFn a))[i.val]?.getD ⟨0, hd⟩ := by rfl

theorem evalFinToCube_eq_getElem {d n N : ℕ} (hd : 0 < d) {v : FinVarWord d}
    (hvlen : v.length = N) (hN : IsNVarWord d n v) (a : Fin n → Fin d) (i : Fin N) :
    evalFinToCube hd v a i =
      (evalFin v (List.ofFn a))[i.val]'(by
        rw [hN.length_evalFin (by simp), hvlen]; exact i.isLt) := by
  rw [evalFinToCube_def, List.getElem?_eq_getElem, Option.getD_some]

theorem evalFinToCube_of_inl {d n N : ℕ} (hd : 0 < d) {v : FinVarWord d}
    (hvlen : v.length = N) (hN : IsNVarWord d n v) (a : Fin n → Fin d) (i : Fin N)
    {c : Fin d} (hvt : v[i.val]'(hvlen ▸ i.isLt) = Sum.inl c) :
    evalFinToCube hd v a i = c := by
  rw [evalFinToCube_eq_getElem hd hvlen hN]
  exact hN.getElem_evalFin_of_inl (by simp) (hvlen ▸ i.isLt) hvt

theorem evalFinToCube_of_inr_range {d n N : ℕ} (hd : 0 < d) {v : FinVarWord d}
    (hvlen : v.length = N) (hN : IsNVarWord d n v)
    (hrange : occurringVarsFin v = Finset.range n) (a : Fin n → Fin d) (i : Fin N)
    {m : ℕ} (hvt : v[i.val]'(hvlen ▸ i.isLt) = Sum.inr m) :
    evalFinToCube hd v a i = a ⟨m, by
      have hm : m ∈ occurringVarsFin v :=
        mem_occurringVarsFin.mpr (varOccursFin_intro (hvlen ▸ i.isLt) hvt)
      rwa [hrange, Finset.mem_range] at hm⟩ := by
  rw [evalFinToCube_eq_getElem hd hvlen hN, hN.getElem_evalFin_of_inr_range hrange (by simp)
    (hvlen ▸ i.isLt) hvt]
  simp [List.getElem_ofFn]

/-- Evaluation of an `n`-variable word `v : FinVarWord d` of length `N` at `a : Fin n → Fin d`,
producing a fixed-length tuple `Fin N → Fin d`. -/
def evalFinNVarToCube {d n N : ℕ} {v : FinVarWord d}
    (hvlen : v.length = N) (hN : IsNVarWord d n v) (a : Fin n → Fin d) :
    Fin N → Fin d :=
  fun i => (evalFin v (List.ofFn a))[i.val]'(by
    rw [hN.length_evalFin (by simp), hvlen]; exact i.isLt)

theorem evalFinNVarToCube_def {d n N : ℕ} {v : FinVarWord d}
    (hvlen : v.length = N) (hN : IsNVarWord d n v) (a : Fin n → Fin d) (i : Fin N) :
    evalFinNVarToCube hvlen hN a i =
      (evalFin v (List.ofFn a))[i.val]'(by
        rw [hN.length_evalFin (by simp), hvlen]; exact i.isLt) := by rfl

theorem evalFinNVarToCube_eq_evalFinToCube {d n N : ℕ} (hd : 0 < d) {v : FinVarWord d}
    (hvlen : v.length = N) (hN : IsNVarWord d n v) (a : Fin n → Fin d) :
    evalFinNVarToCube hvlen hN a = evalFinToCube hd v a := by
  funext i
  exact (evalFinToCube_eq_getElem hd hvlen hN a i).symm

/-- A coloring `f : CubeColoring d k (sectionTotal seq)` has `seq` *sectionally homogeneous* if
there exists a section index `s < seq.length` and a `seq[s]`-variable word `v` over `d` of length
`sectionTotal seq` whose first-occurrence set equals `sectionInterval seq s` and which is
monochromatic for `f`. -/
def IsSectionallyHomogeneous {d k : ℕ} (seq : List ℕ)
    (f : CubeColoring d k (sectionTotal seq)) : Prop :=
  ∃ (s : ℕ) (hs : s < seq.length) (v : FinVarWord d)
    (hvlen : v.length = sectionTotal seq) (hN : IsNVarWord d seq[s] v),
    firstOccSetFin v = sectionInterval seq s ∧
    ∀ a b : Fin seq[s] → Fin d,
      f (evalFinNVarToCube hvlen hN a) = f (evalFinNVarToCube hvlen hN b)

theorem isSectionallyHomogeneous_def {d k : ℕ} (seq : List ℕ)
    (f : CubeColoring d k (sectionTotal seq)) :
    IsSectionallyHomogeneous seq f ↔
      ∃ (s : ℕ) (hs : s < seq.length) (v : FinVarWord d)
        (hvlen : v.length = sectionTotal seq) (hN : IsNVarWord d seq[s] v),
        firstOccSetFin v = sectionInterval seq s ∧
        ∀ a b : Fin seq[s] → Fin d,
          f (evalFinNVarToCube hvlen hN a) = f (evalFinNVarToCube hvlen hN b) := by rfl

@[simp] theorem not_isSectionallyHomogeneous_nil {d k : ℕ}
    (f : CubeColoring d k (sectionTotal [])) :
    ¬ IsSectionallyHomogeneous [] f := by
  rintro ⟨s, hs, _⟩; simp at hs

/-- When `0 < d`, `IsSectionallyHomogeneous` is equivalent to the `evalFinToCube hd` formulation.
-/
theorem isSectionallyHomogeneous_iff_evalFinToCube {d k : ℕ} (hd : 0 < d) (seq : List ℕ)
    (f : CubeColoring d k (sectionTotal seq)) :
    IsSectionallyHomogeneous seq f ↔
      ∃ (s : ℕ) (_ : s < seq.length) (v : FinVarWord d),
        v.length = sectionTotal seq ∧
        IsNVarWord d seq[s] v ∧
        firstOccSetFin v = sectionInterval seq s ∧
        ∀ a b : Fin seq[s] → Fin d, f (evalFinToCube hd v a) = f (evalFinToCube hd v b) := by
  rw [isSectionallyHomogeneous_def]
  constructor
  · rintro ⟨s, hs, v, hvlen, hN, hfirst, hmono⟩
    refine ⟨s, hs, v, hvlen, hN, hfirst, fun a b => ?_⟩
    simpa [evalFinNVarToCube_eq_evalFinToCube hd hvlen hN] using hmono a b
  · rintro ⟨s, hs, v, hvlen, hN, hfirst, hmono⟩
    refine ⟨s, hs, v, hvlen, hN, hfirst, fun a b => ?_⟩
    simpa [evalFinNVarToCube_eq_evalFinToCube hd hvlen hN] using hmono a b

/-- Over the empty alphabet `d = 0`, every nonempty sequence `seq` is sectionally homogeneous for
every coloring `f`. -/
theorem isSectionallyHomogeneous_zero_alphabet {k : ℕ} {seq : List ℕ} (hne : seq ≠ [])
    (f : CubeColoring 0 k (sectionTotal seq)) :
    IsSectionallyHomogeneous seq f := by
  classical
  have hsum_zero : ∀ {l : List ℕ}, (∀ x ∈ l, x = 0) → l.sum = 0 := by
    intro l hl
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp [hl x List.mem_cons_self, ih fun y hy => hl y (List.mem_cons_of_mem _ hy)]
  by_cases hall : ∀ s (hs : s < seq.length), seq[s] = 0
  · have hs0 : 0 < seq.length := List.length_pos_iff.mpr hne
    have htot0 : sectionTotal seq = 0 := by
      rw [sectionTotal_def]
      refine hsum_zero fun x hx => ?_
      obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp hx
      exact hall s hs
    have h0 : seq[0] = 0 := hall 0 hs0
    have hvlen : ([] : FinVarWord 0).length = sectionTotal seq := by simp [htot0]
    have hN : IsNVarWord 0 seq[0] ([] : FinVarWord 0) :=
      isNVarWord_intro (by simp [h0]) isVarOrderedFin_nil
    refine ⟨0, hs0, [], hvlen, hN, ?_, fun a b =>
      congrArg f (funext fun i => Fin.elim0 (i.cast htot0))⟩
    ext t
    simp [sectionInterval_def, sectionOffset_succ_of_lt seq hs0, h0]
  · push Not at hall
    have hex : ∃ s, ∃ hs : s < seq.length, 0 < seq[s] := by
      obtain ⟨s, hs, h0⟩ := hall
      exact ⟨s, hs, Nat.pos_of_ne_zero h0⟩
    let s : ℕ := Nat.find hex
    have hs_spec := Nat.find_spec hex
    have hs : s < seq.length := hs_spec.1
    have hs_pos : 0 < seq[s] := hs_spec.2
    have hoff0 : sectionOffset seq s = 0 := by
      rw [sectionOffset_def]
      refine hsum_zero fun x hx => ?_
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
      have hj_s : j < s := by simp only [List.length_take] at hj; omega
      have hj_len : j < seq.length := hj_s.trans hs
      have hmin := Nat.find_min hex hj_s
      rw [List.getElem_take]
      by_contra hne0
      exact hmin ⟨hj_len, Nat.pos_of_ne_zero hne0⟩
    have hle_tot : seq[s] ≤ sectionTotal seq := by
      have h := sectionOffset_le_sectionTotal seq (s + 1)
      rw [sectionOffset_succ_of_lt seq hs, hoff0, Nat.zero_add] at h
      exact h
    let v : FinVarWord 0 :=
      (List.range seq[s]).map Sum.inr ++ List.replicate (sectionTotal seq - seq[s]) (Sum.inr 0)
    have hvlen : v.length = sectionTotal seq := by simp [v]; omega
    have hv_occ : ∀ m, varOccursFin v m ↔ m < seq[s] := fun m => by
      simp only [varOccursFin_iff_mem, v, List.mem_append, List.mem_map, List.mem_range,
        List.mem_replicate, Sum.inr.injEq, exists_eq_right]
      exact ⟨fun h => by rcases h with hm | ⟨_, rfl⟩ <;> omega, Or.inl⟩
    have hvrange : occurringVarsFin v = Finset.range seq[s] := by
      ext m; rw [mem_occurringVarsFin, hv_occ, Finset.mem_range]
    have hfirst_m : ∀ m (hm : m < seq[s]), firstOccFin v m = m := fun m hm => by
      have hmv : v[m]'(by rw [hvlen]; omega) = Sum.inr m := by
        rw [List.getElem_append_left (by simp [hm])]; simp
      refine le_antisymm
        (firstOccFin_le_of_mem_varPosFin (varPosFin_intro (by rw [hvlen]; omega) hmv)) ?_
      by_cases hlt : firstOccFin v m < seq[s]
      · have hf := firstOccFin_mem_varPosFin ((hv_occ m).mpr hm)
        have hfget := varPosFin_getElem hf
        rw [List.getElem_append_left (by simp [hlt])] at hfget
        simp only [List.getElem_map, List.getElem_range, Sum.inr.injEq] at hfget
        omega
      · omega
    have hvord : IsVarOrderedFin v := isVarOrderedFin_intro fun m₁ m₂ h₁ h₂ hlt => by
      rw [hfirst_m m₁ ((hv_occ m₁).mp h₁), hfirst_m m₂ ((hv_occ m₂).mp h₂)]; exact hlt
    have hN : IsNVarWord 0 seq[s] v :=
      isNVarWord_intro (by rw [hvrange, Finset.card_range]) hvord
    have hfirst : firstOccSetFin v = sectionInterval seq s := by
      ext t; simp only [mem_firstOccSetFin, hv_occ, mem_sectionInterval,
        sectionOffset_succ_of_lt seq hs, hoff0, Nat.zero_add]
      exact ⟨fun ⟨m, hm, ht⟩ => by rw [← ht, hfirst_m m hm]; exact ⟨Nat.zero_le _, hm⟩,
        fun ⟨_, ht⟩ => ⟨t, ht, hfirst_m t ht⟩⟩
    exact ⟨s, hs, v, hvlen, hN, hfirst, fun a _ => Fin.elim0 (a ⟨0, hs_pos⟩)⟩

/-- Canonical normal form of `IsSectionallyHomogeneous` over a positive alphabet (`0 < d`),
normalizing occurring variable indices to `Finset.range seq[s]`. -/
def isSectionallyHomogeneousCanon {d k : ℕ} (hd : 0 < d) (seq : List ℕ)
    (f : CubeColoring d k (sectionTotal seq)) : Prop :=
  ∃ (s : ℕ) (_ : s < seq.length) (v : FinVarWord d),
    v.length = sectionTotal seq ∧
    occurringVarsFin v = Finset.range seq[s] ∧
    IsVarOrderedFin v ∧
    firstOccSetFin v = sectionInterval seq s ∧
    ∀ a b : Fin seq[s] → Fin d, f (evalFinToCube hd v a) = f (evalFinToCube hd v b)

theorem isSectionallyHomogeneous_iff_canon {d k : ℕ} (hd : 0 < d) (seq : List ℕ)
    (f : CubeColoring d k (sectionTotal seq)) :
    IsSectionallyHomogeneous seq f ↔ isSectionallyHomogeneousCanon hd seq f := by
  rw [isSectionallyHomogeneous_iff_evalFinToCube hd]
  constructor
  · rintro ⟨s, hs, v, hvlen, hN, hfirst, hmono⟩
    have hcard : (occurringVarsFin v).card = seq[s] := hN.card
    have hord : IsVarOrderedFin v := hN.isVarOrderedFin
    let v' : FinVarWord d := v.map fun
      | Sum.inl c => Sum.inl c
      | Sum.inr m => Sum.inr ((sortedVarsFin v).idxOf m)
    have hv'len : v'.length = sectionTotal seq := by simpa [v'] using hvlen
    have hv'_occ : ∀ k, varOccursFin v' k ↔
        ∃ m, varOccursFin v m ∧ (sortedVarsFin v).idxOf m = k := fun k => by
      simp only [varOccursFin_iff_mem, v', List.mem_map]
      constructor
      · rintro ⟨sym, hmem, hsym⟩
        cases sym with
        | inl c => simp at hsym
        | inr m => exact ⟨m, hmem, Sum.inr.inj hsym⟩
      · rintro ⟨m, hm, rfl⟩
        exact ⟨Sum.inr m, hm, rfl⟩
    have hv'_range : occurringVarsFin v' = Finset.range seq[s] := by
      ext k
      rw [mem_occurringVarsFin, hv'_occ, Finset.mem_range]
      constructor
      · rintro ⟨m, hm, rfl⟩
        simpa [hcard] using List.idxOf_lt_length_of_mem (mem_sortedVarsFin.mpr hm)
      · intro hk
        have hk' : k < (sortedVarsFin v).length := by simpa [hcard] using hk
        let m := (sortedVarsFin v)[k]'hk'
        exact ⟨m, mem_sortedVarsFin.mp (List.getElem_mem hk'),
          (sortedVarsFin_nodup v).idxOf_getElem k hk'⟩
    have hfirst_v' : ∀ k (hk : k < seq[s]),
        firstOccFin v' k = firstOccFin v ((sortedVarsFin v)[k]'(by simpa [hcard] using hk)) := by
      intro k hk
      have hk' : k < (sortedVarsFin v).length := by simpa [hcard] using hk
      let m := (sortedVarsFin v)[k]'hk'
      have hm : varOccursFin v m := mem_sortedVarsFin.mp (List.getElem_mem hk')
      have hkm : (sortedVarsFin v).idxOf m = k := (sortedVarsFin_nodup v).idxOf_getElem k hk'
      have hk_occ : varOccursFin v' k := (hv'_occ k).mpr ⟨m, hm, hkm⟩
      have hlt_v' : firstOccFin v m < v'.length := by simpa [v'] using firstOccFin_lt_length hm
      have hget_v' : v'[firstOccFin v m]'hlt_v' = Sum.inr k := by
        simp only [v', List.getElem_map]
        rw [getElem_firstOccFin hm]
        simp [hkm]
      refine le_antisymm (firstOccFin_le_of_mem_varPosFin (varPosFin_intro hlt_v' hget_v')) ?_
      have hf := firstOccFin_mem_varPosFin hk_occ
      have hlt : firstOccFin v' k < v.length := by simpa [v'] using varPosFin_lt_length hf
      have hget := varPosFin_getElem hf
      simp only [v', List.getElem_map] at hget
      cases hvt : v[firstOccFin v' k]'hlt with
      | inl c => rw [hvt] at hget; cases hget
      | inr m' =>
        rw [hvt] at hget
        have hidx_eq : (sortedVarsFin v).idxOf m' = k := Sum.inr.inj hget
        have hm' : varOccursFin v m' := varOccursFin_intro hlt hvt
        have hm'k : m' = m := by
          have hl : m' = (sortedVarsFin v)[(sortedVarsFin v).idxOf m']'(
              List.idxOf_lt_length_of_mem (mem_sortedVarsFin.mpr hm')) :=
            (List.getElem_idxOf _).symm
          rw [hl]
          simp only [hidx_eq]
          rfl
        have hvt' : v[firstOccFin v' k]'hlt = Sum.inr m := by rw [hvt, hm'k]
        exact firstOccFin_le_of_mem_varPosFin (varPosFin_intro hlt hvt')
    have hv'_ord : IsVarOrderedFin v' := isVarOrderedFin_intro fun k₁ k₂ hk₁ hk₂ hlt => by
      have hk₁' : k₁ < seq[s] := by
        have : k₁ ∈ occurringVarsFin v' := mem_occurringVarsFin.mpr hk₁
        rwa [hv'_range, Finset.mem_range] at this
      have hk₂' : k₂ < seq[s] := by
        have : k₂ ∈ occurringVarsFin v' := mem_occurringVarsFin.mpr hk₂
        rwa [hv'_range, Finset.mem_range] at this
      rw [hfirst_v' k₁ hk₁', hfirst_v' k₂ hk₂']
      have hk₁_len : k₁ < (sortedVarsFin v).length := by simpa [hcard] using hk₁'
      have hk₂_len : k₂ < (sortedVarsFin v).length := by simpa [hcard] using hk₂'
      have hm_lt : (sortedVarsFin v)[k₁]'hk₁_len < (sortedVarsFin v)[k₂]'hk₂_len :=
        List.pairwise_iff_getElem.mp (sortedVarsFin_pairwise_lt v) _ _ hk₁_len hk₂_len hlt
      exact hord.lt (mem_sortedVarsFin.mp (List.getElem_mem hk₁_len))
        (mem_sortedVarsFin.mp (List.getElem_mem hk₂_len)) hm_lt
    have hv'_firstSet : firstOccSetFin v' = sectionInterval seq s := by
      rw [← hfirst]
      ext t; simp only [mem_firstOccSetFin]
      constructor
      · rintro ⟨k, hk, rfl⟩
        have hk' : k < seq[s] := by
          have : k ∈ occurringVarsFin v' := mem_occurringVarsFin.mpr hk
          rwa [hv'_range, Finset.mem_range] at this
        have hk_len : k < (sortedVarsFin v).length := by simpa [hcard] using hk'
        exact ⟨(sortedVarsFin v)[k]'hk_len, mem_sortedVarsFin.mp (List.getElem_mem hk_len),
          (hfirst_v' k hk').symm⟩
      · rintro ⟨m, hm, rfl⟩
        have hidx_lt : (sortedVarsFin v).idxOf m < seq[s] := by
          simpa [hcard] using List.idxOf_lt_length_of_mem (mem_sortedVarsFin.mpr hm)
        have hidx_occ : varOccursFin v' ((sortedVarsFin v).idxOf m) :=
          mem_occurringVarsFin.mp (hv'_range.symm ▸ Finset.mem_range.mpr hidx_lt)
        refine ⟨(sortedVarsFin v).idxOf m, hidx_occ, ?_⟩
        rw [hfirst_v' _ hidx_lt]
        congr 1; exact List.getElem_idxOf _
    have heval_eq : ∀ a : Fin seq[s] → Fin d,
        evalFinToCube hd v' a = evalFinToCube hd v a := fun a => by
      have ha_len : seq[s] ≤ (List.ofFn a).length := by simp
      have hN' : IsNVarWord d seq[s] v' :=
        isNVarWord_intro (by rw [hv'_range, Finset.card_range]) hv'_ord
      funext i
      have ht_v : i.val < v.length := by rw [hvlen]; exact i.isLt
      have ht_v' : i.val < v'.length := by rw [hv'len]; exact i.isLt
      cases hvt : v[i.val]'ht_v with
      | inl c =>
        have hvt' : v'[i.val]'ht_v' = Sum.inl c := by simp [v', hvt]
        rw [evalFinToCube_of_inl hd hv'len hN' a i hvt',
          evalFinToCube_of_inl hd hvlen hN a i hvt]
      | inr m =>
        have hm_occ : varOccursFin v m := varOccursFin_intro ht_v hvt
        have hidx_lt : (sortedVarsFin v).idxOf m < seq[s] := by
          simpa [hcard] using List.idxOf_lt_length_of_mem (mem_sortedVarsFin.mpr hm_occ)
        have hvt' : v'[i.val]'ht_v' = Sum.inr ((sortedVarsFin v).idxOf m) := by simp [v', hvt]
        rw [evalFinToCube_of_inr_range hd hv'len hN' hv'_range a i hvt']
        rw [evalFinToCube_eq_getElem hd hvlen hN]
        rw [hN.getElem_evalFin_of_inr (by simp) ht_v hvt]
        simp [List.getElem_ofFn]
    refine ⟨s, hs, v', hv'len, hv'_range, hv'_ord, hv'_firstSet, fun a b => ?_⟩
    rw [heval_eq a, heval_eq b]; exact hmono a b
  · rintro ⟨s, hs, v, hvlen, hvrange, hvord, hfirst, hmono⟩
    exact ⟨s, hs, v, hvlen, isNVarWord_intro (by rw [hvrange, Finset.card_range]) hvord,
      hfirst, hmono⟩

theorem isSectionallyHomogeneousCanon_def {d k : ℕ} (hd : 0 < d) (seq : List ℕ)
    (f : CubeColoring d k (sectionTotal seq)) :
    isSectionallyHomogeneousCanon hd seq f ↔
      ∃ (s : ℕ) (_ : s < seq.length) (v : FinVarWord d),
        v.length = sectionTotal seq ∧
        occurringVarsFin v = Finset.range seq[s] ∧
        IsVarOrderedFin v ∧
        firstOccSetFin v = sectionInterval seq s ∧
        ∀ a b : Fin seq[s] → Fin d, f (evalFinToCube hd v a) = f (evalFinToCube hd v b) := by rfl

theorem isSectionallyHomogeneous_canon_intro {d k : ℕ} (hd : 0 < d) (seq : List ℕ)
    {f : CubeColoring d k (sectionTotal seq)} {s : ℕ} (hs : s < seq.length) {v : FinVarWord d}
    (hvlen : v.length = sectionTotal seq)
    (hvrange : occurringVarsFin v = Finset.range seq[s])
    (hvord : IsVarOrderedFin v)
    (hfirst : firstOccSetFin v = sectionInterval seq s)
    (hmono : ∀ a b : Fin seq[s] → Fin d, f (evalFinToCube hd v a) = f (evalFinToCube hd v b)) :
    IsSectionallyHomogeneous seq f :=
  (isSectionallyHomogeneous_iff_canon hd seq f).mpr
    ⟨s, hs, v, hvlen, hvrange, hvord, hfirst, hmono⟩

private theorem isSectionallyHomogeneous_of_const {d k : ℕ} (hd : 0 < d) {seq : List ℕ}
    (hne : seq ≠ []) {f : CubeColoring d k (sectionTotal seq)}
    (hconst : ∀ x y, f x = f y) :
    IsSectionallyHomogeneous seq f := by
  have hs0 : 0 < seq.length := List.length_pos_iff.mpr hne
  have hle0 : seq[0] ≤ sectionTotal seq := by
    have h := sectionOffset_le_sectionTotal seq 1
    rw [sectionOffset_succ_of_lt seq hs0, sectionOffset_zero, Nat.zero_add] at h
    exact h
  let v : FinVarWord d :=
    (List.range seq[0]).map Sum.inr ++ List.replicate (sectionTotal seq - seq[0]) (Sum.inl ⟨0, hd⟩)
  have hvlen : v.length = sectionTotal seq := by simp [v]; omega
  have hv_occ : ∀ m, varOccursFin v m ↔ m < seq[0] := fun m => by
    simp [v, varOccursFin_iff_mem]
  have hvrange : occurringVarsFin v = Finset.range seq[0] := by
    ext m; rw [mem_occurringVarsFin, hv_occ, Finset.mem_range]
  have hfirst_m : ∀ m (hm : m < seq[0]), firstOccFin v m = m := fun m hm => by
    have hmv : v[m]'(by rw [hvlen]; omega) = Sum.inr m := by
      rw [List.getElem_append_left (by simp [hm])]; simp
    refine le_antisymm
      (firstOccFin_le_of_mem_varPosFin (varPosFin_intro (by rw [hvlen]; omega) hmv)) ?_
    by_cases hlt : firstOccFin v m < seq[0]
    · have hf := firstOccFin_mem_varPosFin ((hv_occ m).mpr hm)
      have hfget := varPosFin_getElem hf
      rw [List.getElem_append_left (by simp [hlt])] at hfget
      simp only [List.getElem_map, List.getElem_range, Sum.inr.injEq] at hfget
      omega
    · omega
  have hvord : IsVarOrderedFin v := isVarOrderedFin_intro fun m₁ m₂ h₁ h₂ hlt => by
    rw [hfirst_m m₁ ((hv_occ m₁).mp h₁), hfirst_m m₂ ((hv_occ m₂).mp h₂)]; exact hlt
  have hfirst : firstOccSetFin v = sectionInterval seq 0 := by
    ext t; simp only [mem_firstOccSetFin, hv_occ, mem_sectionInterval,
      sectionOffset_zero, sectionOffset_succ_of_lt seq hs0, Nat.zero_add]
    exact ⟨fun ⟨m, hm, ht⟩ => by rw [← ht, hfirst_m m hm]; exact ⟨Nat.zero_le _, hm⟩,
      fun ⟨_, ht⟩ => ⟨t, ht, hfirst_m t ht⟩⟩
  exact isSectionallyHomogeneous_canon_intro hd seq hs0 hvlen hvrange hvord hfirst
    fun _ _ => hconst _ _

private def canonFinVarWords (d n : ℕ) : ℕ → List (FinVarWord d)
  | 0 => [[]]
  | N + 1 =>
    let symList : List (VarSym d) :=
      (List.finRange d).map Sum.inl ++ (List.range n).map Sum.inr
    (canonFinVarWords d n N).flatMap fun tail => symList.map (· :: tail)

private theorem mem_canonFinVarWords {d n N : ℕ} {v : FinVarWord d} :
    v ∈ canonFinVarWords d n N ↔
      v.length = N ∧ ∀ m ∈ occurringVarsFin v, m < n := by
  induction N generalizing v with
  | zero =>
    simp only [canonFinVarWords, List.mem_singleton]
    exact ⟨by rintro rfl; simp, fun ⟨hlen, _⟩ => List.eq_nil_of_length_eq_zero hlen⟩
  | succ N ih =>
    simp only [canonFinVarWords, List.mem_flatMap, List.mem_map, List.mem_append, List.mem_finRange,
      List.mem_range]
    constructor
    · rintro ⟨tail, htail, sym, hsym, rfl⟩
      obtain ⟨htlen, htvar⟩ := ih.mp htail
      refine ⟨by simp [htlen], fun m hm => ?_⟩
      simp only [mem_occurringVarsFin, varOccursFin_iff_mem, List.mem_cons] at hm
      rcases hm with heq | hmem
      · rcases hsym with ⟨c, _, rfl⟩ | ⟨k, hk, rfl⟩
        · simp at heq
        · simp only [Sum.inr.injEq] at heq; exact heq ▸ hk
      · exact htvar m (mem_occurringVarsFin.mpr (varOccursFin_iff_mem.mpr hmem))
    · rintro ⟨hlen, hvar⟩
      cases v with
      | nil => simp at hlen
      | cons sym tail =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        have htail : tail ∈ canonFinVarWords d n N := ih.mpr ⟨hlen, fun m hm => hvar m (by
          rw [mem_occurringVarsFin, varOccursFin_iff_mem] at hm ⊢
          exact List.mem_cons_of_mem _ hm)⟩
        refine ⟨tail, htail, sym, ?_, rfl⟩
        cases sym with
        | inl c => exact Or.inl ⟨c, trivial, rfl⟩
        | inr m =>
          exact Or.inr ⟨m, hvar m (mem_occurringVarsFin.mpr
            (varOccursFin_iff_mem.mpr List.mem_cons_self)), rfl⟩

private def checkCanonWord {d k : ℕ} (hd : 0 < d) (seq : List ℕ)
    (f : CubeColoring d k (sectionTotal seq)) (s : Fin seq.length) (v : FinVarWord d) : Bool :=
  decide (v.length = sectionTotal seq) &&
    decide (occurringVarsFin v = Finset.range seq[s.val]) &&
    decide (IsVarOrderedFin v) &&
    decide (firstOccSetFin v = sectionInterval seq s.val) &&
    let base : Fin seq[s.val] → Fin d := fun _ => ⟨0, hd⟩
    let c0 := f (evalFinToCube hd v base)
    decide (∀ a : Fin seq[s.val] → Fin d, f (evalFinToCube hd v a) = c0)

private theorem checkCanonWord_eq_true_iff {d k : ℕ} (hd : 0 < d) (seq : List ℕ)
    (f : CubeColoring d k (sectionTotal seq)) (s : Fin seq.length) (v : FinVarWord d) :
    checkCanonWord hd seq f s v = true ↔
      v.length = sectionTotal seq ∧
      occurringVarsFin v = Finset.range seq[s.val] ∧
      IsVarOrderedFin v ∧
      firstOccSetFin v = sectionInterval seq s.val ∧
      ∀ a b : Fin seq[s.val] → Fin d, f (evalFinToCube hd v a) = f (evalFinToCube hd v b) := by
  simp only [checkCanonWord, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => ⟨fun h a b => (h a).trans (h b).symm, fun h a => h a _⟩

/-- `EnshFin d k seq` ($\mathrm{Ensh}_k^d(n_0 \cdots n_{r - 1})$): there exists a coloring
`f : CubeColoring d k (sectionTotal seq)` such that `seq` is *not* sectionally homogeneous for `f`.
-/
def EnshFin (d k : ℕ) (seq : List ℕ) : Prop :=
  ∃ f : CubeColoring d k (sectionTotal seq), ¬ IsSectionallyHomogeneous seq f

theorem enshFin_def (d k : ℕ) (seq : List ℕ) :
    EnshFin d k seq ↔
      ∃ f : CubeColoring d k (sectionTotal seq), ¬ IsSectionallyHomogeneous seq f := by rfl

theorem enshFin_intro {d k : ℕ} {seq : List ℕ}
    (f : CubeColoring d k (sectionTotal seq)) (hf : ¬ IsSectionallyHomogeneous seq f) :
    EnshFin d k seq := ⟨f, hf⟩

theorem EnshFin.exists_coloring {d k : ℕ} {seq : List ℕ}
    (h : EnshFin d k seq) :
    ∃ f : CubeColoring d k (sectionTotal seq), ¬ IsSectionallyHomogeneous seq f := h

/-- Decidability of `IsSectionallyHomogeneous seq f`. -/
def decidableIsSectionallyHomogeneous {d k : ℕ} (seq : List ℕ)
    (f : CubeColoring d k (sectionTotal seq)) :
    Decidable (IsSectionallyHomogeneous seq f) :=
  match d with
  | 0 =>
    match seq with
    | [] => isFalse (not_isSectionallyHomogeneous_nil f)
    | _ :: _ => isTrue (isSectionallyHomogeneous_zero_alphabet (List.cons_ne_nil _ _) f)
  | d' + 1 =>
    let hd : 0 < d' + 1 := Nat.succ_pos d'
    decidable_of_iff
      ((List.finRange seq.length).any fun s =>
        (canonFinVarWords (d' + 1) seq[s.val] (sectionTotal seq)).any (checkCanonWord hd seq f s))
      (by
        rw [isSectionallyHomogeneous_iff_canon hd, List.any_eq_true]
        constructor
        · rintro ⟨s, _, hw⟩
          rw [List.any_eq_true] at hw
          obtain ⟨v, _, hv⟩ := hw
          obtain ⟨hvlen, hvrange, hvord, hfirst, hmono⟩ :=
            (checkCanonWord_eq_true_iff hd seq f s v).mp hv
          exact ⟨s.val, s.isLt, v, hvlen, hvrange, hvord, hfirst, hmono⟩
        · rintro ⟨s, hs, v, hvlen, hvrange, hvord, hfirst, hmono⟩
          refine ⟨⟨s, hs⟩, List.mem_finRange _, List.any_eq_true.mpr ⟨v, ?_, ?_⟩⟩
          · exact mem_canonFinVarWords.mpr ⟨hvlen, fun m hm => by
              rw [hvrange, Finset.mem_range] at hm; exact hm⟩
          · exact (checkCanonWord_eq_true_iff hd seq f ⟨s, hs⟩ v).mpr
              ⟨hvlen, hvrange, hvord, hfirst, hmono⟩)

/-- Decidability of `EnshFin d k seq` by finite search over `CubeColoring d k (sectionTotal seq)`.
-/
def decidableEnshFin (d k : ℕ) (seq : List ℕ) :
    Decidable (EnshFin d k seq) :=
  let _inst : DecidablePred (fun f : CubeColoring d k (sectionTotal seq) =>
      ¬ IsSectionallyHomogeneous seq f) := fun f =>
    @instDecidableNot _ (decidableIsSectionallyHomogeneous seq f)
  Fintype.decidableExistsFintype

/-- When the alphabet size is at most `1`, no nonempty sequence satisfies `EnshFin d k`. -/
theorem not_enshFin_of_le_one_d {d k : ℕ} (hd : d ≤ 1) {seq : List ℕ} (hne : seq ≠ []) :
    ¬ EnshFin d k seq := by
  rintro ⟨f, hf⟩
  rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
  · exact hf (isSectionallyHomogeneous_zero_alphabet hne f)
  · exact hf (isSectionallyHomogeneous_of_const Nat.one_pos hne fun x y =>
      congrArg f (funext fun i => Subsingleton.elim (x i) (y i)))

/-- When the number of colors is at most `1`, no nonempty sequence satisfies `EnshFin d k`. -/
theorem not_enshFin_of_le_one_k {d k : ℕ} (hk : k ≤ 1) {seq : List ℕ} (hne : seq ≠ []) :
    ¬ EnshFin d k seq := by
  rintro ⟨f, hf⟩
  by_cases hd0 : d = 0
  · subst hd0
    exact hf (isSectionallyHomogeneous_zero_alphabet hne f)
  · have hd : 0 < d := Nat.pos_of_ne_zero hd0
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact Fin.elim0 (f fun _ => ⟨0, hd⟩)
    · exact hf (isSectionallyHomogeneous_of_const hd hne fun x y =>
        Subsingleton.elim (f x) (f y))

/-- Infinite $\mathrm{Ensh}_k^d$ property: `X : ℕ → ℕ` is a sequence of positive integers every
positive-length initial segment of which satisfies `EnshFin d k`. -/
def Ensh (d k : ℕ) (X : ℕ → ℕ) : Prop :=
  (∀ s, 0 < X s) ∧ ∀ r, 0 < r → EnshFin d k ((List.range r).map X)

theorem ensh_def (d k : ℕ) (X : ℕ → ℕ) :
    Ensh d k X ↔ (∀ s, 0 < X s) ∧ ∀ r, 0 < r → EnshFin d k ((List.range r).map X) := by
  rfl

theorem ensh_intro {d k : ℕ} {X : ℕ → ℕ}
    (hpos : ∀ s, 0 < X s) (hfin : ∀ r, 0 < r → EnshFin d k ((List.range r).map X)) :
    Ensh d k X := ⟨hpos, hfin⟩

theorem Ensh.pos {d k : ℕ} {X : ℕ → ℕ} (h : Ensh d k X) (s : ℕ) : 0 < X s :=
  h.1 s

theorem Ensh.enshFin {d k : ℕ} {X : ℕ → ℕ} (h : Ensh d k X) {r : ℕ}
    (hr : 0 < r) : EnshFin d k ((List.range r).map X) :=
  h.2 r hr

/-- Any `ω`-sequence satisfying `Ensh d k` forces `2 ≤ d` and `2 ≤ k`. -/
theorem Ensh.two_le_d_and_k {d k : ℕ} {X : ℕ → ℕ} (h : Ensh d k X) : 2 ≤ d ∧ 2 ≤ k := by
  have h1 : EnshFin d k [X 0] := by simpa using h.enshFin Nat.one_pos
  have hne : ([X 0] : List ℕ) ≠ [] := List.cons_ne_nil _ _
  refine ⟨?_, ?_⟩ <;> by_contra! hlt
  · exact not_enshFin_of_le_one_d (by omega) hne h1
  · exact not_enshFin_of_le_one_k (by omega) hne h1

/-! ### Monotonicity of $\mathrm{Ensh}_k^d$: subsequences, dominance, alphabet & colors -/

/-- `IsSubseq seq₁ seq₂` holds if `seq₁` is obtained by selecting a strictly increasing sequence
of indices `idx : Fin seq₁.length → Fin seq₂.length`. -/
def IsSubseq (seq₁ seq₂ : List ℕ) : Prop :=
  ∃ idx : Fin seq₁.length → Fin seq₂.length,
    StrictMono idx ∧ ∀ i : Fin seq₁.length, seq₁[i.val] = seq₂[(idx i).val]

theorem isSubseq_def (seq₁ seq₂ : List ℕ) :
    IsSubseq seq₁ seq₂ ↔
      ∃ idx : Fin seq₁.length → Fin seq₂.length,
        StrictMono idx ∧ ∀ i : Fin seq₁.length, seq₁[i.val] = seq₂[(idx i).val] := by rfl

theorem isSubseq_take (X : ℕ → ℕ) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    IsSubseq ((List.range r₁).map X) ((List.range r₂).map X) := by
  refine ⟨fun i => ⟨i.val, ?_⟩, fun i j hij => hij, fun i => by simp⟩
  have hi := i.isLt
  simp only [List.length_map, List.length_range] at hi ⊢
  exact hi.trans_le h

private noncomputable def subseqEmbedCoord (seq₁ seq₂ : List ℕ)
    (idx : Fin seq₁.length → Fin seq₂.length)
    (hidx_eq : ∀ i : Fin seq₁.length, seq₁[i.val] = seq₂[(idx i).val])
    (j : Fin (sectionTotal seq₁)) : Fin (sectionTotal seq₂) :=
  let h := mem_range_sectionTotal_iff_exists.mp j.isLt
  let s : ℕ := Classical.choose h
  let hs : s < seq₁.length := (Classical.choose_spec h).1
  let hmem : j.val ∈ sectionInterval seq₁ s := (Classical.choose_spec h).2
  let t : ℕ := sectionOffset seq₂ (idx ⟨s, hs⟩).val + (j.val - sectionOffset seq₁ s)
  ⟨t, by
    have hlt1 := (mem_sectionInterval.mp hmem).2
    have hge1 := (mem_sectionInterval.mp hmem).1
    have hlen2 : (idx ⟨s, hs⟩).val < seq₂.length := (idx ⟨s, hs⟩).isLt
    have hlt2 : t < sectionOffset seq₂ ((idx ⟨s, hs⟩).val + 1) := by
      have hs1 := sectionOffset_succ_of_lt seq₁ hs
      have hs2 := sectionOffset_succ_of_lt seq₂ hlen2
      have heq_s := hidx_eq ⟨s, hs⟩
      dsimp only at heq_s
      omega
    exact hlt2.trans_le (sectionOffset_le_sectionTotal seq₂ _)⟩

private theorem subseqEmbedCoord_mem_sectionInterval (seq₁ seq₂ : List ℕ)
    (idx : Fin seq₁.length → Fin seq₂.length)
    (hidx_eq : ∀ i : Fin seq₁.length, seq₁[i.val] = seq₂[(idx i).val])
    {s : ℕ} (hs : s < seq₁.length) {j : Fin (sectionTotal seq₁)}
    (hj : j.val ∈ sectionInterval seq₁ s) :
    (subseqEmbedCoord seq₁ seq₂ idx hidx_eq j).val =
      sectionOffset seq₂ (idx ⟨s, hs⟩).val + (j.val - sectionOffset seq₁ s) ∧
    (subseqEmbedCoord seq₁ seq₂ idx hidx_eq j).val ∈
      sectionInterval seq₂ (idx ⟨s, hs⟩).val := by
  let s' := Classical.choose (mem_range_sectionTotal_iff_exists.mp j.isLt)
  have hs'_spec := Classical.choose_spec (mem_range_sectionTotal_iff_exists.mp j.isLt)
  have hs_eq : s' = s := by
    by_contra hne
    exact (Finset.disjoint_left.mp (sectionInterval_disjoint hne) hs'_spec.2 hj).elim
  dsimp only [subseqEmbedCoord]
  have hcoord : sectionOffset seq₂ (idx ⟨s', hs'_spec.1⟩).val + (j.val - sectionOffset seq₁ s') =
      sectionOffset seq₂ (idx ⟨s, hs⟩).val + (j.val - sectionOffset seq₁ s) := by
    subst hs_eq; rfl
  rw [hcoord]
  refine ⟨rfl, mem_sectionInterval.mpr ⟨Nat.le_add_right _ _, ?_⟩⟩
  have hlt1 := (mem_sectionInterval.mp hj).2
  have hge1 := (mem_sectionInterval.mp hj).1
  have hs1 := sectionOffset_succ_of_lt seq₁ hs
  have hs2 := sectionOffset_succ_of_lt seq₂ (idx ⟨s, hs⟩).isLt
  have heq_s := hidx_eq ⟨s, hs⟩
  dsimp only at heq_s
  omega

private theorem subseqEmbedCoord_strictMono (seq₁ seq₂ : List ℕ)
    (idx : Fin seq₁.length → Fin seq₂.length) (hidx_mono : StrictMono idx)
    (hidx_eq : ∀ i : Fin seq₁.length, seq₁[i.val] = seq₂[(idx i).val]) :
    StrictMono (subseqEmbedCoord seq₁ seq₂ idx hidx_eq) := by
  intro j₁ j₂ hj_lt
  obtain ⟨s₁, hs₁, hmem₁⟩ := mem_range_sectionTotal_iff_exists.mp j₁.isLt
  obtain ⟨s₂, hs₂, hmem₂⟩ := mem_range_sectionTotal_iff_exists.mp j₂.isLt
  obtain ⟨heq₁, hin₁⟩ := subseqEmbedCoord_mem_sectionInterval seq₁ seq₂ idx hidx_eq hs₁ hmem₁
  obtain ⟨heq₂, hin₂⟩ := subseqEmbedCoord_mem_sectionInterval seq₁ seq₂ idx hidx_eq hs₂ hmem₂
  change (subseqEmbedCoord seq₁ seq₂ idx hidx_eq j₁).val <
    (subseqEmbedCoord seq₁ seq₂ idx hidx_eq j₂).val
  have hle_s : s₁ ≤ s₂ := by
    by_contra! hgt
    have hj_ge := (mem_sectionInterval.mp hmem₁).1
    have hj_lt2 := (mem_sectionInterval.mp hmem₂).2
    have hle := sectionOffset_le_of_le seq₁ (Nat.succ_le_of_lt hgt)
    exact ((hj_lt2.trans_le (hle.trans hj_ge)).trans hj_lt).false
  rcases hle_s.eq_or_lt with rfl | hslt
  · have hge₁ := (mem_sectionInterval.mp hmem₁).1
    have hge₂ := (mem_sectionInterval.mp hmem₂).1
    rw [heq₁, heq₂]
    have hjv : j₁.val < j₂.val := hj_lt
    omega
  · have hidx_lt : (idx ⟨s₁, hs₁⟩).val < (idx ⟨s₂, hs₂⟩).val := hidx_mono hslt
    have h1 := (mem_sectionInterval.mp hin₁).2
    have h2 := (mem_sectionInterval.mp hin₂).1
    exact h1.trans_le ((sectionOffset_le_of_le seq₂ (Nat.succ_le_of_lt hidx_lt)).trans h2)

/-- Subsequence monotonicity for `EnshFin`: if `seq₁` is a subsequence of `seq₂` and
`EnshFin d k seq₂` holds, then `EnshFin d k seq₁` holds. -/
theorem enshFin_of_isSubseq {d k : ℕ} {seq₁ seq₂ : List ℕ}
    (hsub : IsSubseq seq₁ seq₂) (hensh : EnshFin d k seq₂) : EnshFin d k seq₁ := by
  classical
  by_cases hd0 : d = 0
  · subst hd0
    by_cases hnil₂ : seq₂ = []
    · subst hnil₂
      obtain ⟨idx, _, _⟩ := hsub
      have hnil₁ : seq₁ = [] := by
        cases h₁ : seq₁ with
        | nil => rfl
        | cons _ _ => exact Fin.elim0 (idx ⟨0, by simp [h₁]⟩)
      rwa [hnil₁]
    · obtain ⟨f₂, hf₂⟩ := hensh
      exact (hf₂ (isSectionallyHomogeneous_zero_alphabet hnil₂ f₂)).elim
  have hd : 0 < d := Nat.pos_of_ne_zero hd0
  obtain ⟨idx, hidx_mono, hidx_eq⟩ := hsub
  obtain ⟨f₂, hf₂⟩ := hensh
  let emb := subseqEmbedCoord seq₁ seq₂ idx hidx_eq
  have hemb_strict := subseqEmbedCoord_strictMono seq₁ seq₂ idx hidx_mono hidx_eq
  let inv : Fin (sectionTotal seq₂) → Option (Fin (sectionTotal seq₁)) :=
    fun t =>
      if h : ∃ j : Fin (sectionTotal seq₁), emb j = t then some (Classical.choose h) else none
  have hinv_emb : ∀ j, inv (emb j) = some j := fun j => by
    have h : ∃ j', emb j' = emb j := ⟨j, rfl⟩
    simp only [inv, dite_eq_left h, Option.some.injEq]
    exact hemb_strict.injective (Classical.choose_spec h)
  let zeroChar : Fin d := ⟨0, hd⟩
  let embedVec : (Fin (sectionTotal seq₁) → Fin d) → (Fin (sectionTotal seq₂) → Fin d) :=
    fun a t => match inv t with
      | some j => a j
      | none => zeroChar
  let f₁ : CubeColoring d k (sectionTotal seq₁) := fun a => f₂ (embedVec a)
  refine ⟨f₁, fun hhom => hf₂ ?_⟩
  obtain ⟨s, hs, v₁, hv₁len, hv₁range, hv₁ord, hv₁first, hmono₁⟩ :=
    (isSectionallyHomogeneous_iff_canon hd seq₁ f₁).mp hhom
  let s₂ : ℕ := (idx ⟨s, hs⟩).val
  have hs₂ : s₂ < seq₂.length := (idx ⟨s, hs⟩).isLt
  have hseq_eq : seq₂[s₂] = seq₁[s] := (hidx_eq ⟨s, hs⟩).symm
  let v₂ : FinVarWord d := List.ofFn fun t : Fin (sectionTotal seq₂) =>
    match inv t with
    | some j => v₁[j.val]'(by rw [hv₁len]; exact j.isLt)
    | none => Sum.inl zeroChar
  have hv₂len : v₂.length = sectionTotal seq₂ := List.length_ofFn
  have hv₂_sym_eq : ∀ j : Fin (sectionTotal seq₁),
      v₂[(emb j).val]'(by rw [hv₂len]; exact (emb j).isLt) =
        v₁[j.val]'(by rw [hv₁len]; exact j.isLt) := fun j => by
    simp [v₂, hinv_emb j]
  have hv₂_pos : ∀ m, varPosFin v₂ m =
      (fun j : Fin (sectionTotal seq₁) => (emb j).val) ''
        {j : Fin (sectionTotal seq₁) | j.val ∈ varPosFin v₁ m} := fun m => by
    ext t; simp only [mem_varPosFin, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ht, hvt⟩
      have hinv_t : ∃ j : Fin (sectionTotal seq₁), emb j = ⟨t, by rw [← hv₂len]; exact ht⟩ := by
        by_contra hno
        have hnone : inv ⟨t, by rw [← hv₂len]; exact ht⟩ = none := dite_eq_right hno
        have hv₂_at : v₂[t]'ht = Sum.inl zeroChar := by simp [v₂, hnone]
        rw [hv₂_at] at hvt; cases hvt
      obtain ⟨j, hj⟩ := hinv_t
      have hjt : (emb j).val = t := congrArg Fin.val hj
      refine ⟨j, ⟨by rw [hv₁len]; exact j.isLt, ?_⟩, hjt⟩
      have := hv₂_sym_eq j
      have hvt' : v₂[(emb j).val]'(by rw [hv₂len]; exact (emb j).isLt) = Sum.inr m := by
        simpa [hjt] using hvt
      exact this.symm.trans hvt'
    · rintro ⟨j, ⟨_, hjv⟩, rfl⟩
      exact ⟨by rw [hv₂len]; exact (emb j).isLt, (hv₂_sym_eq j).trans hjv⟩
  have hv₂_occ_iff : ∀ m, varOccursFin v₂ m ↔ varOccursFin v₁ m := fun m => by
    simp only [varOccursFin_def, hv₂_pos m, Set.Nonempty, Set.mem_image, Set.mem_ofPred_eq,
      mem_varPosFin]
    constructor
    · rintro ⟨_, ⟨j, ⟨hjlen, hjv⟩, rfl⟩⟩; exact ⟨j.val, hjlen, hjv⟩
    · rintro ⟨t, htlen, htv⟩
      have ht' : t < sectionTotal seq₁ := by rw [← hv₁len]; exact htlen
      exact ⟨(emb ⟨t, ht'⟩).val, ⟨⟨t, ht'⟩, ⟨htlen, htv⟩, rfl⟩⟩
  have hv₂_range : occurringVarsFin v₂ = Finset.range seq₂[s₂] := by
    rw [hseq_eq, ← hv₁range]
    ext m; simp only [mem_occurringVarsFin, hv₂_occ_iff]
  have hv₂_first_eq : ∀ m (hm : varOccursFin v₁ m),
      firstOccFin v₂ m =
        (emb ⟨firstOccFin v₁ m, by rw [← hv₁len]; exact firstOccFin_lt_length hm⟩).val := by
    intro m hm
    have hm₂ : varOccursFin v₂ m := (hv₂_occ_iff m).mpr hm
    refine le_antisymm (firstOccFin_le_of_mem_varPosFin ?_) ?_
    · rw [hv₂_pos m]
      exact ⟨⟨firstOccFin v₁ m, by rw [← hv₁len]; exact firstOccFin_lt_length hm⟩,
        firstOccFin_mem_varPosFin hm, rfl⟩
    · have hf₂_in : firstOccFin v₂ m ∈ varPosFin v₂ m := firstOccFin_mem_varPosFin hm₂
      rw [hv₂_pos m] at hf₂_in
      obtain ⟨j, hjpos, hjval⟩ := hf₂_in
      rw [← hjval]
      change (emb ⟨firstOccFin v₁ m, by rw [← hv₁len]; exact firstOccFin_lt_length hm⟩).val ≤
        (emb j).val
      exact hemb_strict.monotone (firstOccFin_le_of_mem_varPosFin hjpos)
  have hv₂_ord : IsVarOrderedFin v₂ := isVarOrderedFin_intro fun m₁ m₂ hm₁ hm₂ hlt => by
    have hm₁' := (hv₂_occ_iff m₁).mp hm₁
    have hm₂' := (hv₂_occ_iff m₂).mp hm₂
    rw [hv₂_first_eq m₁ hm₁', hv₂_first_eq m₂ hm₂']
    exact hemb_strict (hv₁ord.lt hm₁' hm₂' hlt)
  have hv₂_firstSet : firstOccSetFin v₂ = sectionInterval seq₂ s₂ := by
    ext t
    simp only [mem_firstOccSetFin]
    constructor
    · rintro ⟨m, hm₂, rfl⟩
      have hm₁ := (hv₂_occ_iff m).mp hm₂
      rw [hv₂_first_eq m hm₁]
      have hmem1 : firstOccFin v₁ m ∈ sectionInterval seq₁ s := by
        rw [← hv₁first, mem_firstOccSetFin]; exact ⟨m, hm₁, rfl⟩
      exact (subseqEmbedCoord_mem_sectionInterval seq₁ seq₂ idx hidx_eq hs hmem1).2
    · intro ht
      have himg : ((sectionInterval seq₁ s).attach.image fun p =>
          (emb ⟨p.val, Finset.mem_range.mp (sectionInterval_subset_range _ s p.prop)⟩).val) =
          sectionInterval seq₂ s₂ := by
        apply Finset.eq_of_subset_of_card_le
        · intro u hu
          rw [Finset.mem_image] at hu
          obtain ⟨p, _, rfl⟩ := hu
          exact (subseqEmbedCoord_mem_sectionInterval seq₁ seq₂ idx hidx_eq hs p.prop).2
        · rw [Finset.card_image_of_injOn]
          · simp [sectionInterval_card seq₁ hs, sectionInterval_card seq₂ hs₂, hseq_eq]
          · intro p₁ _ p₂ _ h
            exact Subtype.ext (congrArg Fin.val (hemb_strict.injective (Fin.ext h)))
      rw [← himg, Finset.mem_image] at ht
      obtain ⟨⟨u, hu_mem⟩, _, rfl⟩ := ht
      have hu_in_first : u ∈ firstOccSetFin v₁ := by rwa [hv₁first]
      obtain ⟨m, hm₁, hfirst_u⟩ := mem_firstOccSetFin.mp hu_in_first
      refine ⟨m, (hv₂_occ_iff m).mpr hm₁, ?_⟩
      rw [hv₂_first_eq m hm₁]
      have hfin : (⟨firstOccFin v₁ m, by rw [← hv₁len]; exact firstOccFin_lt_length hm₁⟩ :
          Fin (sectionTotal seq₁)) =
          ⟨u, Finset.mem_range.mp (sectionInterval_subset_range _ s hu_mem)⟩ :=
        Fin.ext hfirst_u
      rw [hfin]
  have hN₁ : IsNVarWord d seq₁[s] v₁ :=
    isNVarWord_intro (by rw [hv₁range, Finset.card_range]) hv₁ord
  have hN₂ : IsNVarWord d seq₂[s₂] v₂ :=
    isNVarWord_intro (by rw [hv₂_range, Finset.card_range]) hv₂_ord
  have hemb_eval : ∀ a : Fin seq₂[s₂] → Fin d,
      evalFinToCube hd v₂ a =
        embedVec (evalFinToCube hd v₁ (fun i => a (i.cast hseq_eq.symm))) := by
    intro a
    funext t
    have ht_v₂ : t.val < v₂.length := by rw [hv₂len]; exact t.isLt
    dsimp only [embedVec]
    cases hinv : inv t with
    | none =>
      have hv₂_at : v₂[t.val]'ht_v₂ = Sum.inl zeroChar := by simp [v₂, hinv]
      exact evalFinToCube_of_inl hd hv₂len hN₂ a t hv₂_at
    | some j =>
      have hj_emb : emb j = t := by
        have h : ∃ j', emb j' = t := by
          by_contra hno
          have : inv t = none := by simp only [inv, dite_eq_right hno]
          rw [this] at hinv; cases hinv
        have h' : inv t = some (Classical.choose h) := by simp only [inv, dite_eq_left h]
        rw [h'] at hinv
        exact (Option.some.inj hinv) ▸ Classical.choose_spec h
      have hj_v₁ : j.val < v₁.length := by rw [hv₁len]; exact j.isLt
      have hv₂_at : v₂[t.val]'ht_v₂ = v₁[j.val]'hj_v₁ := by
        simpa [hj_emb] using hv₂_sym_eq j
      cases hv₁j : v₁[j.val]'hj_v₁ with
      | inl c =>
        rw [evalFinToCube_of_inl hd hv₂len hN₂ a t (hv₂_at.trans hv₁j)]
        exact (evalFinToCube_of_inl hd hv₁len hN₁ _ j hv₁j).symm
      | inr m =>
        have hL := evalFinToCube_of_inr_range hd hv₂len hN₂ hv₂_range a t (hv₂_at.trans hv₁j)
        have hR := evalFinToCube_of_inr_range hd hv₁len hN₁ hv₁range
          (fun i => a (i.cast hseq_eq.symm)) j hv₁j
        exact hL.trans (by simpa using hR.symm)
  refine (isSectionallyHomogeneous_iff_canon hd seq₂ f₂).mpr
    ⟨s₂, hs₂, v₂, hv₂len, hv₂_range, hv₂_ord, hv₂_firstSet, fun a b => ?_⟩
  rw [hemb_eval a, hemb_eval b]
  exact hmono₁ (fun i => a (i.cast hseq_eq.symm)) (fun i => b (i.cast hseq_eq.symm))

theorem firstOccFin_eq_sectionOffset_add {d : ℕ} {seq : List ℕ} {s : ℕ}
    (hs : s < seq.length) {v : FinVarWord d}
    (hvrange : occurringVarsFin v = Finset.range seq[s])
    (hvord : IsVarOrderedFin v) (hfirst : firstOccSetFin v = sectionInterval seq s)
    {m : ℕ} (hm : m < seq[s]) :
    firstOccFin v m = sectionOffset seq s + m := by
  have hinj : ∀ k < seq[s], firstOccFin v k ∈ sectionInterval seq s := fun k hk => by
    rw [← hfirst, mem_firstOccSetFin]
    exact ⟨k, mem_occurringVarsFin.mp (hvrange.symm ▸ Finset.mem_range.mpr hk), rfl⟩
  have hmono_f : ∀ {k₁ k₂}, k₁ < seq[s] → k₂ < seq[s] → k₁ < k₂ →
      firstOccFin v k₁ < firstOccFin v k₂ := fun h₁ h₂ hlt =>
    hvord.lt (mem_occurringVarsFin.mp (hvrange.symm ▸ Finset.mem_range.mpr h₁))
      (mem_occurringVarsFin.mp (hvrange.symm ▸ Finset.mem_range.mpr h₂)) hlt
  have hlow : ∀ k < seq[s], sectionOffset seq s + k ≤ firstOccFin v k := by
    intro k hk
    induction k with
    | zero => exact (mem_sectionInterval.mp (hinj 0 hk)).1
    | succ k ih =>
      have hlt := hmono_f (Nat.lt_of_succ_lt hk) hk (Nat.lt_succ_self k)
      have := ih (Nat.lt_of_succ_lt hk)
      omega
  have hupp : ∀ k, k < seq[s] → firstOccFin v k + (seq[s] - k) ≤ sectionOffset seq (s + 1) := by
    intro k hk
    obtain ⟨d', hd'⟩ := Nat.exists_eq_add_of_lt hk
    have hd'_eq : seq[s] - k = d' + 1 := by omega
    rw [hd'_eq]
    clear hd'_eq
    induction d' generalizing k with
    | zero =>
      have hlt1 := (mem_sectionInterval.mp (hinj k hk)).2
      omega
    | succ d' ih =>
      have hk1 : k + 1 < seq[s] := by omega
      have hlt := hmono_f hk hk1 (Nat.lt_succ_self k)
      have hrec := ih (k + 1) hk1 (by omega)
      omega
  have h1 := hlow m hm
  have h2 := hupp m hm
  rw [sectionOffset_succ_of_lt seq hs] at h2
  omega

/-- Coordinate dominance monotonicity for `EnshFin`: if `seq₁.length = seq₂.length`,
`∀ i, seq₂[i] ≤ seq₁[i]`, and `EnshFin d k seq₂` holds, then `EnshFin d k seq₁` holds. -/
theorem enshFin_of_le {d k : ℕ} {seq₁ seq₂ : List ℕ}
    (hlen : seq₁.length = seq₂.length)
    (hle : ∀ i : Fin seq₁.length, seq₂[i.val]'(hlen ▸ i.isLt) ≤ seq₁[i.val])
    (hensh : EnshFin d k seq₂) : EnshFin d k seq₁ := by
  classical
  by_cases hd0 : d = 0
  · subst hd0
    by_cases hnil₂ : seq₂ = []
    · subst hnil₂
      have hnil₁ : seq₁ = [] := List.eq_nil_of_length_eq_zero hlen
      rwa [hnil₁]
    · obtain ⟨f₂, hf₂⟩ := hensh
      exact (hf₂ (isSectionallyHomogeneous_zero_alphabet hnil₂ f₂)).elim
  have hd : 0 < d := Nat.pos_of_ne_zero hd0
  obtain ⟨f₂, hf₂⟩ := hensh
  let proj : Fin (sectionTotal seq₂) → Fin (sectionTotal seq₁) := fun j =>
    let h := mem_range_sectionTotal_iff_exists.mp j.isLt
    let s : ℕ := Classical.choose h
    let hs : s < seq₂.length := (Classical.choose_spec h).1
    let hmem : j.val ∈ sectionInterval seq₂ s := (Classical.choose_spec h).2
    let t : ℕ := sectionOffset seq₁ s + (j.val - sectionOffset seq₂ s)
    ⟨t, by
      have hlt2 := (mem_sectionInterval.mp hmem).2
      have hge2 := (mem_sectionInterval.mp hmem).1
      have hs₁ : s < seq₁.length := hlen ▸ hs
      have hle_s : seq₂[s] ≤ seq₁[s] := hle ⟨s, hs₁⟩
      rw [sectionOffset_succ_of_lt seq₂ hs] at hlt2
      have hlt1 : t < sectionOffset seq₁ (s + 1) := by
        rw [sectionOffset_succ_of_lt seq₁ hs₁]; omega
      exact hlt1.trans_le (sectionOffset_le_sectionTotal seq₁ _)⟩
  have hproj_mem : ∀ {s : ℕ} (hs : s < seq₂.length) {j : Fin (sectionTotal seq₂)}
      (hj : j.val ∈ sectionInterval seq₂ s),
      (proj j).val = sectionOffset seq₁ s + (j.val - sectionOffset seq₂ s) ∧
      (proj j).val ∈ sectionInterval seq₁ s := by
    intro s hs j hj
    let s' := Classical.choose (mem_range_sectionTotal_iff_exists.mp j.isLt)
    have hs'_spec := Classical.choose_spec (mem_range_sectionTotal_iff_exists.mp j.isLt)
    have hs_eq : s' = s := by
      by_contra hne
      exact (Finset.disjoint_left.mp (sectionInterval_disjoint hne) hs'_spec.2 hj).elim
    dsimp only [proj]
    have hcoord : sectionOffset seq₁ s' + (j.val - sectionOffset seq₂ s') =
        sectionOffset seq₁ s + (j.val - sectionOffset seq₂ s) := by subst hs_eq; rfl
    rw [hcoord]
    refine ⟨rfl, mem_sectionInterval.mpr ⟨Nat.le_add_right _ _, ?_⟩⟩
    have hlt2 := (mem_sectionInterval.mp hj).2
    have hge2 := (mem_sectionInterval.mp hj).1
    have hs₁ : s < seq₁.length := hlen ▸ hs
    have hle_s : seq₂[s] ≤ seq₁[s] := hle ⟨s, hs₁⟩
    rw [sectionOffset_succ_of_lt seq₂ hs] at hlt2
    rw [sectionOffset_succ_of_lt seq₁ hs₁]; omega
  have hproj_strict : StrictMono proj := by
    intro j₁ j₂ hj_lt
    obtain ⟨s₁, hs₁, hmem₁⟩ := mem_range_sectionTotal_iff_exists.mp j₁.isLt
    obtain ⟨s₂, hs₂, hmem₂⟩ := mem_range_sectionTotal_iff_exists.mp j₂.isLt
    obtain ⟨heq₁, hin₁⟩ := hproj_mem hs₁ hmem₁
    obtain ⟨heq₂, hin₂⟩ := hproj_mem hs₂ hmem₂
    change (proj j₁).val < (proj j₂).val
    have hle_s : s₁ ≤ s₂ := by
      by_contra! hgt
      have hj_ge := (mem_sectionInterval.mp hmem₁).1
      have hj_lt2 := (mem_sectionInterval.mp hmem₂).2
      have hle' := sectionOffset_le_of_le seq₂ (Nat.succ_le_of_lt hgt)
      exact ((hj_lt2.trans_le (hle'.trans hj_ge)).trans hj_lt).false
    rcases hle_s.eq_or_lt with rfl | hslt
    · have hge₁ := (mem_sectionInterval.mp hmem₁).1
      have hge₂ := (mem_sectionInterval.mp hmem₂).1
      rw [heq₁, heq₂]
      have hjv : j₁.val < j₂.val := hj_lt
      omega
    · have h1 := (mem_sectionInterval.mp hin₁).2
      have h2 := (mem_sectionInterval.mp hin₂).1
      exact h1.trans_le ((sectionOffset_le_of_le seq₁ (Nat.succ_le_of_lt hslt)).trans h2)
  let f₁ : CubeColoring d k (sectionTotal seq₁) := fun a => f₂ (fun j => a (proj j))
  refine ⟨f₁, fun hhom => hf₂ ?_⟩
  obtain ⟨s, hs₁, v₁, hv₁len, hv₁range, hv₁ord, hv₁first, hmono₁⟩ :=
    (isSectionallyHomogeneous_iff_canon hd seq₁ f₁).mp hhom
  have hs₂ : s < seq₂.length := hlen ▸ hs₁
  have hle_s : seq₂[s] ≤ seq₁[s] := hle ⟨s, hs₁⟩
  let zeroChar : Fin d := ⟨0, hd⟩
  let symMap : VarSym d → VarSym d := fun
    | Sum.inl c => Sum.inl c
    | Sum.inr m => if m < seq₂[s] then Sum.inr m else Sum.inl zeroChar
  let v₂ : FinVarWord d := List.ofFn fun j : Fin (sectionTotal seq₂) =>
    symMap (v₁[(proj j).val]'(by rw [hv₁len]; exact (proj j).isLt))
  have hv₂len : v₂.length = sectionTotal seq₂ := List.length_ofFn
  have hv₂_first_pos : ∀ m < seq₂[s],
      let j₀ : ℕ := sectionOffset seq₂ s + m
      ∃ hj₀ : j₀ < sectionTotal seq₂,
        (proj ⟨j₀, hj₀⟩).val = sectionOffset seq₁ s + m ∧
        v₂[j₀]'(by rw [hv₂len]; exact hj₀) = Sum.inr m := by
    intro m hm
    have hj₀_sec : sectionOffset seq₂ s + m ∈ sectionInterval seq₂ s := by
      rw [mem_sectionInterval, sectionOffset_succ_of_lt seq₂ hs₂]
      exact ⟨Nat.le_add_right _ _, by omega⟩
    have hj₀ : sectionOffset seq₂ s + m < sectionTotal seq₂ :=
      Finset.mem_range.mp (sectionInterval_subset_range _ s hj₀_sec)
    obtain ⟨hproj_eq, _⟩ := hproj_mem hs₂ (j := ⟨sectionOffset seq₂ s + m, hj₀⟩) hj₀_sec
    have hproj_val : (proj ⟨sectionOffset seq₂ s + m, hj₀⟩).val = sectionOffset seq₁ s + m := by
      rw [hproj_eq, Nat.add_sub_cancel_left]
    have hfirst_m : firstOccFin v₁ m = sectionOffset seq₁ s + m :=
      firstOccFin_eq_sectionOffset_add hs₁ hv₁range hv₁ord hv₁first (hm.trans_le hle_s)
    have hm_occ : varOccursFin v₁ m :=
      mem_occurringVarsFin.mp (hv₁range.symm ▸ Finset.mem_range.mpr (hm.trans_le hle_s))
    have hv₁_at := getElem_firstOccFin hm_occ
    refine ⟨hj₀, hproj_val, ?_⟩
    simp only [v₂, List.getElem_ofFn, symMap]
    have hproj_lt_v₁ : (proj ⟨sectionOffset seq₂ s + m, hj₀⟩).val < v₁.length := by
      rw [hv₁len]; exact (proj ⟨sectionOffset seq₂ s + m, hj₀⟩).isLt
    have hv₁_eq : v₁[(proj ⟨sectionOffset seq₂ s + m, hj₀⟩).val]'hproj_lt_v₁ = Sum.inr m := by
      simpa [hproj_val, ← hfirst_m] using hv₁_at
    simp [hv₁_eq, hm]
  have hv₂_occ : ∀ m, varOccursFin v₂ m ↔ m < seq₂[s] := fun m => by
    constructor
    · intro hm_occ
      obtain ⟨j, hj, hjv⟩ := varOccursFin_exists hm_occ
      have hj' : j < sectionTotal seq₂ := by rw [← hv₂len]; exact hj
      have hjv' : v₂[j]'(by rw [hv₂len]; exact hj') = Sum.inr m := hjv
      simp only [v₂, List.getElem_ofFn] at hjv'
      cases h : v₁[(proj ⟨j, hj'⟩).val]'(by rw [hv₁len]; exact (proj ⟨j, hj'⟩).isLt) with
      | inl c => simp [symMap, h] at hjv'
      | inr m' =>
        simp only [symMap, h] at hjv'
        split_ifs at hjv' with hm'
        · simp only [Sum.inr.injEq] at hjv'; exact hjv' ▸ hm'
    · intro hm
      obtain ⟨hj₀, _, hget⟩ := hv₂_first_pos m hm
      exact varOccursFin_intro (by rw [hv₂len]; exact hj₀) hget
  have hv₂_range : occurringVarsFin v₂ = Finset.range seq₂[s] := by
    ext m; rw [mem_occurringVarsFin, hv₂_occ, Finset.mem_range]
  have hv₂_first : ∀ m (hm : m < seq₂[s]), firstOccFin v₂ m = sectionOffset seq₂ s + m := by
    intro m hm
    obtain ⟨hj₀, hproj_val, hget⟩ := hv₂_first_pos m hm
    have hm₂ : varOccursFin v₂ m := (hv₂_occ m).mpr hm
    refine le_antisymm
      (firstOccFin_le_of_mem_varPosFin (varPosFin_intro (by rw [hv₂len]; exact hj₀) hget)) ?_
    have hf := firstOccFin_mem_varPosFin hm₂
    have hflt : firstOccFin v₂ m < sectionTotal seq₂ := by
      rw [← hv₂len]; exact varPosFin_lt_length hf
    have hfget := varPosFin_getElem hf
    simp only [v₂, List.getElem_ofFn] at hfget
    cases h : v₁[(proj ⟨firstOccFin v₂ m, hflt⟩).val]'(
        by rw [hv₁len]; exact (proj ⟨firstOccFin v₂ m, hflt⟩).isLt) with
    | inl c => rw [h] at hfget; cases hfget
    | inr m' =>
      rw [h] at hfget
      dsimp only [symMap] at hfget
      by_cases hm' : m' < seq₂[s]
      · rw [ite_eq_left hm'] at hfget
        have hmeq : m' = m := Sum.inr.inj hfget
        have h₁ : v₁[(proj ⟨firstOccFin v₂ m, hflt⟩).val]'(
            by rw [hv₁len]; exact (proj ⟨firstOccFin v₂ m, hflt⟩).isLt) = Sum.inr m := by
          rw [h, hmeq]
        have hle_f₁ : firstOccFin v₁ m ≤ (proj ⟨firstOccFin v₂ m, hflt⟩).val :=
          firstOccFin_le_of_mem_varPosFin
            (varPosFin_intro (by rw [hv₁len]; exact (proj ⟨firstOccFin v₂ m, hflt⟩).isLt) h₁)
        rw [firstOccFin_eq_sectionOffset_add hs₁ hv₁range hv₁ord hv₁first (hm.trans_le hle_s),
          ← hproj_val] at hle_f₁
        by_contra! hlt_j
        exact (hproj_strict hlt_j).not_ge hle_f₁
      · rw [ite_eq_right hm'] at hfget; cases hfget
  have hv₂_ord : IsVarOrderedFin v₂ := isVarOrderedFin_intro fun m₁ m₂ hm₁ hm₂ hlt => by
    rw [hv₂_first m₁ ((hv₂_occ m₁).mp hm₁), hv₂_first m₂ ((hv₂_occ m₂).mp hm₂)]
    omega
  have hv₂_firstSet : firstOccSetFin v₂ = sectionInterval seq₂ s := by
    ext t; simp only [mem_firstOccSetFin, hv₂_occ, mem_sectionInterval,
      sectionOffset_succ_of_lt seq₂ hs₂]
    constructor
    · rintro ⟨m, hm, rfl⟩; rw [hv₂_first m hm]; exact ⟨Nat.le_add_right _ _, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨t - sectionOffset seq₂ s, by omega, by
        rw [hv₂_first _ (by omega)]; omega⟩
  have hN₁ : IsNVarWord d seq₁[s] v₁ :=
    isNVarWord_intro (by rw [hv₁range, Finset.card_range]) hv₁ord
  have hN₂ : IsNVarWord d seq₂[s] v₂ :=
    isNVarWord_intro (by rw [hv₂_range, Finset.card_range]) hv₂_ord
  have heval_rel : ∀ b : Fin seq₂[s] → Fin d,
      (fun j => evalFinToCube hd v₁ (fun i : Fin seq₁[s] =>
        if hi : i.val < seq₂[s] then b ⟨i.val, hi⟩ else zeroChar) (proj j)) =
      evalFinToCube hd v₂ b := by
    intro b
    funext j
    have hj_v₁ : (proj j).val < v₁.length := by rw [hv₁len]; exact (proj j).isLt
    have hj_v₂ : j.val < v₂.length := by rw [hv₂len]; exact j.isLt
    have hv₂_at : v₂[j.val]'hj_v₂ = symMap (v₁[(proj j).val]'hj_v₁) := by simp [v₂]
    cases hv₁j : v₁[(proj j).val]'hj_v₁ with
    | inl c =>
      have hv₂_inl : v₂[j.val]'hj_v₂ = Sum.inl c := by rw [hv₂_at, hv₁j]
      rw [evalFinToCube_of_inl hd hv₁len hN₁ _ (proj j) hv₁j,
        evalFinToCube_of_inl hd hv₂len hN₂ b j hv₂_inl]
    | inr m =>
      rw [evalFinToCube_of_inr_range hd hv₁len hN₁ hv₁range _ (proj j) hv₁j]
      dsimp only []
      by_cases hm₂ : m < seq₂[s]
      · have hv₂_inr : v₂[j.val]'hj_v₂ = Sum.inr m := by
          rw [hv₂_at, hv₁j]; simp [symMap, hm₂]
        rw [evalFinToCube_of_inr_range hd hv₂len hN₂ hv₂_range b j hv₂_inr,
          dite_eq_left hm₂]
      · have hv₂_inl : v₂[j.val]'hj_v₂ = Sum.inl zeroChar := by
          rw [hv₂_at, hv₁j]; simp [symMap, hm₂]
        rw [evalFinToCube_of_inl hd hv₂len hN₂ b j hv₂_inl,
          dite_eq_right hm₂]
  refine (isSectionallyHomogeneous_iff_canon hd seq₂ f₂).mpr
    ⟨s, hs₂, v₂, hv₂len, hv₂_range, hv₂_ord, hv₂_firstSet, fun a b => ?_⟩
  have h1 := congrArg f₂ (heval_rel a)
  have h2 := congrArg f₂ (heval_rel b)
  rw [← h1, ← h2]
  exact hmono₁ _ _

/-- Alphabet and color enlargement monotonicity for `EnshFin`: if `d₁ ≤ d₂`, `k₁ ≤ k₂`, and
`EnshFin d₁ k₁ seq` holds, then `EnshFin d₂ k₂ seq` holds. -/
theorem enshFin_of_le_alphabet_color {d₁ d₂ k₁ k₂ : ℕ}
    (hd : d₁ ≤ d₂) (hk : k₁ ≤ k₂) {seq : List ℕ}
    (hensh : EnshFin d₁ k₁ seq) : EnshFin d₂ k₂ seq := by
  by_cases hd₁0 : d₁ = 0
  · subst hd₁0
    obtain ⟨f₁, hf₁⟩ := hensh
    by_cases hnil : seq = []
    · subst hnil
      exact ⟨fun _ => (f₁ Fin.elim0).castLE hk, not_isSectionallyHomogeneous_nil _⟩
    · exact (hf₁ (isSectionallyHomogeneous_zero_alphabet hnil f₁)).elim
  have hd₁ : 0 < d₁ := Nat.pos_of_ne_zero hd₁0
  have hd₂ : 0 < d₂ := lt_of_lt_of_le hd₁ hd
  obtain ⟨f₁, hf₁⟩ := hensh
  let clamp : Fin d₂ → Fin d₁ := fun x => if hx : x.val < d₁ then ⟨x.val, hx⟩ else ⟨0, hd₁⟩
  let f₂ : CubeColoring d₂ k₂ (sectionTotal seq) := fun a =>
    (f₁ (fun i => clamp (a i))).castLE hk
  refine ⟨f₂, fun hhom => hf₁ ?_⟩
  obtain ⟨s, hs, v₂, hv₂len, hv₂range, hv₂ord, hv₂first, hmono₂⟩ :=
    (isSectionallyHomogeneous_iff_canon hd₂ seq f₂).mp hhom
  let symClamp : VarSym d₂ → VarSym d₁
    | Sum.inl c => Sum.inl (clamp c)
    | Sum.inr m => Sum.inr m
  let v₁ : FinVarWord d₁ := v₂.map symClamp
  have hv₁len : v₁.length = sectionTotal seq := by simpa [v₁] using hv₂len
  have hv₁_occ : ∀ m, varOccursFin v₁ m ↔ varOccursFin v₂ m := fun m => by
    simp only [varOccursFin_iff_mem, v₁, List.mem_map]
    constructor
    · rintro ⟨sym, hmem, hsym⟩
      cases sym with
      | inl c => simp [symClamp] at hsym
      | inr m' =>
        simp only [symClamp, Sum.inr.injEq] at hsym
        rw [← hsym]; exact hmem
    · intro hm; exact ⟨Sum.inr m, hm, rfl⟩
  have hv₁_range : occurringVarsFin v₁ = Finset.range seq[s] := by
    rw [← hv₂range]; ext m; simp only [mem_occurringVarsFin]
    exact hv₁_occ m
  have hv₁_first : ∀ m, firstOccFin v₁ m = firstOccFin v₂ m := fun m => by
    by_cases hm : varOccursFin v₂ m
    · have hm₁ : varOccursFin v₁ m := (hv₁_occ m).mpr hm
      have hlt_v₁ : firstOccFin v₂ m < v₁.length := by simpa [v₁] using firstOccFin_lt_length hm
      have hget_v₁ : v₁[firstOccFin v₂ m]'hlt_v₁ = Sum.inr m := by
        simp only [v₁, List.getElem_map]
        rw [getElem_firstOccFin hm]
      refine le_antisymm (firstOccFin_le_of_mem_varPosFin (varPosFin_intro hlt_v₁ hget_v₁)) ?_
      have hf := firstOccFin_mem_varPosFin hm₁
      have hlt : firstOccFin v₁ m < v₂.length := by simpa [v₁] using varPosFin_lt_length hf
      have hget := varPosFin_getElem hf
      simp only [v₁, List.getElem_map] at hget
      cases h : v₂[firstOccFin v₁ m]'hlt with
      | inl c => rw [h] at hget; cases hget
      | inr m' =>
        rw [h] at hget
        have hmeq : m' = m := Sum.inr.inj hget
        have hv₂_eq : v₂[firstOccFin v₁ m]'hlt = Sum.inr m := by rw [h, hmeq]
        exact firstOccFin_le_of_mem_varPosFin (varPosFin_intro hlt hv₂_eq)
    · rw [firstOccFin_eq_length_of_not_occurs (mt (hv₁_occ m).mp hm),
        firstOccFin_eq_length_of_not_occurs hm]
      simp [v₁]
  have hv₁_ord : IsVarOrderedFin v₁ := isVarOrderedFin_intro fun m₁ m₂ h₁ h₂ hlt => by
    rw [hv₁_first, hv₁_first]
    exact hv₂ord.lt ((hv₁_occ m₁).mp h₁) ((hv₁_occ m₂).mp h₂) hlt
  have hv₁_firstSet : firstOccSetFin v₁ = sectionInterval seq s := by
    rw [← hv₂first]; ext t; simp only [mem_firstOccSetFin]
    exact ⟨fun ⟨m, hm, ht⟩ => ⟨m, (hv₁_occ m).mp hm, hv₁_first m ▸ ht⟩,
      fun ⟨m, hm, ht⟩ => ⟨m, (hv₁_occ m).mpr hm, (hv₁_first m).symm ▸ ht⟩⟩
  have hN₁ : IsNVarWord d₁ seq[s] v₁ :=
    isNVarWord_intro (by rw [hv₁_range, Finset.card_range]) hv₁_ord
  have hN₂ : IsNVarWord d₂ seq[s] v₂ :=
    isNVarWord_intro (by rw [hv₂range, Finset.card_range]) hv₂ord
  have heval_clamp : ∀ a : Fin seq[s] → Fin d₁,
      evalFinToCube hd₁ v₁ a =
        fun i => clamp (evalFinToCube hd₂ v₂ (fun r => (a r).castLE hd) i) := fun a => by
    funext i
    have hi₁ : i.val < v₁.length := by rw [hv₁len]; exact i.isLt
    have hi₂ : i.val < v₂.length := by rw [hv₂len]; exact i.isLt
    have hv₁_at : v₁[i.val]'hi₁ = symClamp (v₂[i.val]'hi₂) := by simp [v₁]
    cases hv₂i : v₂[i.val]'hi₂ with
    | inl c =>
      have hv₁_inl : v₁[i.val]'hi₁ = Sum.inl (clamp c) := by rw [hv₁_at, hv₂i]
      rw [evalFinToCube_of_inl hd₁ hv₁len hN₁ a i hv₁_inl,
        evalFinToCube_of_inl hd₂ hv₂len hN₂ _ i hv₂i]
    | inr m =>
      have hv₁_inr : v₁[i.val]'hi₁ = Sum.inr m := by rw [hv₁_at, hv₂i]
      rw [evalFinToCube_of_inr_range hd₁ hv₁len hN₁ hv₁_range a i hv₁_inr,
        evalFinToCube_of_inr_range hd₂ hv₂len hN₂ hv₂range (fun r => (a r).castLE hd) i hv₂i]
      have hm_lt : m < seq[s] := by
        have : m ∈ occurringVarsFin v₂ := mem_occurringVarsFin.mpr (varOccursFin_intro hi₂ hv₂i)
        rwa [hv₂range, Finset.mem_range] at this
      have ha_lt : (a ⟨m, hm_lt⟩).val < d₁ := (a ⟨m, hm_lt⟩).isLt
      ext; simp [clamp, ha_lt]
  refine (isSectionallyHomogeneous_iff_canon hd₁ seq f₁).mpr
    ⟨s, hs, v₁, hv₁len, hv₁_range, hv₁_ord, hv₁_firstSet, fun a b => ?_⟩
  have heq := congrArg Fin.val (hmono₂ (fun r => (a r).castLE hd) (fun r => (b r).castLE hd))
  simp only [f₂, Fin.val_castLE] at heq
  rw [← heval_clamp a, ← heval_clamp b] at heq
  exact Fin.ext heq

end Papers.arxiv_2012_13588
