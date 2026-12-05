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

public import Papers.arxiv_2012_13588.EnshProperty
public import Mathlib.Combinatorics.HalesJewett
import Mathlib.Tactic.FinCases

/-!
# Concrete Witnesses, Hales–Jewett, and Disjoint-Support Lemmas for $\mathrm{Ensh}_k^d$

This module formalizes the concrete $\mathrm{Ensh}_2^2$ witnesses (`[2, 2]`, `[2, 2, 2]`, `[n]`),
the equivalence between constant-section $\mathrm{Ensh}_k^d$ and Mathlib's Hales–Jewett theorem,
$\neg \mathrm{Ensh}_2^2(1n)$, and the search-argument disjoint-support lemma, all in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2012_13588.enshFin_singleton`,
  `Papers.arxiv_2012_13588.enshFin_two_two`,
  `Papers.arxiv_2012_13588.enshFin_two_two_two`: concrete witnesses for $\mathrm{Ensh}_2^2$.
* `Papers.arxiv_2012_13588.halesJewett_finite_words`,
  `Papers.arxiv_2012_13588.not_enshFin_replicate`,
  `Papers.arxiv_2012_13588.not_ensh_const_iff_halesJewett`: Hales–Jewett theorem and its
  constant-section equivalence.
* `Papers.arxiv_2012_13588.not_enshFin_one_cons`,
  `Papers.arxiv_2012_13588.exists_disjoint_zero_supports`: $\neg \mathrm{Ensh}_2^2(1n)$ and the
  search-argument disjoint-support lemma.

## Source correspondence

* Section 3, Proposition 3.3:
  `enshFin_two_two`, `enshFin_two_two_two`, `enshFin_singleton`.
* Section 4, Hales–Jewett theorem, Proposition 4.2,
  Remark 4.3: `halesJewett_finite_words`, `not_enshFin_replicate`,
  `not_ensh_const_iff_halesJewett`.
* Section 4, Proposition (lines 1200–1224): `not_enshFin_one_cons`.
* Section 4, Lemma 4.5: `exists_disjoint_zero_supports`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_13588

/-! ### Concrete witnesses of $\mathrm{Ensh}_2^2$ -/

/-- For every $n > 0$, $\mathrm{Ensh}_2^2(n)$ holds, witnessed by
$f(\vec{a}) = \vec{a}(0) \bmod 2$. -/
theorem enshFin_singleton {n : ℕ} (hn : 0 < n) :
    EnshFin 2 2 [n] := by
  have htot : sectionTotal [n] = n := by simp
  let idx0 : Fin (sectionTotal [n]) := ⟨0, by rw [htot]; exact hn⟩
  let f : CubeColoring 2 2 (sectionTotal [n]) := fun a => a idx0
  refine enshFin_intro f fun hhom => ?_
  obtain ⟨s, hs, v, hvlen, hvrange, hvord, hfirst, hmono⟩ :=
    (isSectionallyHomogeneousCanon_def _ _ _).mp
      ((isSectionallyHomogeneous_iff_canon (by omega) [n] f).mp hhom)
  have hs0 : s = 0 := Nat.lt_one_iff.mp hs
  subst hs0
  have hfirst0 : firstOccFin v 0 = 0 := by
    simpa using firstOccFin_eq_sectionOffset_add hs hvrange hvord hfirst (by simpa using hn)
  have hm0 : varOccursFin v 0 :=
    mem_occurringVarsFin.mp (hvrange.symm ▸ Finset.mem_range.mpr (by simpa using hn))
  have hN : IsNVarWord 2 [n][0] v :=
    isNVarWord_intro (by rw [hvrange, Finset.card_range]) hvord
  let a₀ : Fin [n][0] → Fin 2 := fun _ => 0
  let a₁ : Fin [n][0] → Fin 2 := fun _ => 1
  have hv0 : v[0]'(by rw [hvlen, htot]; exact hn) = Sum.inr 0 := by
    simpa [hfirst0] using getElem_firstOccFin hm0
  have h0_eq : evalFinToCube (by omega) v a₀ idx0 = 0 :=
    evalFinToCube_of_inr_range (by omega) hvlen hN hvrange a₀ idx0 hv0
  have h1_eq : evalFinToCube (by omega) v a₁ idx0 = 1 :=
    evalFinToCube_of_inr_range (by omega) hvlen hN hvrange a₁ idx0 hv0
  have hc := hmono a₀ a₁
  dsimp only [f] at hc
  rw [h0_eq, h1_eq] at hc
  exact absurd hc (by decide)

private theorem nat_lt_two_cases {m : ℕ} (hm : m < 2) : m = 0 ∨ m = 1 := by omega

private theorem fin2_eq_zero_or_one (c : Fin 2) : c = 0 ∨ c = 1 := by
  rcases nat_lt_two_cases c.isLt with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

private theorem evalFinToCube_twoVars_eq {N : ℕ} {v : FinVarWord 2} (hvlen : v.length = N)
    (hvrange : occurringVarsFin v = Finset.range 2) (hvord : IsVarOrderedFin v)
    (x₀ x₁ : Fin 2) (t : Fin N) :
    evalFinToCube (by omega) v (fun i : Fin 2 => if i.val = 0 then x₀ else x₁) t =
      match v[t.val]'(by rw [hvlen]; exact t.isLt) with
      | Sum.inl c => c
      | Sum.inr m => if m = 0 then x₀ else x₁ := by
  have hN : IsNVarWord 2 2 v :=
    isNVarWord_intro (by rw [hvrange, Finset.card_range]) hvord
  cases hvt : v[t.val]'(by rw [hvlen]; exact t.isLt) with
  | inl c => exact evalFinToCube_of_inl (by omega) hvlen hN _ t hvt
  | inr m =>
    rw [evalFinToCube_of_inr_range (by omega) hvlen hN hvrange _ t hvt]

private theorem evalFinToCube_twoVars_eq' {N : ℕ} {v : FinVarWord 2} (hvlen : v.length = N)
    (hvrange : occurringVarsFin v = Finset.range 2) (hvord : IsVarOrderedFin v)
    (a : Fin 2 → Fin 2) (t : Fin N) :
    evalFinToCube (by omega) v a t =
      match v[t.val]'(by rw [hvlen]; exact t.isLt) with
      | Sum.inl c => c
      | Sum.inr m => if m = 0 then a 0 else a 1 := by
  have ha : a = fun i : Fin 2 => if i.val = 0 then a 0 else a 1 := by
    funext i
    rcases nat_lt_two_cases i.isLt with hi | hi
    · have : i = 0 := Fin.ext hi
      subst this; rfl
    · have : i = 1 := Fin.ext hi
      subst this; rfl
  conv_lhs => rw [ha]
  exact evalFinToCube_twoVars_eq hvlen hvrange hvord (a 0) (a 1) t

private theorem eq_inl_of_lt_sectionOffset {d : ℕ} {seq : List ℕ} {s : ℕ} (hs : s < seq.length)
    {v : FinVarWord d} (hvrange : occurringVarsFin v = Finset.range seq[s])
    (hvord : IsVarOrderedFin v) (hfirst : firstOccSetFin v = sectionInterval seq s)
    {t : ℕ} (ht_len : t < v.length) (ht : t < sectionOffset seq s) :
    ∃ c : Fin d, v[t]'ht_len = Sum.inl c := by
  cases h : v[t]'ht_len with
  | inl c => exact ⟨c, rfl⟩
  | inr m =>
    have hm : m < seq[s] := by
      have : m ∈ occurringVarsFin v := mem_occurringVarsFin.mpr (varOccursFin_intro ht_len h)
      rwa [hvrange, Finset.mem_range] at this
    have h1 : firstOccFin v m ≤ t := firstOccFin_le_of_mem_varPosFin (varPosFin_intro ht_len h)
    have h2 : firstOccFin v m = sectionOffset seq s + m :=
      firstOccFin_eq_sectionOffset_add hs hvrange hvord hfirst hm
    omega

/-- $\mathrm{Ensh}_2^2(22)$ holds, witnessed by
$f(\vec{a}) = \vec{a}(0) + \vec{a}(1) + \vec{a}(2) \bmod 2$. -/
theorem enshFin_two_two : EnshFin 2 2 [2, 2] := by
  have htot : sectionTotal [2, 2] = 4 := by simp
  let f : CubeColoring 2 2 (sectionTotal [2, 2]) := fun a =>
    a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩
  refine enshFin_intro f fun hhom => ?_
  obtain ⟨s, hs, v, hvlen, hvrange, hvord, hfirst, hmono⟩ :=
    (isSectionallyHomogeneousCanon_def _ _ _).mp
      ((isSectionallyHomogeneous_iff_canon (by omega) [2, 2] f).mp hhom)
  have hs_cases : s = 0 ∨ s = 1 := by simp at hs; omega
  rcases hs_cases with rfl | rfl
  · have h0lt : 0 < [2, 2][0] := Nat.zero_lt_two
    have h1lt : 1 < [2, 2][0] := Nat.one_lt_two
    have h0 : firstOccFin v 0 = 0 := by
      simpa using firstOccFin_eq_sectionOffset_add hs hvrange hvord hfirst h0lt
    have h1 : firstOccFin v 1 = 1 := by
      simpa using firstOccFin_eq_sectionOffset_add hs hvrange hvord hfirst h1lt
    have h2lt : 2 < v.length := by rw [hvlen, htot]; omega
    have hm0 : varOccursFin v 0 :=
      mem_occurringVarsFin.mp (hvrange.symm ▸ Finset.mem_range.mpr h0lt)
    have hm1 : varOccursFin v 1 :=
      mem_occurringVarsFin.mp (hvrange.symm ▸ Finset.mem_range.mpr h1lt)
    have hv0 : v[0]'(by rw [hvlen, htot]; omega) = Sum.inr 0 := by
      simpa [h0] using getElem_firstOccFin hm0
    have hv1 : v[1]'(by rw [hvlen, htot]; omega) = Sum.inr 1 := by
      simpa [h1] using getElem_firstOccFin hm1
    have hrange2 : occurringVarsFin v = Finset.range 2 := hvrange
    let a00 : Fin [2, 2][0] → Fin 2 := fun _ => 0
    let a01 : Fin [2, 2][0] → Fin 2 := fun i => if i.val = 0 then 0 else 1
    let a10 : Fin [2, 2][0] → Fin 2 := fun i => if i.val = 0 then 1 else 0
    have heval : ∀ (a : Fin [2, 2][0] → Fin 2) (t : Fin (sectionTotal [2, 2])),
        evalFinToCube (by omega) v a t =
          match v[t.val]'(by rw [hvlen]; exact t.isLt) with
          | Sum.inl c => c
          | Sum.inr m => if m = 0 then a ⟨0, h0lt⟩ else a ⟨1, h1lt⟩ := fun a t =>
      evalFinToCube_twoVars_eq' hvlen hrange2 hvord a t
    cases hv2 : v[2]'h2lt with
    | inl c =>
      have hc := hmono a00 a10
      dsimp only [f] at hc
      rw [heval a00 ⟨0, by omega⟩, heval a00 ⟨1, by omega⟩, heval a00 ⟨2, by omega⟩,
        heval a10 ⟨0, by omega⟩, heval a10 ⟨1, by omega⟩, heval a10 ⟨2, by omega⟩,
        hv0, hv1, hv2] at hc
      dsimp only [a00, a10] at hc
      rcases fin2_eq_zero_or_one c with rfl | rfl <;>
        exact absurd (congrArg Fin.val hc) (by simp [Fin.add_def])
    | inr m =>
      have hm : m < 2 := by
        have : m ∈ occurringVarsFin v := mem_occurringVarsFin.mpr (varOccursFin_intro h2lt hv2)
        simpa [hvrange] using this
      rcases nat_lt_two_cases hm with rfl | rfl
      · have hc := hmono a00 a01
        dsimp only [f] at hc
        rw [heval a00 ⟨0, by omega⟩, heval a00 ⟨1, by omega⟩, heval a00 ⟨2, by omega⟩,
          heval a01 ⟨0, by omega⟩, heval a01 ⟨1, by omega⟩, heval a01 ⟨2, by omega⟩,
          hv0, hv1, hv2] at hc
        dsimp only [a00, a01] at hc
        exact absurd (congrArg Fin.val hc) (by simp [Fin.add_def])
      · have hc := hmono a00 a10
        dsimp only [f] at hc
        rw [heval a00 ⟨0, by omega⟩, heval a00 ⟨1, by omega⟩, heval a00 ⟨2, by omega⟩,
          heval a10 ⟨0, by omega⟩, heval a10 ⟨1, by omega⟩, heval a10 ⟨2, by omega⟩,
          hv0, hv1, hv2] at hc
        dsimp only [a00, a10] at hc
        exact absurd (congrArg Fin.val hc) (by simp [Fin.add_def])
  · have h0lt : 0 < [2, 2][1] := Nat.zero_lt_two
    have h2 : firstOccFin v 0 = 2 := by
      simpa using firstOccFin_eq_sectionOffset_add hs hvrange hvord hfirst h0lt
    have h0len : 0 < v.length := by rw [hvlen, htot]; omega
    have h1len : 1 < v.length := by rw [hvlen, htot]; omega
    obtain ⟨c₀, hv0⟩ := eq_inl_of_lt_sectionOffset hs hvrange hvord hfirst h0len (by simp)
    obtain ⟨c₁, hv1⟩ := eq_inl_of_lt_sectionOffset hs hvrange hvord hfirst h1len (by simp)
    have hm0 : varOccursFin v 0 :=
      mem_occurringVarsFin.mp (hvrange.symm ▸ Finset.mem_range.mpr h0lt)
    have hv2 : v[2]'(by rw [hvlen, htot]; omega) = Sum.inr 0 := by
      simpa [h2] using getElem_firstOccFin hm0
    have hrange2 : occurringVarsFin v = Finset.range 2 := hvrange
    let a0 : Fin [2, 2][1] → Fin 2 := fun _ => 0
    let a1 : Fin [2, 2][1] → Fin 2 := fun _ => 1
    have heval : ∀ (a : Fin [2, 2][1] → Fin 2) (t : Fin (sectionTotal [2, 2])),
        evalFinToCube (by omega) v a t =
          match v[t.val]'(by rw [hvlen]; exact t.isLt) with
          | Sum.inl c => c
          | Sum.inr m => if m = 0 then a ⟨0, h0lt⟩ else a ⟨1, Nat.one_lt_two⟩ := fun a t =>
      evalFinToCube_twoVars_eq' hvlen hrange2 hvord a t
    have hc := hmono a0 a1
    dsimp only [f] at hc
    rw [heval a0 ⟨0, by omega⟩, heval a0 ⟨1, by omega⟩, heval a0 ⟨2, by omega⟩,
      heval a1 ⟨0, by omega⟩, heval a1 ⟨1, by omega⟩, heval a1 ⟨2, by omega⟩,
      hv0, hv1, hv2] at hc
    dsimp only [a0, a1] at hc
    rcases fin2_eq_zero_or_one c₀ with rfl | rfl <;>
      rcases fin2_eq_zero_or_one c₁ with rfl | rfl <;>
      exact absurd (congrArg Fin.val hc) (by simp [Fin.add_def])

/-- $\mathrm{Ensh}_2^2(222)$ holds, witnessed by
$f(\vec{a}) = I(\vec{a}(0) + \vec{a}(1) > 0) + \vec{a}(2) + \vec{a}(3) + \vec{a}(4) \bmod 2$. -/
theorem enshFin_two_two_two : EnshFin 2 2 [2, 2, 2] := by
  have htot : sectionTotal [2, 2, 2] = 6 := by simp
  let f : CubeColoring 2 2 (sectionTotal [2, 2, 2]) := fun a =>
    let ind : ℕ := if 0 < (a ⟨0, by omega⟩).val + (a ⟨1, by omega⟩).val then 1 else 0
    ⟨(ind + (a ⟨2, by omega⟩).val + (a ⟨3, by omega⟩).val + (a ⟨4, by omega⟩).val) % 2,
      Nat.mod_lt _ (by decide)⟩
  refine enshFin_intro f fun hhom => ?_
  obtain ⟨s, hs, v, hvlen, hvrange, hvord, hfirst, hmono⟩ :=
    (isSectionallyHomogeneousCanon_def _ _ _).mp
      ((isSectionallyHomogeneous_iff_canon (by omega) [2, 2, 2] f).mp hhom)
  have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 := by simp at hs; omega
  rcases hs_cases with rfl | rfl | rfl
  · have h0lt : 0 < [2, 2, 2][0] := Nat.zero_lt_two
    have h1lt : 1 < [2, 2, 2][0] := Nat.one_lt_two
    have h0 : firstOccFin v 0 = 0 := by
      simpa using firstOccFin_eq_sectionOffset_add hs hvrange hvord hfirst h0lt
    have h1 : firstOccFin v 1 = 1 := by
      simpa using firstOccFin_eq_sectionOffset_add hs hvrange hvord hfirst h1lt
    have hm0 : varOccursFin v 0 :=
      mem_occurringVarsFin.mp (hvrange.symm ▸ Finset.mem_range.mpr h0lt)
    have hm1 : varOccursFin v 1 :=
      mem_occurringVarsFin.mp (hvrange.symm ▸ Finset.mem_range.mpr h1lt)
    have hv0 : v[0]'(by rw [hvlen, htot]; omega) = Sum.inr 0 := by
      simpa [h0] using getElem_firstOccFin hm0
    have hv1 : v[1]'(by rw [hvlen, htot]; omega) = Sum.inr 1 := by
      simpa [h1] using getElem_firstOccFin hm1
    let a00 : Fin [2, 2, 2][0] → Fin 2 := fun _ => 0
    let a01 : Fin [2, 2, 2][0] → Fin 2 := fun i => if i.val = 0 then 0 else 1
    let a10 : Fin [2, 2, 2][0] → Fin 2 := fun i => if i.val = 0 then 1 else 0
    let a11 : Fin [2, 2, 2][0] → Fin 2 := fun _ => 1
    have hsum :
        ((f (evalFinToCube (by omega) v a00)).val + (f (evalFinToCube (by omega) v a01)).val +
         (f (evalFinToCube (by omega) v a10)).val +
         (f (evalFinToCube (by omega) v a11)).val) % 2 = 0 := by
      have e1 := congrArg Fin.val (hmono a00 a01)
      have e2 := congrArg Fin.val (hmono a00 a10)
      have e3 := congrArg Fin.val (hmono a00 a11)
      omega
    have hm_lt : ∀ t (ht : t < v.length) m, v[t]'ht = Sum.inr m → m < 2 := fun t ht m hvt => by
      have : m ∈ occurringVarsFin v := mem_occurringVarsFin.mpr (varOccursFin_intro ht hvt)
      simpa [hvrange] using this
    let symVal : VarSym 2 → Fin 2 → Fin 2 → ℕ := fun sym x₀ x₁ =>
      match sym with
      | Sum.inl c => c.val
      | Sum.inr m => if m = 0 then x₀.val else x₁.val
    have hsym_even : ∀ sym : VarSym 2, (∀ m, sym = Sum.inr m → m < 2) →
        (symVal sym 0 0 + symVal sym 0 1 + symVal sym 1 0 + symVal sym 1 1) % 2 = 0 := by
      intro sym hsym
      cases sym with
      | inl c => rcases fin2_eq_zero_or_one c with rfl | rfl <;> simp [symVal]
      | inr m =>
        rcases nat_lt_two_cases (hsym m rfl) with rfl | rfl <;> simp [symVal]
    have e2 := hsym_even (v[2]'(by rw [hvlen, htot]; omega))
      (hm_lt 2 (by rw [hvlen, htot]; omega))
    have e3 := hsym_even (v[3]'(by rw [hvlen, htot]; omega))
      (hm_lt 3 (by rw [hvlen, htot]; omega))
    have e4 := hsym_even (v[4]'(by rw [hvlen, htot]; omega))
      (hm_lt 4 (by rw [hvlen, htot]; omega))
    have hrange2 : occurringVarsFin v = Finset.range 2 := hvrange
    have hcoord_val : ∀ (a : Fin [2, 2, 2][0] → Fin 2) (t : Fin (sectionTotal [2, 2, 2])),
        (evalFinToCube (by omega) v a t).val =
          symVal (v[t.val]'(by rw [hvlen]; exact t.isLt)) (a ⟨0, h0lt⟩) (a ⟨1, h1lt⟩) := by
      intro a t
      rw [evalFinToCube_twoVars_eq' hvlen hrange2 hvord a t]
      cases v[t.val]'(by rw [hvlen]; exact t.isLt) with
      | inl c => rfl
      | inr m => dsimp only [symVal]; split_ifs <;> rfl
    dsimp only [f] at hsum
    rw [hcoord_val a00 ⟨0, by omega⟩, hcoord_val a00 ⟨1, by omega⟩,
      hcoord_val a00 ⟨2, by omega⟩, hcoord_val a00 ⟨3, by omega⟩, hcoord_val a00 ⟨4, by omega⟩,
      hcoord_val a01 ⟨0, by omega⟩, hcoord_val a01 ⟨1, by omega⟩,
      hcoord_val a01 ⟨2, by omega⟩, hcoord_val a01 ⟨3, by omega⟩, hcoord_val a01 ⟨4, by omega⟩,
      hcoord_val a10 ⟨0, by omega⟩, hcoord_val a10 ⟨1, by omega⟩,
      hcoord_val a10 ⟨2, by omega⟩, hcoord_val a10 ⟨3, by omega⟩, hcoord_val a10 ⟨4, by omega⟩,
      hcoord_val a11 ⟨0, by omega⟩, hcoord_val a11 ⟨1, by omega⟩,
      hcoord_val a11 ⟨2, by omega⟩, hcoord_val a11 ⟨3, by omega⟩, hcoord_val a11 ⟨4, by omega⟩,
      hv0, hv1] at hsum
    dsimp only [symVal, a00, a01, a10, a11] at hsum
    simp only [Fin.val_zero, Fin.val_one] at hsum
    have hsum_mod :
        ((symVal (v[2]'(by rw [hvlen, htot]; omega)) 0 0 +
          symVal (v[2]'(by rw [hvlen, htot]; omega)) 0 1 +
          symVal (v[2]'(by rw [hvlen, htot]; omega)) 1 0 +
          symVal (v[2]'(by rw [hvlen, htot]; omega)) 1 1) +
         (symVal (v[3]'(by rw [hvlen, htot]; omega)) 0 0 +
          symVal (v[3]'(by rw [hvlen, htot]; omega)) 0 1 +
          symVal (v[3]'(by rw [hvlen, htot]; omega)) 1 0 +
          symVal (v[3]'(by rw [hvlen, htot]; omega)) 1 1) +
         (symVal (v[4]'(by rw [hvlen, htot]; omega)) 0 0 +
          symVal (v[4]'(by rw [hvlen, htot]; omega)) 0 1 +
          symVal (v[4]'(by rw [hvlen, htot]; omega)) 1 0 +
          symVal (v[4]'(by rw [hvlen, htot]; omega)) 1 1)) % 2 = 0 := by omega
    change ((0 + symVal (v[2]'(by rw [hvlen, htot]; omega)) 0 0 +
        symVal (v[3]'(by rw [hvlen, htot]; omega)) 0 0 +
        symVal (v[4]'(by rw [hvlen, htot]; omega)) 0 0) % 2 +
      (1 + symVal (v[2]'(by rw [hvlen, htot]; omega)) 0 1 +
        symVal (v[3]'(by rw [hvlen, htot]; omega)) 0 1 +
        symVal (v[4]'(by rw [hvlen, htot]; omega)) 0 1) % 2 +
      (1 + symVal (v[2]'(by rw [hvlen, htot]; omega)) 1 0 +
        symVal (v[3]'(by rw [hvlen, htot]; omega)) 1 0 +
        symVal (v[4]'(by rw [hvlen, htot]; omega)) 1 0) % 2 +
      (1 + symVal (v[2]'(by rw [hvlen, htot]; omega)) 1 1 +
        symVal (v[3]'(by rw [hvlen, htot]; omega)) 1 1 +
        symVal (v[4]'(by rw [hvlen, htot]; omega)) 1 1) % 2) % 2 = 0 at hsum
    omega
  · have h0lt : 0 < [2, 2, 2][1] := Nat.zero_lt_two
    have h1lt : 1 < [2, 2, 2][1] := Nat.one_lt_two
    have h2 : firstOccFin v 0 = 2 := by
      have h' := firstOccFin_eq_sectionOffset_add hs hvrange hvord hfirst h0lt
      simpa using h'
    have h3 : firstOccFin v 1 = 3 := by
      have h' := firstOccFin_eq_sectionOffset_add hs hvrange hvord hfirst h1lt
      simpa using h'
    have h0len : 0 < v.length := by rw [hvlen, htot]; omega
    have h1len : 1 < v.length := by rw [hvlen, htot]; omega
    obtain ⟨c₀, hv0⟩ := eq_inl_of_lt_sectionOffset hs hvrange hvord hfirst h0len (by simp)
    obtain ⟨c₁, hv1⟩ := eq_inl_of_lt_sectionOffset hs hvrange hvord hfirst h1len (by simp)
    have hm0 : varOccursFin v 0 :=
      mem_occurringVarsFin.mp (hvrange.symm ▸ Finset.mem_range.mpr h0lt)
    have hm1 : varOccursFin v 1 :=
      mem_occurringVarsFin.mp (hvrange.symm ▸ Finset.mem_range.mpr h1lt)
    have hv2 : v[2]'(by rw [hvlen, htot]; omega) = Sum.inr 0 := by
      simpa [h2] using getElem_firstOccFin hm0
    have hv3 : v[3]'(by rw [hvlen, htot]; omega) = Sum.inr 1 := by
      simpa [h3] using getElem_firstOccFin hm1
    have hrange2 : occurringVarsFin v = Finset.range 2 := hvrange
    have h4lt : 4 < v.length := by rw [hvlen, htot]; omega
    let a00 : Fin [2, 2, 2][1] → Fin 2 := fun _ => 0
    let a01 : Fin [2, 2, 2][1] → Fin 2 := fun i => if i.val = 0 then 0 else 1
    let a10 : Fin [2, 2, 2][1] → Fin 2 := fun i => if i.val = 0 then 1 else 0
    have heval : ∀ (a : Fin [2, 2, 2][1] → Fin 2) (t : Fin (sectionTotal [2, 2, 2])),
        evalFinToCube (by omega) v a t =
          match v[t.val]'(by rw [hvlen]; exact t.isLt) with
          | Sum.inl c => c
          | Sum.inr m => if m = 0 then a ⟨0, h0lt⟩ else a ⟨1, h1lt⟩ := fun a t =>
      evalFinToCube_twoVars_eq' hvlen hrange2 hvord a t
    cases hv4 : v[4]'h4lt with
    | inl c =>
      have hc := hmono a00 a10
      dsimp only [f] at hc
      rw [heval a00 ⟨0, by omega⟩, heval a00 ⟨1, by omega⟩, heval a00 ⟨2, by omega⟩,
        heval a00 ⟨3, by omega⟩, heval a00 ⟨4, by omega⟩,
        heval a10 ⟨0, by omega⟩, heval a10 ⟨1, by omega⟩, heval a10 ⟨2, by omega⟩,
        heval a10 ⟨3, by omega⟩, heval a10 ⟨4, by omega⟩,
        hv0, hv1, hv2, hv3, hv4] at hc
      dsimp only [a00, a10] at hc
      rcases fin2_eq_zero_or_one c₀ with rfl | rfl <;>
        rcases fin2_eq_zero_or_one c₁ with rfl | rfl <;>
        rcases fin2_eq_zero_or_one c with rfl | rfl <;>
        exact absurd (congrArg Fin.val hc) (by simp)
    | inr m =>
      have hm : m < 2 := by
        have : m ∈ occurringVarsFin v := mem_occurringVarsFin.mpr (varOccursFin_intro h4lt hv4)
        simpa [hvrange] using this
      rcases nat_lt_two_cases hm with rfl | rfl
      · have hc := hmono a00 a01
        dsimp only [f] at hc
        rw [heval a00 ⟨0, by omega⟩, heval a00 ⟨1, by omega⟩, heval a00 ⟨2, by omega⟩,
          heval a00 ⟨3, by omega⟩, heval a00 ⟨4, by omega⟩,
          heval a01 ⟨0, by omega⟩, heval a01 ⟨1, by omega⟩, heval a01 ⟨2, by omega⟩,
          heval a01 ⟨3, by omega⟩, heval a01 ⟨4, by omega⟩,
          hv0, hv1, hv2, hv3, hv4] at hc
        dsimp only [a00, a01] at hc
        rcases fin2_eq_zero_or_one c₀ with rfl | rfl <;>
          rcases fin2_eq_zero_or_one c₁ with rfl | rfl <;>
          exact absurd (congrArg Fin.val hc) (by simp)
      · have hc := hmono a00 a10
        dsimp only [f] at hc
        rw [heval a00 ⟨0, by omega⟩, heval a00 ⟨1, by omega⟩, heval a00 ⟨2, by omega⟩,
          heval a00 ⟨3, by omega⟩, heval a00 ⟨4, by omega⟩,
          heval a10 ⟨0, by omega⟩, heval a10 ⟨1, by omega⟩, heval a10 ⟨2, by omega⟩,
          heval a10 ⟨3, by omega⟩, heval a10 ⟨4, by omega⟩,
          hv0, hv1, hv2, hv3, hv4] at hc
        dsimp only [a00, a10] at hc
        rcases fin2_eq_zero_or_one c₀ with rfl | rfl <;>
          rcases fin2_eq_zero_or_one c₁ with rfl | rfl <;>
          exact absurd (congrArg Fin.val hc) (by simp)
  · have h0lt : 0 < [2, 2, 2][2] := Nat.zero_lt_two
    have h4 : firstOccFin v 0 = 4 := by
      have h' := firstOccFin_eq_sectionOffset_add hs hvrange hvord hfirst h0lt
      simpa [sectionOffset_def] using h'
    have h0len : 0 < v.length := by rw [hvlen, htot]; omega
    have h1len : 1 < v.length := by rw [hvlen, htot]; omega
    have h2len : 2 < v.length := by rw [hvlen, htot]; omega
    have h3len : 3 < v.length := by rw [hvlen, htot]; omega
    obtain ⟨c₀, hv0⟩ := eq_inl_of_lt_sectionOffset hs hvrange hvord hfirst h0len (by simp)
    obtain ⟨c₁, hv1⟩ := eq_inl_of_lt_sectionOffset hs hvrange hvord hfirst h1len (by simp)
    obtain ⟨c₂, hv2⟩ := eq_inl_of_lt_sectionOffset hs hvrange hvord hfirst h2len (by simp)
    obtain ⟨c₃, hv3⟩ := eq_inl_of_lt_sectionOffset hs hvrange hvord hfirst h3len (by simp)
    have hm0 : varOccursFin v 0 :=
      mem_occurringVarsFin.mp (hvrange.symm ▸ Finset.mem_range.mpr h0lt)
    have hv4 : v[4]'(by rw [hvlen, htot]; omega) = Sum.inr 0 := by
      simpa [h4] using getElem_firstOccFin hm0
    have hrange2 : occurringVarsFin v = Finset.range 2 := hvrange
    let a0 : Fin [2, 2, 2][2] → Fin 2 := fun _ => 0
    let a1 : Fin [2, 2, 2][2] → Fin 2 := fun _ => 1
    have heval : ∀ (a : Fin [2, 2, 2][2] → Fin 2) (t : Fin (sectionTotal [2, 2, 2])),
        evalFinToCube (by omega) v a t =
          match v[t.val]'(by rw [hvlen]; exact t.isLt) with
          | Sum.inl c => c
          | Sum.inr m => if m = 0 then a ⟨0, h0lt⟩ else a ⟨1, Nat.one_lt_two⟩ := fun a t =>
      evalFinToCube_twoVars_eq' hvlen hrange2 hvord a t
    have hc := hmono a0 a1
    dsimp only [f] at hc
    rw [heval a0 ⟨0, by omega⟩, heval a0 ⟨1, by omega⟩, heval a0 ⟨2, by omega⟩,
      heval a0 ⟨3, by omega⟩, heval a0 ⟨4, by omega⟩,
      heval a1 ⟨0, by omega⟩, heval a1 ⟨1, by omega⟩, heval a1 ⟨2, by omega⟩,
      heval a1 ⟨3, by omega⟩, heval a1 ⟨4, by omega⟩,
      hv0, hv1, hv2, hv3, hv4] at hc
    dsimp only [a0, a1] at hc
    rcases fin2_eq_zero_or_one c₀ with rfl | rfl <;>
      rcases fin2_eq_zero_or_one c₁ with rfl | rfl <;>
      rcases fin2_eq_zero_or_one c₂ with rfl | rfl <;>
      rcases fin2_eq_zero_or_one c₃ with rfl | rfl <;>
      exact absurd (congrArg Fin.val hc) (by simp)

/-! ### Hales–Jewett theorem and constant-section $\mathrm{Ensh}_k^d$ -/

/-- **Hales–Jewett Theorem** (`HJ(d, k, n)`): for all `d, k, n`, there exists `N` such that every
`k`-coloring of `Fin N → Fin d` admits a monochromatic `n`-variable word of length `N` (with
variables in ascending first-occurrence order). -/
theorem halesJewett_finite_words (d k n : ℕ) :
    ∃ N : ℕ, ∀ c : CubeColoring d k N,
      ∃ (v : FinVarWord d) (hvlen : v.length = N) (hv_nvar : IsNVarWord d n v),
        ∀ a b : Fin n → Fin d,
          c (evalFinNVarToCube hvlen hv_nvar a) = c (evalFinNVarToCube hvlen hv_nvar b) := by
  classical
  by_cases hd0 : d = 0
  · subst hd0
    by_cases hn0 : n = 0
    · subst hn0
      exact ⟨0, fun c => ⟨[], rfl, isNVarWord_intro (by simp) isVarOrderedFin_nil,
        fun _ _ => congrArg c (funext fun i => i.elim0)⟩⟩
    · have hn : 0 < n := Nat.pos_of_ne_zero hn0
      let v : FinVarWord 0 := (List.range n).map Sum.inr
      have hvlen : v.length = n := by simp [v]
      have hv_occ : ∀ m, varOccursFin v m ↔ m < n := fun m => by
        simp [v, varOccursFin_iff_mem]
      have hv_range : occurringVarsFin v = Finset.range n := by
        ext m; rw [mem_occurringVarsFin, hv_occ, Finset.mem_range]
      have hfirst_m : ∀ m (hm : m < n), firstOccFin v m = m := fun m hm => by
        have hmv : v[m]'(by rw [hvlen]; exact hm) = Sum.inr m := by simp [v]
        refine le_antisymm
          (firstOccFin_le_of_mem_varPosFin (varPosFin_intro (by rw [hvlen]; exact hm) hmv)) ?_
        have hf := firstOccFin_mem_varPosFin ((hv_occ m).mpr hm)
        have hfget := varPosFin_getElem hf
        have hmeq : firstOccFin v m = m := by
          dsimp only [v] at hfget
          simpa using hfget
        omega
      have hv_ord : IsVarOrderedFin v := isVarOrderedFin_intro fun m₁ m₂ h₁ h₂ hlt => by
        rw [hfirst_m m₁ ((hv_occ m₁).mp h₁), hfirst_m m₂ ((hv_occ m₂).mp h₂)]; exact hlt
      have hv_nvar : IsNVarWord 0 n v :=
        isNVarWord_intro (by rw [hv_range, Finset.card_range]) hv_ord
      exact ⟨n, fun _ => ⟨v, hvlen, hv_nvar, fun a _ => Fin.elim0 (a ⟨0, hn⟩)⟩⟩
  have hd : 0 < d := Nat.pos_of_ne_zero hd0
  by_cases hk0 : k = 0
  · subst hk0
    exact ⟨0, fun c => Fin.elim0 (c fun i => i.elim0)⟩
  obtain ⟨N, hN_hj⟩ :=
    Combinatorics.Subspace.exists_mono_in_high_dimension_fin (Fin d) (Fin k) (Fin n)
  refine ⟨N, fun c => ?_⟩
  obtain ⟨l, col, hl⟩ := hN_hj c
  let hasPos : ∀ e : Fin n, ∃ t, ∃ ht : t < N, l.idxFun ⟨t, ht⟩ = Sum.inr e := fun e =>
    ⟨(l.proper e).choose.val, (l.proper e).choose.isLt, (l.proper e).choose_spec⟩
  let firstPos : Fin n → ℕ := fun e => Nat.find (hasPos e)
  have hfirstPos_lt : ∀ e : Fin n, firstPos e < N := fun e => (Nat.find_spec (hasPos e)).1
  have hfirstPos_eq : ∀ e : Fin n,
      l.idxFun ⟨firstPos e, hfirstPos_lt e⟩ = Sum.inr e := fun e =>
    (Nat.find_spec (hasPos e)).2
  have hfirstPos_min : ∀ e : Fin n, ∀ t < firstPos e,
      ∀ ht : t < N, l.idxFun ⟨t, ht⟩ ≠ Sum.inr e := fun e t ht_lt ht h =>
    Nat.find_min (hasPos e) ht_lt ⟨ht, h⟩
  have hfirstPos_inj : Function.Injective firstPos := fun e₁ e₂ heq => by
    have h1 := hfirstPos_eq e₁
    have h2 := hfirstPos_eq e₂
    have hfin : (⟨firstPos e₁, hfirstPos_lt e₁⟩ : Fin N) = ⟨firstPos e₂, hfirstPos_lt e₂⟩ :=
      Fin.ext heq
    rw [hfin] at h1
    exact Sum.inr.inj (h1.symm.trans h2)
  let lePos : Fin n → Fin n → Bool := fun e₁ e₂ => decide (firstPos e₁ ≤ firstPos e₂)
  let ordered : List (Fin n) := (List.finRange n).mergeSort lePos
  have hperm : ordered.Perm (List.finRange n) := List.mergeSort_perm (List.finRange n) lePos
  have hord_len : ordered.length = n := by rw [hperm.length_eq, List.length_finRange]
  have hord_nodup : ordered.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange n)
  have hord_mem : ∀ e : Fin n, e ∈ ordered := fun e =>
    hperm.mem_iff.mpr (List.mem_finRange e)
  have hord_sorted : ordered.Pairwise (fun e₁ e₂ : Fin n => firstPos e₁ ≤ firstPos e₂) := by
    have hpw : ordered.Pairwise (fun e₁ e₂ : Fin n => lePos e₁ e₂ = true) :=
      List.pairwise_mergeSort
        (fun a b c hab hbc => by simp only [lePos, decide_eq_true_eq] at hab hbc ⊢; omega)
        (fun a b => by simp only [lePos, Bool.or_eq_true, decide_eq_true_eq]; omega)
        (List.finRange n)
    exact hpw.imp fun h => by simpa [lePos] using h
  let v : FinVarWord d := List.ofFn fun i : Fin N =>
    match l.idxFun i with
    | Sum.inl x => Sum.inl x
    | Sum.inr e => Sum.inr (ordered.idxOf e)
  have hvlen : v.length = N := List.length_ofFn
  have hv_occ : ∀ m, varOccursFin v m ↔ m < n := fun m => by
    simp only [varOccursFin_iff_mem, v, List.mem_ofFn]
    constructor
    · rintro ⟨i, hi⟩
      cases hl_i : l.idxFun i with
      | inl x => simp [hl_i] at hi
      | inr e =>
        simp only [hl_i, Sum.inr.injEq] at hi
        rw [← hi]
        calc ordered.idxOf e < ordered.length := List.idxOf_lt_length_of_mem (hord_mem e)
          _ = n := hord_len
    · intro hm
      have hm' : m < ordered.length := by omega
      let e := ordered[m]'hm'
      refine ⟨⟨firstPos e, hfirstPos_lt e⟩, ?_⟩
      simp only [hfirstPos_eq e, Sum.inr.injEq]
      exact hord_nodup.idxOf_getElem m hm'
  have hv_range : occurringVarsFin v = Finset.range n := by
    ext m; rw [mem_occurringVarsFin, hv_occ, Finset.mem_range]
  have hv_first : ∀ m (hm : m < n),
      firstOccFin v m = firstPos (ordered[m]'(by omega)) := by
    intro m hm
    have hm' : m < ordered.length := by omega
    let e := ordered[m]'hm'
    have hidx : ordered.idxOf e = m := hord_nodup.idxOf_getElem m hm'
    have hm_occ : varOccursFin v m := (hv_occ m).mpr hm
    have hget_at : v[firstPos e]'(by rw [hvlen]; exact hfirstPos_lt e) = Sum.inr m := by
      simp only [v, List.getElem_ofFn]
      rw [hfirstPos_eq e]
      exact congrArg Sum.inr hidx
    refine le_antisymm
      (firstOccFin_le_of_mem_varPosFin
        (varPosFin_intro (by rw [hvlen]; exact hfirstPos_lt e) hget_at)) ?_
    have hf := firstOccFin_mem_varPosFin hm_occ
    have hflt : firstOccFin v m < N := by rw [← hvlen]; exact varPosFin_lt_length hf
    have hfget := varPosFin_getElem hf
    simp only [v, List.getElem_ofFn] at hfget
    cases hl_f : l.idxFun ⟨firstOccFin v m, hflt⟩ with
    | inl x => rw [hl_f] at hfget; cases hfget
    | inr e' =>
      rw [hl_f] at hfget
      have hidx' : ordered.idxOf e' = m := Sum.inr.inj hfget
      have he' : e' = e := by
        have hlt' : ordered.idxOf e' < ordered.length := List.idxOf_lt_length_of_mem (hord_mem e')
        have he'' : ordered[ordered.idxOf e']'hlt' = e' := List.getElem_idxOf hlt'
        rw [← he'']; simp only [hidx', e]
      subst he'
      by_contra! hlt_pos
      exact hfirstPos_min e (firstOccFin v m) hlt_pos hflt hl_f
  have hv_ord : IsVarOrderedFin v := isVarOrderedFin_intro fun m₁ m₂ hm₁ hm₂ hlt => by
    have hm₁' := (hv_occ m₁).mp hm₁
    have hm₂' := (hv_occ m₂).mp hm₂
    rw [hv_first m₁ hm₁', hv_first m₂ hm₂']
    have hle := List.pairwise_iff_getElem.mp hord_sorted m₁ m₂ (by omega) (by omega) hlt
    have hne : ordered[m₁]'(by omega) ≠ ordered[m₂]'(by omega) := fun h => by
      have := hord_nodup.getElem_inj_iff.mp h
      omega
    exact lt_of_le_of_ne hle (fun h => hne (hfirstPos_inj h))
  have hv_nvar : IsNVarWord d n v :=
    isNVarWord_intro (by rw [hv_range, Finset.card_range]) hv_ord
  refine ⟨v, hvlen, hv_nvar, fun a b => ?_⟩
  rw [evalFinNVarToCube_eq_evalFinToCube hd hvlen hv_nvar a,
    evalFinNVarToCube_eq_evalFinToCube hd hvlen hv_nvar b]
  have heval_l : ∀ u : Fin n → Fin d,
      evalFinToCube hd v u = l (fun e => u ⟨ordered.idxOf e,
        by have hlt := List.idxOf_lt_length_of_mem (hord_mem e); omega⟩) := fun u => by
    funext i
    have hi_v : i.val < v.length := by rw [hvlen]; exact i.isLt
    cases hl_i : l.idxFun i with
    | inl x =>
      have hvt : v[i.val]'hi_v = Sum.inl x := by simp [v, hl_i]
      rw [evalFinToCube_of_inl hd hvlen hv_nvar u i hvt, Combinatorics.Subspace.apply_inl hl_i]
    | inr e =>
      have hvt : v[i.val]'hi_v = Sum.inr (ordered.idxOf e) := by simp [v, hl_i]
      rw [evalFinToCube_of_inr_range hd hvlen hv_nvar hv_range u i hvt,
        Combinatorics.Subspace.apply_inr hl_i]
  rw [heval_l a, heval_l b, hl _, hl _]

private theorem not_enshFin_replicate_of_hj1
    (hj1 : ∀ D K : ℕ, ∃ R : ℕ, ∀ c : CubeColoring D K R,
      ∃ (v : FinVarWord D) (hvlen : v.length = R) (hv_nvar : IsNVarWord D 1 v),
        ∀ a b : Fin 1 → Fin D,
          c (evalFinNVarToCube hvlen hv_nvar a) = c (evalFinNVarToCube hvlen hv_nvar b))
    (d k n : ℕ) :
    ∃ r : ℕ, 0 < r ∧ ¬ EnshFin d k (List.replicate r n) := by
  classical
  by_cases hd0 : d = 0
  · subst hd0
    exact ⟨1, Nat.one_pos, not_enshFin_of_le_one_d (Nat.zero_le 1) (List.cons_ne_nil _ _)⟩
  have hd : 0 < d := Nat.pos_of_ne_zero hd0
  by_cases hk0 : k = 0
  · subst hk0
    exact ⟨1, Nat.one_pos, fun h => let ⟨f, _⟩ := h.exists_coloring; Fin.elim0 (f fun _ => ⟨0, hd⟩)⟩
  have hk : 0 < k := Nat.pos_of_ne_zero hk0
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨1, Nat.one_pos, fun h => let ⟨f, hf⟩ := h.exists_coloring; hf ?_⟩
    have htot0 : sectionTotal (List.replicate 1 0) = 0 := by simp
    refine isSectionallyHomogeneous_canon_intro hd (List.replicate 1 0) (s := 0) (by simp) (v := [])
      htot0.symm (by simp) isVarOrderedFin_nil ?_ fun a b =>
      congrArg f (funext fun i => Fin.elim0 (i.cast htot0))
    ext t; simp
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  let D : ℕ := d ^ n
  have hD : 0 < D := Nat.pow_pos hd
  obtain ⟨r, hr⟩ := hj1 D k
  have hr_pos : 0 < r := by
    let c0 : CubeColoring D k r := fun _ => ⟨0, hk⟩
    obtain ⟨v0, hv0_len, hv0_nvar, _⟩ := hr c0
    obtain ⟨m0, hm0⟩ := Finset.card_pos.mp (by rw [hv0_nvar.card]; exact Nat.one_pos)
    have hm0_occ : varOccursFin v0 m0 := mem_occurringVarsFin.mp hm0
    exact hv0_len ▸ Nat.lt_of_le_of_lt (Nat.zero_le _) (firstOccFin_lt_length hm0_occ)
  refine ⟨r, hr_pos, fun h => let ⟨f, hf⟩ := h.exists_coloring; hf ?_⟩
  let seq := List.replicate r n
  have hcard : Fintype.card (Fin n → Fin d) = D := by simp [D]
  let eqvBlock : (Fin n → Fin d) ≃ Fin D := Fintype.equivFinOfCardEq hcard
  let pack : (Fin r → (Fin n → Fin d)) → (Fin (sectionTotal seq) → Fin d) :=
    fun mat i =>
      let q := i.val / n
      let rem := i.val % n
      have hq : q < r := by
        have hi : i.val < r * n := by
          rw [← sectionTotal_replicate r n]; exact i.isLt
        exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      mat ⟨q, hq⟩ ⟨rem, Nat.mod_lt i.val hn_pos⟩
  let c : CubeColoring D k r := fun g => f (pack fun t => eqvBlock.symm (g t))
  obtain ⟨vHat, hvHat_len, hvHat_nvar, hvHat_mono⟩ := hr c
  obtain ⟨m0, hm0_eq⟩ := Finset.card_eq_one.mp hvHat_nvar.card
  have hm0_occ : varOccursFin vHat m0 :=
    mem_occurringVarsFin.mp (hm0_eq ▸ Finset.mem_singleton_self m0)
  let s : ℕ := firstOccFin vHat m0
  have hs_lt : s < r := hvHat_len ▸ firstOccFin_lt_length hm0_occ
  have hs_get : vHat[s]'(hvHat_len ▸ hs_lt) = Sum.inr m0 := getElem_firstOccFin hm0_occ
  have hs_len : s < seq.length := by simp [seq, hs_lt]
  have hseq_s : seq[s] = n := by simp [seq]
  have hdiv_lt : ∀ i : Fin (sectionTotal seq), i.val / n < r := fun i => by
    have hi : i.val < r * n := by
      rw [← sectionTotal_replicate r n]; exact i.isLt
    exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  let v : FinVarWord d := List.ofFn fun i : Fin (sectionTotal seq) =>
    match vHat[i.val / n]'(hvHat_len ▸ hdiv_lt i) with
    | Sum.inl x => Sum.inl (eqvBlock.symm x ⟨i.val % n, Nat.mod_lt i.val hn_pos⟩)
    | Sum.inr _ => Sum.inr (i.val % n)
  have hvlen : v.length = sectionTotal seq := List.length_ofFn
  have hv_occ : ∀ m, varOccursFin v m ↔ m < seq[s] := fun m => by
    rw [hseq_s, varOccursFin_iff_mem]
    simp only [v, List.mem_ofFn]
    constructor
    · rintro ⟨i, hi⟩
      cases hvt : vHat[i.val / n]'(hvHat_len ▸ hdiv_lt i) with
      | inl x => simp [hvt] at hi
      | inr m' =>
        simp only [hvt, Sum.inr.injEq] at hi
        rw [← hi]; exact Nat.mod_lt i.val hn_pos
    · intro hm
      have hi_lt : s * n + m < sectionTotal seq := by
        rw [show sectionTotal seq = r * n from sectionTotal_replicate r n]
        calc s * n + m < s * n + n := Nat.add_lt_add_left hm _
          _ = (s + 1) * n := (Nat.succ_mul s n).symm
          _ ≤ r * n := Nat.mul_le_mul_right n hs_lt
      refine ⟨⟨s * n + m, hi_lt⟩, ?_⟩
      have hq_eq : (s * n + m) / n = s := by
        rw [Nat.add_comm (s * n) m, Nat.mul_comm s n, Nat.add_mul_div_left _ _ hn_pos,
          Nat.div_eq_of_lt hm, Nat.zero_add]
      have hrem_eq : (s * n + m) % n = m := by
        rw [Nat.add_comm (s * n) m, Nat.mul_comm s n, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hm]
      simp only [hq_eq, hrem_eq, hs_get]
  have hv_range : occurringVarsFin v = Finset.range seq[s] := by
    ext m; rw [mem_occurringVarsFin, hv_occ, Finset.mem_range]
  have hv_first : ∀ m (hm : m < seq[s]), firstOccFin v m = sectionOffset seq s + m := by
    intro m hm
    have hm_n : m < n := hseq_s ▸ hm
    have hm_occ : varOccursFin v m := (hv_occ m).mpr hm
    have hi_lt : s * n + m < sectionTotal seq := by
      rw [show sectionTotal seq = r * n from sectionTotal_replicate r n]
      calc s * n + m < s * n + n := Nat.add_lt_add_left hm_n _
        _ = (s + 1) * n := (Nat.succ_mul s n).symm
        _ ≤ r * n := Nat.mul_le_mul_right n hs_lt
    have hq_eq : (s * n + m) / n = s := by
      rw [Nat.add_comm (s * n) m, Nat.mul_comm s n, Nat.add_mul_div_left _ _ hn_pos,
        Nat.div_eq_of_lt hm_n, Nat.zero_add]
    have hrem_eq : (s * n + m) % n = m := by
      rw [Nat.add_comm (s * n) m, Nat.mul_comm s n, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hm_n]
    have hoff_eq : sectionOffset seq s = s * n := sectionOffset_replicate hs_lt.le
    rw [hoff_eq]
    have hget_at : v[s * n + m]'(by rw [hvlen]; exact hi_lt) = Sum.inr m := by
      simp only [v, List.getElem_ofFn, hq_eq, hrem_eq, hs_get]
    refine le_antisymm
      (firstOccFin_le_of_mem_varPosFin
        (varPosFin_intro (by rw [hvlen]; exact hi_lt) hget_at)) ?_
    have hf := firstOccFin_mem_varPosFin hm_occ
    have hflt : firstOccFin v m < sectionTotal seq := by
      rw [← hvlen]; exact varPosFin_lt_length hf
    have hfget := varPosFin_getElem hf
    simp only [v, List.getElem_ofFn] at hfget
    cases hvt : vHat[firstOccFin v m / n]'(hvHat_len ▸ hdiv_lt ⟨firstOccFin v m, hflt⟩) with
    | inl x => rw [hvt] at hfget; cases hfget
    | inr m' =>
      rw [hvt] at hfget
      have hmeq : firstOccFin v m % n = m := Sum.inr.inj hfget
      have hm'_eq : m' = m0 := by
        have hm'_mem : m' ∈ occurringVarsFin vHat :=
          mem_occurringVarsFin.mpr
            (varOccursFin_intro (hvHat_len ▸ hdiv_lt ⟨firstOccFin v m, hflt⟩) hvt)
        simpa [hm0_eq] using hm'_mem
      have hq_ge : s ≤ firstOccFin v m / n := firstOccFin_le_of_mem_varPosFin
        (varPosFin_intro (hvHat_len ▸ hdiv_lt ⟨firstOccFin v m, hflt⟩) (hm'_eq ▸ hvt))
      have hdiv : firstOccFin v m = (firstOccFin v m / n) * n + firstOccFin v m % n :=
        (Nat.div_add_mod' _ _).symm
      rw [hmeq] at hdiv
      calc s * n + m ≤ (firstOccFin v m / n) * n + m :=
          Nat.add_le_add_right (Nat.mul_le_mul_right n hq_ge) m
        _ = firstOccFin v m := hdiv.symm
  have hv_ord : IsVarOrderedFin v := isVarOrderedFin_intro fun m₁ m₂ hm₁ hm₂ hlt => by
    rw [hv_first m₁ ((hv_occ m₁).mp hm₁), hv_first m₂ ((hv_occ m₂).mp hm₂)]
    omega
  have hv_firstSet : firstOccSetFin v = sectionInterval seq s := by
    ext t; simp only [mem_firstOccSetFin, hv_occ, mem_sectionInterval,
      sectionOffset_succ_of_lt seq hs_len]
    constructor
    · rintro ⟨m, hm, rfl⟩; rw [hv_first m hm]; exact ⟨Nat.le_add_right _ _, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨t - sectionOffset seq s, by omega, by
        rw [hv_first _ (by omega)]; omega⟩
  have hN_v : IsNVarWord d seq[s] v :=
    isNVarWord_intro (by rw [hv_range, Finset.card_range]) hv_ord
  have heval_v : ∀ a : Fin seq[s] → Fin d,
      evalFinToCube hd v a = pack fun t => eqvBlock.symm
        (evalFinNVarToCube hvHat_len hvHat_nvar
          (fun _ => eqvBlock fun j => a (j.cast hseq_s.symm)) t) := fun a => by
    let aHat : Fin 1 → Fin D := fun _ => eqvBlock fun j => a (j.cast hseq_s.symm)
    funext i
    have hi_v : i.val < v.length := by rw [hvlen]; exact i.isLt
    dsimp only [pack]
    let q : Fin r := ⟨i.val / n, hdiv_lt i⟩
    let rem : Fin n := ⟨i.val % n, Nat.mod_lt i.val hn_pos⟩
    rw [evalFinNVarToCube_eq_evalFinToCube hD hvHat_len hvHat_nvar aHat]
    cases hqt : vHat[q.val]'(hvHat_len ▸ q.isLt) with
    | inl x =>
      have hvt : v[i.val]'hi_v = Sum.inl (eqvBlock.symm x rem) := by
        simp only [v, List.getElem_ofFn, q, rem, hqt]
      rw [evalFinToCube_of_inl hd hvlen hN_v a i hvt,
        evalFinToCube_of_inl hD hvHat_len hvHat_nvar aHat q hqt]
    | inr m' =>
      have hvt : v[i.val]'hi_v = Sum.inr rem.val := by
        simp only [v, List.getElem_ofFn, q, rem, hqt]
      rw [evalFinToCube_of_inr_range hd hvlen hN_v hv_range a i hvt,
        evalFinToCube_eq_getElem hD hvHat_len hvHat_nvar aHat q,
        hvHat_nvar.getElem_evalFin_of_inr (by simp) (hvHat_len ▸ q.isLt) hqt]
      have hm_lt1 : (sortedVarsFin vHat).idxOf m' < 1 := by
        have hm_mem : m' ∈ sortedVarsFin vHat :=
          mem_sortedVarsFin.mpr (varOccursFin_intro (hvHat_len ▸ q.isLt) hqt)
        have hlen1 : (sortedVarsFin vHat).length = 1 := by
          rw [length_sortedVarsFin]; exact hvHat_nvar.card
        exact hlen1 ▸ List.idxOf_lt_length_of_mem hm_mem
      have hget_aHat : (List.ofFn aHat)[(sortedVarsFin vHat).idxOf m']'(by
          simp [hm_lt1]) = aHat 0 := by
        simp only [List.getElem_ofFn]
        exact congrArg aHat (Subsingleton.elim (⟨(sortedVarsFin vHat).idxOf m', hm_lt1⟩ : Fin 1) 0)
      rw [hget_aHat]
      dsimp only [aHat]
      rw [eqvBlock.symm_apply_apply]
      rfl
  refine isSectionallyHomogeneous_canon_intro hd seq hs_len
    hvlen hv_range hv_ord hv_firstSet fun a b => ?_
  rw [heval_v a, heval_v b]
  exact hvHat_mono _ _

/-- **Constant-section Hales–Jewett**: for all `d, k, n`, there exists `r > 0` such that
`¬ EnshFin d k (List.replicate r n)`. -/
theorem not_enshFin_replicate (d k n : ℕ) :
    ∃ r : ℕ, 0 < r ∧ ¬ EnshFin d k (List.replicate r n) :=
  not_enshFin_replicate_of_hj1 (fun D K => halesJewett_finite_words D K 1) d k n

/-- The absence of constant sequences `fun _ => n` in `Ensh d k` for all `d, k, n` is equivalent
to the Hales–Jewett theorem `halesJewett_finite_words`. -/
theorem not_ensh_const_iff_halesJewett :
    (∀ d k n : ℕ, 0 < n → ¬ Ensh d k (fun _ => n)) ↔
      (∀ d k n : ℕ, ∃ N : ℕ, ∀ c : CubeColoring d k N,
        ∃ (v : FinVarWord d) (hvlen : v.length = N) (hv_nvar : IsNVarWord d n v),
          ∀ a b : Fin n → Fin d,
            c (evalFinNVarToCube hvlen hv_nvar a) = c (evalFinNVarToCube hvlen hv_nvar b)) := by
  constructor
  · intro h d k n
    by_cases hn0 : n = 0
    · subst hn0
      exact ⟨0, fun c => ⟨[], rfl, isNVarWord_intro (by simp) isVarOrderedFin_nil,
        fun _ _ => congrArg c (funext fun i => Fin.elim0 i)⟩⟩
    · have hn : 0 < n := Nat.pos_of_ne_zero hn0
      have hnot_all : ¬ ∀ r : ℕ, 0 < r → EnshFin d k ((List.range r).map fun _ => n) :=
        fun hfin => h d k n hn (ensh_intro (fun _ => hn) hfin)
      push Not at hnot_all
      obtain ⟨r, _, hnot_ensh⟩ := hnot_all
      let seq := List.replicate r n
      have hmap : ((List.range r).map fun _ => n) = seq := by ext i v; simp [seq]
      rw [hmap] at hnot_ensh
      have htot : sectionTotal seq = r * n := sectionTotal_replicate r n
      refine ⟨r * n, fun c => ?_⟩
      let c' : CubeColoring d k (sectionTotal seq) := fun x => c fun i => x (i.cast htot.symm)
      have hhom : IsSectionallyHomogeneous seq c' :=
        not_not.mp fun hnot_hom => hnot_ensh (enshFin_intro c' hnot_hom)
      obtain ⟨s, hs, v, hvlen, hN, _, hmono⟩ := (isSectionallyHomogeneous_def _ _).mp hhom
      have hseq_s : seq[s] = n := List.getElem_replicate (by simpa [seq] using hs)
      have hvlen' : v.length = r * n := hvlen.trans htot
      have hv_nvar : IsNVarWord d n v := hseq_s ▸ hN
      refine ⟨v, hvlen', hv_nvar, fun a b => ?_⟩
      have hlist : ∀ u : Fin n → Fin d,
          List.ofFn (fun j : Fin seq[s] => u (j.cast hseq_s)) = List.ofFn u := fun u => by
        apply List.ext_getElem
        · simp [hseq_s]
        · intro i hi₁ hi₂
          simp
      have heval : ∀ u : Fin n → Fin d,
          evalFinNVarToCube hvlen' hv_nvar u = fun i => evalFinNVarToCube hvlen hN
            (fun j => u (j.cast hseq_s)) (i.cast htot.symm) := fun u => by
        funext i
        rw [evalFinNVarToCube_def, evalFinNVarToCube_def]
        simp only [Fin.val_cast, hlist u]
      rw [heval a, heval b]
      exact hmono _ _
  · intro hj d k n _ hensh
    obtain ⟨r, hr_pos, hnot⟩ := not_enshFin_replicate_of_hj1 (fun D K => hj D K 1) d k n
    have hmap : ((List.range r).map (fun _ => n)) = List.replicate r n := by
      ext i v; simp
    exact hnot (hmap ▸ hensh.enshFin hr_pos)

/-! ### Negation $\neg \mathrm{Ensh}_2^2(1n)$ and search-argument disjoint supports -/

/-- For every $n$, $\neg \mathrm{Ensh}_2^2(1n)$. -/
theorem not_enshFin_one_cons (n : ℕ) : ¬ EnshFin 2 2 [1, n] := by
  intro hensh
  obtain ⟨f, hf⟩ := hensh.exists_coloring
  apply hf
  let zVec : Fin (sectionTotal [1, n]) → Fin 2 := fun _ => 0
  let oVec : Fin (sectionTotal [1, n]) → Fin 2 := fun _ => 1
  let col0 := f zVec
  by_cases h_all : ∀ a : Fin (sectionTotal [1, n]) → Fin 2,
      a ⟨0, by simp⟩ = 0 → f a = col0
  · let v : FinVarWord 2 := Sum.inl 0 :: List.ofFn (fun i : Fin n => Sum.inr i.val)
    have hvlen : v.length = sectionTotal [1, n] := by simp [v]; omega
    have hv_occ : ∀ m, varOccursFin v m ↔ m < [1, n][1] := fun m => by
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, varOccursFin_iff_mem, v,
        List.mem_cons, List.mem_ofFn]
      constructor
      · rintro (h | ⟨i, hi⟩)
        · cases h
        · simp only [Sum.inr.injEq] at hi; exact hi ▸ i.isLt
      · intro hm; exact Or.inr ⟨⟨m, hm⟩, rfl⟩
    have hv_range : occurringVarsFin v = Finset.range [1, n][1] := by
      ext m; rw [mem_occurringVarsFin, hv_occ, Finset.mem_range]
    have hv_first : ∀ m (hm : m < [1, n][1]), firstOccFin v m = sectionOffset [1, n] 1 + m := by
      intro m hm
      have hm_n : m < n := hm
      have hm_occ : varOccursFin v m := (hv_occ m).mpr hm
      have hoff : sectionOffset [1, n] 1 = 1 := by simp
      rw [hoff]
      have hlt_v : 1 + m < v.length := by simp [v]; omega
      have hget_v : v[1 + m]'hlt_v = Sum.inr m := by
        change (Sum.inl 0 :: List.ofFn fun i : Fin n => (Sum.inr i.val : VarSym 2))[1 + m]'hlt_v =
          Sum.inr m
        have hidx_eq : 1 + m = m + 1 := Nat.add_comm 1 m
        simp only [hidx_eq, List.getElem_cons_succ, List.getElem_ofFn]
      refine le_antisymm (firstOccFin_le_of_mem_varPosFin (varPosFin_intro hlt_v hget_v)) ?_
      have hf' := firstOccFin_mem_varPosFin hm_occ
      have hfget := varPosFin_getElem hf'
      cases h0 : firstOccFin v m with
      | zero => simp [v, h0] at hfget
      | succ t =>
        simp only [v, h0, List.getElem_cons_succ, List.getElem_ofFn, Sum.inr.injEq] at hfget
        omega
    have hv_ord : IsVarOrderedFin v := isVarOrderedFin_intro fun m₁ m₂ hm₁ hm₂ hlt => by
      rw [hv_first m₁ ((hv_occ m₁).mp hm₁), hv_first m₂ ((hv_occ m₂).mp hm₂)]
      omega
    have hv_firstSet : firstOccSetFin v = sectionInterval [1, n] 1 := by
      have hs1 : (1 : ℕ) < [1, n].length := Nat.one_lt_two
      have h1len : [1, n][1] = n := rfl
      have hoff1 : sectionOffset [1, n] 1 = 1 := by simp
      ext t; simp only [mem_firstOccSetFin, hv_occ, mem_sectionInterval,
        sectionOffset_succ_of_lt [1, n] hs1]
      constructor
      · rintro ⟨m, hm, rfl⟩
        rw [hv_first m hm, hoff1]
        have hm_n : m < n := hm
        rw [h1len]; omega
      · rintro ⟨h1, h2⟩
        have h1' : 1 ≤ t := by rw [hoff1] at h1; exact h1
        have h2' : t < 1 + n := by rw [hoff1, h1len] at h2; exact h2
        have hlt1 : t - 1 < [1, n][1] := by rw [h1len]; omega
        refine ⟨t - 1, hlt1, ?_⟩
        rw [hv_first (t - 1) hlt1, hoff1]; omega
    have hN : IsNVarWord 2 [1, n][1] v :=
      isNVarWord_intro (by rw [hv_range, Finset.card_range]) hv_ord
    refine isSectionallyHomogeneous_canon_intro (by omega) [1, n] Nat.one_lt_two
      hvlen hv_range hv_ord hv_firstSet fun a b => ?_
    have h0tot : 0 < sectionTotal [1, n] := by simp
    have hv0 : v[0]'(by rw [hvlen]; exact h0tot) = Sum.inl 0 := rfl
    have ha0 : evalFinToCube (by omega) v a ⟨0, h0tot⟩ = 0 :=
      evalFinToCube_of_inl (by omega) hvlen hN a ⟨0, h0tot⟩ hv0
    have hb0 : evalFinToCube (by omega) v b ⟨0, h0tot⟩ = 0 :=
      evalFinToCube_of_inl (by omega) hvlen hN b ⟨0, h0tot⟩ hv0
    rw [h_all _ ha0, h_all _ hb0]
  · push Not at h_all
    obtain ⟨aBad, haBad0, haBad_ne⟩ := h_all
    have haBad_col : f aBad = 1 - col0 := by
      have ha : (f aBad).val ≠ col0.val := fun h => haBad_ne (Fin.ext h)
      have := (f aBad).isLt; have := col0.isLt
      ext; simp [Fin.sub_def]; omega
    by_cases ho : f oVec = col0
    · let v : FinVarWord 2 := List.replicate (sectionTotal [1, n]) (Sum.inr 0)
      have hvlen : v.length = sectionTotal [1, n] := List.length_replicate
      have hv_occ : ∀ m, varOccursFin v m ↔ m < [1, n][0] := fun m => by
        simp only [List.getElem_cons_zero, varOccursFin_iff_mem, v, List.mem_replicate,
          ne_eq, Sum.inr.injEq, Nat.lt_one_iff]
        exact ⟨fun ⟨_, h⟩ => h, fun hm => ⟨by simp, hm⟩⟩
      have hv_range : occurringVarsFin v = Finset.range [1, n][0] := by
        ext m; rw [mem_occurringVarsFin, hv_occ, Finset.mem_range]
      have hv_first : ∀ m (hm : m < [1, n][0]),
          firstOccFin v m = sectionOffset [1, n] 0 + m := by
        intro m hm
        have hm0 : m = 0 := Nat.lt_one_iff.mp hm
        subst hm0
        rw [sectionOffset_zero, Nat.add_zero]
        refine le_antisymm
          (firstOccFin_le_of_mem_varPosFin
            (varPosFin_intro (by rw [hvlen]; simp) (by simp [v])))
          (Nat.zero_le _)
      have hv_ord : IsVarOrderedFin v := isVarOrderedFin_intro fun m₁ m₂ hm₁ hm₂ hlt => by
        have h1 : m₁ = 0 := by simpa using (hv_occ m₁).mp hm₁
        have h2 : m₂ = 0 := by simpa using (hv_occ m₂).mp hm₂
        omega
      have hv_firstSet : firstOccSetFin v = sectionInterval [1, n] 0 := by
        have hs0 : (0 : ℕ) < [1, n].length := Nat.zero_lt_two
        ext t; simp only [mem_firstOccSetFin, hv_occ, mem_sectionInterval,
          sectionOffset_succ_of_lt [1, n] hs0]
        constructor
        · rintro ⟨m, hm, rfl⟩
          rw [hv_first m hm]
          have hm0 : m = 0 := Nat.lt_one_iff.mp hm
          subst hm0; simp
        · rintro ⟨h1, h2⟩
          refine ⟨0, Nat.zero_lt_one, ?_⟩
          rw [hv_first 0 Nat.zero_lt_one]
          simp at h1 h2 ⊢; omega
      have hN : IsNVarWord 2 [1, n][0] v :=
        isNVarWord_intro (by rw [hv_range, Finset.card_range]) hv_ord
      have heval_const : ∀ u : Fin [1, n][0] → Fin 2,
          evalFinToCube (by omega) v u = if u ⟨0, Nat.zero_lt_one⟩ = 0 then zVec else oVec := by
        intro u
        funext i
        have hvi : v[i.val]'(by rw [hvlen]; exact i.isLt) = Sum.inr 0 := by simp [v]
        rw [evalFinToCube_of_inr_range (by omega) hvlen hN hv_range u i hvi]
        split_ifs with h0
        · exact h0
        · have := (u ⟨0, Nat.zero_lt_one⟩).isLt
          have hne0 : (u ⟨0, Nat.zero_lt_one⟩).val ≠ 0 := fun h => h0 (Fin.ext h)
          ext; change (u ⟨0, Nat.zero_lt_one⟩).val = (1 : Fin 2).val; omega
      refine isSectionallyHomogeneous_canon_intro (by omega) [1, n] Nat.zero_lt_two
        hvlen hv_range hv_ord hv_firstSet fun a b => ?_
      rw [heval_const a, heval_const b]
      split_ifs <;> simp [ho, col0]
    · have ho_col : f oVec = 1 - col0 := by
        have : (f oVec).val ≠ col0.val := fun h => ho (Fin.ext h)
        have := (f oVec).isLt; have := col0.isLt
        ext; simp [Fin.sub_def]; omega
      let v : FinVarWord 2 := List.ofFn fun i : Fin (sectionTotal [1, n]) =>
        if aBad i = 0 then Sum.inr 0 else Sum.inl 1
      have hvlen : v.length = sectionTotal [1, n] := List.length_ofFn
      have h0tot : 0 < sectionTotal [1, n] := by simp
      have hv0 : v[0]'(by rw [hvlen]; exact h0tot) = Sum.inr 0 := by
        simp only [v, List.getElem_ofFn]
        rw [ite_eq_left haBad0]
      have hv_occ : ∀ m, varOccursFin v m ↔ m < [1, n][0] := fun m => by
        simp only [List.getElem_cons_zero, varOccursFin_iff_mem, v, List.mem_ofFn,
          Nat.lt_one_iff]
        constructor
        · rintro ⟨i, hi⟩; split_ifs at hi with h; simp at hi; exact hi.symm
        · rintro rfl; exact ⟨⟨0, h0tot⟩, by simp only [haBad0, ite_true]⟩
      have hv_range : occurringVarsFin v = Finset.range [1, n][0] := by
        ext m; rw [mem_occurringVarsFin, hv_occ, Finset.mem_range]
      have hv_first : ∀ m (hm : m < [1, n][0]),
          firstOccFin v m = sectionOffset [1, n] 0 + m := by
        intro m hm
        have hm0 : m = 0 := Nat.lt_one_iff.mp hm
        subst hm0
        rw [sectionOffset_zero, Nat.add_zero]
        refine le_antisymm
          (firstOccFin_le_of_mem_varPosFin (varPosFin_intro (by rw [hvlen]; exact h0tot) hv0))
          (Nat.zero_le _)
      have hv_ord : IsVarOrderedFin v := isVarOrderedFin_intro fun m₁ m₂ hm₁ hm₂ hlt => by
        have h1 : m₁ = 0 := by simpa using (hv_occ m₁).mp hm₁
        have h2 : m₂ = 0 := by simpa using (hv_occ m₂).mp hm₂
        omega
      have hv_firstSet : firstOccSetFin v = sectionInterval [1, n] 0 := by
        have hs0 : (0 : ℕ) < [1, n].length := Nat.zero_lt_two
        ext t; simp only [mem_firstOccSetFin, hv_occ, mem_sectionInterval,
          sectionOffset_succ_of_lt [1, n] hs0]
        constructor
        · rintro ⟨m, hm, rfl⟩
          rw [hv_first m hm]
          have hm0 : m = 0 := Nat.lt_one_iff.mp hm
          subst hm0; simp
        · rintro ⟨h1, h2⟩
          refine ⟨0, Nat.zero_lt_one, ?_⟩
          rw [hv_first 0 Nat.zero_lt_one]
          simp at h1 h2 ⊢; omega
      have hN : IsNVarWord 2 [1, n][0] v :=
        isNVarWord_intro (by rw [hv_range, Finset.card_range]) hv_ord
      have heval_v : ∀ u : Fin [1, n][0] → Fin 2,
          evalFinToCube (by omega) v u =
            if u ⟨0, Nat.zero_lt_one⟩ = 0 then aBad else oVec := by
        intro u
        funext i
        have hi_v : i.val < v.length := by rw [hvlen]; exact i.isLt
        by_cases ha : aBad i = 0
        · have hvi : v[i.val]'hi_v = Sum.inr 0 := by simp [v, ha]
          rw [evalFinToCube_of_inr_range (by omega) hvlen hN hv_range u i hvi]
          split_ifs with h0
          · rw [h0, ha]
          · have := (u ⟨0, Nat.zero_lt_one⟩).isLt
            have hne0 : (u ⟨0, Nat.zero_lt_one⟩).val ≠ 0 := fun h => h0 (Fin.ext h)
            ext; change (u ⟨0, Nat.zero_lt_one⟩).val = (1 : Fin 2).val; omega
        · have hvi : v[i.val]'hi_v = Sum.inl 1 := by simp [v, ha]
          rw [evalFinToCube_of_inl (by omega) hvlen hN u i hvi]
          split_ifs
          · have : (aBad i).val ≠ 0 := fun h => ha (Fin.ext h)
            have := (aBad i).isLt
            ext; omega
          · rfl
      refine isSectionallyHomogeneous_canon_intro (by omega) [1, n] Nat.zero_lt_two
        hvlen hv_range hv_ord hv_firstSet fun a b => ?_
      rw [heval_v a, heval_v b]
      split_ifs <;> simp [haBad_col, ho_col]

/-- **Search-argument disjoint supports**: if `n₀ :: rest` has length at least `n₀ + 1`
(`n₀ ≤ rest.length`) and `f : CubeColoring 2 2 (sectionTotal (n₀ :: rest))` makes `n₀ :: rest`
*not* sectionally homogeneous, then there exist vectors `a_0, ..., a_{n₀ - 1}` whose `1`-supports
are mutually disjoint, each containing `m` with `f (a_m) = 0`. -/
theorem exists_disjoint_zero_supports (n₀ : ℕ) (rest : List ℕ) (hlen : n₀ ≤ rest.length)
    (f : CubeColoring 2 2 (sectionTotal (n₀ :: rest)))
    (hf : ¬ IsSectionallyHomogeneous (n₀ :: rest) f) :
    ∃ a : Fin n₀ → (Fin (sectionTotal (n₀ :: rest)) → Fin 2),
      (∀ m : Fin n₀, a m ⟨m.val, by
        simp only [sectionTotal_cons]
        exact m.isLt.trans_le (Nat.le_add_right _ _)⟩ = 1) ∧
      (∀ m₁ m₂ : Fin n₀, m₁ ≠ m₂ →
        Disjoint {t : Fin (sectionTotal (n₀ :: rest)) | a m₁ t = 1}
          {t : Fin (sectionTotal (n₀ :: rest)) | a m₂ t = 1}) ∧
      ∀ m : Fin n₀, f (a m) = 0 := by
  classical
  have hsingle : ∀ m : Fin n₀, ∃ u : Fin (sectionTotal (n₀ :: rest)) → Fin 2,
      u ⟨m.val, by
        simp only [sectionTotal_cons]; exact m.isLt.trans_le (Nat.le_add_right _ _)⟩ = 1 ∧
      (∀ t : Fin (sectionTotal (n₀ :: rest)),
        t.val ≠ m.val → t.val ∉ sectionInterval (n₀ :: rest) (m.val + 1) → u t = 0) ∧
      f u = 0 := by
    intro m
    by_contra hno
    push Not at hno
    have hm_sec : m.val + 1 < (n₀ :: rest).length := by
      simp only [List.length_cons]; exact Nat.succ_lt_succ (m.isLt.trans_le hlen)
    let v : FinVarWord 2 := List.ofFn fun t : Fin (sectionTotal (n₀ :: rest)) =>
      if t.val ∈ sectionInterval (n₀ :: rest) (m.val + 1) then
        Sum.inr (t.val - sectionOffset (n₀ :: rest) (m.val + 1))
      else if t.val = m.val then Sum.inl 1 else Sum.inl 0
    have hvlen : v.length = sectionTotal (n₀ :: rest) := List.length_ofFn
    have hv_occ : ∀ k, varOccursFin v k ↔ k < (n₀ :: rest)[m.val + 1] := fun k => by
      simp only [varOccursFin_iff_mem, v, List.mem_ofFn]
      constructor
      · rintro ⟨t, ht⟩
        by_cases hmem : t.val ∈ sectionInterval (n₀ :: rest) (m.val + 1)
        · rw [ite_eq_left hmem] at ht
          have hkeq : t.val - sectionOffset (n₀ :: rest) (m.val + 1) = k := Sum.inr.inj ht
          rw [mem_sectionInterval, sectionOffset_succ_of_lt _ hm_sec] at hmem
          omega
        · rw [ite_eq_right hmem] at ht
          by_cases heq : t.val = m.val <;> simp [heq] at ht
      · intro hk
        have ht_mem : sectionOffset (n₀ :: rest) (m.val + 1) + k ∈
            sectionInterval (n₀ :: rest) (m.val + 1) := by
          rw [mem_sectionInterval, sectionOffset_succ_of_lt _ hm_sec]
          exact ⟨Nat.le_add_right _ _, by omega⟩
        have ht_tot : sectionOffset (n₀ :: rest) (m.val + 1) + k < sectionTotal (n₀ :: rest) :=
          Finset.mem_range.mp (sectionInterval_subset_range _ _ ht_mem)
        refine ⟨⟨sectionOffset (n₀ :: rest) (m.val + 1) + k, ht_tot⟩, ?_⟩
        rw [ite_eq_left ht_mem]
        exact congrArg Sum.inr (Nat.add_sub_cancel_left _ _)
    have hv_range : occurringVarsFin v = Finset.range (n₀ :: rest)[m.val + 1] := by
      ext k; rw [mem_occurringVarsFin, hv_occ, Finset.mem_range]
    have hv_first : ∀ k (hk : k < (n₀ :: rest)[m.val + 1]),
        firstOccFin v k = sectionOffset (n₀ :: rest) (m.val + 1) + k := by
      intro k hk
      have hk_occ : varOccursFin v k := (hv_occ k).mpr hk
      have ht_mem : sectionOffset (n₀ :: rest) (m.val + 1) + k ∈
          sectionInterval (n₀ :: rest) (m.val + 1) := by
        rw [mem_sectionInterval, sectionOffset_succ_of_lt _ hm_sec]
        exact ⟨Nat.le_add_right _ _, by omega⟩
      have ht_tot : sectionOffset (n₀ :: rest) (m.val + 1) + k < sectionTotal (n₀ :: rest) :=
        Finset.mem_range.mp (sectionInterval_subset_range _ _ ht_mem)
      have hget_v : v[sectionOffset (n₀ :: rest) (m.val + 1) + k]'(by rw [hvlen]; exact ht_tot) =
          Sum.inr k := by
        simp only [v, List.getElem_ofFn]
        rw [ite_eq_left ht_mem]
        simp
      refine le_antisymm
        (firstOccFin_le_of_mem_varPosFin (varPosFin_intro (by rw [hvlen]; exact ht_tot) hget_v)) ?_
      have hf' := firstOccFin_mem_varPosFin hk_occ
      have hflt : firstOccFin v k < sectionTotal (n₀ :: rest) := by
        rw [← hvlen]; exact varPosFin_lt_length hf'
      have hfget := varPosFin_getElem hf'
      simp only [v, List.getElem_ofFn] at hfget
      by_cases hmem : firstOccFin v k ∈ sectionInterval (n₀ :: rest) (m.val + 1)
      · rw [ite_eq_left hmem] at hfget
        have hkeq : firstOccFin v k - sectionOffset (n₀ :: rest) (m.val + 1) = k :=
          Sum.inr.inj hfget
        have hge := (mem_sectionInterval.mp hmem).1
        omega
      · rw [ite_eq_right hmem] at hfget
        by_cases heq : firstOccFin v k = m.val
        · rw [ite_eq_left heq] at hfget; cases hfget
        · rw [ite_eq_right heq] at hfget; cases hfget
    have hv_ord : IsVarOrderedFin v := isVarOrderedFin_intro fun k₁ k₂ hk₁ hk₂ hlt => by
      rw [hv_first k₁ ((hv_occ k₁).mp hk₁), hv_first k₂ ((hv_occ k₂).mp hk₂)]
      omega
    have hv_firstSet : firstOccSetFin v = sectionInterval (n₀ :: rest) (m.val + 1) := by
      ext t; simp only [mem_firstOccSetFin, hv_occ, mem_sectionInterval,
        sectionOffset_succ_of_lt _ hm_sec]
      constructor
      · rintro ⟨k, hk, rfl⟩; rw [hv_first k hk]; exact ⟨Nat.le_add_right _ _, by omega⟩
      · rintro ⟨h1, h2⟩; exact ⟨t - sectionOffset (n₀ :: rest) (m.val + 1), by omega, by
          rw [hv_first _ (by omega)]; omega⟩
    have hN : IsNVarWord 2 (n₀ :: rest)[m.val + 1] v :=
      isNVarWord_intro (by rw [hv_range, Finset.card_range]) hv_ord
    have hval_one : ∀ a : Fin (n₀ :: rest)[m.val + 1] → Fin 2,
        f (evalFinToCube (by omega) v a) = 1 := fun a => by
      have hm_not_mem : m.val ∉ sectionInterval (n₀ :: rest) (m.val + 1) := by
        rw [mem_sectionInterval]
        have h1 : sectionOffset (n₀ :: rest) 1 ≤ sectionOffset (n₀ :: rest) (m.val + 1) :=
          sectionOffset_le_of_le _ (Nat.succ_le_succ (Nat.zero_le _))
        have hlt_sec : m.val < sectionOffset (n₀ :: rest) 1 := by
          simp [m.isLt]
        omega
      have hm_tot : m.val < sectionTotal (n₀ :: rest) := by
        simp only [sectionTotal_cons]; exact m.isLt.trans_le (Nat.le_add_right _ _)
      have hvm : v[m.val]'(by rw [hvlen]; exact hm_tot) = Sum.inl 1 := by
        simp only [v, List.getElem_ofFn, hm_not_mem, ite_false, ite_true]
      have ha_m : evalFinToCube (by omega) v a ⟨m.val, hm_tot⟩ = 1 :=
        evalFinToCube_of_inl (by omega) hvlen hN a ⟨m.val, hm_tot⟩ hvm
      have ha_out : ∀ t : Fin (sectionTotal (n₀ :: rest)),
          t.val ≠ m.val → t.val ∉ sectionInterval (n₀ :: rest) (m.val + 1) →
          evalFinToCube (by omega) v a t = 0 := fun t htm htmem => by
        have hvt : v[t.val]'(by rw [hvlen]; exact t.isLt) = Sum.inl 0 := by
          simp only [v, List.getElem_ofFn, htmem, ite_false, htm]
        exact evalFinToCube_of_inl (by omega) hvlen hN a t hvt
      have hne0 := hno (evalFinToCube (by omega) v a) ha_m ha_out
      have := (f (evalFinToCube (by omega) v a)).isLt
      ext; change (f (evalFinToCube (by omega) v a)).val = 1
      have hval_ne : (f (evalFinToCube (by omega) v a)).val ≠ 0 :=
        fun h => hne0 (Fin.ext h)
      omega
    exact hf (isSectionallyHomogeneous_canon_intro (by omega) (n₀ :: rest) hm_sec
      hvlen hv_range hv_ord hv_firstSet fun a b => (hval_one a).trans (hval_one b).symm)
  refine ⟨fun m => Classical.choose (hsingle m),
    fun m => (Classical.choose_spec (hsingle m)).1,
    fun m₁ m₂ hne => Set.disjoint_left.mpr fun t ht₁ ht₂ => ?_,
    fun m => (Classical.choose_spec (hsingle m)).2.2⟩
  have hm₁_spec := (Classical.choose_spec (hsingle m₁)).2.1 t
  have hm₂_spec := (Classical.choose_spec (hsingle m₂)).2.1 t
  have ht₁_val : Classical.choose (hsingle m₁) t = 1 := ht₁
  have ht₂_val : Classical.choose (hsingle m₂) t = 1 := ht₂
  have hc₁ : t.val = m₁.val ∨ t.val ∈ sectionInterval (n₀ :: rest) (m₁.val + 1) := by
    by_contra! hnot
    have h0 := hm₁_spec hnot.1 hnot.2
    rw [ht₁_val] at h0; cases h0
  have hc₂ : t.val = m₂.val ∨ t.val ∈ sectionInterval (n₀ :: rest) (m₂.val + 1) := by
    by_contra! hnot
    have h0 := hm₂_spec hnot.1 hnot.2
    rw [ht₂_val] at h0; cases h0
  have hm_lt_sec : ∀ m : Fin n₀, m.val ∈ sectionInterval (n₀ :: rest) 0 := fun m => by
    rw [mem_sectionInterval]; simp [m.isLt]
  rcases hc₁ with h1 | h1 <;> rcases hc₂ with h2 | h2
  · exact hne (Fin.ext (h1.symm.trans h2))
  · have hmem0 : t.val ∈ sectionInterval (n₀ :: rest) 0 := h1 ▸ hm_lt_sec m₁
    exact Finset.disjoint_left.mp (sectionInterval_disjoint (Nat.zero_ne_add_one m₂.val)) hmem0 h2
  · have hmem0 : t.val ∈ sectionInterval (n₀ :: rest) 0 := h2 ▸ hm_lt_sec m₂
    exact Finset.disjoint_left.mp (sectionInterval_disjoint (Nat.zero_ne_add_one m₁.val)) hmem0 h1
  · have hne_sec : m₁.val + 1 ≠ m₂.val + 1 := fun h => hne (Fin.ext (by omega))
    exact Finset.disjoint_left.mp (sectionInterval_disjoint hne_sec) h1 h2

end Papers.arxiv_2012_13588
