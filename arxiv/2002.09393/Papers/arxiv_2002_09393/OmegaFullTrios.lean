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

public import Papers.arxiv_2002_09393.Defs
public import TauCeti.Computability.Hierarchy.Basic

import Cslib.Computability.Automata.DA.Basic
import Cslib.Computability.Automata.DA.Buchi
import Cslib.Computability.Automata.NA.Basic
import Cslib.Computability.Languages.LanguageHom
import Cslib.Computability.Languages.OmegaRegularLanguage
import Cslib.Computability.Languages.RegularLanguage
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Papers.arxiv_2002_09393.BuchiMSO
import Papers.arxiv_2002_09393.FiniteFullTrios
import Papers.arxiv_2002_09393.IntroExamples
import Papers.arxiv_2002_09393.MarkedLoopComplete
import Papers.arxiv_2002_09393.MSOPlusU

/-!
# Boolean-Closed Full Trios of Infinite Words (Theorem 5.1)

This module proves **Theorem 5.1 (`thm:full trios`)** of Bojańczyk, Kelmendi, Stefański, and
Zetzsche (`arXiv:2002.09393`): every Boolean-closed full trio of languages of words of length
`≤ ω` containing at least one non-regular language contains the loop representation
`{w v^ω : w ∈ Σ^*, v ∈ L}` of every finite-word language `L` in the arithmetic hierarchy.

It also formalizes the pure `ω`-language Boolean-closed full trio analog (`main.tex` Section 5,
final paragraph), where homomorphic images and preimages retain only resulting `ω`-words.

## Main definitions

* `Papers.arxiv_2002_09393.omegaHomImage`: `ω`-word image of an `ω`-language under a
  homomorphism `f : α → List β` (`main.tex` Section 5).
* `Papers.arxiv_2002_09393.omegaHomPreimage`: `ω`-word inverse image of an `ω`-language under a
  homomorphism `f : α → List β` (`main.tex` Section 5).
* `Papers.arxiv_2002_09393.IsFullTrioOmega`: full trio of `ω`-languages under `omegaHomImage`,
  `omegaHomPreimage`, and intersection with `ω`-regular languages.
* `Papers.arxiv_2002_09393.IsBooleanClosedOmega`: Boolean-closed class of `ω`-languages.

## Main results

* `Papers.arxiv_2002_09393.markedLoopRep_mem_of_booleanClosedFullTrioLeOmega`: every
  Boolean-closed full trio of `LangLeOmega` containing a non-regular language contains
  `markedLoopRep L` for every `L` in `InArithmeticHierarchy`.
* `Papers.arxiv_2002_09393.loopRep_mem_of_booleanClosedFullTrioLeOmega`: **Theorem 5.1**
  (`thm:full trios`) for `InArithmeticHierarchy`.
* `Papers.arxiv_2002_09393.loopRep_mem_of_booleanClosedFullTrioLeOmega_of_isSigma`: direct
  `Σ⁰_n` corollary of Theorem 5.1.
* `Papers.arxiv_2002_09393.markedLoopRep_mem_of_booleanClosedFullTrioOmega` and
  `Papers.arxiv_2002_09393.loopRep_infPart_mem_of_booleanClosedFullTrioOmega`: pure
  `ω`-language Boolean-closed full trio analog (`main.tex` Section 5).
-/

public section

namespace Papers.arxiv_2002_09393

open Cslib Cslib.Automata Filter

/-! ### Composition lemmas for `homLeOmega` and `concatSeq` -/

private theorem prefixConcat_flatMap {α β : Type*} (f : α → List β) (w : ℕ → List α) (N : ℕ) :
    prefixConcat (fun n ↦ (w n).flatMap f) N = (prefixConcat w N).flatMap f := by
  induction N with
  | zero => simp
  | succ N ih => rw [prefixConcat_succ, prefixConcat_succ, ih, List.flatMap_append]

private theorem take_succ_eq {α : Type*} (u : ωSequence α) (M : ℕ) :
    u.take (M + 1) = u.take M ++ [u M] := by
  induction M generalizing u with
  | zero => simp [ωSequence.take]
  | succ M ih => simp only [ωSequence.take, List.cons_append]; congr 1; exact ih u.tail

private theorem prefixConcat_fun_eq_take_flatMap {α β : Type*} (f : α → List β)
    (u : ωSequence α) (M : ℕ) :
    prefixConcat (fun n ↦ f (u n)) M = (u.take M).flatMap f := by
  induction M with
  | zero => simp [ωSequence.take]
  | succ M ih => rw [prefixConcat_succ, ih, take_succ_eq, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]

private theorem prefixConcat_eq_take_of_eq_inf {α : Type*} {w : ℕ → List α} {u : ωSequence α}
    (hw : concatSeq w = .inf u) (N : ℕ) :
    prefixConcat w N = u.take (prefixConcat w N).length := by
  rw [concatSeq_eq_inf_iff] at hw
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    rw [← hw.2 N i hi1]; simp

private theorem range_split_le {a b : ℕ} (h : a ≤ b) :
    List.range b = List.range a ++ List.range' a (b - a) := by
  rw [List.range_eq_range', List.range_eq_range']
  have hb : b = a + (b - a) := (Nat.add_sub_of_le h).symm
  conv_lhs => rw [hb]
  simpa using (List.range'_append (s := 0) (m := a) (n := b - a) (step := 1)).symm

/-- Applying `homLeOmega f` to `concatSeq w` distributes `List.flatMap f` across blocks. -/
theorem homLeOmega_concatSeq {α β : Type*} (f : α → List β) (w : ℕ → List α) :
    homLeOmega f (concatSeq w) = concatSeq (fun n ↦ (w n).flatMap f) := by
  cases hw : concatSeq w with
  | fin s =>
    rw [homLeOmega_fin]
    symm
    rw [concatSeq_eq_fin_iff] at hw ⊢
    obtain ⟨N, hN, rfl⟩ := hw
    exact ⟨N, fun n hn ↦ by simp [hN n hn], prefixConcat_flatMap f w N⟩
  | inf u =>
    rw [homLeOmega_inf]
    have hpref_eq := prefixConcat_eq_take_of_eq_inf hw
    have hinf_iff : HasInfNonempty (fun n ↦ (w n).flatMap f) ↔
        HasInfNonempty (fun n ↦ f (u n)) := by
      rw [concatSeq_eq_inf_iff] at hw
      rw [hasInfNonempty_iff, hasInfNonempty_iff]
      constructor
      · intro h k
        obtain ⟨N, hN⟩ := exists_lt_length_prefixConcat hw.1 k
        obtain ⟨n, hn, hne⟩ := h N
        have hmem : ∃ a ∈ w n, f a ≠ [] := by
          by_contra hall; push Not at hall
          exact hne (List.flatMap_eq_nil_iff.2 hall)
        obtain ⟨a, ha, hfa⟩ := hmem
        obtain ⟨j, hj, hget⟩ := List.getElem_of_mem ha
        have hlt : (prefixConcat w n).length + j < (prefixConcat w (n + 1)).length := by
          rw [prefixConcat_succ, List.length_append]; omega
        have huget : u ((prefixConcat w n).length + j) = a := by
          rw [hw.2 (n + 1) _ hlt]
          have h1 : (prefixConcat w (n + 1))[(prefixConcat w n).length + j]'hlt =
              (prefixConcat w n ++ w n)[(prefixConcat w n).length + j]'(by
                rw [← prefixConcat_succ]; exact hlt) := by
            congr 1; exact prefixConcat_succ w n
          rw [h1, List.getElem_append_right (Nat.le_add_right _ _)]
          simpa using hget
        have hge : k ≤ (prefixConcat w n).length + j := by
          have := length_prefixConcat_mono w hn; omega
        exact ⟨(prefixConcat w n).length + j, hge, by rwa [huget]⟩
      · intro h k
        obtain ⟨m, hm, hne⟩ := h (prefixConcat w k).length
        obtain ⟨N, hN⟩ := exists_lt_length_prefixConcat hw.1 m
        have hkn : k ≤ N := by
          by_contra hlt; push Not at hlt
          have := length_prefixConcat_mono w (le_of_lt hlt); omega
        have hsplit : prefixConcat w N = prefixConcat w k ++ (List.range' k (N - k)).flatMap w := by
          have hFlat : ∀ M, prefixConcat w M = (List.range M).flatMap w := fun M ↦ by
            induction M with
            | zero => simp
            | succ M ih =>
              rw [prefixConcat_succ, ih, List.range_succ, List.flatMap_append,
                List.flatMap_singleton]
          rw [hFlat N, hFlat k, range_split_le hkn, List.flatMap_append]
        have hmget : (prefixConcat w N)[m]'hN = u m := (hw.2 N m hN).symm
        have hmem_rest : u m ∈ (List.range' k (N - k)).flatMap w := by
          have hget' : (prefixConcat w k ++ (List.range' k (N - k)).flatMap w)[m]'(by
              rw [← hsplit]; exact hN) = u m := by simpa [hsplit] using hmget
          rw [List.getElem_append_right hm] at hget'
          rw [← hget']; exact List.getElem_mem _
        rw [List.mem_flatMap] at hmem_rest
        obtain ⟨n, hn, hbn⟩ := hmem_rest
        rw [List.mem_range'] at hn
        obtain ⟨r, _, rfl⟩ := hn
        simp only [one_mul] at hbn
        refine ⟨k + r, Nat.le_add_right _ _, fun hnil ↦ ?_⟩
        exact hne (List.flatMap_eq_nil_iff.1 hnil (u m) hbn)
    by_cases hinf : HasInfNonempty (fun n ↦ (w n).flatMap f)
    · obtain ⟨z, hz⟩ := exists_concatSeq_eq_inf hinf
      rw [hz]
      rw [concatSeq_eq_inf_iff] at hz ⊢
      refine ⟨hinf_iff.1 hinf, fun M i hi ↦ ?_⟩
      rw [concatSeq_eq_inf_iff] at hw
      obtain ⟨N, hN⟩ := exists_lt_length_prefixConcat hw.1 M
      have hsub : u.take M <+: prefixConcat w N := by
        rw [hpref_eq N]
        refine ⟨u.extract M (prefixConcat w N).length, ?_⟩
        apply List.ext_getElem
        · simp [ωSequence.extract]; omega
        · intro j hj1 hj2
          by_cases hjm : j < M
          · rw [List.getElem_append_left (by simpa using hjm)]; simp
          · push Not at hjm
            rw [List.getElem_append_right (by simpa using hjm)]
            simp [ωSequence.extract, Nat.add_sub_of_le hjm]
      have hflat_pre : (u.take M).flatMap f <+: (prefixConcat w N).flatMap f := by
        obtain ⟨rest, hrest⟩ := hsub
        exact ⟨rest.flatMap f, by rw [← List.flatMap_append, hrest]⟩
      have hiN : i < (prefixConcat (fun n ↦ (w n).flatMap f) N).length := by
        rw [prefixConcat_flatMap]
        exact lt_of_lt_of_le (by rwa [← prefixConcat_fun_eq_take_flatMap f u M]) hflat_pre.length_le
      rw [hz.2 N i hiN]
      have hget1 : (prefixConcat (fun n ↦ (w n).flatMap f) N)[i]'hiN =
          ((prefixConcat w N).flatMap f)[i]'(by rw [← prefixConcat_flatMap]; exact hiN) := by
        congr 1; exact prefixConcat_flatMap f w N
      have hget2 : (prefixConcat (fun n ↦ f (u n)) M)[i]'hi =
          ((u.take M).flatMap f)[i]'(by
            rw [← prefixConcat_fun_eq_take_flatMap f u M]; exact hi) := by
        congr 1; exact prefixConcat_fun_eq_take_flatMap f u M
      rw [hget1, hget2]
      exact (hflat_pre.getElem _).symm
    · have hinf' : ¬ HasInfNonempty (fun n ↦ f (u n)) := fun h ↦ hinf (hinf_iff.2 h)
      have hfin1 : ∃ N, ∀ n ≥ N, (w n).flatMap f = [] := by
        rw [hasInfNonempty_iff] at hinf; simpa using hinf
      have hfin2 : ∃ M, ∀ m ≥ M, f (u m) = [] := by
        rw [hasInfNonempty_iff] at hinf'; simpa using hinf'
      obtain ⟨N, hN⟩ := hfin1
      obtain ⟨M, hM⟩ := hfin2
      rw [concatSeq_eq_inf_iff] at hw
      obtain ⟨N', hN'⟩ := exists_lt_length_prefixConcat hw.1 M
      let K := max N N'
      have hMK : M ≤ (prefixConcat w K).length :=
        le_trans (le_of_lt hN') (length_prefixConcat_mono w (le_max_right _ _))
      have hflat_eq : (prefixConcat w K).flatMap f = (u.take M).flatMap f := by
        rw [hpref_eq K]
        have htk : u.take (prefixConcat w K).length =
            u.take M ++ u.extract M (prefixConcat w K).length := by
          apply List.ext_getElem
          · simp [ωSequence.extract]; omega
          · intro j hj1 hj2
            by_cases hjm : j < M
            · rw [List.getElem_append_left (by simpa using hjm)]; simp
            · push Not at hjm
              rw [List.getElem_append_right (by simpa using hjm)]
              simp [ωSequence.extract, Nat.add_sub_of_le hjm]
        rw [htk, List.flatMap_append]
        have hnil : (u.extract M (prefixConcat w K).length).flatMap f = [] := by
          rw [List.flatMap_eq_nil_iff]
          intro a ha
          obtain ⟨j, hj, hget⟩ := List.getElem_of_mem ha
          have hget' : u (M + j) = a := by simpa [ωSequence.extract] using hget
          rw [← hget']; exact hM (M + j) (Nat.le_add_right _ _)
        rw [hnil, List.append_nil]
      have h1 : concatSeq (fun n ↦ (w n).flatMap f) = .fin ((prefixConcat w K).flatMap f) := by
        rw [concatSeq_eq_fin_iff]
        exact ⟨K, fun n hn ↦ hN n (le_trans (le_max_left _ _) hn), prefixConcat_flatMap f w K⟩
      have h2 : concatSeq (fun n ↦ f (u n)) = .fin ((u.take M).flatMap f) := by
        rw [concatSeq_eq_fin_iff]
        exact ⟨M, hM, prefixConcat_fun_eq_take_flatMap f u M⟩
      rw [h1, h2, hflat_eq]

private theorem concatSeq_prependWord_fin {α : Type*} (a : List α) {w : ℕ → List α} {s : List α}
    (hw : concatSeq w = .fin s) :
    concatSeq (prependWord a w) = .fin (a ++ s) := by
  rw [concatSeq_eq_fin_iff] at hw ⊢
  obtain ⟨N, hN, rfl⟩ := hw
  refine ⟨N + 1, fun n hn ↦ ?_, prefixConcat_prependWord a w N⟩
  cases n with
  | zero => omega
  | succ n => rw [prependWord_succ]; exact hN n (by omega)

/-- Action of `homLeOmega f` on a prepended `ω`-word `w ++ω u`. -/
theorem homLeOmega_inf_append {α β : Type*} (f : α → List β) (w : List α) (u : ωSequence α) :
    homLeOmega f (.inf (w ++ω u)) =
      match homLeOmega f (.inf u) with
      | .fin s => .fin (w.flatMap f ++ s)
      | .inf v => .inf (w.flatMap f ++ω v) := by
  have hprep : concatSeq (prependWord w (fun n ↦ [u n])) = .inf (w ++ω u) :=
    concatSeq_prependWord_inf w (concatSeq_singleton u)
  rw [← hprep, homLeOmega_concatSeq]
  have hfun : (fun n ↦ (prependWord w (fun m ↦ [u m]) n).flatMap f) =
      prependWord (w.flatMap f) (fun n ↦ f (u n)) := by
    funext n; cases n <;> simp [prependWord_zero, prependWord_succ]
  rw [hfun, homLeOmega_inf]
  cases hc : concatSeq (fun n ↦ f (u n)) with
  | fin s => exact concatSeq_prependWord_fin (w.flatMap f) hc
  | inf v => exact concatSeq_prependWord_inf (w.flatMap f) hc

private theorem homLeOmega_singleton_inf {α β : Type*} (f : α → β) (u : ωSequence α) :
    homLeOmega (fun a ↦ [f a]) (.inf u) = .inf (u.map f) := by
  rw [homLeOmega_inf]
  simpa [ωSequence.get_map] using concatSeq_singleton (u.map f)

/-! ### Uniqueness of the loop word in `markedLoopRep` -/

private theorem prefixConcat_const_length {γ : Type*} (b : List γ) (N : ℕ) :
    (prefixConcat (fun _ : ℕ ↦ b) N).length = N * b.length := by
  induction N with
  | zero => simp
  | succ N ih => rw [prefixConcat_succ, List.length_append, ih, Nat.add_mul, one_mul]

private theorem prefixConcat_const_getElem {γ : Type*} (b : List γ) (hb : 0 < b.length)
    (N i : ℕ) (hi : i < (prefixConcat (fun _ : ℕ ↦ b) N).length) :
    (prefixConcat (fun _ : ℕ ↦ b) N)[i]'hi = b[i % b.length]'(Nat.mod_lt i hb) := by
  induction N with
  | zero => simp at hi
  | succ N ih =>
    have hlenN : (prefixConcat (fun _ : ℕ ↦ b) N).length = N * b.length :=
      prefixConcat_const_length b N
    have hsucc : (prefixConcat (fun _ : ℕ ↦ b) (N + 1))[i]'hi =
        (prefixConcat (fun _ : ℕ ↦ b) N ++ b)[i]'(by rw [← prefixConcat_succ]; exact hi) := by
      congr 1; exact prefixConcat_succ _ N
    rw [hsucc]
    by_cases hiN : i < (prefixConcat (fun _ : ℕ ↦ b) N).length
    · rw [List.getElem_append_left hiN]; exact ih hiN
    · push Not at hiN
      rw [List.getElem_append_right hiN]
      have hmod : i - (prefixConcat (fun _ : ℕ ↦ b) N).length = i % b.length := by
        rw [hlenN] at hiN ⊢
        have hilt : i < (N + 1) * b.length := by
          rw [prefixConcat_succ, List.length_append, hlenN] at hi
          rw [Nat.add_mul, one_mul]; exact hi
        have hdiv : i = N * b.length + (i - N * b.length) := by omega
        have hlt' : i - N * b.length < b.length := by rw [Nat.add_mul, one_mul] at hilt; omega
        conv_rhs => rw [hdiv, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt']
      congr 1

private theorem concatSeq_const_get {γ : Type*} {b : List γ} {t : ωSequence γ}
    (ht : concatSeq (fun _ : ℕ ↦ b) = .inf t) (hb : 0 < b.length) (i : ℕ) :
    t i = b[i % b.length]'(Nat.mod_lt i hb) := by
  rw [concatSeq_eq_inf_iff] at ht
  have hi : i < (prefixConcat (fun _ : ℕ ↦ b) (i + 1)).length := by
    rw [prefixConcat_const_length]
    have : (i + 1) * 1 ≤ (i + 1) * b.length := Nat.mul_le_mul_left _ hb
    omega
  rw [ht.2 (i + 1) i hi]
  exact prefixConcat_const_getElem b hb (i + 1) i hi

/-- The separator `#` (`none`) uniquely determines the repeating loop word `v` in
`markedLoopRep`: if `w ++ω (# v)^ω = w' ++ω (# v')^ω`, then `v = v'`. -/
theorem markedLoopRep_period_eq {α : Type*} {w w' : List (Option α)} {v v' : List α}
    {t t' : ωSequence (Option α)}
    (ht : concatSeq (fun _ ↦ none :: v.map some) = .inf t)
    (ht' : concatSeq (fun _ ↦ none :: v'.map some) = .inf t')
    (hEq : w ++ω t = w' ++ω t') :
    v = v' := by
  let b : List (Option α) := none :: v.map some
  let b' : List (Option α) := none :: v'.map some
  have hbLen : b.length = v.length + 1 := by simp [b]
  have hb'Len : b'.length = v'.length + 1 := by simp [b']
  have ht_get : ∀ i, t i = b[i % (v.length + 1)]'(by rw [hbLen]; exact Nat.mod_lt i (by omega)) :=
    fun i ↦ by simpa [hbLen] using concatSeq_const_get (b := b) ht (by rw [hbLen]; omega) i
  have ht'_get : ∀ i,
      t' i = b'[i % (v'.length + 1)]'(by rw [hb'Len]; exact Nat.mod_lt i (by omega)) :=
    fun i ↦ by simpa [hb'Len] using concatSeq_const_get (b := b') ht' (by rw [hb'Len]; omega) i
  have hb_none_iff : ∀ r (hr : r < v.length + 1), b[r]'(by rw [hbLen]; exact hr) = none ↔ r = 0 :=
    fun r hr ↦ by
      cases r with
      | zero => simp [b]
      | succ r => simp [b]
  have hb'_none_iff : ∀ r (hr : r < v'.length + 1),
      b'[r]'(by rw [hb'Len]; exact hr) = none ↔ r = 0 :=
    fun r hr ↦ by
      cases r with
      | zero => simp [b']
      | succ r => simp [b']
  let p := w.length + w'.length * (v.length + 1)
  have hp_ge : w'.length ≤ p := by
    have : w'.length * 1 ≤ w'.length * (v.length + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hu_eq : ∀ d : ℕ, t (w'.length * (v.length + 1) + d) = t' (p - w'.length + d) := fun d ↦ by
    have h1 := congrArg (fun u : ωSequence (Option α) ↦ u (p + d)) hEq
    rw [ωSequence.get_append_right' (by omega : w.length ≤ p + d),
      ωSequence.get_append_right' (by omega : w'.length ≤ p + d)] at h1
    have hi1 : p + d - w.length = w'.length * (v.length + 1) + d := by omega
    have hi2 : p + d - w'.length = p - w'.length + d := by omega
    rwa [hi1, hi2] at h1
  have hmod0 : (p - w'.length) % (v'.length + 1) = 0 := by
    have h0 := hu_eq 0
    rw [Nat.add_zero, Nat.add_zero, ht_get, ht'_get] at h0
    simp only [Nat.mul_mod_left] at h0
    have hl : b[0]'(by simp [b]) = none := rfl
    rw [hl] at h0
    exact (hb'_none_iff _ (Nat.mod_lt _ (by omega))).1 h0.symm
  have hlenEq : v.length = v'.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := hu_eq (v.length + 1)
      rw [ht_get, ht'_get] at h1
      have hml : (w'.length * (v.length + 1) + (v.length + 1)) % (v.length + 1) = 0 := by
        rw [Nat.add_mod, Nat.mul_mod_left, Nat.mod_self, Nat.zero_add, Nat.zero_mod]
      have hmr : (p - w'.length + (v.length + 1)) % (v'.length + 1) = v.length + 1 := by
        rw [Nat.add_mod, hmod0, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      simp only [hml, hmr] at h1
      have hl : b[0]'(by simp [b]) = none := rfl
      rw [hl] at h1
      have h0 := (hb'_none_iff (v.length + 1) (by omega)).1 h1.symm
      omega
    · have h1 := hu_eq (v'.length + 1)
      rw [ht_get, ht'_get] at h1
      have hml : (w'.length * (v.length + 1) + (v'.length + 1)) % (v.length + 1) =
          v'.length + 1 := by
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      have hmr : (p - w'.length + (v'.length + 1)) % (v'.length + 1) = 0 := by
        rw [Nat.add_mod, hmod0, Nat.mod_self, Nat.zero_add, Nat.zero_mod]
      simp only [hml, hmr] at h1
      have hr : b'[0]'(by simp [b']) = none := rfl
      rw [hr] at h1
      have h0 := (hb_none_iff (v'.length + 1) (by omega)).1 h1
      omega
  apply List.ext_getElem hlenEq
  intro i hi1 hi2
  have h1 := hu_eq (i + 1)
  rw [ht_get, ht'_get] at h1
  have hml : (w'.length * (v.length + 1) + (i + 1)) % (v.length + 1) = i + 1 := by
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  have hmr : (p - w'.length + (i + 1)) % (v'.length + 1) = i + 1 := by
    rw [Nat.add_mod, hmod0, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  simp only [hml, hmr] at h1
  have hl : b[i + 1]'(by rw [hbLen]; omega) = some (v[i]'hi1) := by simp [b]
  have hr : b'[i + 1]'(by rw [hb'Len]; omega) = some (v'[i]'hi2) := by simp [b']
  rw [hl, hr] at h1
  exact Option.some.inj h1

/-- Complement of `markedLoopRep` inside `markedLoopRep ⊤`:
`markedLoopRep Lᶜ = markedLoopRep ⊤ ⊓ (markedLoopRep L)ᶜ`. -/
theorem markedLoopRep_compl {α : Type*} (L : Language α) :
    markedLoopRep Lᶜ = markedLoopRep (⊤ : Language α) ⊓ (markedLoopRep L)ᶜ := by
  refine ωLanguage.mem_ext fun u ↦ ?_
  rw [ωLanguage.mem_inf, ωLanguage.mem_compl, mem_markedLoopRep_iff, mem_markedLoopRep_iff,
    mem_markedLoopRep_iff]
  constructor
  · rintro ⟨w, v, hv, t, ht, rfl⟩
    refine ⟨⟨w, v, trivial, t, ht, rfl⟩, ?_⟩
    rintro ⟨w', v', hv', t', ht', hEq⟩
    have hvEq : v = v' := markedLoopRep_period_eq ht ht' hEq
    exact hv (hvEq ▸ hv')
  · rintro ⟨⟨w, v, _, t, ht, rfl⟩, hnot⟩
    refine ⟨w, v, fun hvL ↦ hnot ⟨w, v, hvL, t, ht, rfl⟩, t, ht, rfl⟩

/-! ### Homomorphic image closure of `markedLoopRep` -/

/-- Regular prefix-then-suffix language `{z ∈ (Option α ⊕ Option β)^ω : z ∈ inr^* inl^ω}` used
for homomorphic image closure of `markedLoopRep`. -/
private def prefSplitLang (α β : Type) : ωLanguage (Option α ⊕ Option β) :=
  ωLanguage.ofSet {z | (∃ n, ∀ m ≥ n, (z m).isLeft) ∧
    (∀ i j, i < j → (z i).isLeft → (z j).isLeft)}

private theorem isRegular_prefSplitLang (α β : Type) : (prefSplitLang α β).IsRegular := by
  let da : DA.Buchi (Option Bool) (Option α ⊕ Option β) :=
    { tr := fun s x ↦ match s, x with
        | some false, .inr _ => some false
        | some false, .inl _ => some true
        | some true, .inl _ => some true
        | _, _ => none
      start := some false
      accept := {some true} }
  have hEq : ωAcceptor.language da = prefSplitLang α β := by
    refine ωLanguage.mem_ext fun z ↦ ?_
    rw [ωAcceptor.mem_language]
    change (∃ᶠ k in atTop, da.run z k ∈ ({some true} : Set (Option Bool))) ↔
      (∃ n, ∀ m ≥ n, (z m).isLeft) ∧ ∀ i j, i < j → (z i).isLeft → (z j).isLeft
    have hnone_sink : ∀ k, da.run z k = none → ∀ m ≥ k, da.run z m = none := by
      intro k hk m hm
      induction hm with
      | refl => exact hk
      | @step m _ ih => rw [DA.run_succ, ih]
    have htrue_mono : ∀ k, da.run z k = some true → ∀ m ≥ k,
        da.run z m = some true ∨ da.run z m = none := by
      intro k hk m hm
      induction hm with
      | refl => exact Or.inl hk
      | @step m _ ih =>
        rw [DA.run_succ]
        rcases ih with h | h
        · rw [h]; cases z m <;> simp [da]
        · rw [h]; exact Or.inr rfl
    have hstep_left : ∀ k, da.run z (k + 1) = some true → (z k).isLeft := by
      intro k hk
      rw [DA.run_succ] at hk
      cases hprev : da.run z k with
      | none => rw [hprev] at hk; cases hk
      | some b =>
        cases b <;> cases hzk : z k <;> simp [da, hprev, hzk] at hk ⊢
    constructor
    · intro hacc
      rw [Filter.frequently_atTop] at hacc
      have hnever_none : ∀ k, da.run z k ≠ none := by
        intro k hk
        obtain ⟨m, hm, hmT⟩ := hacc k
        rw [hnone_sink k hk m hm] at hmT
        cases hmT
      obtain ⟨k₀, _, hk₀⟩ := hacc 0
      have hk₀_pos : 0 < k₀ := by
        cases k₀ with
        | zero => rw [DA.run_zero] at hk₀; cases hk₀
        | succ _ => exact Nat.succ_pos _
      have hall_true : ∀ m ≥ k₀, da.run z m = some true := fun m hm ↦ by
        rcases htrue_mono k₀ hk₀ m hm with h | h
        · exact h
        · exact absurd h (hnever_none m)
      refine ⟨⟨k₀, fun m hm ↦ hstep_left m (hall_true (m + 1) (by omega))⟩, fun i j hij hi ↦ ?_⟩
      have h1 : da.run z (i + 1) = some true := by
        rw [DA.run_succ]
        cases hprev : da.run z i with
        | none => exact absurd hprev (hnever_none i)
        | some b => cases b <;> cases hzi : z i <;> simp [da, hzi] at hi ⊢
      have h2 : da.run z (j + 1) = some true := by
        rcases htrue_mono (i + 1) h1 (j + 1) (by omega) with h | h
        · exact h
        · exact absurd h (hnever_none (j + 1))
      exact hstep_left j h2
    · rintro ⟨⟨n, hn⟩, hmono⟩
      have hrun_le : ∀ k, (∀ i < k, ¬ (z i).isLeft) → da.run z k = some false := by
        intro k hk
        induction k with
        | zero => exact DA.run_zero
        | succ k ih =>
          rw [DA.run_succ, ih fun i hi ↦ hk i (by omega)]
          have hzk := hk k (Nat.lt_succ_self k)
          cases hz : z k <;> simp [da, hz] at hzk ⊢
      have hrun_gt : ∀ k, (∃ i < k, (z i).isLeft) → da.run z k = some true := by
        intro k hk
        induction k with
        | zero => obtain ⟨_, hi, _⟩ := hk; omega
        | succ k ih =>
          rw [DA.run_succ]
          by_cases hprev : ∃ i < k, (z i).isLeft
          · rw [ih hprev]
            obtain ⟨i, hik, hiL⟩ := hprev
            have hzk := hmono i k hik hiL
            cases hz : z k <;> simp [da, hz] at hzk ⊢
          · push Not at hprev
            rw [hrun_le k hprev]
            obtain ⟨i, hi, hiL⟩ := hk
            have hik : i = k := by
              by_contra hne; exact hprev i (by omega) hiL
            subst hik
            cases hz : z i <;> simp [da, hz] at hiL ⊢
      rw [Filter.frequently_atTop]
      intro N
      exact ⟨max N (n + 1), le_max_left _ _,
        hrun_gt (max N (n + 1)) ⟨n, by omega, hn n le_rfl⟩⟩
  rw [← hEq]
  exact ωLanguage.IsRegular.of_da_buchi da

private theorem mem_prefSplitLang_iff_split {α β : Type} (z : ωSequence (Option α ⊕ Option β)) :
    z ∈ prefSplitLang α β ↔
      ∃ (w : List (Option β)) (u : ωSequence (Option α)),
        z = w.map Sum.inr ++ω u.map Sum.inl := by
  classical
  constructor
  · rintro ⟨hEx, hMono⟩
    let n := Nat.find hEx
    have hn : ∀ m ≥ n, (z m).isLeft := Nat.find_spec hEx
    have hlt_right : ∀ i < n, ∃ y : Option β, z i = Sum.inr y := fun i hi ↦ by
      cases hzi : z i with
      | inr y => exact ⟨y, rfl⟩
      | inl x =>
        exfalso
        have hall : ∀ m ≥ i, (z m).isLeft := fun m hm ↦ by
          rcases eq_or_lt_of_le hm with rfl | hlt
          · simp [hzi]
          · exact hMono i m hlt (by simp [hzi])
        exact Nat.find_min hEx hi hall
    have hge_left : ∀ k : ℕ, ∃ x : Option α, z (n + k) = Sum.inl x := fun k ↦ by
      have hL := hn (n + k) (Nat.le_add_right n k)
      cases hzk : z (n + k) with
      | inl x => exact ⟨x, rfl⟩
      | inr y => simp [hzk] at hL
    let w : List (Option β) :=
      List.ofFn fun i : Fin n ↦ Classical.choose (hlt_right i.1 i.2)
    let u : ωSequence (Option α) :=
      ωSequence.mk fun k ↦ Classical.choose (hge_left k)
    refine ⟨w, u, ?_⟩
    apply ωSequence.ext; intro m
    by_cases hm : m < n
    · rw [ωSequence.get_append_left (h := by simp [w, hm])]
      simp only [List.getElem_map, w, List.getElem_ofFn]
      exact Classical.choose_spec (hlt_right m hm)
    · push Not at hm
      rw [ωSequence.get_append_right' (by simp [w, hm])]
      simp only [List.length_map, w, List.length_ofFn, ωSequence.get_map, u, ωSequence.get_fun]
      have hspec := Classical.choose_spec (hge_left (m - n))
      simpa [Nat.add_sub_of_le hm] using hspec
  · rintro ⟨w, u, rfl⟩
    refine ⟨⟨w.length, fun m hm ↦ ?_⟩, fun i j hij hi ↦ ?_⟩
    · rw [ωSequence.get_append_right' (by simpa using hm), ωSequence.get_map]; rfl
    · have hj : w.length ≤ j := by
        by_contra hlt; push Not at hlt
        have hi' : i < (w.map (Sum.inr : Option β → Option α ⊕ Option β)).length := by simp; omega
        rw [ωSequence.get_append_left (h := hi')] at hi
        simp at hi
      rw [ωSequence.get_append_right' (by simpa using hj), ωSequence.get_map]; rfl

private theorem markedLoopRep_image_eq {α β : Type} (h : Language.Hom α β) (L : Language α) :
    let g_pre : Option α ⊕ Option β → List (Option α) := fun x ↦ match x with
      | .inl a => [a]
      | .inr _ => []
    let g_out : Option α ⊕ Option β → List (Option β) := fun x ↦ match x with
      | .inr y => [y]
      | .inl none => [none]
      | .inl (some a) => (h [a]).map some
    LangLeOmega.image g_out
      (LangLeOmega.preimage g_pre (WordLeOmega.inf '' (markedLoopRep L).toSet) ∩
        (WordLeOmega.inf '' (prefSplitLang α β).toSet)) =
      WordLeOmega.inf '' (markedLoopRep (L.image h)).toSet := by
  intro g_pre g_out
  have hMapInr : ∀ w : List (Option β),
      (w.map Sum.inr).flatMap g_pre = [] ∧ (w.map Sum.inr).flatMap g_out = w := fun w ↦ by
    induction w with
    | nil => simp
    | cons y rest ih => simp [g_pre, g_out, ih.1, ih.2]
  have hInlPre : ∀ u : ωSequence (Option α),
      homLeOmega g_pre (.inf (u.map Sum.inl)) = .inf u := fun u ↦ by
    rw [homLeOmega_inf]
    simpa [ωSequence.get_map, g_pre] using concatSeq_singleton u
  have hOutBlock : ∀ v : List α,
      ((none :: v.map some).map Sum.inl).flatMap g_out = none :: (h v).map some := fun v ↦ by
    simp only [List.map_cons, List.flatMap_cons, g_out, List.singleton_append]
    congr 1
    induction v with
    | nil => simp [Language.Hom.map_nil]
    | cons a rest ih =>
      rw [List.map_cons, List.map_cons, List.flatMap_cons, ih,
        show a :: rest = [a] ++ rest from rfl, Language.Hom.map_append, List.map_append]
  ext x
  rw [LangLeOmega.mem_image_iff]
  constructor
  · rintro ⟨y, ⟨hyPre, ⟨z, hzSplit, rfl⟩⟩, rfl⟩
    obtain ⟨w, u, rfl⟩ := (mem_prefSplitLang_iff_split z).1 hzSplit
    rw [LangLeOmega.mem_preimage, homLeOmega_inf_append, hInlPre, (hMapInr w).1] at hyPre
    dsimp only at hyPre
    rw [ωSequence.nil_append_ωSequence] at hyPre
    obtain ⟨u', hu'Mem, hu'Eq⟩ := hyPre
    cases hu'Eq
    obtain ⟨w₀, v, hvL, t, ht, rfl⟩ := (mem_markedLoopRep_iff L u).1 hu'Mem
    let inl : Option α → Option α ⊕ Option β := Sum.inl
    have hMapT : (w₀ ++ω t).map inl = w₀.map inl ++ω t.map inl := by
      apply ωSequence.ext; intro n
      rw [ωSequence.get_map]
      by_cases hn : n < w₀.length
      · rw [ωSequence.get_append_left (h := hn), ωSequence.get_append_left (h := by simpa using hn)]
        simp
      · push Not at hn
        rw [ωSequence.get_append_right' hn, ωSequence.get_append_right' (by simpa using hn),
          ωSequence.get_map]
        simp
    have hFlatInl : ∀ l : List (Option α), l.flatMap (fun a ↦ [inl a]) = l.map inl := fun l ↦ by
      induction l with | nil => rfl | cons a r ih => simp [ih]
    have ht_inl :
        concatSeq (fun _ : ℕ ↦ (none :: v.map some).map inl) = .inf (t.map inl) := by
      have h1 := homLeOmega_concatSeq (fun a : Option α ↦ [inl a])
        (fun _ : ℕ ↦ none :: v.map some)
      rw [ht, homLeOmega_singleton_inf] at h1
      have h2 : (fun _ : ℕ ↦ (none :: v.map some).flatMap (fun a ↦ [inl a])) =
          (fun _ : ℕ ↦ (none :: v.map some).map inl) := funext fun _ ↦ hFlatInl _
      rw [h2] at h1; exact h1.symm
    obtain ⟨t', ht'⟩ := exists_concatSeq_eq_inf
      ((hasInfNonempty_iff _).2 fun k ↦ ⟨k, le_rfl, List.cons_ne_nil none _⟩ :
        HasInfNonempty fun _ : ℕ ↦ none :: (h v).map some)
    have ht_out : homLeOmega g_out (.inf (t.map inl)) = .inf t' := by
      rw [← ht_inl, homLeOmega_concatSeq]
      have h2 : (fun _ : ℕ ↦ ((none :: v.map some).map inl).flatMap g_out) =
          (fun _ : ℕ ↦ none :: (h v).map some) := by funext _; exact hOutBlock v
      rwa [h2]
    rw [homLeOmega_inf_append, hMapT, homLeOmega_inf_append, ht_out, (hMapInr w).2]
    refine ⟨w ++ω ((w₀.map Sum.inl).flatMap g_out ++ω t'), ?_, rfl⟩
    change _ ∈ markedLoopRep (L.image h)
    rw [mem_markedLoopRep_iff]
    exact ⟨w ++ (w₀.map Sum.inl).flatMap g_out, h v, (Language.mem_image _ _ _).2 ⟨v, hvL, rfl⟩,
      t', ht', (ωSequence.append_append_ωSequence w ((w₀.map Sum.inl).flatMap g_out) t').symm⟩
  · rintro ⟨u, huMem, rfl⟩
    obtain ⟨w, v', hv'Mem, t', ht', rfl⟩ := (mem_markedLoopRep_iff (L.image h) u).1 huMem
    obtain ⟨v, hvL, rfl⟩ := (Language.mem_image _ _ _).1 hv'Mem
    obtain ⟨t, ht⟩ := exists_concatSeq_eq_inf
      ((hasInfNonempty_iff _).2 fun k ↦ ⟨k, le_rfl, List.cons_ne_nil none _⟩ :
        HasInfNonempty fun _ : ℕ ↦ none :: v.map some)
    let inl : Option α → Option α ⊕ Option β := Sum.inl
    let z : ωSequence (Option α ⊕ Option β) := w.map Sum.inr ++ω t.map inl
    have hFlatInl : ∀ l : List (Option α), l.flatMap (fun a ↦ [inl a]) = l.map inl := fun l ↦ by
      induction l with | nil => rfl | cons a r ih => simp [ih]
    have ht_inl :
        concatSeq (fun _ : ℕ ↦ (none :: v.map some).map inl) = .inf (t.map inl) := by
      have h1 := homLeOmega_concatSeq (fun a : Option α ↦ [inl a])
        (fun _ : ℕ ↦ none :: v.map some)
      rw [ht, homLeOmega_singleton_inf] at h1
      have h2 : (fun _ : ℕ ↦ (none :: v.map some).flatMap (fun a ↦ [inl a])) =
          (fun _ : ℕ ↦ (none :: v.map some).map inl) := funext fun _ ↦ hFlatInl _
      rw [h2] at h1; exact h1.symm
    have ht_out : homLeOmega g_out (.inf (t.map inl)) = .inf t' := by
      rw [← ht_inl, homLeOmega_concatSeq]
      have h2 : (fun _ : ℕ ↦ ((none :: v.map some).map inl).flatMap g_out) =
          (fun _ : ℕ ↦ none :: (h v).map some) := by funext _; exact hOutBlock v
      rwa [h2]
    refine ⟨.inf z, ⟨?_, ⟨z, (mem_prefSplitLang_iff_split z).2 ⟨w, t, rfl⟩, rfl⟩⟩, ?_⟩
    · rw [LangLeOmega.mem_preimage]
      dsimp only [z]
      rw [homLeOmega_inf_append, hInlPre, (hMapInr w).1]
      dsimp only
      rw [ωSequence.nil_append_ωSequence]
      exact ⟨t, (mem_markedLoopRep_iff L t).2
        ⟨[], v, hvL, t, ht, (ωSequence.nil_append_ωSequence t).symm⟩, rfl⟩
    · dsimp only [z]
      rw [homLeOmega_inf_append, ht_out, (hMapInr w).2]

/-- Erasing the separator `none` maps `markedLoopRep L` surjectively onto `loopRep L`. -/
theorem markedLoopRep_erase_eq_loopRep {α : Type*} (L : Language α) :
    LangLeOmega.image Option.toList (WordLeOmega.inf '' (markedLoopRep L).toSet) = loopRep L := by
  have hFlatOpt : ∀ v : List α, (none :: v.map some).flatMap Option.toList = v := fun v ↦ by
    simp only [List.flatMap_cons, Option.toList_none, List.nil_append]
    induction v with
    | nil => rfl
    | cons a rest ih => simp [ih]
  have hPrefNil : ∀ N : ℕ, prefixConcat (fun _ : ℕ ↦ ([] : List α)) N = [] := fun N ↦ by
    induction N with
    | zero => exact prefixConcat_zero _
    | succ N ih => rw [prefixConcat_succ, ih, List.append_nil]
  have hMapSome : ∀ l : List α, (l.map some).flatMap Option.toList = l := fun l ↦ by
    induction l with
    | nil => rfl
    | cons a rest ih => simp [ih]
  ext x
  rw [LangLeOmega.mem_image_iff, mem_loopRep_iff]
  constructor
  · rintro ⟨_, ⟨u, huMem, rfl⟩, rfl⟩
    obtain ⟨w, v, hvL, t, ht, rfl⟩ := (mem_markedLoopRep_iff L u).1 huMem
    have hEraseT : homLeOmega Option.toList (.inf t) = concatSeq (fun _ : ℕ ↦ v) := by
      rw [← ht, homLeOmega_concatSeq]
      congr 1; funext _; exact hFlatOpt v
    refine ⟨w.flatMap Option.toList, v, hvL, ?_⟩
    rw [homLeOmega_inf_append, hEraseT]
    cases hcv : concatSeq (fun _ : ℕ ↦ v) with
    | fin s =>
      have hs : s = [] := by
        rw [concatSeq_eq_fin_iff] at hcv
        obtain ⟨N, hN, rfl⟩ := hcv
        have hvNil : v = [] := hN N le_rfl
        subst hvNil
        exact hPrefNil N
      simp [hs]
    | inf t' => rfl
  · rintro ⟨w, v, hvL, hx⟩
    obtain ⟨t, ht⟩ := exists_concatSeq_eq_inf
      ((hasInfNonempty_iff _).2 fun k ↦ ⟨k, le_rfl, List.cons_ne_nil none _⟩ :
        HasInfNonempty fun _ : ℕ ↦ none :: v.map some)
    have hEraseT : homLeOmega Option.toList (.inf t) = concatSeq (fun _ : ℕ ↦ v) := by
      rw [← ht, homLeOmega_concatSeq]
      congr 1; funext _; exact hFlatOpt v
    refine ⟨.inf (w.map some ++ω t),
      ⟨w.map some ++ω t, (mem_markedLoopRep_iff L _).2 ⟨w.map some, v, hvL, t, ht, rfl⟩, rfl⟩, ?_⟩
    rw [homLeOmega_inf_append, hEraseT, hMapSome w]
    cases hcv : concatSeq (fun _ : ℕ ↦ v) with
    | fin s =>
      rw [hcv] at hx
      have hs : s = [] := by
        rw [concatSeq_eq_fin_iff] at hcv
        obtain ⟨N, hN, rfl⟩ := hcv
        have hvNil : v = [] := hN N le_rfl
        subst hvNil
        exact hPrefNil N
      simp [hs, hx]
    | inf t' =>
      rw [hcv] at hx; exact hx.symm

/-! ### Extracting a non-regular `ω`-language with a neutral letter -/

private def ωWords (α : Type*) : LangLeOmega α := Set.range WordLeOmega.inf

private theorem isRegular_ωWords (α : Type) : (ωWords α).IsRegular := by
  rw [LangLeOmega.isRegular_iff]
  refine ⟨?_, ?_⟩
  · have h0 : (ωWords α).finPart = 0 := by ext w; simp [ωWords]
    rw [h0]; exact Cslib.Language.IsRegular.zero
  · have hT : (ωWords α).infPart = ⊤ := ωLanguage.mem_ext fun u ↦ by simp [ωWords]
    rw [hT]; exact ωLanguage.IsRegular.top

private theorem isRegular_infImage {α : Type} {K : ωLanguage α} (hK : K.IsRegular) :
    LangLeOmega.IsRegular (WordLeOmega.inf '' K.toSet) := by
  rw [LangLeOmega.isRegular_iff]
  refine ⟨?_, ?_⟩
  · have h0 : LangLeOmega.finPart (WordLeOmega.inf '' K.toSet) = 0 := by ext w; simp
    rw [h0]; exact Cslib.Language.IsRegular.zero
  · have hI : LangLeOmega.infPart (WordLeOmega.inf '' K.toSet) = K :=
      ωLanguage.mem_ext fun u ↦ by
        rw [LangLeOmega.mem_infPart]
        simp only [Set.mem_image, WordLeOmega.inf.injEq, exists_eq_right]
        exact Iff.rfl
    rwa [hI]

private theorem trioLeOmega_inter {ℒ : ∀ (α : Type) [Finite α], Set (LangLeOmega α)}
    (hB : IsBooleanClosedLeOmega ℒ) {α : Type} [Finite α] {L₁ L₂ : LangLeOmega α}
    (h₁ : L₁ ∈ ℒ α) (h₂ : L₂ ∈ ℒ α) :
    L₁ ∩ L₂ ∈ ℒ α := by
  have hEq : L₁ ∩ L₂ = (L₁ᶜ ∪ L₂ᶜ)ᶜ := by ext x; simp
  rw [hEq]
  exact hB.compl (hB.union (hB.compl h₁) (hB.compl h₂))

private theorem trioLeOmega_reg {ℒ : ∀ (α : Type) [Finite α], Set (LangLeOmega α)}
    (hT : IsFullTrioLeOmega ℒ) (hB : IsBooleanClosedLeOmega ℒ)
    {α₀ : Type} [Finite α₀] {L₀ : LangLeOmega α₀} (hL₀ : L₀ ∈ ℒ α₀)
    {α : Type} [Finite α] {R : LangLeOmega α} (hR : R.IsRegular) :
    R ∈ ℒ α := by
  have hUniv₀ : (Set.univ : LangLeOmega α₀) ∈ ℒ α₀ := by
    have hEq : (Set.univ : LangLeOmega α₀) = L₀ ∪ L₀ᶜ := by ext x; simp
    rw [hEq]; exact hB.union hL₀ (hB.compl hL₀)
  have hUniv : (Set.univ : LangLeOmega α) ∈ ℒ α := by
    have hEq : (Set.univ : LangLeOmega α) =
        LangLeOmega.preimage (fun _ : α ↦ []) (Set.univ : LangLeOmega α₀) := by ext x; simp
    rw [hEq]; exact hT.preimage (fun _ ↦ []) hUniv₀
  have hEq : R = Set.univ ∩ R := (Set.univ_inter R).symm
  rw [hEq]
  exact hT.inter_reg hUniv hR

private def eventuallyNoneLang (α : Type) : ωLanguage (Option α) :=
  ωLanguage.ofSet {u | ∃ N, ∀ n ≥ N, u n = none}

private theorem isRegular_eventuallyNoneLang (α : Type) :
    (eventuallyNoneLang α).IsRegular := by
  rw [ωLanguage.isRegular_iff.{0, 0}]
  let na : NA.Buchi Bool (Option α) :=
    { Tr := fun s x s' ↦ match s, s' with
        | false, false => True
        | false, true => x = none
        | true, true => x = none
        | true, false => False
      start := {false}
      accept := {true} }
  refine ⟨Bool, inferInstance, na, ωLanguage.mem_ext fun u ↦ ?_⟩
  rw [ωAcceptor.mem_language]
  change (∃ ss, na.Run u ss ∧ ∃ᶠ k in atTop, ss k ∈ ({true} : Set Bool)) ↔
    ∃ N, ∀ n ≥ N, u n = none
  constructor
  · rintro ⟨ss, hrun, hacc⟩
    rw [Filter.frequently_atTop] at hacc
    obtain ⟨N, _, hNT⟩ := hacc 0
    have hall : ∀ n ≥ N, ss n = true := by
      intro n hn
      induction hn with
      | refl => exact hNT
      | @step m _ ih =>
        have hstep := hrun.trans m
        rw [ih] at hstep
        cases hsm : ss (m + 1) with
        | true => rfl
        | false => simp [na, hsm] at hstep
    refine ⟨N, fun n hn ↦ ?_⟩
    have hstep := hrun.trans n
    rw [hall n hn, hall (n + 1) (by omega)] at hstep
    exact hstep
  · rintro ⟨N, hN⟩
    let ss : ωSequence Bool := ωSequence.mk fun k ↦ decide (N + 1 ≤ k)
    refine ⟨ss, ⟨?_, fun k ↦ ?_⟩, ?_⟩
    · change decide (N + 1 ≤ 0) = false; simp
    · change (match decide (N + 1 ≤ k), decide (N + 1 ≤ k + 1) with
        | false, false => True
        | false, true => u k = none
        | true, true => u k = none
        | true, false => False)
      by_cases hk1 : N + 1 ≤ k
      · have hk2 : N + 1 ≤ k + 1 := by omega
        simp [hk1, hk2, hN k (by omega)]
      · by_cases hk2 : N + 1 ≤ k + 1
        · simp [hk1, hk2, hN k (by omega)]
        · simp [hk1, hk2]
    · rw [Filter.frequently_atTop]
      intro M
      exact ⟨max M (N + 1), le_max_left _ _, by change decide (N + 1 ≤ max M (N + 1)) = true; simp⟩

private theorem eventuallyNone_iff_hom_fin {α : Type} (u : ωSequence (Option α)) :
    u ∈ eventuallyNoneLang α ↔ ∃ s : List α, homLeOmega Option.toList (.inf u) = .fin s := by
  rw [homLeOmega_inf]
  change (∃ N, ∀ n ≥ N, u n = none) ↔ ∃ s : List α, concatSeq (fun n ↦ (u n).toList) = .fin s
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨prefixConcat (fun n ↦ (u n).toList) N, (concatSeq_eq_fin_iff).2 ⟨N, fun n hn ↦ ?_, rfl⟩⟩
    rw [hN n hn]; rfl
  · rintro ⟨s, hs⟩
    obtain ⟨N, hN, _⟩ := (concatSeq_eq_fin_iff).1 hs
    refine ⟨N, fun n hn ↦ ?_⟩
    have h := hN n hn
    cases hun : u n with
    | none => rfl
    | some a => simp [hun] at h

private theorem exists_nonRegular_neutral_of_nonRegular_leOmega
    {ℒ : ∀ (α : Type) [Finite α], Set (LangLeOmega α)}
    (hT : IsFullTrioLeOmega ℒ)
    {α₀ : Type} [Finite α₀] {L₀ : LangLeOmega α₀} (hL₀ : L₀ ∈ ℒ α₀) (hNR : ¬ L₀.IsRegular) :
    ∃ L₁ : ωLanguage (Option α₀),
      WordLeOmega.inf '' L₁.toSet ∈ ℒ (Option α₀) ∧ ¬ L₁.IsRegular ∧ HasNeutralLetter L₁ none := by
  have hEraseApp : ∀ w : ℕ → List (Option α₀),
      homLeOmega Option.toList (concatSeq fun n ↦ w n ++ [none]) =
        homLeOmega Option.toList (concatSeq w) := fun w ↦ by
    rw [homLeOmega_concatSeq, homLeOmega_concatSeq]
    congr 1; funext n; simp
  by_cases hInfReg : L₀.infPart.IsRegular
  · -- Case 2: `¬ L₀.finPart.IsRegular`.
    have hFinNR : ¬ L₀.finPart.IsRegular :=
      fun h ↦ hNR ((LangLeOmega.isRegular_iff L₀).2 ⟨h, hInfReg⟩)
    let K : LangLeOmega (Option α₀) :=
      L₀.preimage Option.toList ∩ (WordLeOmega.inf '' (eventuallyNoneLang α₀).toSet)
    have hK_mem : K ∈ ℒ (Option α₀) :=
      hT.inter_reg (hT.preimage Option.toList hL₀)
        (isRegular_infImage (isRegular_eventuallyNoneLang α₀))
    let L₁ : ωLanguage (Option α₀) := K.infPart
    have hK_eq : WordLeOmega.inf '' L₁.toSet = K := by
      ext x
      constructor
      · rintro ⟨u, hu, rfl⟩; exact (LangLeOmega.mem_infPart K u).1 hu
      · rintro ⟨h1, u, hu, rfl⟩; exact ⟨u, (LangLeOmega.mem_infPart K u).2 ⟨h1, u, hu, rfl⟩, rfl⟩
    refine ⟨L₁, hK_eq ▸ hK_mem, ?_, ?_⟩
    · intro hL₁Reg
      apply hFinNR
      rw [ωLanguage.isRegular_iff.{0, 0}] at hL₁Reg
      obtain ⟨σ, hFinσ, na, hnaLang⟩ := hL₁Reg
      let nfa : NA.FinAcc σ α₀ :=
        { Tr := fun s a s' ↦ na.Tr s (some a) s'
          start := na.start
          accept := {s | ∃ ss : ωSequence σ, ss 0 = s ∧
            na.OmegaExecution ss (ωSequence.const none) ∧ ∃ᶠ k in atTop, ss k ∈ na.accept} }
      have hLangEq : Acceptor.language nfa = L₀.finPart := by
        ext w
        rw [Acceptor.mem_language, LangLeOmega.mem_finPart]
        change (∃ s ∈ na.start, ∃ s' ∈ nfa.accept, nfa.MTr s w s') ↔ WordLeOmega.fin w ∈ L₀
        have hHomFin : homLeOmega Option.toList
            (.inf (w.map some ++ω ωSequence.const (none : Option α₀))) = .fin w := by
          rw [homLeOmega_inf_append]
          have hNone : homLeOmega Option.toList
              (.inf (ωSequence.const (none : Option α₀))) = .fin [] := by
            rw [homLeOmega_inf, concatSeq_eq_fin_iff]
            exact ⟨0, fun _ _ ↦ rfl, prefixConcat_zero _⟩
          have hMap : (w.map some).flatMap Option.toList = w := by
            induction w with | nil => rfl | cons a rest ih => simp [ih]
          rw [hNone, hMap]; simp
        constructor
        · rintro ⟨s, hsStart, s', ⟨ss', hss'0, hss'Exec, hss'Acc⟩, hMtr⟩
          have hRunOfMTr : ∀ {v : List α₀} {q₁ q₂ : σ}, nfa.MTr q₁ v q₂ →
              ∃ ss : ωSequence σ, ss 0 = q₁ ∧ ss v.length = q₂ ∧
                ∀ k (hk : k < v.length), na.Tr (ss k) (some v[k]) (ss (k + 1)) := by
            intro v q₁ q₂ hM
            induction hM with
            | refl => exact ⟨ωSequence.const _, rfl, rfl, fun k hk ↦ by simp at hk⟩
            | @stepL q₁ a qMid rest q₂ hTr _ ih =>
              obtain ⟨ssRest, h0, hEnd, hSteps⟩ := ih
              refine ⟨ωSequence.mk (fun k ↦ match k with | 0 => q₁ | k + 1 => ssRest k),
                rfl, by simpa using hEnd, fun k hk ↦ ?_⟩
              cases k with
              | zero => simpa [h0] using hTr
              | succ k => simpa using hSteps k (by simp at hk; omega)
          obtain ⟨ssPre, hPre0, hPreEnd, hPreSteps⟩ := hRunOfMTr hMtr
          let ss : ωSequence σ := ωSequence.mk fun k ↦
            if k < w.length then ssPre k else ss' (k - w.length)
          have hRun : na.Run (w.map some ++ω ωSequence.const none) ss := by
            refine ⟨?_, fun k ↦ ?_⟩
            · cases hw0 : w with
              | nil =>
                simp only [ss, ωSequence.get_fun, hw0, List.length_nil, lt_irrefl, ↓reduceIte,
                  Nat.sub_zero, hss'0]
                have hEqS : s = s' := (hw0 ▸ hMtr).nil_eq
                rwa [← hEqS]
              | cons _ _ =>
                simp only [ss, ωSequence.get_fun, hw0, List.length_cons, Nat.zero_lt_succ,
                  ↓reduceIte, hPre0]
                exact hsStart
            · by_cases hk : k < w.length
              · rw [ωSequence.get_append_left (h := by simpa using hk)]
                simp only [List.getElem_map, ss, ωSequence.get_fun, hk, ↓reduceIte]
                by_cases hk1 : k + 1 < w.length
                · simp only [hk1, ↓reduceIte]; exact hPreSteps k hk
                · have hkEq : k + 1 = w.length := by omega
                  simp only [hk1, ↓reduceIte]
                  rw [hkEq, Nat.sub_self, hss'0, ← hPreEnd]
                  simpa [hkEq] using hPreSteps k hk
              · have hk' : ¬ k < w.length := hk
                push Not at hk
                have hk1 : ¬ k + 1 < w.length := by omega
                rw [ωSequence.get_append_right' (by simpa using hk)]
                simp only [ss, ωSequence.get_fun, hk', hk1, ↓reduceIte]
                have hSub : k + 1 - w.length = (k - w.length) + 1 := by omega
                rw [hSub]
                simpa using hss'Exec (k - w.length)
          have hAcc : ∃ᶠ k in atTop, ss k ∈ na.accept := by
            rw [Filter.frequently_atTop] at hss'Acc ⊢
            intro M
            obtain ⟨j, hj, hjAcc⟩ := hss'Acc M
            refine ⟨w.length + j, by omega, ?_⟩
            simp only [ss, ωSequence.get_fun, show ¬ w.length + j < w.length by omega, ↓reduceIte,
              Nat.add_sub_cancel_left]
            exact hjAcc
          have hInL₁ : w.map some ++ω ωSequence.const none ∈ L₁ := by
            rw [← hnaLang, ωAcceptor.mem_language]; exact ⟨ss, hRun, hAcc⟩
          have hInPre := ((LangLeOmega.mem_infPart K _).1 hInL₁).1
          rw [LangLeOmega.mem_preimage, hHomFin] at hInPre
          exact hInPre
        · intro hwL₀
          have hEv : w.map some ++ω ωSequence.const (none : Option α₀) ∈ eventuallyNoneLang α₀ :=
            ⟨w.length, fun n hn ↦ by
              rw [ωSequence.get_append_right' (by simpa using hn)]; rfl⟩
          have hInL₁ : w.map some ++ω ωSequence.const none ∈ L₁ :=
            (LangLeOmega.mem_infPart K _).2
              ⟨by rw [LangLeOmega.mem_preimage, hHomFin]; exact hwL₀, ⟨_, hEv, rfl⟩⟩
          rw [← hnaLang, ωAcceptor.mem_language] at hInL₁
          obtain ⟨ss, hrun, hacc⟩ := hInL₁
          have hMtr : ∀ (m : ℕ) (hm : m ≤ w.length), nfa.MTr (ss 0) (w.take m) (ss m) := by
            intro m hm
            induction m with
            | zero => simp
            | succ m ih =>
              have hstep := hrun.trans m
              rw [ωSequence.get_append_left (h := by simp; omega), List.getElem_map] at hstep
              rw [List.take_succ_eq_append_getElem (by omega)]
              exact LTS.MTr.stepR nfa.toLTS (ih (by omega)) hstep
          have hMtrW : nfa.MTr (ss 0) w (ss w.length) := by
            simpa [List.take_length] using hMtr w.length le_rfl
          refine ⟨ss 0, hrun.start, ss w.length, ?_, hMtrW⟩
          refine ⟨ωSequence.mk (fun k ↦ ss (w.length + k)), by simp, fun k ↦ ?_, ?_⟩
          · have hstep := hrun.trans (w.length + k)
            rw [ωSequence.get_append_right' (by simp)] at hstep
            simpa [Nat.add_assoc] using hstep
          · rw [Filter.frequently_atTop] at hacc ⊢
            intro M
            obtain ⟨n, hn, hnAcc⟩ := hacc (w.length + M)
            exact ⟨n - w.length, by omega, by simpa [Nat.add_sub_of_le (by omega : w.length ≤ n)]
              using hnAcc⟩
      rw [Cslib.Language.IsRegular.iff_nfa]
      exact ⟨σ, hFinσ, nfa, hLangEq⟩
    · -- `HasNeutralLetter L₁ none`
      rw [hasNeutralLetter_iff]
      intro w hw
      obtain ⟨u₁, hu₁⟩ := exists_concatSeq_eq_inf
        ((hasInfNonempty_iff _).2 fun k ↦
          ⟨k, le_rfl, List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)⟩ :
          HasInfNonempty fun n ↦ w n ++ [none])
      obtain ⟨u₂, hu₂⟩ := exists_concatSeq_eq_inf hw
      rw [concatInL_iff_of_eq_inf hu₁, concatInL_iff_of_eq_inf hu₂]
      have hHomEq : homLeOmega Option.toList (.inf u₁) = homLeOmega Option.toList (.inf u₂) := by
        rw [← hu₁, ← hu₂]; exact hEraseApp w
      have hL₁_iff : ∀ u : ωSequence (Option α₀),
          u ∈ L₁ ↔ homLeOmega Option.toList (.inf u) ∈ L₀ ∧ u ∈ eventuallyNoneLang α₀ := fun u ↦ by
        rw [LangLeOmega.mem_infPart]
        simp only [K, Set.mem_inter_iff, LangLeOmega.mem_preimage, Set.mem_image,
          WordLeOmega.inf.injEq, exists_eq_right]
        exact Iff.rfl
      rw [hL₁_iff u₁, hL₁_iff u₂, eventuallyNone_iff_hom_fin, eventuallyNone_iff_hom_fin, hHomEq]
  · -- Case 1: `¬ L₀.infPart.IsRegular`.
    let K : LangLeOmega (Option α₀) :=
      (L₀ ∩ ωWords α₀).preimage Option.toList ∩ ωWords (Option α₀)
    have hK_mem : K ∈ ℒ (Option α₀) :=
      hT.inter_reg (hT.preimage Option.toList (hT.inter_reg hL₀ (isRegular_ωWords α₀)))
        (isRegular_ωWords (Option α₀))
    let L₁ : ωLanguage (Option α₀) := K.infPart
    have hK_eq : WordLeOmega.inf '' L₁.toSet = K := by
      ext x
      constructor
      · rintro ⟨u, hu, rfl⟩; exact (LangLeOmega.mem_infPart K u).1 hu
      · rintro ⟨h1, u, rfl⟩; exact ⟨u, (LangLeOmega.mem_infPart K u).2 ⟨h1, u, rfl⟩, rfl⟩
    refine ⟨L₁, hK_eq ▸ hK_mem, ?_, ?_⟩
    · intro hL₁Reg
      apply hInfReg
      have hEq : L₀.infPart = omegaPreimage some L₁ := by
        refine ωLanguage.mem_ext fun u ↦ ?_
        rw [mem_omegaPreimage, LangLeOmega.mem_infPart, LangLeOmega.mem_infPart]
        have hHom : homLeOmega Option.toList (.inf (u.map some)) = .inf u := by
          rw [homLeOmega_inf]
          simpa [ωSequence.get_map] using concatSeq_singleton u
        simp [K, hHom, ωWords]
      rw [hEq]
      exact isRegular_omegaPreimage some hL₁Reg
    · rw [hasNeutralLetter_iff]
      intro w hw
      obtain ⟨u₁, hu₁⟩ := exists_concatSeq_eq_inf
        ((hasInfNonempty_iff _).2 fun k ↦
          ⟨k, le_rfl, List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)⟩ :
          HasInfNonempty fun n ↦ w n ++ [none])
      obtain ⟨u₂, hu₂⟩ := exists_concatSeq_eq_inf hw
      rw [concatInL_iff_of_eq_inf hu₁, concatInL_iff_of_eq_inf hu₂]
      have hHomEq : homLeOmega Option.toList (.inf u₁) = homLeOmega Option.toList (.inf u₂) := by
        rw [← hu₁, ← hu₂]; exact hEraseApp w
      have hL₁_iff : ∀ u : ωSequence (Option α₀),
          u ∈ L₁ ↔ homLeOmega Option.toList (.inf u) ∈ L₀ ∧
            homLeOmega Option.toList (.inf u) ∈ ωWords α₀ := fun u ↦ by
        simp [L₁, K, ωWords]
      rw [hL₁_iff u₁, hL₁_iff u₂, hHomEq]

/-! ### Embedding `MSO+L₁` into a Boolean-closed full trio -/

private theorem msoPlusL_subset_of_fullTrioLeOmega
    {ℒ : ∀ (α : Type) [Finite α], Set (LangLeOmega α)}
    (hT : IsFullTrioLeOmega ℒ) (hB : IsBooleanClosedLeOmega ℒ)
    {α₁ : Type} [Fintype α₁] {L₁ : ωLanguage α₁}
    (hL₁ : WordLeOmega.inf '' L₁.toSet ∈ ℒ α₁)
    {β : Type} [Fintype β] {K : ωLanguage β} (hK : MSOPlusLDefinable L₁ K) :
    WordLeOmega.inf '' K.toSet ∈ ℒ β := by
  have hCl := msoPlusLClosure_of_msoPlusLDefinable hK
  clear hK
  induction hCl with
  | base => exact hL₁
  | regular hReg => exact trioLeOmega_reg hT hB hL₁ (isRegular_infImage hReg)
  | @compl γ _ M _ ih =>
    have hEq : WordLeOmega.inf '' (Mᶜ).toSet = (WordLeOmega.inf '' M.toSet)ᶜ ∩ ωWords γ := by
      ext x
      cases x with
      | fin w => simp [ωWords]
      | inf u =>
        simp only [Set.mem_image, WordLeOmega.inf.injEq, exists_eq_right, Set.mem_inter_iff,
          Set.mem_compl_iff, ωWords, Set.mem_range, exists_apply_eq_apply, and_true]
        exact Iff.rfl
    rw [hEq]
    exact hT.inter_reg (hB.compl ih) (isRegular_ωWords γ)
  | @sup γ _ M₁ M₂ _ _ ih₁ ih₂ =>
    have hEq : WordLeOmega.inf '' (M₁ ⊔ M₂).toSet =
        (WordLeOmega.inf '' M₁.toSet) ∪ (WordLeOmega.inf '' M₂.toSet) := by
      ext x; cases x with
      | fin w => simp
      | inf u =>
        simp only [Set.mem_image, WordLeOmega.inf.injEq, exists_eq_right, Set.mem_union]
        exact Iff.rfl
    rw [hEq]
    exact hB.union ih₁ ih₂
  | @map γ δ _ _ f M _ ih =>
    have hEq : WordLeOmega.inf '' (M.map f).toSet =
        LangLeOmega.image (fun a ↦ [f a]) (WordLeOmega.inf '' M.toSet) := by
      ext x
      rw [LangLeOmega.mem_image_iff]
      cases x with
      | fin w =>
        constructor
        · rintro ⟨_, _, h⟩; cases h
        · rintro ⟨_, ⟨u, _, rfl⟩, h⟩; rw [homLeOmega_singleton_inf] at h; cases h
      | inf v =>
        constructor
        · rintro ⟨_, hv, hEq⟩
          cases hEq
          obtain ⟨u, hu, rfl⟩ := (mem_omegaMap_iff f M v).1 hv
          exact ⟨.inf u, ⟨u, hu, rfl⟩, homLeOmega_singleton_inf f u⟩
        · rintro ⟨_, ⟨u, hu, rfl⟩, h⟩
          rw [homLeOmega_singleton_inf] at h
          cases h
          exact ⟨u.map f, (mem_omegaMap_iff f M _).2 ⟨u, hu, rfl⟩, rfl⟩
    rw [hEq]
    exact hT.image (fun a ↦ [f a]) ih
  | @preimage γ δ _ _ f M _ ih =>
    have hEq : WordLeOmega.inf '' (omegaPreimage f M).toSet =
        LangLeOmega.preimage (fun a ↦ [f a]) (WordLeOmega.inf '' M.toSet) := by
      ext x
      rw [LangLeOmega.mem_preimage]
      cases x with
      | fin w => simp
      | inf u =>
        rw [homLeOmega_singleton_inf]
        simp only [Set.mem_image, WordLeOmega.inf.injEq, exists_eq_right]
        exact mem_omegaPreimage f M u
    rw [hEq]
    exact hT.preimage (fun a ↦ [f a]) ih

/-! ### Theorem 5.1 (`thm:full trios`) for words of length `≤ ω` -/

/-- Every Boolean-closed full trio of languages of words of length `≤ ω` containing at least one
non-regular language contains `markedLoopRep L` for every `L` in `InArithmeticHierarchy`. -/
theorem markedLoopRep_mem_of_booleanClosedFullTrioLeOmega
    {ℒ : ∀ (α : Type) [Finite α], Set (LangLeOmega α)}
    (hT : IsFullTrioLeOmega ℒ) (hB : IsBooleanClosedLeOmega ℒ)
    {α₀ : Type} [Finite α₀] {L₀ : LangLeOmega α₀} (hL₀ : L₀ ∈ ℒ α₀) (hNR : ¬ L₀.IsRegular)
    {α : Type} [Fintype α] [Primcodable α] {L : Language α}
    (hArith : InArithmeticHierarchy L) :
    WordLeOmega.inf '' (markedLoopRep L).toSet ∈ ℒ (Option α) := by
  obtain ⟨L₁, hL₁Mem, hL₁NR, hL₁Neut⟩ :=
    exists_nonRegular_neutral_of_nonRegular_leOmega hT hL₀ hNR
  have _ : Fintype (Option α₀) := Fintype.ofFinite (Option α₀)
  have hRE_case : ∀ {γ : Type} [Fintype γ] [Primcodable γ] {M : Language γ},
      REPred (fun v : List γ ↦ v ∈ M) →
        WordLeOmega.inf '' (markedLoopRep M).toSet ∈ ℒ (Option γ) := by
    intro γ _ _ M hM
    obtain ⟨K, hKU, hKEq⟩ := exists_msoPlusU_padded_markedLoopRep hM
    have hKL₁ : MSOPlusLDefinable L₁ K := msoPlusU_subset_msoPlusL hL₁NR hL₁Neut hKU
    have hKMem : WordLeOmega.inf '' K.toSet ∈ ℒ (Option (Option γ)) :=
      msoPlusL_subset_of_fullTrioLeOmega hT hB hL₁Mem hKL₁
    have hImgEq : LangLeOmega.image Option.toList (WordLeOmega.inf '' K.toSet) =
        WordLeOmega.inf '' (markedLoopRep M).toSet := by
      ext x
      rw [LangLeOmega.mem_image_iff]
      constructor
      · rintro ⟨_, ⟨w, hwK, rfl⟩, rfl⟩
        obtain ⟨u, huM, hx⟩ := (hKEq _).2 ⟨w, hwK, rfl⟩
        exact ⟨u, huM, hx.symm⟩
      · rintro ⟨u, huM, rfl⟩
        obtain ⟨w, hwK, hwEq⟩ := (hKEq (.inf u)).1 ⟨u, huM, rfl⟩
        exact ⟨.inf w, ⟨w, hwK, rfl⟩, hwEq⟩
    rw [← hImgEq]
    exact hT.image Option.toList hKMem
  induction hArith with
  | of_re hRE => exact hRE_case hRE
  | @compl γ _ _ M _ ih =>
    have hTopRE : REPred (fun _ : List γ ↦ True) :=
      (ComputablePred.of_eq
        (ComputablePred.computable_iff.2 ⟨fun _ ↦ true, Computable.const true, rfl⟩)
        fun _ ↦ by simp).to_re
    have hTopMem : WordLeOmega.inf '' (markedLoopRep (⊤ : Language γ)).toSet ∈ ℒ (Option γ) :=
      hRE_case hTopRE
    have hEq : WordLeOmega.inf '' (markedLoopRep Mᶜ).toSet =
        (WordLeOmega.inf '' (markedLoopRep (⊤ : Language γ)).toSet) ∩
          (WordLeOmega.inf '' (markedLoopRep M).toSet)ᶜ := by
      rw [markedLoopRep_compl]
      ext x
      cases x with
      | fin w => simp
      | inf u =>
        simp only [Set.mem_image, WordLeOmega.inf.injEq, exists_eq_right, Set.mem_inter_iff,
          Set.mem_compl_iff]
        exact Iff.rfl
    rw [hEq]
    exact trioLeOmega_inter hB hTopMem (hB.compl ih)
  | @image γ δ _ _ _ _ h M _ ih =>
    rw [← markedLoopRep_image_eq h M]
    exact hT.image _ (hT.inter_reg (hT.preimage _ ih)
      (isRegular_infImage (isRegular_prefSplitLang γ δ)))

/-- **Theorem 5.1 (`thm:full trios`)**: every Boolean-closed full trio of languages of words of
length `≤ ω` containing at least one non-regular language contains the loop representation
`loopRep L = {w v^ω : w ∈ Σ^*, v ∈ L}` of every finite-word language `L` in the arithmetic
hierarchy `InArithmeticHierarchy`. -/
theorem loopRep_mem_of_booleanClosedFullTrioLeOmega
    {ℒ : ∀ (α : Type) [Finite α], Set (LangLeOmega α)}
    (hT : IsFullTrioLeOmega ℒ) (hB : IsBooleanClosedLeOmega ℒ)
    {α₀ : Type} [Finite α₀] {L₀ : LangLeOmega α₀} (hL₀ : L₀ ∈ ℒ α₀) (hNR : ¬ L₀.IsRegular)
    {α : Type} [Fintype α] [Primcodable α] {L : Language α}
    (hArith : InArithmeticHierarchy L) :
    loopRep L ∈ ℒ α := by
  rw [← markedLoopRep_erase_eq_loopRep L]
  exact hT.image Option.toList
    (markedLoopRep_mem_of_booleanClosedFullTrioLeOmega hT hB hL₀ hNR hArith)

/-- Direct corollary of **Theorem 5.1 (`thm:full trios`)** for
`TauCeti.ArithmeticalHierarchy.IsSigma`: every Boolean-closed full trio of `LangLeOmega` containing
a non-regular language contains `loopRep L` for every `Σ⁰_n` language `L` over every finite
`Primcodable` alphabet. -/
theorem loopRep_mem_of_booleanClosedFullTrioLeOmega_of_isSigma
    {ℒ : ∀ (α : Type) [Finite α], Set (LangLeOmega α)}
    (hT : IsFullTrioLeOmega ℒ) (hB : IsBooleanClosedLeOmega ℒ)
    {α₀ : Type} [Finite α₀] {L₀ : LangLeOmega α₀} (hL₀ : L₀ ∈ ℒ α₀) (hNR : ¬ L₀.IsRegular)
    (n : ℕ) {α : Type} [Finite α] [Primcodable α] {L : Language α}
    (hSigma : TauCeti.ArithmeticalHierarchy.IsSigma ∅ n (fun w : List α ↦ w ∈ L)) :
    loopRep L ∈ ℒ α :=
  @loopRep_mem_of_booleanClosedFullTrioLeOmega ℒ hT hB α₀ _ L₀ hL₀ hNR
    α (Fintype.ofFinite α) _ L
    (@inArithmeticHierarchy_of_isSigma n α (Fintype.ofFinite α) _ L hSigma)

/-! ### Pure `ω`-language Boolean-closed full trios (`main.tex` Section 5, final paragraph) -/

/-- The `ω`-word image of an `ω`-language `K` under a homomorphism `f : α → List β`, retaining
only resulting infinite `ω`-words (`main.tex` Section 5). -/
noncomputable def omegaHomImage {α β : Type*} (f : α → List β) (K : ωLanguage α) : ωLanguage β :=
  ωLanguage.ofSet {v : ωSequence β | ∃ u ∈ K, homLeOmega f (.inf u) = .inf v}

/-- Membership characterization of `omegaHomImage`. -/
theorem mem_omegaHomImage_iff {α β : Type*} (f : α → List β) (K : ωLanguage α)
    (v : ωSequence β) :
    v ∈ omegaHomImage f K ↔ ∃ u ∈ K, homLeOmega f (.inf u) = .inf v :=
  Iff.rfl

/-- The `ω`-word inverse image of an `ω`-language `K` under a homomorphism `f : α → List β`,
retaining only `ω`-words whose image is an infinite word in `K` (`main.tex` Section 5). -/
noncomputable def omegaHomPreimage {α β : Type*} (f : α → List β) (K : ωLanguage β) :
    ωLanguage α :=
  ωLanguage.ofSet {u : ωSequence α | ∃ v ∈ K, homLeOmega f (.inf u) = .inf v}

/-- Membership characterization of `omegaHomPreimage`. -/
theorem mem_omegaHomPreimage_iff {α β : Type*} (f : α → List β) (K : ωLanguage β)
    (u : ωSequence α) :
    u ∈ omegaHomPreimage f K ↔ ∃ v ∈ K, homLeOmega f (.inf u) = .inf v :=
  Iff.rfl

/-- A class `ℒ` of `ω`-languages is a full trio (`main.tex` Section 5, final paragraph) if it is
closed under `omegaHomImage`, `omegaHomPreimage`, and intersections with `ω`-regular languages. -/
structure IsFullTrioOmega (ℒ : ∀ (α : Type) [Finite α], Set (ωLanguage α)) : Prop where
  /-- Closed under `ω`-word images under homomorphisms `f : α → List β`. -/
  image : ∀ {α β : Type} [Finite α] [Finite β] (f : α → List β) {K : ωLanguage α},
    K ∈ ℒ α → omegaHomImage f K ∈ ℒ β
  /-- Closed under `ω`-word inverse images under homomorphisms `f : α → List β`. -/
  preimage : ∀ {α β : Type} [Finite α] [Finite β] (f : α → List β) {K : ωLanguage β},
    K ∈ ℒ β → omegaHomPreimage f K ∈ ℒ α
  /-- Closed under intersections with `ω`-regular languages. -/
  inter_reg : ∀ {α : Type} [Finite α] {K R : ωLanguage α},
    K ∈ ℒ α → R.IsRegular → K ⊓ R ∈ ℒ α

/-- A class `ℒ` of `ω`-languages is Boolean-closed if it is closed under binary union and
complementation. -/
structure IsBooleanClosedOmega (ℒ : ∀ (α : Type) [Finite α], Set (ωLanguage α)) : Prop where
  /-- Closed under binary union. -/
  sup : ∀ {α : Type} [Finite α] {K₁ K₂ : ωLanguage α},
    K₁ ∈ ℒ α → K₂ ∈ ℒ α → K₁ ⊔ K₂ ∈ ℒ α
  /-- Closed under complementation. -/
  compl : ∀ {α : Type} [Finite α] {K : ωLanguage α},
    K ∈ ℒ α → Kᶜ ∈ ℒ α

private theorem trioOmega_inter {ℒ : ∀ (α : Type) [Finite α], Set (ωLanguage α)}
    (hB : IsBooleanClosedOmega ℒ) {α : Type} [Finite α] {K₁ K₂ : ωLanguage α}
    (h₁ : K₁ ∈ ℒ α) (h₂ : K₂ ∈ ℒ α) :
    K₁ ⊓ K₂ ∈ ℒ α := by
  have hEq : K₁ ⊓ K₂ = (K₁ᶜ ⊔ K₂ᶜ)ᶜ := by ext u; simp
  rw [hEq]
  exact hB.compl (hB.sup (hB.compl h₁) (hB.compl h₂))

private theorem trioOmega_reg {ℒ : ∀ (α : Type) [Finite α], Set (ωLanguage α)}
    (hT : IsFullTrioOmega ℒ) (hB : IsBooleanClosedOmega ℒ)
    {α₀ : Type} [Finite α₀] {L₀ : ωLanguage α₀} (hL₀ : L₀ ∈ ℒ α₀) (hNR : ¬ L₀.IsRegular)
    {α : Type} [Finite α] {R : ωLanguage α} (hR : R.IsRegular) :
    R ∈ ℒ α := by
  have hNe : Nonempty α₀ := by
    by_contra hEmpty
    have hE : IsEmpty α₀ := not_nonempty_iff.1 hEmpty
    have hBot : L₀ = ⊥ := ωLanguage.mem_ext fun u ↦ hE.elim (u 0)
    exact hNR (hBot ▸ ωLanguage.IsRegular.bot)
  obtain ⟨a₀⟩ := hNe
  have hTop₀ : (⊤ : ωLanguage α₀) ∈ ℒ α₀ := by
    have hEq : (⊤ : ωLanguage α₀) = L₀ ⊔ L₀ᶜ := by
      refine ωLanguage.mem_ext fun u ↦ ?_; simp
    rw [hEq]; exact hB.sup hL₀ (hB.compl hL₀)
  have hTop : (⊤ : ωLanguage α) ∈ ℒ α := by
    have hEq : (⊤ : ωLanguage α) = omegaHomPreimage (fun _ : α ↦ [a₀]) (⊤ : ωLanguage α₀) := by
      refine ωLanguage.mem_ext fun u ↦ ?_
      rw [mem_omegaHomPreimage_iff]
      refine ⟨fun _ ↦ ⟨ωSequence.const a₀, trivial, ?_⟩, fun _ ↦ trivial⟩
      rw [homLeOmega_inf]
      simpa using concatSeq_singleton (ωSequence.const a₀)
    rw [hEq]; exact hT.preimage (fun _ ↦ [a₀]) hTop₀
  have hEq : R = ⊤ ⊓ R := (top_inf_eq R).symm
  rw [hEq]
  exact hT.inter_reg hTop hR

private theorem msoPlusL_subset_of_fullTrioOmega
    {ℒ : ∀ (α : Type) [Finite α], Set (ωLanguage α)}
    (hT : IsFullTrioOmega ℒ) (hB : IsBooleanClosedOmega ℒ)
    {α₁ : Type} [Fintype α₁] {L₁ : ωLanguage α₁} (hL₁ : L₁ ∈ ℒ α₁) (hL₁NR : ¬ L₁.IsRegular)
    {β : Type} [Fintype β] {K : ωLanguage β} (hK : MSOPlusLDefinable L₁ K) :
    K ∈ ℒ β := by
  have hCl := msoPlusLClosure_of_msoPlusLDefinable hK
  clear hK
  induction hCl with
  | base => exact hL₁
  | regular hReg => exact trioOmega_reg hT hB hL₁ hL₁NR hReg
  | compl _ ih => exact hB.compl ih
  | sup _ _ ih₁ ih₂ => exact hB.sup ih₁ ih₂
  | @map γ δ _ _ f M _ ih =>
    have hEq : M.map f = omegaHomImage (fun a ↦ [f a]) M := by
      refine ωLanguage.mem_ext fun v ↦ ?_
      rw [mem_omegaMap_iff, mem_omegaHomImage_iff]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, homLeOmega_singleton_inf f u⟩
      · rintro ⟨u, hu, h⟩; rw [homLeOmega_singleton_inf] at h; cases h; exact ⟨u, hu, rfl⟩
    rw [hEq]
    exact hT.image (fun a ↦ [f a]) ih
  | @preimage γ δ _ _ f M _ ih =>
    have hEq : omegaPreimage f M = omegaHomPreimage (fun a ↦ [f a]) M := by
      refine ωLanguage.mem_ext fun u ↦ ?_
      rw [mem_omegaPreimage, mem_omegaHomPreimage_iff]
      constructor
      · intro hu; exact ⟨u.map f, hu, homLeOmega_singleton_inf f u⟩
      · rintro ⟨v, hv, h⟩; rw [homLeOmega_singleton_inf] at h; cases h; exact hv
    rw [hEq]
    exact hT.preimage (fun a ↦ [f a]) ih

/-- **Pure `ω`-language analog of Theorem 5.1 (`main.tex` Section 5, final paragraph)**: every
Boolean-closed full trio of `ω`-languages containing at least one non-regular `ω`-language contains
`markedLoopRep L` for every `L` in `InArithmeticHierarchy`. -/
theorem markedLoopRep_mem_of_booleanClosedFullTrioOmega
    {ℒ : ∀ (α : Type) [Finite α], Set (ωLanguage α)}
    (hT : IsFullTrioOmega ℒ) (hB : IsBooleanClosedOmega ℒ)
    {α₀ : Type} [Finite α₀] {L₀ : ωLanguage α₀} (hL₀ : L₀ ∈ ℒ α₀) (hNR : ¬ L₀.IsRegular)
    {α : Type} [Fintype α] [Primcodable α] {L : Language α}
    (hArith : InArithmeticHierarchy L) :
    markedLoopRep L ∈ ℒ (Option α) := by
  let L₁ : ωLanguage (Option α₀) := omegaHomPreimage Option.toList L₀
  have hL₁Mem : L₁ ∈ ℒ (Option α₀) := hT.preimage Option.toList hL₀
  have hL₁NR : ¬ L₁.IsRegular := by
    intro hReg
    apply hNR
    have hEq : L₀ = omegaPreimage some L₁ := by
      refine ωLanguage.mem_ext fun u ↦ ?_
      rw [mem_omegaPreimage, mem_omegaHomPreimage_iff]
      have hHom : homLeOmega Option.toList (.inf (u.map some)) = .inf u := by
        rw [homLeOmega_inf]; simpa [ωSequence.get_map] using concatSeq_singleton u
      rw [hHom]
      exact ⟨fun hu ↦ ⟨u, hu, rfl⟩, fun ⟨v, hv, h⟩ ↦ by cases h; exact hv⟩
    rw [hEq]; exact isRegular_omegaPreimage some hReg
  have hL₁Neut : HasNeutralLetter L₁ none := by
    rw [hasNeutralLetter_iff]
    intro w hw
    obtain ⟨u₁, hu₁⟩ := exists_concatSeq_eq_inf
      ((hasInfNonempty_iff _).2 fun k ↦
        ⟨k, le_rfl, List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)⟩ :
        HasInfNonempty fun n ↦ w n ++ [none])
    obtain ⟨u₂, hu₂⟩ := exists_concatSeq_eq_inf hw
    rw [concatInL_iff_of_eq_inf hu₁, concatInL_iff_of_eq_inf hu₂,
      mem_omegaHomPreimage_iff, mem_omegaHomPreimage_iff]
    have hHomEq : homLeOmega Option.toList (.inf u₁) = homLeOmega Option.toList (.inf u₂) := by
      rw [← hu₁, ← hu₂, homLeOmega_concatSeq, homLeOmega_concatSeq]
      congr 1; funext n; simp
    rw [hHomEq]
  have _ : Fintype (Option α₀) := Fintype.ofFinite (Option α₀)
  have hRE_case : ∀ {γ : Type} [Fintype γ] [Primcodable γ] {M : Language γ},
      REPred (fun v : List γ ↦ v ∈ M) → markedLoopRep M ∈ ℒ (Option γ) := by
    intro γ _ _ M hM
    obtain ⟨K, hKU, hKEq⟩ := exists_msoPlusU_padded_markedLoopRep hM
    have hKL₁ : MSOPlusLDefinable L₁ K := msoPlusU_subset_msoPlusL hL₁NR hL₁Neut hKU
    have hKMem : K ∈ ℒ (Option (Option γ)) :=
      msoPlusL_subset_of_fullTrioOmega hT hB hL₁Mem hL₁NR hKL₁
    have hImgEq : omegaHomImage Option.toList K = markedLoopRep M := by
      refine ωLanguage.mem_ext fun u ↦ ?_
      rw [mem_omegaHomImage_iff]
      constructor
      · rintro ⟨w, hwK, hwEq⟩
        obtain ⟨u', hu'M, hu'Eq⟩ := (hKEq (.inf u)).2 ⟨w, hwK, hwEq⟩
        cases hu'Eq; exact hu'M
      · intro huM
        exact (hKEq (.inf u)).1 ⟨u, huM, rfl⟩
    rw [← hImgEq]
    exact hT.image Option.toList hKMem
  induction hArith with
  | of_re hRE => exact hRE_case hRE
  | @compl γ _ _ M _ ih =>
    have hTopRE : REPred (fun _ : List γ ↦ True) :=
      (ComputablePred.of_eq
        (ComputablePred.computable_iff.2 ⟨fun _ ↦ true, Computable.const true, rfl⟩)
        fun _ ↦ by simp).to_re
    rw [markedLoopRep_compl]
    exact trioOmega_inter hB (hRE_case hTopRE) (hB.compl ih)
  | @image γ δ _ _ _ _ h M _ ih =>
    let g_pre : Option γ ⊕ Option δ → List (Option γ) := fun x ↦ match x with
      | .inl a => [a] | .inr _ => []
    let g_out : Option γ ⊕ Option δ → List (Option δ) := fun x ↦ match x with
      | .inr y => [y] | .inl none => [none] | .inl (some a) => (h [a]).map some
    have hImgEq : omegaHomImage g_out
        (omegaHomPreimage g_pre (markedLoopRep M) ⊓ prefSplitLang γ δ) =
        markedLoopRep (M.image h) := by
      have hLe := markedLoopRep_image_eq h M
      refine ωLanguage.mem_ext fun v ↦ ?_
      have h1 : WordLeOmega.inf v ∈ WordLeOmega.inf '' (markedLoopRep (M.image h)).toSet ↔
          v ∈ markedLoopRep (M.image h) := by
        simp only [Set.mem_image, WordLeOmega.inf.injEq, exists_eq_right]; exact Iff.rfl
      rw [← h1, ← hLe, LangLeOmega.mem_image_iff, mem_omegaHomImage_iff]
      constructor
      · rintro ⟨z, ⟨⟨u, huM, hzPre⟩, hzSplit⟩, hzOut⟩
        exact ⟨.inf z, ⟨by rw [LangLeOmega.mem_preimage, hzPre]; exact ⟨u, huM, rfl⟩,
          ⟨z, hzSplit, rfl⟩⟩, hzOut⟩
      · rintro ⟨_, ⟨hzPre, ⟨z, hzSplit, rfl⟩⟩, hzOut⟩
        rw [LangLeOmega.mem_preimage] at hzPre
        obtain ⟨u, huM, huEq⟩ := hzPre
        exact ⟨z, ⟨⟨u, huM, huEq.symm⟩, hzSplit⟩, hzOut⟩
    rw [← hImgEq]
    exact hT.image g_out (hT.inter_reg (hT.preimage g_pre ih) (isRegular_prefSplitLang γ δ))

/-- **Pure `ω`-language analog of Theorem 5.1 (`main.tex` Section 5, final paragraph)**: every
Boolean-closed full trio of `ω`-languages containing a non-regular `ω`-language contains the
infinite-word loop representation `(loopRep L).infPart = {w v^ω : w ∈ Σ^*, v ∈ L, v ≠ ε}` for
every `L` in `InArithmeticHierarchy`. -/
theorem loopRep_infPart_mem_of_booleanClosedFullTrioOmega
    {ℒ : ∀ (α : Type) [Finite α], Set (ωLanguage α)}
    (hT : IsFullTrioOmega ℒ) (hB : IsBooleanClosedOmega ℒ)
    {α₀ : Type} [Finite α₀] {L₀ : ωLanguage α₀} (hL₀ : L₀ ∈ ℒ α₀) (hNR : ¬ L₀.IsRegular)
    {α : Type} [Fintype α] [Primcodable α] {L : Language α}
    (hArith : InArithmeticHierarchy L) :
    (loopRep L).infPart ∈ ℒ α := by
  have hImgEq : omegaHomImage Option.toList (markedLoopRep L) = (loopRep L).infPart := by
    have hLe := markedLoopRep_erase_eq_loopRep L
    refine ωLanguage.mem_ext fun v ↦ ?_
    have h1 : v ∈ (loopRep L).infPart ↔ WordLeOmega.inf v ∈ loopRep L :=
      LangLeOmega.mem_infPart (loopRep L) v
    rw [h1, ← hLe, LangLeOmega.mem_image_iff, mem_omegaHomImage_iff]
    constructor
    · rintro ⟨u, hu, hEq⟩; exact ⟨.inf u, ⟨u, hu, rfl⟩, hEq⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, hEq⟩; exact ⟨u, hu, hEq⟩
  rw [← hImgEq]
  exact hT.image Option.toList
    (markedLoopRep_mem_of_booleanClosedFullTrioOmega hT hB hL₀ hNR hArith)

end Papers.arxiv_2002_09393
