module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. N. Trahtman, "Precise estimation on the
   order of local testability of deterministic finite automaton", arXiv:2011.06253,
   https://arxiv.org/abs/2011.06253. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_06253.Defs
import Mathlib.Algebra.Group.WithOne.Defs
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.TakeDrop

/-!
# Trahtman's Identity Basis for `k`-Testable Semigroups and KMM Necessity Lemmas

This module proves unconditionally under standard Lean axioms:

1. **Trahtman's basis of identities** (`isKTestableSemigroup_iff_identities`, Section 2,
   equations `(1)` and `(2)` of `arXiv:2011.06253`, citing Trahtman 1983): a semigroup `S` is
   `k`-testable (`k ≥ 1`) if and only if it satisfies `α_1, …, α_k` and `β`.
2. **Reduced automaton / transition semigroup equivalence** (`isKTestableAutomaton_iff_semigroup`):
   a reduced partial DFA is `k`-testable if and only if its transition semigroup is `k`-testable
   (and satisfies `α_1, …, α_k, β`).
3. **Finite idempotent and local semilattice characterization** (`exists_idempotent_pow`,
   `localSubsemigroup_idempotent`, `localSubsemigroup_comm`).
4. **Lemma 3.1** (`lemma_3_1`, `main.tex:265-273`, Kim–McNaughton–McCloskey 1989) and
   **Lemma 3.1a** (`lemma_3_1a`, `main.tex:275-282`, Kim–McNaughton–McCloskey 1991 Lemma 4).
-/

public section

universe u v

namespace Papers.arxiv_2011_06253

/-! ## Soundness of Trahtman's Identities `α_r` and `β` -/

private theorem singleton_infix_iff {α : Type*} {a : α} {l : List α} :
    [a] <:+: l ↔ a ∈ l := by
  constructor
  · rintro ⟨l₁, l₂, rfl⟩
    simp
  · intro h
    obtain ⟨l₁, l₂, rfl⟩ := List.mem_iff_append.mp h
    exact ⟨l₁, l₂, by simp⟩

private theorem wordFactors_append_middle {α : Type*} {k : ℕ} (hk : 1 ≤ k)
    (A X B : List α) (hX : k - 1 ≤ X.length) :
    wordFactors k (A ++ X ++ B) = wordFactors k (A ++ X) ∪ wordFactors k (X ++ B) := by
  ext f
  simp only [Set.mem_union, mem_wordFactors_iff]
  constructor
  · rintro ⟨hlen, l₁, l₂, heq⟩
    by_cases h1 : l₁.length + k ≤ (A ++ X).length
    · left
      refine ⟨hlen, l₁, (A ++ X).drop (l₁.length + k), ?_⟩
      have htake : (A ++ X ++ B).take (l₁.length + k) = l₁ ++ f := by
        rw [← heq, List.take_left' (by simp [hlen])]
      rw [List.take_append_of_le_length h1] at htake
      rw [← htake, List.take_append_drop]
    · right
      push Not at h1
      simp only [List.length_append] at h1
      have hge : A.length ≤ l₁.length := by omega
      refine ⟨hlen, l₁.drop A.length, l₂, ?_⟩
      have hdrop := congrArg (List.drop A.length) heq
      rw [List.append_assoc A X B, List.drop_left, List.append_assoc l₁ f l₂,
        List.drop_append_of_le_length hge, ← List.append_assoc] at hdrop
      exact hdrop
  · rintro (⟨hlen, hf⟩ | ⟨hlen, hf⟩)
    · exact ⟨hlen, hf.trans (List.prefix_append (A ++ X) B).isInfix⟩
    · refine ⟨hlen, hf.trans ?_⟩
      rw [List.append_assoc]
      exact (List.suffix_append A (X ++ B)).isInfix

private theorem freeWordToList_powSucc {α : Type*} (w : FreeSemigroup α) (n : ℕ) :
    freeWordToList (powSucc w n) = (List.replicate (n + 1) (freeWordToList w)).flatten := by
  induction n with
  | zero => simp [powSucc_zero]
  | succ n ih =>
    rw [powSucc_succ, freeWordToList_mul, ih]
    conv_rhs =>
      rw [List.replicate_succ', List.flatten_append, List.flatten_cons, List.flatten_nil,
        List.append_nil]

private theorem freeWordToList_mulList {α : Type*} (x : FreeSemigroup α)
    (l : List (FreeSemigroup α)) :
    freeWordToList (mulList x l) = freeWordToList x ++ (l.map freeWordToList).flatten := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih =>
    simp only [mulList_cons, ih, freeWordToList_mul, List.map_cons, List.flatten_cons,
      List.append_assoc]

private theorem freeWordToList_listProd {α : Type*} (l : List (FreeSemigroup α)) (hl : l ≠ []) :
    freeWordToList (listProd l hl) = (l.map freeWordToList).flatten := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a t =>
    rw [listProd_cons_eq_mulList, freeWordToList_mulList, List.map_cons, List.flatten_cons]

private theorem length_flatten_ge {α : Type*} (l : List (FreeSemigroup α)) :
    l.length ≤ (l.map freeWordToList).flatten.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.map_cons, List.flatten_cons, List.length_append,
      freeWordToList_length]
    have hpos : 1 ≤ a.length := by
      change 1 ≤ a.tail.length + 1
      omega
    omega

private theorem getElem_periodic_replicate {α : Type*} (w : List α) (hw : 0 < w.length)
    (n i : ℕ) (hi : i < (List.replicate n w).flatten.length) :
    (List.replicate n w).flatten[i]'hi = w[i % w.length]'(Nat.mod_lt _ hw) := by
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons]
    by_cases hlt : i < w.length
    · rw [List.getElem_append_left hlt]
      congr 1
      exact (Nat.mod_eq_of_lt hlt).symm
    · push Not at hlt
      rw [List.getElem_append_right hlt]
      have hsub : i - w.length < (List.replicate n w).flatten.length := by
        simp only [List.replicate_succ, List.flatten_cons, List.length_append] at hi
        omega
      rw [ih (i - w.length) hsub]
      congr 1
      have h1 : i = (i - w.length) + w.length := (Nat.sub_add_cancel hlt).symm
      conv_rhs => rw [h1, Nat.add_mod_right]

private theorem locallyEquiv_alpha_words {α : Type*} {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (ws : List (FreeSemigroup α)) (hws : ws ≠ []) (hlen : ws.length = r) :
    let W := listProd ws hws
    let m := (k - 1) / r
    let p := (k - 1) % r
    LocallyEquiv k
      (freeWordToList (mulList (powSucc W m) (ws.take p)))
      (freeWordToList (mulList (powSucc W (m + 1)) (ws.take p))) := by
  intro W m p
  let w := freeWordToList W
  let t := ((ws.take p).map freeWordToList).flatten
  have hw_eq : w = (ws.map freeWordToList).flatten := freeWordToList_listProd ws hws
  have hw_len : r ≤ w.length := by
    rw [hw_eq, ← hlen]; exact length_flatten_ge ws
  have hw_pos : 0 < w.length := by omega
  have ht_len : p ≤ t.length := by
    have htp : (ws.take p).length = p := by
      have hp : p < r := Nat.mod_lt _ (by omega)
      exact List.length_take_of_le (by omega)
    rw [← htp]; exact length_flatten_ge (ws.take p)
  have ht_pref : t <+: w := by
    rw [hw_eq]
    refine ⟨((ws.drop p).map freeWordToList).flatten, ?_⟩
    rw [← List.flatten_append, ← List.map_append, List.take_append_drop]
  have hu_eq : freeWordToList (mulList (powSucc W m) (ws.take p)) =
      (List.replicate (m + 1) w).flatten ++ t := by
    rw [freeWordToList_mulList, freeWordToList_powSucc]
  have hv_eq : freeWordToList (mulList (powSucc W (m + 1)) (ws.take p)) =
      (List.replicate (m + 2) w).flatten ++ t := by
    rw [freeWordToList_mulList, freeWordToList_powSucc]
  rw [hu_eq, hv_eq]
  set u := (List.replicate (m + 1) w).flatten ++ t
  set v := (List.replicate (m + 2) w).flatten ++ t
  have hrep_len : ∀ n, (List.replicate n w).flatten.length = n * w.length := by
    intro n; simp [List.length_flatten, List.map_replicate, List.sum_replicate]
  have hkm : m * r + p = k - 1 := by
    have := Nat.div_add_mod (k - 1) r
    rw [Nat.mul_comm] at this
    exact this
  have hmt : k - 1 ≤ m * w.length + t.length := by
    have hmul : m * r ≤ m * w.length := Nat.mul_le_mul_left m hw_len
    omega
  have hu_len : u.length = (m + 1) * w.length + t.length := by
    simp [u, List.length_append, hrep_len]
  have hv_len : v.length = (m + 2) * w.length + t.length := by
    simp [v, List.length_append, hrep_len]
  have hv_eq_wu : v = w ++ u := by
    simp [v, u, List.replicate_succ, List.flatten_cons, List.append_assoc]
  have hu_pref_v : u <+: v := by
    rcases ht_pref with ⟨t', ht'⟩
    refine ⟨t' ++ t, ?_⟩
    calc
      u ++ (t' ++ t) = (List.replicate (m + 1) w).flatten ++ (t ++ t') ++ t := by
        simp [u, List.append_assoc]
      _ = (List.replicate (m + 1) w).flatten ++ w ++ t := by rw [ht']
      _ = v := by
        simp [v, List.replicate_succ', List.flatten_append]
  have hv_pref_rep : v <+: (List.replicate (m + 3) w).flatten := by
    rcases ht_pref with ⟨t', ht'⟩
    refine ⟨t', ?_⟩
    calc
      v ++ t' = (List.replicate (m + 2) w).flatten ++ (t ++ t') := by
        simp [v, List.append_assoc]
      _ = (List.replicate (m + 2) w).flatten ++ w := by rw [ht']
      _ = (List.replicate (m + 3) w).flatten := by
        simp [List.replicate_succ', List.flatten_append]
  have hu_pref_rep : u <+: (List.replicate (m + 3) w).flatten := hu_pref_v.trans hv_pref_rep
  rw [locallyEquiv_iff]
  refine ⟨?_, ?_, ?_⟩
  · rcases hu_pref_v with ⟨rest, hrest⟩
    have hulen : k - 1 ≤ u.length := by
      have : (m + 1) * w.length = m * w.length + w.length := by rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [wordPrefix_eq_take, wordPrefix_eq_take]
    conv_rhs => rw [← hrest, List.take_append_of_le_length hulen]
  · have h1 : w.length ≤ w.length + u.length - (k - 1) := by
      have : (m + 1) * w.length = m * w.length + w.length := by rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [wordSuffix_eq_drop, wordSuffix_eq_drop]
    conv_rhs =>
      rw [hv_eq_wu, List.length_append, List.drop_append, List.drop_eq_nil_of_le h1,
        List.nil_append]
    congr 1; omega
  · ext f
    simp only [mem_wordFactors_iff]
    constructor
    · rintro ⟨hflen, hf⟩
      exact ⟨hflen, hf.trans hu_pref_v.isInfix⟩
    · rintro ⟨hflen, l₁, l₂, heq⟩
      let j := l₁.length % w.length
      have hj_lt : j < w.length := Nat.mod_lt _ hw_pos
      have hj_end : j + k ≤ u.length := by
        have : (m + 1) * w.length = m * w.length + w.length := by rw [Nat.add_mul, Nat.one_mul]
        omega
      refine ⟨hflen, u.take j, u.drop (j + k), ?_⟩
      have hf_eq : f = (u.drop j).take k := by
        apply List.ext_getElem
        · simp [hflen]; omega
        · intro i hi1 hi2
          have hfi : f[i]'hi1 = v[l₁.length + i]'(by
              rw [← heq]; simp only [List.length_append]; omega) := by
            have h1 : (l₁ ++ (f ++ l₂))[l₁.length + i]'(by simp only [List.length_append]; omega) =
                f[i]'hi1 := by
              rw [List.getElem_append_right (Nat.le_add_right _ _)]
              simp [List.getElem_append_left hi1]
            have hheq : l₁ ++ (f ++ l₂) = v := by simpa [List.append_assoc] using heq
            simpa [hheq] using h1.symm
          let hrep := (List.replicate (m + 3) w).flatten
          have hhrep_len : hrep.length = (m + 3) * w.length := hrep_len (m + 3)
          have hv_get : v[l₁.length + i]'(by rw [← heq]; simp only [List.length_append]; omega) =
              hrep[l₁.length + i]'(by
                have hle := hv_pref_rep.length_le
                have hveq := congrArg List.length heq
                simp only [List.length_append] at hveq
                change v.length ≤ hrep.length at hle
                omega) := by
            rcases hv_pref_rep with ⟨z, hz⟩
            have h1 : (v ++ z)[l₁.length + i]'(by
                rw [← heq]; simp only [List.length_append]; omega) =
                v[l₁.length + i]'(by rw [← heq]; simp only [List.length_append]; omega) :=
              List.getElem_append_left _
            simpa [hrep, hz] using h1.symm
          have hu_get : u[j + i]'(by omega) =
              hrep[j + i]'(by
                have hle := hu_pref_rep.length_le
                change u.length ≤ hrep.length at hle
                omega) := by
            rcases hu_pref_rep with ⟨z, hz⟩
            have h1 : (u ++ z)[j + i]'(by simp only [List.length_append]; omega) =
                u[j + i]'(by omega) := List.getElem_append_left _
            simpa [hrep, hz] using h1.symm
          rw [hfi, hv_get, List.getElem_take, List.getElem_drop, hu_get]
          simp only [hrep]
          rw [getElem_periodic_replicate w hw_pos (m + 3),
            getElem_periodic_replicate w hw_pos (m + 3)]
          congr 1
          simp [j, Nat.add_mod]
      have hdrop_add : u.drop (j + k) = (u.drop j).drop k := by
        rw [List.drop_drop, Nat.add_comm]
      rw [hf_eq, hdrop_add, List.append_assoc, List.take_append_drop, List.take_append_drop]

/-- Soundness of identity `α_r` for any surjective morphism identifying `k`-locally equivalent
words (valid across arbitrary universe levels of `α` and `S`). -/
theorem satisfiesAlpha_of_surj_loc {α : Type u} {S : Type v} [Semigroup S] {k r : ℕ}
    (hk : 1 ≤ k) (hr : 1 ≤ r) (φ : FreeSemigroup α →ₙ* S) (hsurj : Function.Surjective φ)
    (hloc : ∀ u v : FreeSemigroup α, LocallyEquiv k (freeWordToList u) (freeWordToList v) →
      φ u = φ v) : SatisfiesAlpha k r S := by
  rw [satisfiesAlpha_iff]
  intro xs hxs hlen
  choose pre hpre using hsurj
  let ws := xs.map pre
  have hws : ws ≠ [] := by simpa [ws] using hxs
  have hwslen : ws.length = r := by simpa [ws] using hlen
  have heq := hloc _ _ (locallyEquiv_alpha_words hk hr ws hws hwslen)
  have hmap_ws : ws.map φ = xs := by
    simp only [ws, List.map_map]
    conv_rhs => rw [← List.map_id xs]
    exact List.map_congr_left fun x _ => hpre x
  have hW : φ (listProd ws hws) = listProd xs hxs := by
    rw [map_listProd, listProd_congr hmap_ws _ hxs]
  have htake : (ws.take ((k - 1) % r)).map φ = xs.take ((k - 1) % r) := by
    calc
      (ws.take ((k - 1) % r)).map φ = (ws.map φ).take ((k - 1) % r) := List.map_take
      _ = xs.take ((k - 1) % r) := by rw [hmap_ws]
  simpa only [map_mulList, map_powSucc, hW, htake] using heq

/-- Soundness of Trahtman's basis: any `k`-testable semigroup satisfies `α_r` for all `r ≥ 1`
(in particular `1 ≤ r ≤ k`). -/
theorem satisfiesAlpha_of_isKTestableSemigroup {k r : ℕ} {S : Type u} [Semigroup S]
    (h : IsKTestableSemigroup k S) (hr : 1 ≤ r) : SatisfiesAlpha k r S := by
  rcases isKTestableSemigroup_iff.mp h with ⟨hk, α, φ, hsurj, hloc⟩
  exact satisfiesAlpha_of_surj_loc hk hr φ hsurj hloc

/-- Soundness of identity `β` for any surjective morphism identifying `k`-locally equivalent
words (valid across arbitrary universe levels of `α` and `S`). -/
theorem satisfiesBeta_of_surj_loc {α : Type u} {S : Type v} [Semigroup S] {k : ℕ}
    (hk : 1 ≤ k) (φ : FreeSemigroup α →ₙ* S) (hsurj : Function.Surjective φ)
    (hloc : ∀ u v : FreeSemigroup α, LocallyEquiv k (freeWordToList u) (freeWordToList v) →
      φ u = φ v) : SatisfiesBeta k S := by
  rw [satisfiesBeta_iff]
  choose pre hpre using hsurj
  intro xs hlen y z
  cases xs with
  | nil =>
    have hk1 : k = 1 := by simp at hlen; omega
    subst hk1
    have hloc1 : LocallyEquiv 1 (freeWordToList (pre y * pre z))
        (freeWordToList (pre z * pre y)) := by
      rw [locallyEquiv_iff]
      refine ⟨by simp, by simp, ?_⟩
      ext f
      simp only [mem_wordFactors_iff, freeWordToList_mul]
      constructor <;> rintro ⟨hfl, hf⟩
      · rcases List.length_eq_one_iff.mp hfl with ⟨c, rfl⟩
        have hmem : c ∈ freeWordToList (pre y) ++ freeWordToList (pre z) :=
          singleton_infix_iff.mp hf
        rw [List.mem_append, or_comm, ← List.mem_append] at hmem
        exact ⟨rfl, singleton_infix_iff.mpr hmem⟩
      · rcases List.length_eq_one_iff.mp hfl with ⟨c, rfl⟩
        have hmem : c ∈ freeWordToList (pre z) ++ freeWordToList (pre y) :=
          singleton_infix_iff.mp hf
        rw [List.mem_append, or_comm, ← List.mem_append] at hmem
        exact ⟨rfl, singleton_infix_iff.mpr hmem⟩
    have heq := hloc _ _ hloc1
    simpa [betaTerm_nil, map_mul, hpre] using heq
  | cons a as =>
    let ws := (a :: as).map pre
    have hws : ws ≠ [] := List.cons_ne_nil _ _
    let Xw := listProd ws hws
    have hXlen : k - 1 ≤ (freeWordToList Xw).length := by
      rw [freeWordToList_listProd, ← hlen]
      simpa [ws] using length_flatten_ge ws
    have hXφ : φ Xw = mulList a as := by
      rw [map_listProd]
      have hmap : ws.map φ = a :: as := by
        simp only [ws, List.map_map]
        conv_rhs => rw [← List.map_id (a :: as)]
        exact List.map_congr_left fun x _ => hpre x
      rw [listProd_congr hmap _ (List.cons_ne_nil _ _), listProd_cons_eq_mulList]
    let u := Xw * pre y * Xw * pre z * Xw
    let v := Xw * pre z * Xw * pre y * Xw
    have hloc_uv : LocallyEquiv k (freeWordToList u) (freeWordToList v) := by
      let X := freeWordToList Xw
      let Y := freeWordToList (pre y)
      let Z := freeWordToList (pre z)
      have hu : freeWordToList u = X ++ Y ++ X ++ Z ++ X := by simp [u, X, Y, Z]
      have hv : freeWordToList v = X ++ Z ++ X ++ Y ++ X := by simp [v, X, Y, Z]
      rw [hu, hv, locallyEquiv_iff]
      refine ⟨?_, ?_, ?_⟩
      · simp only [wordPrefix_eq_take, List.append_assoc]
        rw [List.take_append_of_le_length hXlen, List.take_append_of_le_length hXlen]
      · simp only [wordSuffix_eq_drop]
        have hXlen' : k - 1 ≤ X.length := hXlen
        have h1 : (X ++ Y ++ X ++ Z).length ≤ (X ++ Y ++ X ++ Z ++ X).length - (k - 1) := by
          simp only [List.length_append]; omega
        have h2 : (X ++ Z ++ X ++ Y).length ≤ (X ++ Z ++ X ++ Y ++ X).length - (k - 1) := by
          simp only [List.length_append]; omega
        conv_lhs =>
          rw [List.drop_append, List.drop_eq_nil_of_le h1, List.nil_append]
        conv_rhs =>
          rw [List.drop_append, List.drop_eq_nil_of_le h2, List.nil_append]
        congr 1; simp only [List.length_append]; omega
      · have h1 := wordFactors_append_middle hk (X ++ Y) X (Z ++ X) hXlen
        have h2 := wordFactors_append_middle hk (X ++ Z) X (Y ++ X) hXlen
        simp only [List.append_assoc] at h1 h2 ⊢
        rw [h1, h2, Set.union_comm]
    have heq := hloc u v hloc_uv
    simpa [u, v, betaTerm_cons, map_mul, hXφ, hpre] using heq

/-- Soundness of identity `β` for `k`-testable semigroups. -/
theorem satisfiesBeta_of_isKTestableSemigroup {k : ℕ} {S : Type u} [Semigroup S]
    (h : IsKTestableSemigroup k S) : SatisfiesBeta k S := by
  rcases isKTestableSemigroup_iff.mp h with ⟨hk, α, φ, hsurj, hloc⟩
  exact satisfiesBeta_of_surj_loc hk φ hsurj hloc

/-! ## Completeness of Trahtman's Identities (De Bruijn Walk Loop Absorption) -/

section Completeness

variable {α : Type*} {S : Type*} [Semigroup S]

/-- Evaluate a list of symbols into `WithOne S` via `φ : α → S`. -/
private def evalM (φ : α → S) : List α → WithOne S
  | [] => 1
  | a :: l => (φ a : WithOne S) * evalM φ l

private theorem evalM_nil (φ : α → S) : evalM φ [] = 1 := rfl

private theorem evalM_cons (φ : α → S) (a : α) (l : List α) :
    evalM φ (a :: l) = (φ a : WithOne S) * evalM φ l := rfl

private theorem evalM_append (φ : α → S) (u v : List α) :
    evalM φ (u ++ v) = evalM φ u * evalM φ v := by
  induction u with
  | nil => simp [evalM]
  | cons a u ih => simp [evalM, ih, mul_assoc]

private theorem evalM_freeWordToList (φ : FreeSemigroup α →ₙ* S) (w : FreeSemigroup α) :
    evalM (φ ∘ FreeSemigroup.of) (freeWordToList w) = WithOne.coe (φ w) := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a => simp [evalM]
  | ih2 a y _ ihy =>
    rw [freeWordToList_mul, evalM_append, map_mul, ihy, freeWordToList_of]
    simp [evalM, WithOne.coe_mul]

private theorem evalM_listProd (φ : α → S) (l : List α) (hl : l ≠ []) :
    evalM φ l = WithOne.coe (listProd (l.map φ) (by simpa using hl)) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a t =>
    induction t generalizing a with
    | nil => simp [evalM]
    | cons b t ih =>
      rw [evalM_cons, ih b (List.cons_ne_nil _ _)]
      simp only [List.map_cons, listProd_cons_cons, WithOne.coe_mul]

private theorem evalM_replicate_flatten (φ : α → S) (x : List α) (hx : x ≠ []) (n : ℕ) :
    evalM φ (List.replicate (n + 1) x).flatten =
      WithOne.coe (powSucc (listProd (x.map φ) (by simpa using hx)) n) := by
  induction n with
  | zero => simp [powSucc_zero, evalM_listProd φ x hx]
  | succ n ih =>
    rw [List.replicate_succ', List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil, evalM_append, ih, evalM_listProd φ x hx, powSucc_succ, WithOne.coe_mul]

private theorem evalM_mulList (φ : α → S) (x : S) (l : List α) :
    WithOne.coe x * evalM φ l = WithOne.coe (mulList x (l.map φ)) := by
  induction l generalizing x with
  | nil => simp [evalM]
  | cons a t ih =>
    rw [evalM_cons, ← mul_assoc, ← WithOne.coe_mul, ih (x * φ a)]
    simp [mulList_cons]

/-- End vertex of a walk starting at `v` along edge-label sequence `e` in the `d`-de Bruijn
graph. -/
private def endV (v e : List α) : List α :=
  (v ++ e).drop e.length

private theorem endV_length (v e : List α) : (endV v e).length = v.length := by
  simp [endV, List.length_drop, List.length_append]

private theorem endV_nil (v : List α) : endV v [] = v := by
  simp [endV]

private theorem endV_isSuffix (v e : List α) : endV v e <:+ v ++ e :=
  List.drop_suffix _ _

private theorem endV_append (v e₁ e₂ : List α) :
    endV (endV v e₁) e₂ = endV v (e₁ ++ e₂) := by
  simp only [endV, List.length_append]
  have h1 : v ++ e₁ = (v ++ e₁).take e₁.length ++ (v ++ e₁).drop e₁.length :=
    (List.take_append_drop _ _).symm
  have hlen : ((v ++ e₁).take e₁.length).length = e₁.length := by
    simp [List.length_take, List.length_append]
  calc
    ((v ++ e₁).drop e₁.length ++ e₂).drop e₂.length
        = ((v ++ e₁).take e₁.length ++ ((v ++ e₁).drop e₁.length ++ e₂)).drop
            (e₁.length + e₂.length) := by
          have hnil : ((v ++ e₁).take e₁.length).drop (e₁.length + e₂.length) = [] :=
            List.drop_eq_nil_of_le (by omega)
          conv_rhs =>
            rw [List.drop_append, hnil, List.nil_append, hlen, Nat.add_sub_cancel_left]
    _ = (v ++ (e₁ ++ e₂)).drop (e₁.length + e₂.length) := by
          rw [← List.append_assoc, ← h1, List.append_assoc]

private theorem isSuffix_iff_endV_eq {v c : List α} : v <:+ v ++ c ↔ endV v c = v := by
  constructor
  · rintro ⟨p, hp⟩
    have hplen : p.length = c.length := by
      have := congrArg List.length hp
      simp only [List.length_append] at this
      omega
    rw [endV, ← hp, ← hplen, List.drop_left]
  · intro h
    simpa [h] using endV_isSuffix v c

private theorem exists_prefix_of_endV_eq {v c : List α} (h : endV v c = v) :
    ∃ p, p ++ v = v ++ c :=
  isSuffix_iff_endV_eq.mpr h

private theorem endV_replicate_flatten {v c : List α} (hc : endV v c = v) (n : ℕ) :
    endV v (List.replicate n c).flatten = v := by
  induction n with
  | zero => simp [endV]
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, ← endV_append, hc, ih]

private theorem wordFactors_ctx_dup {d : ℕ} {p c q u : List α} (hu : u.length = d)
    (hpu : u <:+ p) (hc : endV u c = u) :
    wordFactors (d + 1) (p ++ c ++ q) = wordFactors (d + 1) (p ++ c ++ c ++ q) := by
  rcases hpu with ⟨p₀, rfl⟩
  have hpc_suf : u <:+ p₀ ++ u ++ c := by
    rw [List.append_assoc]
    exact (isSuffix_iff_endV_eq.mpr hc).trans (List.suffix_append p₀ (u ++ c))
  rcases hpc_suf with ⟨p₁, hp₁⟩
  have hL : wordFactors (d + 1) (p₀ ++ u ++ c ++ q) =
      wordFactors (d + 1) (p₀ ++ u ++ c) ∪ wordFactors (d + 1) (u ++ q) := by
    rw [← hp₁]
    exact wordFactors_append_middle (by omega) p₁ u q (by omega)
  have hR1 : wordFactors (d + 1) (p₀ ++ u ++ c ++ c ++ q) =
      wordFactors (d + 1) (p₀ ++ u ++ c) ∪ wordFactors (d + 1) (u ++ c ++ q) := by
    rw [List.append_assoc (p₀ ++ u ++ c), ← hp₁]
    simpa [List.append_assoc] using
      wordFactors_append_middle (by omega) p₁ u (c ++ q) (by omega)
  have hR2 : wordFactors (d + 1) (u ++ c ++ q) =
      wordFactors (d + 1) (u ++ c) ∪ wordFactors (d + 1) (u ++ q) := by
    rcases exists_prefix_of_endV_eq hc with ⟨r, hr⟩
    rw [← hr]
    exact wordFactors_append_middle (by omega) r u q (by omega)
  have hsub : wordFactors (d + 1) (u ++ c) ⊆ wordFactors (d + 1) (p₀ ++ u ++ c) := by
    intro f hf
    rw [mem_wordFactors_iff] at hf ⊢
    refine ⟨hf.1, hf.2.trans ?_⟩
    rw [List.append_assoc]
    exact (List.suffix_append p₀ (u ++ c)).isInfix
  rw [hL, hR1, hR2, ← Set.union_assoc, Set.union_eq_left.mpr hsub]

/-- Loop Idempotence from `α_1, …, α_{d+1}`: any closed walk `c` at vertex `v` (`|v| = d ≥ 1`)
satisfies `evalM φ (v ++ c) = evalM φ (v ++ c ++ c)`. -/
private theorem evalM_loop_dup {d : ℕ} (hd : 1 ≤ d) (φ : α → S)
    (hα : SatisfiesAlphaAll (d + 1) S)
    {v c : List α} (hv : v.length = d) (hc : endV v c = v) :
    evalM φ (v ++ c) = evalM φ (v ++ c ++ c) := by
  by_cases hcnil : c = []
  · simp [hcnil]
  · have hcpos : 0 < c.length := List.length_pos_of_ne_nil hcnil
    by_cases hclong : d + 1 ≤ c.length
    · obtain ⟨p, hp⟩ := exists_prefix_of_endV_eq hc
      have hplen : p.length = c.length := by
        have := congrArg List.length hp
        simp only [List.length_append] at this
        omega
      let y := p.drop v.length
      have hy_ne : y ≠ [] := by
        intro hyn
        have := congrArg List.length hyn
        simp only [y, List.length_drop, List.length_nil] at this
        omega
      have hc_eq : c = y ++ v := by
        have hdrop := congrArg (List.drop v.length) hp
        rw [List.drop_left, List.drop_append_of_le_length (by omega)] at hdrop
        exact hdrop.symm
      have hxyx := satisfiesXYX_of_satisfiesAlpha (by omega)
        (satisfiesAlphaAll_iff.mp hα (d + 1) (by omega) le_rfl)
      have hv_ne : v ≠ [] := by intro h; rw [h] at hv; simp at hv; omega
      have hpow : InSemigroupPower S d (listProd (v.map φ) (by simpa using hv_ne)) :=
        inSemigroupPower_iff.mpr ⟨v.map φ, by simpa using hv_ne, by simp [hv], rfl⟩
      cases d with
      | zero => omega
      | succ d' =>
        have hid := satisfiesXYX_add_two_iff.mp hxyx
          (listProd (v.map φ) (by simpa using hv_ne)) hpow
          (listProd (y.map φ) (by simpa using hy_ne))
        have h1 : evalM φ (v ++ c) =
            WithOne.coe (listProd (v.map φ) (by simpa using hv_ne) *
              listProd (y.map φ) (by simpa using hy_ne) *
              listProd (v.map φ) (by simpa using hv_ne)) := by
          rw [hc_eq, ← List.append_assoc, evalM_append, evalM_append, evalM_listProd φ v hv_ne,
            evalM_listProd φ y hy_ne, WithOne.coe_mul, WithOne.coe_mul]
        have h2 : evalM φ (v ++ c ++ c) =
            WithOne.coe (listProd (v.map φ) (by simpa using hv_ne) *
              listProd (y.map φ) (by simpa using hy_ne) *
              listProd (v.map φ) (by simpa using hv_ne) *
              listProd (y.map φ) (by simpa using hy_ne) *
              listProd (v.map φ) (by simpa using hv_ne)) := by
          rw [hc_eq]
          simp only [evalM_append, evalM_listProd φ v hv_ne, evalM_listProd φ y hy_ne,
            WithOne.coe_mul, mul_assoc]
        rw [h1, h2]
        exact congrArg WithOne.coe hid
    · push Not at hclong
      let r := c.length
      have hr1 : 1 ≤ r := hcpos
      have hrk : r ≤ d + 1 := by omega
      let x := (v ++ c).take r
      have hxlen : x.length = r := by
        simp [x, List.length_take, List.length_append]; omega
      have hxne : x ≠ [] := by intro h; rw [h] at hxlen; simp at hxlen; omega
      have hper : ∀ i (hi : i < d),
          (v ++ c)[i]'(by simp [hv]; omega) =
          (v ++ c)[i + r]'(by simp [hv, r]; omega) := by
        intro i hi
        have h1 : (v ++ c)[i]'(by simp [hv]; omega) = v[i]'(by omega) :=
          List.getElem_append_left (by omega)
        have h2 : (v ++ c)[i + r]'(by simp [hv, r]; omega) =
            (endV v c)[i]'(by rw [endV_length]; omega) := by
          simp only [endV, List.getElem_drop]
          congr 1; omega
        rw [h1, h2]
        simp only [hc]
      let m := d / r
      let p := d % r
      have hmp : m * r + p = d := by
        have := Nat.div_add_mod d r; rw [Nat.mul_comm] at this; exact this
      have hp_lt : p < r := Nat.mod_lt d hr1
      have hget_vc : ∀ i (hi : i < d + r),
          (v ++ c)[i]'(by rw [List.length_append, hv]; exact hi) =
            x[i % r]'(by rw [hxlen]; exact Nat.mod_lt _ hr1) := by
        intro i
        induction i using Nat.strong_induction_on with
        | _ i ih =>
          intro hi
          by_cases hlt : i < r
          · simp [Nat.mod_eq_of_lt hlt, x]
          · push Not at hlt
            have h1 := hper (i - r) (by omega)
            have hadd : i - r + r = i := Nat.sub_add_cancel hlt
            have h1' : (v ++ c)[i]'(by rw [List.length_append, hv]; exact hi) =
                (v ++ c)[i - r]'(by rw [List.length_append, hv]; omega) := by
              simpa [hadd] using h1.symm
            have h2 := ih (i - r) (by omega) (by omega)
            have hmod : (i - r) % r = i % r := by
              conv_rhs => rw [← hadd, Nat.add_mod_right]
            rw [h1', h2]
            simp only [hmod]
      have hlen_rep : (List.replicate (m + 1) x).flatten.length = (m + 1) * r := by
        simp [List.length_flatten, List.map_replicate, List.sum_replicate, hxlen]
      have hvc_eq : v ++ c = (List.replicate (m + 1) x).flatten ++ x.take p := by
        apply List.ext_getElem
        · have hlen_lhs : (v ++ c).length = d + r := by simp [hv, r]
          have hlen_rhs : ((List.replicate (m + 1) x).flatten ++ x.take p).length =
              (m + 1) * r + p := by
            rw [List.length_append, hlen_rep, List.length_take, hxlen,
              Nat.min_eq_left (Nat.le_of_lt hp_lt)]
          rw [hlen_lhs, hlen_rhs, Nat.add_mul, Nat.one_mul]
          omega
        · intro i hi1 hi2
          rw [hget_vc i (by rw [List.length_append, hv] at hi1; exact hi1)]
          by_cases hlt : i < (m + 1) * r
          · have hlt' : i < (List.replicate (m + 1) x).flatten.length := by
              rw [hlen_rep]; exact hlt
            rw [List.getElem_append_left hlt',
              getElem_periodic_replicate x (by omega) (m + 1) i hlt']
            congr 1; simp [hxlen]
          · push Not at hlt
            have hge' : (List.replicate (m + 1) x).flatten.length ≤ i := by
              rw [hlen_rep]; exact hlt
            conv_rhs => rw [List.getElem_append_right hge', List.getElem_take]
            congr 1
            rw [hlen_rep]
            have hsub_lt : i - (m + 1) * r < r := by
              have hlen_lhs : (v ++ c).length = d + r := by simp [hv, r]
              have : (m + 1) * r = m * r + r := by rw [Nat.add_mul, Nat.one_mul]
              omega
            have hadd : i = (i - (m + 1) * r) + (m + 1) * r := (Nat.sub_add_cancel hlt).symm
            conv_lhs => rw [hadd, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsub_lt]
      have hvcc_eq : v ++ c ++ c = (List.replicate (m + 2) x).flatten ++ x.take p := by
        have hvc_eq' : v ++ c = x ++ v := by
          have := (List.take_append_drop r (v ++ c)).symm
          have hdrop : (v ++ c).drop r = v := hc
          rwa [hdrop] at this
        calc
          v ++ c ++ c = (x ++ v) ++ c := by rw [hvc_eq']
          _ = x ++ (v ++ c) := List.append_assoc _ _ _
          _ = x ++ ((List.replicate (m + 1) x).flatten ++ x.take p) := by rw [hvc_eq]
          _ = (List.replicate (m + 2) x).flatten ++ x.take p := by
            simp [List.replicate_succ, List.flatten_cons, List.append_assoc]
      rw [hvcc_eq, hvc_eq, evalM_append, evalM_append,
        evalM_replicate_flatten φ x hxne m, evalM_replicate_flatten φ x hxne (m + 1),
        evalM_mulList, evalM_mulList]
      have hαr := satisfiesAlpha_iff.mp (satisfiesAlphaAll_iff.mp hα r hr1 hrk)
        (x.map φ) (by simpa using hxne) (by simp [hxlen])
      simp only [Nat.add_sub_cancel, ← List.map_take] at hαr
      exact congrArg WithOne.coe hαr

private theorem evalM_loop_dup_rep {d : ℕ} (hd : 1 ≤ d) (φ : α → S)
    (hα : SatisfiesAlphaAll (d + 1) S) {v c : List α} (hv : v.length = d) (hc : endV v c = v)
    (n : ℕ) : evalM φ (v ++ (List.replicate (n + 1) c).flatten) = evalM φ (v ++ c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : (List.replicate (n + 2) c).flatten =
        (List.replicate (n + 1) c).flatten ++ c := by
      simp [List.replicate_succ', List.flatten_append]
    have hdup := evalM_loop_dup hd φ hα hv hc
    calc
      evalM φ (v ++ (List.replicate (n + 2) c).flatten)
          = evalM φ (v ++ (List.replicate (n + 1) c).flatten) * evalM φ c := by
            rw [hsplit, ← List.append_assoc, evalM_append]
      _ = evalM φ (v ++ c) * evalM φ c := by rw [ih]
      _ = evalM φ (v ++ c ++ c) := (evalM_append _ _ _).symm
      _ = evalM φ (v ++ c) := hdup.symm

/-- Loop Commutativity from `α_1, …, α_{d+1}` and `β`: any two closed walks `c₁, c₂` at `v`
(`|v| = d ≥ 1`) satisfy `evalM φ (v ++ c₁ ++ c₂) = evalM φ (v ++ c₂ ++ c₁)`. -/
private theorem evalM_loop_comm {d : ℕ} (hd : 1 ≤ d) (φ : α → S)
    (hα : SatisfiesAlphaAll (d + 1) S) (hβ : SatisfiesBeta (d + 1) S)
    {v c₁ c₂ : List α} (hv : v.length = d) (hc₁ : endV v c₁ = v) (hc₂ : endV v c₂ = v) :
    evalM φ (v ++ c₁ ++ c₂) = evalM φ (v ++ c₂ ++ c₁) := by
  by_cases h1 : c₁ = []
  · simp [h1]
  by_cases h2 : c₂ = []
  · simp [h2]
  let C₁ := (List.replicate (d + 1) c₁).flatten
  let C₂ := (List.replicate (d + 1) c₂).flatten
  have hC₁_end : endV v C₁ = v := endV_replicate_flatten hc₁ (d + 1)
  have hC₂_end : endV v C₂ = v := endV_replicate_flatten hc₂ (d + 1)
  have hC₁_len : d + 1 ≤ C₁.length := by
    have hpos : 0 < c₁.length := List.length_pos_of_ne_nil h1
    have hlen : C₁.length = (d + 1) * c₁.length := by
      simp [C₁, List.length_flatten, List.map_replicate, List.sum_replicate]
    rw [hlen]
    exact Nat.le_mul_of_pos_right (d + 1) hpos
  have hC₂_len : d + 1 ≤ C₂.length := by
    have hpos : 0 < c₂.length := List.length_pos_of_ne_nil h2
    have hlen : C₂.length = (d + 1) * c₂.length := by
      simp [C₂, List.length_flatten, List.map_replicate, List.sum_replicate]
    rw [hlen]
    exact Nat.le_mul_of_pos_right (d + 1) hpos
  have hsplit : ∀ {C : List α}, endV v C = v → d + 1 ≤ C.length → ∃ y ≠ [], C = y ++ v := by
    intro C hC hClen
    obtain ⟨p, hp⟩ := exists_prefix_of_endV_eq hC
    have hplen : p.length = C.length := by
      have := congrArg List.length hp; simp at this; omega
    have hdrop := congrArg (List.drop v.length) hp
    rw [List.drop_left, List.drop_append_of_le_length (by omega)] at hdrop
    refine ⟨p.drop v.length, ?_, hdrop.symm⟩
    intro hnil
    have := congrArg List.length hnil
    simp [List.length_drop, hplen, hv] at this
    omega
  obtain ⟨y₁, hy₁, hC₁_eq⟩ := hsplit hC₁_end hC₁_len
  obtain ⟨y₂, hy₂, hC₂_eq⟩ := hsplit hC₂_end hC₂_len
  have hv_ne : v ≠ [] := by intro h; rw [h] at hv; simp at hv; omega
  have hstep1 : evalM φ (v ++ c₁ ++ c₂) = evalM φ (v ++ C₁ ++ c₂) := by
    rw [evalM_append (u := v ++ c₁), evalM_append (u := v ++ C₁),
      evalM_loop_dup_rep hd φ hα hv hc₁ d]
  have hstep2 : evalM φ (v ++ C₁ ++ c₂) = evalM φ (v ++ C₁ ++ C₂) := by
    rw [hC₁_eq, ← List.append_assoc, List.append_assoc (v ++ y₁),
      evalM_append (u := v ++ y₁), List.append_assoc (v ++ y₁),
      evalM_append (u := v ++ y₁), evalM_loop_dup_rep hd φ hα hv hc₂ d]
  have hstep3 : evalM φ (v ++ c₂ ++ c₁) = evalM φ (v ++ C₂ ++ c₁) := by
    rw [evalM_append (u := v ++ c₂), evalM_append (u := v ++ C₂),
      evalM_loop_dup_rep hd φ hα hv hc₂ d]
  have hstep4 : evalM φ (v ++ C₂ ++ c₁) = evalM φ (v ++ C₂ ++ C₁) := by
    rw [hC₂_eq, ← List.append_assoc, List.append_assoc (v ++ y₂),
      evalM_append (u := v ++ y₂), List.append_assoc (v ++ y₂),
      evalM_append (u := v ++ y₂), evalM_loop_dup_rep hd φ hα hv hc₁ d]
  rw [hstep1, hstep2, hstep3, hstep4, hC₁_eq, hC₂_eq]
  have hβ' := (satisfiesBeta_iff_xyxzx (by omega)).mp hβ
    (listProd (v.map φ) (by simpa using hv_ne))
    (inSemigroupPower_iff.mpr ⟨v.map φ, by simpa using hv_ne, by simp [hv], rfl⟩)
    (listProd (y₁.map φ) (by simpa using hy₁))
    (listProd (y₂.map φ) (by simpa using hy₂))
  have hL : evalM φ (v ++ (y₁ ++ v) ++ (y₂ ++ v)) =
      WithOne.coe (listProd (v.map φ) (by simpa using hv_ne) *
        listProd (y₁.map φ) (by simpa using hy₁) *
        listProd (v.map φ) (by simpa using hv_ne) *
        listProd (y₂.map φ) (by simpa using hy₂) *
        listProd (v.map φ) (by simpa using hv_ne)) := by
    simp only [evalM_append, evalM_listProd φ v hv_ne, evalM_listProd φ y₁ hy₁,
      evalM_listProd φ y₂ hy₂, WithOne.coe_mul, mul_assoc]
  have hR : evalM φ (v ++ (y₂ ++ v) ++ (y₁ ++ v)) =
      WithOne.coe (listProd (v.map φ) (by simpa using hv_ne) *
        listProd (y₂.map φ) (by simpa using hy₂) *
        listProd (v.map φ) (by simpa using hv_ne) *
        listProd (y₁.map φ) (by simpa using hy₁) *
        listProd (v.map φ) (by simpa using hv_ne)) := by
    simp only [evalM_append, evalM_listProd φ v hv_ne, evalM_listProd φ y₁ hy₁,
      evalM_listProd φ y₂ hy₂, WithOne.coe_mul, mul_assoc]
  rw [hL, hR]
  exact congrArg WithOne.coe hβ'

private theorem evalM_ctx_dup {d : ℕ} (hd : 1 ≤ d) (φ : α → S)
    (hα : SatisfiesAlphaAll (d + 1) S)
    {p c q : List α} {v : List α} (hv : v.length = d) (hpv : v <:+ p) (hc : endV v c = v) :
    evalM φ (p ++ c ++ q) = evalM φ (p ++ c ++ c ++ q) := by
  rcases hpv with ⟨p₀, rfl⟩
  calc
    evalM φ (p₀ ++ v ++ c ++ q)
        = evalM φ p₀ * evalM φ (v ++ c) * evalM φ q := by
          simp only [evalM_append, mul_assoc]
    _ = evalM φ p₀ * evalM φ (v ++ c ++ c) * evalM φ q := by
          rw [evalM_loop_dup hd φ hα hv hc]
    _ = evalM φ (p₀ ++ v ++ c ++ c ++ q) := by
          simp only [evalM_append, mul_assoc]

private theorem evalM_ctx_comm {d : ℕ} (hd : 1 ≤ d) (φ : α → S)
    (hα : SatisfiesAlphaAll (d + 1) S) (hβ : SatisfiesBeta (d + 1) S)
    {p c₁ c₂ q : List α} {v : List α} (hv : v.length = d) (hpv : v <:+ p)
    (hc₁ : endV v c₁ = v) (hc₂ : endV v c₂ = v) :
    evalM φ (p ++ c₁ ++ c₂ ++ q) = evalM φ (p ++ c₂ ++ c₁ ++ q) := by
  rcases hpv with ⟨p₀, rfl⟩
  calc
    evalM φ (p₀ ++ v ++ c₁ ++ c₂ ++ q)
        = evalM φ p₀ * evalM φ (v ++ c₁ ++ c₂) * evalM φ q := by
          simp only [evalM_append, mul_assoc]
    _ = evalM φ p₀ * evalM φ (v ++ c₂ ++ c₁) * evalM φ q := by
          rw [evalM_loop_comm hd φ hα hβ hv hc₁ hc₂]
    _ = evalM φ (p₀ ++ v ++ c₂ ++ c₁ ++ q) := by
          simp only [evalM_append, mul_assoc]

/-- Position decomposition of a factor `u ++ [a]` inside `s ++ e` when `u.length = s.length`. -/
private theorem factor_split_in_walk {s e u : List α} {a : α} (hu : u.length = s.length)
    (hin : u ++ [a] <:+: s ++ e) :
    ∃ e₁ e₂ : List α, e = e₁ ++ [a] ++ e₂ ∧ endV s e₁ = u := by
  rcases hin with ⟨l₁, l₂, heq⟩
  have h1 : l₁.length + u.length ≤ (s ++ e).length := by
    rw [← heq]; simp only [List.length_append, List.length_singleton]; omega
  have hlen_l1 : l₁.length ≤ e.length := by
    simp only [List.length_append] at h1; omega
  let e₁ := e.take l₁.length
  let e₂ := e.drop (l₁.length + 1)
  have he₁_len : e₁.length = l₁.length := List.length_take_of_le hlen_l1
  have hse₁ : (s ++ e).take (l₁.length + u.length) = l₁ ++ u := by
    rw [← heq, List.append_assoc, List.append_assoc, ← List.append_assoc l₁ u,
      List.take_left' (by simp)]
  have hend : endV s e₁ = u := by
    rw [endV, he₁_len]
    have htake_eq : s ++ e₁ = (s ++ e).take (l₁.length + s.length) := by
      rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel]
    rw [htake_eq, ← hu, hse₁, List.drop_left]
  have ha_eq : e = e₁ ++ [a] ++ e₂ := by
    have hget : (s ++ e)[s.length + l₁.length]'(by
        rw [← heq]; simp only [List.length_append, List.length_singleton]; omega) = a := by
      have hheq : l₁ ++ (u ++ ([a] ++ l₂)) = s ++ e := by simpa [List.append_assoc] using heq
      have htmp : (l₁ ++ (u ++ ([a] ++ l₂)))[l₁.length + u.length]'(by
          simp only [List.length_append, List.length_singleton]; omega) = a := by
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simp [List.getElem_append_right le_rfl]
      have htmp' : (s ++ e)[l₁.length + u.length]'(by
          rw [← heq]; simp only [List.length_append, List.length_singleton]; omega) = a := by
        simp only [← hheq]; exact htmp
      have hidx : s.length + l₁.length = l₁.length + u.length := by omega
      simp only [hidx]
      exact htmp'
    have hget_e : e[l₁.length]'(by
        have := congrArg List.length heq
        simp only [List.length_append, List.length_singleton] at this; omega) = a := by
      have hge := List.getElem_append_right (as := s) (bs := e) (i := s.length + l₁.length)
        (Nat.le_add_right _ _) (h₂ := by
          rw [← heq]; simp only [List.length_append, List.length_singleton]; omega)
      simpa [hget] using hge.symm
    have hlt : l₁.length < e.length := by
      have := congrArg List.length heq
      simp only [List.length_append, List.length_singleton] at this; omega
    have htake1 : e.take (l₁.length + 1) = e₁ ++ [a] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, hget_e]
    rw [← htake1, List.take_append_drop]
  exact ⟨e₁, e₂, ha_eq, hend⟩

private theorem split_left_of_append_eq {A B U E : List α} {a : α}
    (heq : A ++ B = U ++ [a] ++ E) (hlt : U.length < A.length) :
    A = U ++ [a] ++ A.drop (U.length + 1) := by
  have htake := congrArg (List.take A.length) heq
  rw [List.take_left] at htake
  have hlen1 : (U ++ [a]).length ≤ A.length := by simp; omega
  have htake1 : (U ++ [a] ++ E).take A.length =
      U ++ [a] ++ E.take (A.length - (U.length + 1)) := by
    rw [List.take_append, List.take_of_length_le hlen1]; simp
  rw [htake1] at htake
  have hdrop := congrArg (List.drop (U.length + 1)) htake
  have hlen2 : (U ++ [a]).length = U.length + 1 := by simp
  rw [List.drop_append_of_le_length (le_of_eq hlen2.symm),
    List.drop_eq_nil_of_le (le_of_eq hlen2), List.nil_append] at hdrop
  rw [hdrop]
  exact htake

/-- Joint prefix-guarded edge alignment (core induction for Loop Absorption). -/
private theorem align_walk_joint {d : ℕ} (hd : 1 ≤ d) (φ : α → S)
    (hα : SatisfiesAlphaAll (d + 1) S) (hβ : SatisfiesBeta (d + 1) S)
    {s α₁ α₂ δ : List α} (hs : s.length = d) (hδ : endV (endV s α₁) δ = endV s α₁) :
    ∀ β : List α,
      wordFactors (d + 1) (endV s α₁ ++ β) ⊆ wordFactors (d + 1) (s ++ α₁ ++ α₂) →
      ∃ Y R : List α,
        evalM φ (s ++ α₁ ++ α₂) = evalM φ (s ++ α₁ ++ Y ++ R) ∧
        evalM φ (s ++ α₁ ++ δ ++ α₂) = evalM φ (s ++ α₁ ++ δ ++ Y ++ R) ∧
        endV (endV s α₁) Y = endV (endV s α₁) β ∧
        wordFactors (d + 1) (s ++ α₁ ++ Y ++ R) = wordFactors (d + 1) (s ++ α₁ ++ α₂) ∧
        (∀ T : List α, endV (endV s α₁) (Y ++ T) = endV s α₁ →
          evalM φ (endV s α₁ ++ Y ++ T ++ Y) = evalM φ (endV s α₁ ++ Y ++ T ++ β)) := by
  let v := endV s α₁
  have hv : v.length = d := by simp [v, endV_length, hs]
  intro β
  induction β using List.reverseRecOn with
  | nil =>
    intro _
    exact ⟨[], α₂, by simp, by simp, by simp, by simp, fun _ _ => rfl⟩
  | append_singleton β' a ih =>
    intro hsub
    have hsub' : wordFactors (d + 1) (v ++ β') ⊆ wordFactors (d + 1) (s ++ α₁ ++ α₂) := by
      intro f hf
      apply hsub
      rw [mem_wordFactors_iff] at hf ⊢
      exact ⟨hf.1, hf.2.trans (by rw [← List.append_assoc]; exact (List.prefix_append _ _).isInfix)⟩
    obtain ⟨Y', R', heq1, heq2, hend', hfac', hstrip'⟩ := ih hsub'
    let u := endV v β'
    have hu_len : u.length = d := by simp [u, endV_length, hv]
    have hu_eq : u = endV v Y' := hend'.symm
    have hedge_in : u ++ [a] ∈ wordFactors (d + 1) (s ++ α₁ ++ Y' ++ R') := by
      rw [hfac']
      apply hsub
      rw [mem_wordFactors_iff]
      refine ⟨by simp [hu_len], ?_⟩
      obtain ⟨p, hp⟩ := endV_isSuffix v β'
      refine ⟨p, [], ?_⟩
      rw [List.append_nil, ← List.append_assoc, ← List.append_assoc, hp, List.append_assoc]
    have hsplit_all : s ++ α₁ ++ Y' ++ R' = s ++ (α₁ ++ Y' ++ R') := by simp [List.append_assoc]
    rw [hsplit_all] at hedge_in
    obtain ⟨e₁, e₂, he_eq, he₁_end⟩ :=
      factor_split_in_walk (by omega : u.length = s.length) (mem_wordFactors_iff.mp hedge_in).2
    by_cases hA : (α₁ ++ Y').length ≤ e₁.length
    · -- Case A: `[a]` occurs in `R'`.
      have hdrop := congrArg (List.drop (α₁ ++ Y').length) he_eq
      rw [List.drop_left, List.append_assoc, List.drop_append_of_le_length hA] at hdrop
      let Q := e₁.drop (α₁ ++ Y').length
      have hR'_eq : R' = Q ++ [a] ++ e₂ := by simpa [Q, List.append_assoc] using hdrop
      have hQ_end : endV u Q = u := by
        have he₁_split : e₁ = (α₁ ++ Y') ++ Q := by
          have htake := congrArg (List.take (α₁ ++ Y').length) he_eq
          rw [List.take_left, List.append_assoc, List.take_append_of_le_length hA] at htake
          rw [htake, List.take_append_drop]
        rw [he₁_split, ← endV_append, ← endV_append] at he₁_end
        simpa [v, hu_eq] using he₁_end
      refine ⟨Y' ++ Q ++ [a], e₂, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [hR'_eq, List.append_assoc] using heq1
      · simpa [hR'_eq, List.append_assoc] using heq2
      · rw [← endV_append, ← endV_append, ← hu_eq, hQ_end, endV_append]
      · simpa [hR'_eq, List.append_assoc] using hfac'
      · intro T hT
        have hT' : endV v (Y' ++ (Q ++ [a] ++ T)) = v := by
          simpa [List.append_assoc] using hT
        have hstep := hstrip' (Q ++ [a] ++ T) hT'
        have hloop_aT : endV u ([a] ++ T ++ β') = u := by
          have h_aT : endV u ([a] ++ T) = v := by
            rw [← hQ_end, endV_append, hu_eq, endV_append]
            simpa [v, List.append_assoc] using hT
          rw [← endV_append, h_aT]
        have hu_suf : u <:+ v ++ Y' := by
          rw [hu_eq]; exact endV_isSuffix v Y'
        calc
          evalM φ (v ++ (Y' ++ Q ++ [a]) ++ T ++ (Y' ++ Q ++ [a]))
              = evalM φ (v ++ Y' ++ (Q ++ [a] ++ T) ++ Y') * evalM φ (Q ++ [a]) := by
                simp only [evalM_append, mul_assoc]
          _ = evalM φ (v ++ Y' ++ (Q ++ [a] ++ T) ++ β') * evalM φ (Q ++ [a]) := by
                rw [hstep]
          _ = evalM φ ((v ++ Y') ++ Q ++ ([a] ++ T ++ β') ++ (Q ++ [a])) := by
                simp only [evalM_append, mul_assoc]
          _ = evalM φ ((v ++ Y') ++ ([a] ++ T ++ β') ++ Q ++ (Q ++ [a])) := by
                exact evalM_ctx_comm hd φ hα hβ hu_len hu_suf hQ_end hloop_aT
          _ = evalM φ (((v ++ Y') ++ ([a] ++ T ++ β')) ++ Q ++ Q ++ [a]) := by
                simp only [List.append_assoc]
          _ = evalM φ (((v ++ Y') ++ ([a] ++ T ++ β')) ++ Q ++ [a]) := by
                have hu_suf2 : u <:+ (v ++ Y') ++ ([a] ++ T ++ β') := by
                  have h1 : endV (endV v Y') ([a] ++ T ++ β') = u := by
                    rw [← hu_eq]; exact hloop_aT
                  rw [endV_append] at h1
                  rw [← h1]
                  simpa [List.append_assoc] using endV_isSuffix v (Y' ++ ([a] ++ T ++ β'))
                exact (evalM_ctx_dup hd φ hα hu_len hu_suf2 hQ_end).symm
          _ = evalM φ ((v ++ Y') ++ ([a] ++ T ++ β') ++ Q ++ [a]) := by
                simp only [List.append_assoc]
          _ = evalM φ ((v ++ Y') ++ Q ++ ([a] ++ T ++ β') ++ [a]) := by
                exact evalM_ctx_comm hd φ hα hβ hu_len hu_suf hloop_aT hQ_end
          _ = evalM φ (v ++ (Y' ++ Q ++ [a]) ++ T ++ (β' ++ [a])) := by
                simp only [evalM_append, mul_assoc]
    · push Not at hA
      by_cases hB : α₁.length ≤ e₁.length
      · -- Case B: `[a]` occurs in `Y'`.
        have hdrop := congrArg (List.drop α₁.length) he_eq
        rw [List.append_assoc α₁, List.drop_left, List.append_assoc e₁,
          List.drop_append_of_le_length hB] at hdrop
        let U := e₁.drop α₁.length
        have hU_lt : U.length < Y'.length := by
          simp only [U, List.length_drop]; simp only [List.length_append] at hA; omega
        let V := Y'.drop (U.length + 1)
        have hY'_eq : Y' = U ++ [a] ++ V :=
          split_left_of_append_eq (by simpa [U, List.append_assoc] using hdrop) hU_lt
        have hU_end : endV v U = u := by
          have he₁_eq : e₁ = α₁ ++ U := by
            have htake := congrArg (List.take α₁.length) he_eq
            rw [List.append_assoc α₁, List.take_left, List.append_assoc e₁,
              List.take_append_of_le_length hB] at htake
            rw [htake, List.take_append_drop]
          rw [he₁_eq, ← endV_append] at he₁_end
          exact he₁_end
        have haV_end : endV u ([a] ++ V) = u := by
          rw [← hU_end, endV_append, ← List.append_assoc, ← hY'_eq, ← hu_eq]
          exact hU_end.symm
        have hu_suf1 : u <:+ s ++ α₁ ++ U := by
          rw [← hU_end, endV_append]; simpa [List.append_assoc] using endV_isSuffix s (α₁ ++ U)
        have hu_suf2 : u <:+ s ++ α₁ ++ δ ++ U := by
          have h1 : endV s (α₁ ++ δ ++ U) = u := by
            rw [← endV_append, ← endV_append, hδ]; exact hU_end
          rw [← h1]; simpa [List.append_assoc] using endV_isSuffix s (α₁ ++ δ ++ U)
        refine ⟨Y' ++ [a], V ++ R', ?_, ?_, ?_, ?_, ?_⟩
        · rw [heq1]
          calc
            evalM φ (s ++ α₁ ++ Y' ++ R')
                = evalM φ ((s ++ α₁ ++ U) ++ ([a] ++ V) ++ R') := by
                  congr 1; conv_lhs => rw [hY'_eq]
                  simp only [List.append_assoc]
            _ = evalM φ ((s ++ α₁ ++ U) ++ ([a] ++ V) ++ ([a] ++ V) ++ R') :=
                  evalM_ctx_dup hd φ hα hu_len hu_suf1 haV_end
            _ = evalM φ (s ++ α₁ ++ (Y' ++ [a]) ++ (V ++ R')) := by
                  congr 1; conv_rhs => rw [hY'_eq]
                  simp only [List.append_assoc]
        · rw [heq2]
          calc
            evalM φ (s ++ α₁ ++ δ ++ Y' ++ R')
                = evalM φ ((s ++ α₁ ++ δ ++ U) ++ ([a] ++ V) ++ R') := by
                  congr 1; conv_lhs => rw [hY'_eq]
                  simp only [List.append_assoc]
            _ = evalM φ ((s ++ α₁ ++ δ ++ U) ++ ([a] ++ V) ++ ([a] ++ V) ++ R') :=
                  evalM_ctx_dup hd φ hα hu_len hu_suf2 haV_end
            _ = evalM φ (s ++ α₁ ++ δ ++ (Y' ++ [a]) ++ (V ++ R')) := by
                  congr 1; conv_rhs => rw [hY'_eq]
                  simp only [List.append_assoc]
        · rw [← endV_append, ← hu_eq, endV_append]
        · rw [← hfac']
          have hdupF := wordFactors_ctx_dup hu_len hu_suf1 haV_end (q := R')
          have h1 : (s ++ α₁ ++ U) ++ ([a] ++ V) ++ R' = s ++ α₁ ++ Y' ++ R' := by
            conv_rhs => rw [hY'_eq]
            simp only [List.append_assoc]
          have h2 : (s ++ α₁ ++ U) ++ ([a] ++ V) ++ ([a] ++ V) ++ R' =
              s ++ α₁ ++ (Y' ++ [a]) ++ (V ++ R') := by
            conv_rhs => rw [hY'_eq]
            simp only [List.append_assoc]
          rw [← h2, ← hdupF, h1]
        · intro T hT
          have hT' : endV v (Y' ++ ([a] ++ T)) = v := by simpa [List.append_assoc] using hT
          have hstep := hstrip' ([a] ++ T) hT'
          calc
            evalM φ (v ++ (Y' ++ [a]) ++ T ++ (Y' ++ [a]))
                = evalM φ (v ++ Y' ++ ([a] ++ T) ++ Y') * evalM φ [a] := by
                  simp only [evalM_append, mul_assoc]
            _ = evalM φ (v ++ Y' ++ ([a] ++ T) ++ β') * evalM φ [a] := by rw [hstep]
            _ = evalM φ (v ++ (Y' ++ [a]) ++ T ++ (β' ++ [a])) := by
                  simp only [evalM_append, mul_assoc]
      · -- Case C: `[a]` occurs in `α₁`.
        push Not at hB
        let U := e₁
        let V₁ := α₁.drop (e₁.length + 1)
        have hα₁_eq : α₁ = U ++ [a] ++ V₁ :=
          split_left_of_append_eq (by simpa [U, List.append_assoc] using he_eq) hB
        have hloop1 : endV u ([a] ++ V₁ ++ Y') = u := by
          rw [← he₁_end, endV_append, ← List.append_assoc, ← List.append_assoc, ← hα₁_eq,
            ← endV_append]
          exact hu_eq.symm.trans he₁_end.symm
        have hloop2 : endV u ([a] ++ V₁ ++ δ ++ Y') = u := by
          rw [← he₁_end, endV_append]
          have : U ++ ([a] ++ V₁ ++ δ ++ Y') = (α₁ ++ δ) ++ Y' := by
            rw [hα₁_eq]; simp [List.append_assoc]
          rw [this, ← endV_append, ← endV_append, hδ]
          exact hu_eq.symm.trans he₁_end.symm
        have hu_suf : u <:+ s ++ U := by
          rw [← he₁_end]; exact endV_isSuffix s U
        have hv_suf : v <:+ s ++ α₁ := endV_isSuffix s α₁
        have hloop_v : endV v (Y' ++ [a] ++ V₁) = v := by
          rw [List.append_assoc, ← endV_append, ← hu_eq, ← he₁_end, endV_append]
          have : U ++ ([a] ++ V₁) = α₁ := by rw [hα₁_eq]; simp [List.append_assoc]
          rw [this]
        refine ⟨Y' ++ [a], V₁ ++ Y' ++ R', ?_, ?_, ?_, ?_, ?_⟩
        · rw [heq1]
          calc
            evalM φ (s ++ α₁ ++ Y' ++ R')
                = evalM φ ((s ++ U) ++ ([a] ++ V₁ ++ Y') ++ R') := by
                  congr 1; rw [hα₁_eq]; simp only [List.append_assoc]
            _ = evalM φ ((s ++ U) ++ ([a] ++ V₁ ++ Y') ++ ([a] ++ V₁ ++ Y') ++ R') :=
                  evalM_ctx_dup hd φ hα hu_len hu_suf hloop1
            _ = evalM φ (s ++ α₁ ++ (Y' ++ [a]) ++ (V₁ ++ Y' ++ R')) := by
                  congr 1; rw [hα₁_eq]; simp only [List.append_assoc]
        · rw [heq2]
          calc
            evalM φ (s ++ α₁ ++ δ ++ Y' ++ R')
                = evalM φ ((s ++ U) ++ ([a] ++ V₁ ++ δ ++ Y') ++ R') := by
                  congr 1; rw [hα₁_eq]; simp only [List.append_assoc]
            _ = evalM φ ((s ++ U) ++ ([a] ++ V₁ ++ δ ++ Y') ++ ([a] ++ V₁ ++ δ ++ Y') ++ R') :=
                  evalM_ctx_dup hd φ hα hu_len hu_suf hloop2
            _ = evalM φ ((s ++ α₁) ++ δ ++ (Y' ++ [a] ++ V₁) ++ (δ ++ Y' ++ R')) := by
                  congr 1; rw [hα₁_eq]; simp only [List.append_assoc]
            _ = evalM φ ((s ++ α₁) ++ (Y' ++ [a] ++ V₁) ++ δ ++ (δ ++ Y' ++ R')) :=
                  evalM_ctx_comm hd φ hα hβ hv hv_suf hδ hloop_v
            _ = evalM φ (((s ++ α₁) ++ (Y' ++ [a] ++ V₁)) ++ δ ++ δ ++ (Y' ++ R')) := by
                  simp only [List.append_assoc]
            _ = evalM φ (((s ++ α₁) ++ (Y' ++ [a] ++ V₁)) ++ δ ++ (Y' ++ R')) := by
                  have hv_suf2 : v <:+ (s ++ α₁) ++ (Y' ++ [a] ++ V₁) := by
                    have h1 : endV (endV s α₁) (Y' ++ [a] ++ V₁) = v := hloop_v
                    rw [endV_append] at h1
                    rw [← h1]
                    simpa [List.append_assoc] using endV_isSuffix s (α₁ ++ (Y' ++ [a] ++ V₁))
                  exact (evalM_ctx_dup hd φ hα hv hv_suf2 hδ).symm
            _ = evalM φ ((s ++ α₁) ++ (Y' ++ [a] ++ V₁) ++ δ ++ (Y' ++ R')) := by
                  simp only [List.append_assoc]
            _ = evalM φ ((s ++ α₁) ++ δ ++ (Y' ++ [a] ++ V₁) ++ (Y' ++ R')) :=
                  evalM_ctx_comm hd φ hα hβ hv hv_suf hloop_v hδ
            _ = evalM φ (s ++ α₁ ++ δ ++ (Y' ++ [a]) ++ (V₁ ++ Y' ++ R')) := by
                  simp only [List.append_assoc]
        · rw [← endV_append, ← hu_eq, endV_append]
        · rw [← hfac']
          have hdupF := wordFactors_ctx_dup hu_len hu_suf hloop1 (q := R')
          have h1 : (s ++ U) ++ ([a] ++ V₁ ++ Y') ++ R' = s ++ α₁ ++ Y' ++ R' := by
            conv_rhs => rw [hα₁_eq]
            simp only [List.append_assoc]
          have h2 : (s ++ U) ++ ([a] ++ V₁ ++ Y') ++ ([a] ++ V₁ ++ Y') ++ R' =
              s ++ α₁ ++ (Y' ++ [a]) ++ (V₁ ++ Y' ++ R') := by
            conv_rhs => rw [hα₁_eq]
            simp only [List.append_assoc]
          rw [← h2, ← hdupF, h1]
        · intro T hT
          have hT' : endV v (Y' ++ ([a] ++ T)) = v := by simpa [List.append_assoc] using hT
          have hstep := hstrip' ([a] ++ T) hT'
          calc
            evalM φ (v ++ (Y' ++ [a]) ++ T ++ (Y' ++ [a]))
                = evalM φ (v ++ Y' ++ ([a] ++ T) ++ Y') * evalM φ [a] := by
                  simp only [evalM_append, mul_assoc]
            _ = evalM φ (v ++ Y' ++ ([a] ++ T) ++ β') * evalM φ [a] := by rw [hstep]
            _ = evalM φ (v ++ (Y' ++ [a]) ++ T ++ (β' ++ [a])) := by
                  simp only [evalM_append, mul_assoc]

/-- **Loop Absorption**: inserting any closed walk `δ` at a visited vertex `v = endV s α₁` whose
edges all occur in `s ++ α₁ ++ α₂` preserves `evalM`. -/
private theorem evalM_insert_loop {d : ℕ} (hd : 1 ≤ d) (φ : α → S)
    (hα : SatisfiesAlphaAll (d + 1) S) (hβ : SatisfiesBeta (d + 1) S)
    {s α₁ α₂ δ : List α} (hs : s.length = d) (hδ : endV (endV s α₁) δ = endV s α₁)
    (hsub : wordFactors (d + 1) (endV s α₁ ++ δ) ⊆ wordFactors (d + 1) (s ++ α₁ ++ α₂)) :
    evalM φ (s ++ α₁ ++ α₂) = evalM φ (s ++ α₁ ++ δ ++ α₂) := by
  let v := endV s α₁
  have hv : v.length = d := by simp [v, endV_length, hs]
  obtain ⟨Y, R, heq1, heq2, hend, _, hstrip⟩ :=
    align_walk_joint hd φ hα hβ hs hδ δ hsub
  have hY_end : endV v Y = v := hend.trans hδ
  have hstrip0 : evalM φ (v ++ Y ++ Y) = evalM φ (v ++ Y ++ δ) := by
    simpa [List.append_nil] using hstrip [] (by simpa [List.append_nil] using hY_end)
  have hdupY : evalM φ (v ++ Y) = evalM φ (v ++ Y ++ Y) := evalM_loop_dup hd φ hα hv hY_end
  have hcomm : evalM φ (v ++ Y ++ δ) = evalM φ (v ++ δ ++ Y) :=
    evalM_loop_comm hd φ hα hβ hv hY_end hδ
  have hY_abs : evalM φ (v ++ Y) = evalM φ (v ++ δ ++ Y) :=
    hdupY.trans (hstrip0.trans hcomm)
  have hv_suf : v <:+ s ++ α₁ := endV_isSuffix s α₁
  rcases hv_suf with ⟨p₀, hp₀⟩
  rw [heq1, heq2]
  calc
    evalM φ (s ++ α₁ ++ Y ++ R)
        = evalM φ p₀ * evalM φ (v ++ Y) * evalM φ R := by
          rw [← hp₀]; simp only [evalM_append, mul_assoc]
    _ = evalM φ p₀ * evalM φ (v ++ δ ++ Y) * evalM φ R := by rw [hY_abs]
    _ = evalM φ (s ++ α₁ ++ δ ++ Y ++ R) := by
          rw [← hp₀]; simp only [evalM_append, mul_assoc]

/-- Walk rewriting between two walks with the same endpoints and same edge set. -/
private theorem evalM_eq_of_same_edges {d : ℕ} (hd : 1 ≤ d) (φ : α → S)
    (hα : SatisfiesAlphaAll (d + 1) S) (hβ : SatisfiesBeta (d + 1) S)
    {s e₁ e₂ : List α} (hs : s.length = d) (hend : endV s e₁ = endV s e₂)
    (hfac : wordFactors (d + 1) (s ++ e₁) = wordFactors (d + 1) (s ++ e₂)) :
    evalM φ (s ++ e₁) = evalM φ (s ++ e₂) := by
  have hmain : ∀ β : List α,
      wordFactors (d + 1) (s ++ β) ⊆ wordFactors (d + 1) (s ++ e₁) →
      ∃ Y R : List α,
        evalM φ (s ++ e₁) = evalM φ (s ++ Y ++ R) ∧
        endV s Y = endV s β ∧
        endV s (Y ++ R) = endV s e₁ ∧
        wordFactors (d + 1) (s ++ Y ++ R) = wordFactors (d + 1) (s ++ e₁) ∧
        (∀ γ : List α, wordFactors (d + 1) (s ++ e₁) ⊆ wordFactors (d + 1) (s ++ β ++ γ) →
          evalM φ (s ++ β ++ γ) = evalM φ (s ++ Y ++ γ)) := by
    intro β
    induction β using List.reverseRecOn with
    | nil =>
      intro _
      exact ⟨[], e₁, by simp, by simp, by simp, by simp, fun _ _ => rfl⟩
    | append_singleton β' a ih =>
      intro hsub
      have hsub' : wordFactors (d + 1) (s ++ β') ⊆ wordFactors (d + 1) (s ++ e₁) := by
        intro f hf
        apply hsub
        rw [mem_wordFactors_iff] at hf ⊢
        exact ⟨hf.1, hf.2.trans (by
          rw [← List.append_assoc]
          exact (List.prefix_append _ _).isInfix)⟩
      obtain ⟨Y', R', heq1, hend', hendYR', hfac', hins'⟩ := ih hsub'
      let u := endV s β'
      have hu_len : u.length = d := by simp [u, endV_length, hs]
      have hu_eq : u = endV s Y' := hend'.symm
      have hedge_in : u ++ [a] ∈ wordFactors (d + 1) (s ++ Y' ++ R') := by
        rw [hfac']
        apply hsub
        rw [mem_wordFactors_iff]
        refine ⟨by simp [hu_len], ?_⟩
        obtain ⟨p, hp⟩ := endV_isSuffix s β'
        refine ⟨p, [], ?_⟩
        rw [List.append_nil, ← List.append_assoc, ← List.append_assoc, hp, List.append_assoc]
      rw [List.append_assoc] at hedge_in
      obtain ⟨eL, eR, he_eq, heL_end⟩ :=
        factor_split_in_walk (by omega : u.length = s.length) (mem_wordFactors_iff.mp hedge_in).2
      by_cases hA : Y'.length ≤ eL.length
      · have hdrop := congrArg (List.drop Y'.length) he_eq
        rw [List.drop_left, List.append_assoc, List.drop_append_of_le_length hA] at hdrop
        let Q := eL.drop Y'.length
        have hR'_eq : R' = Q ++ [a] ++ eR := by simpa [Q, List.append_assoc] using hdrop
        have hQ_end : endV u Q = u := by
          have heL_split : eL = Y' ++ Q := by
            have htake := congrArg (List.take Y'.length) he_eq
            rw [List.take_left, List.append_assoc, List.take_append_of_le_length hA] at htake
            rw [htake, List.take_append_drop]
          rw [heL_split, ← endV_append] at heL_end
          simpa [hu_eq] using heL_end
        have hQ_fac : wordFactors (d + 1) (u ++ Q) ⊆ wordFactors (d + 1) (s ++ e₁) := by
          rw [← hfac']
          intro f hf
          rw [mem_wordFactors_iff] at hf ⊢
          refine ⟨hf.1, hf.2.trans ?_⟩
          have hu_suf : u <:+ s ++ Y' := by rw [hu_eq]; exact endV_isSuffix s Y'
          rcases hu_suf with ⟨p₀, hp₀⟩
          refine ⟨p₀, [a] ++ eR, ?_⟩
          rw [hR'_eq]
          calc
            p₀ ++ (u ++ Q) ++ ([a] ++ eR) = (p₀ ++ u) ++ Q ++ [a] ++ eR := by
              simp [List.append_assoc]
            _ = s ++ Y' ++ (Q ++ [a] ++ eR) := by rw [hp₀]; simp [List.append_assoc]
        refine ⟨Y' ++ Q ++ [a], eR, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [hR'_eq, List.append_assoc] using heq1
        · rw [← endV_append, ← endV_append, ← hu_eq, hQ_end, endV_append]
        · simpa [hR'_eq, List.append_assoc] using hendYR'
        · simpa [hR'_eq, List.append_assoc] using hfac'
        · intro γ hγ
          have hγ' :
              wordFactors (d + 1) (s ++ e₁) ⊆ wordFactors (d + 1) (s ++ β' ++ ([a] ++ γ)) := by
            simpa [List.append_assoc] using hγ
          have hstep1 := evalM_insert_loop hd φ hα hβ hs (α₁ := β') (α₂ := [a] ++ γ) (δ := Q)
            hQ_end (hQ_fac.trans hγ')
          have hstep2 := hins' (Q ++ [a] ++ γ) (by
            intro f hf
            have hf' := hγ' hf
            rcases endV_isSuffix s β' with ⟨p₀, hp₀⟩
            have h1 := wordFactors_append_middle (k := d + 1) (by omega) p₀ u ([a] ++ γ) (by omega)
            have h2 := wordFactors_append_middle (k := d + 1) (by omega) p₀ u (Q ++ ([a] ++ γ))
              (by omega)
            have h3 : wordFactors (d + 1) (u ++ Q ++ ([a] ++ γ)) =
                wordFactors (d + 1) (u ++ Q) ∪ wordFactors (d + 1) (u ++ ([a] ++ γ)) := by
              rcases exists_prefix_of_endV_eq hQ_end with ⟨r, hr⟩
              rw [← hr]
              exact wordFactors_append_middle (k := d + 1) (by omega) r u ([a] ++ γ) (by omega)
            rw [← hp₀] at hf'
            change f ∈ wordFactors (d + 1) (p₀ ++ u ++ ([a] ++ γ)) at hf'
            rw [h1] at hf'
            change f ∈ wordFactors (d + 1) (s ++ β' ++ (Q ++ [a] ++ γ))
            rw [List.append_assoc Q, ← hp₀, h2, ← List.append_assoc, h3]
            rcases hf' with hleft | hright
            · exact Or.inl hleft
            · exact Or.inr (Or.inr hright))
          have hstep2' : evalM φ (s ++ β' ++ Q ++ ([a] ++ γ)) =
              evalM φ (s ++ Y' ++ (Q ++ [a] ++ γ)) := by
            simpa [List.append_assoc] using hstep2
          simpa [List.append_assoc] using hstep1.trans hstep2'
      · push Not at hA
        let U := eL
        let V := Y'.drop (U.length + 1)
        have hY'_eq : Y' = U ++ [a] ++ V :=
          split_left_of_append_eq (by simpa [U, List.append_assoc] using he_eq) hA
        have haV_end : endV u ([a] ++ V) = u := by
          rw [← heL_end, endV_append, ← List.append_assoc, ← hY'_eq, ← hu_eq]
          exact heL_end.symm
        have hu_suf : u <:+ s ++ U := by
          rw [← heL_end]; exact endV_isSuffix s U
        refine ⟨Y' ++ [a], V ++ R', ?_, ?_, ?_, ?_, ?_⟩
        · rw [heq1]
          calc
            evalM φ (s ++ Y' ++ R')
                = evalM φ ((s ++ U) ++ ([a] ++ V) ++ R') := by
                  congr 1; conv_lhs => rw [hY'_eq]
                  simp only [List.append_assoc]
            _ = evalM φ ((s ++ U) ++ ([a] ++ V) ++ ([a] ++ V) ++ R') :=
                  evalM_ctx_dup hd φ hα hu_len hu_suf haV_end
            _ = evalM φ (s ++ (Y' ++ [a]) ++ (V ++ R')) := by
                  congr 1; conv_rhs => rw [hY'_eq]
                  simp only [List.append_assoc]
        · rw [← endV_append, ← hu_eq, endV_append]
        · have h1 : (Y' ++ [a]) ++ (V ++ R') = Y' ++ ([a] ++ V) ++ R' := by
            simp only [List.append_assoc]
          rw [h1, ← endV_append, ← endV_append, ← hu_eq, haV_end, hu_eq, endV_append, hendYR']
        · rw [← hfac']
          have hdupF := wordFactors_ctx_dup hu_len hu_suf haV_end (q := R')
          have h1 : (s ++ U) ++ ([a] ++ V) ++ R' = s ++ Y' ++ R' := by
            conv_rhs => rw [hY'_eq]
            simp only [List.append_assoc]
          have h2 : (s ++ U) ++ ([a] ++ V) ++ ([a] ++ V) ++ R' =
              s ++ (Y' ++ [a]) ++ (V ++ R') := by
            conv_rhs => rw [hY'_eq]
            simp only [List.append_assoc]
          rw [← h2, ← hdupF, h1]
        · intro γ hγ
          simpa [List.append_assoc] using hins' ([a] ++ γ) (by simpa [List.append_assoc] using hγ)
  obtain ⟨Y, R, heq1, hendY, hendYR, hfacYR, hins⟩ := hmain e₂ (by rw [hfac])
  have hR_end : endV (endV s e₂) R = endV s e₂ := by
    conv_lhs => rw [← hendY]
    rw [endV_append, hendYR, hend]
  have hR_fac : wordFactors (d + 1) (endV s e₂ ++ R) ⊆ wordFactors (d + 1) (s ++ e₂) := by
    rw [← hfac, ← hfacYR]
    intro f hf
    rw [mem_wordFactors_iff] at hf ⊢
    refine ⟨hf.1, hf.2.trans ?_⟩
    have hsuf : endV s e₂ <:+ s ++ Y := by rw [← hendY]; exact endV_isSuffix s Y
    rcases hsuf with ⟨p₀, hp₀⟩
    refine ⟨p₀, [], ?_⟩
    rw [List.append_nil, ← List.append_assoc, hp₀]
  have hstep1 : evalM φ (s ++ e₂) = evalM φ (s ++ e₂ ++ R) := by
    simpa [List.append_nil] using
      evalM_insert_loop hd φ hα hβ hs (α₁ := e₂) (α₂ := []) (δ := R) hR_end
        (by simpa [List.append_nil] using hR_fac)
  have hstep2 : evalM φ (s ++ e₂ ++ R) = evalM φ (s ++ Y ++ R) := by
    apply hins R
    rw [hfac]
    intro f hf
    rw [mem_wordFactors_iff] at hf ⊢
    exact ⟨hf.1, hf.2.trans (List.prefix_append (s ++ e₂) R).isInfix⟩
  exact heq1.trans (hstep2.symm.trans hstep1.symm)

/-- The `k = 1` (semilattice) case: if `x = x * x` and `x * y = y * x` in `S`, then `evalM φ`
depends only on the set of letters appearing in a word. -/
private theorem evalM_eq_of_mem_iff_semilattice (φ : α → S)
    (hidem : ∀ x : S, x = x * x) (hcomm : ∀ x y : S, x * y = y * x)
    {u v : List α} (hmem : ∀ a, a ∈ u ↔ a ∈ v) : evalM φ u = evalM φ v := by
  have hcommM : ∀ x y : WithOne S, x * y = y * x := by
    intro x y
    cases x <;> cases y <;> simp [← WithOne.coe_mul, hcomm]
  have habsorb : ∀ (a : α) (l : List α), a ∈ l → (φ a : WithOne S) * evalM φ l = evalM φ l := by
    intro a l ha
    induction l with
    | nil => cases ha
    | cons b t ih =>
      simp only [List.mem_cons] at ha
      rcases ha with rfl | ht
      · rw [evalM_cons, ← mul_assoc, ← WithOne.coe_mul, ← hidem (φ a)]
      · rw [evalM_cons, ← mul_assoc, hcommM (φ a : WithOne S) (φ b : WithOne S),
          mul_assoc, ih ht]
  have hsub : ∀ l₁ l₂ : List α, (∀ a ∈ l₁, a ∈ l₂) → evalM φ l₁ * evalM φ l₂ = evalM φ l₂ := by
    intro l₁ l₂ h
    induction l₁ with
    | nil => simp [evalM]
    | cons a t ih =>
      rw [evalM_cons, mul_assoc, ih (fun b hb => h b (List.mem_cons_of_mem a hb)),
        habsorb a l₂ (h a List.mem_cons_self)]
  calc
    evalM φ u = evalM φ v * evalM φ u := (hsub v u (fun a ha => (hmem a).mpr ha)).symm
    _ = evalM φ u * evalM φ v := hcommM _ _
    _ = evalM φ v := hsub u v (fun a ha => (hmem a).mp ha)

/-- **Completeness of Trahtman's basis (Trahtman 1983)**: if `S` satisfies `α_1, …, α_k` and `β`
for `k ≥ 1`, then every semigroup morphism `φ : α⁺ →ₙ* S` identifies all `k`-locally equivalent
words. -/
theorem map_eq_of_locallyEquiv_of_identities {k : ℕ} (hk : 1 ≤ k)
    (hα : SatisfiesAlphaAll k S) (hβ : SatisfiesBeta k S)
    (φ : FreeSemigroup α →ₙ* S) {u v : FreeSemigroup α}
    (hloc : LocallyEquiv k (freeWordToList u) (freeWordToList v)) : φ u = φ v := by
  apply WithOne.coe_injective
  rw [← evalM_freeWordToList φ u, ← evalM_freeWordToList φ v]
  cases k with
  | zero => omega
  | succ d =>
    cases d with
    | zero =>
      have hidem : ∀ x : S, x = x * x :=
        satisfiesXYX_one_iff.mp (satisfiesXYX_of_satisfiesAlpha (by omega)
          (satisfiesAlphaAll_iff.mp hα 1 le_rfl le_rfl))
      have hcomm : ∀ x y : S, x * y = y * x := fun x y =>
        by simpa [betaTerm_nil] using satisfiesBeta_iff.mp hβ [] rfl x y
      apply evalM_eq_of_mem_iff_semilattice _ hidem hcomm
      intro a
      have h1 : [a] ∈ wordFactors 1 (freeWordToList u) ↔ [a] ∈ wordFactors 1 (freeWordToList v) :=
        by rw [(locallyEquiv_iff.mp hloc).2.2]
      simpa [mem_wordFactors_iff, singleton_infix_iff] using h1
    | succ d' =>
      set d := d' + 1
      have hd : 1 ≤ d := Nat.succ_le_succ (Nat.zero_le d')
      by_cases hshort : (freeWordToList u).length < d + 1
      · rw [locallyEquiv_eq_of_lt hloc hshort]
      · push Not at hshort
        have hloc' := locallyEquiv_iff.mp hloc
        have hv_len : d + 1 ≤ (freeWordToList v).length := by
          by_contra hlt
          push Not at hlt
          have hne := wordFactors_nonempty_of_le hshort
          rw [hloc'.2.2, wordFactors_eq_empty_of_lt hlt] at hne
          exact Set.not_nonempty_empty hne
        let s := (freeWordToList u).take d
        let e₁ := (freeWordToList u).drop d
        let e₂ := (freeWordToList v).drop d
        have hs_len : s.length = d := List.length_take_of_le (by omega)
        have hu_eq : freeWordToList u = s ++ e₁ := (List.take_append_drop d _).symm
        have hv_eq : freeWordToList v = s ++ e₂ := by
          have hs_v : s = (freeWordToList v).take d := by
            simpa [s, wordPrefix_eq_take] using hloc'.1
          rw [hs_v]
          exact (List.take_append_drop d _).symm
        have hend : endV s e₁ = endV s e₂ := by
          have he₁_len : e₁.length = (freeWordToList u).length - d := List.length_drop
          have he₂_len : e₂.length = (freeWordToList v).length - d := List.length_drop
          rw [endV, endV, ← hu_eq, ← hv_eq, he₁_len, he₂_len]
          simpa [wordSuffix_eq_drop] using hloc'.2.1
        rw [hu_eq, hv_eq]
        exact evalM_eq_of_same_edges hd (φ ∘ FreeSemigroup.of) hα hβ hs_len hend
          (by rw [← hu_eq, ← hv_eq]; exact hloc'.2.2)

end Completeness

/-- **Trahtman's 1983 Basis Theorem** (Section 2, equations `(1)` and `(2)`): a semigroup `S` is
`k`-testable if and only if `k ≥ 1` and `S` satisfies `α_1, …, α_k` and `β`. -/
theorem isKTestableSemigroup_iff_identities {k : ℕ} {S : Type u} [Semigroup S] :
    IsKTestableSemigroup k S ↔ 1 ≤ k ∧ SatisfiesAlphaAll k S ∧ SatisfiesBeta k S := by
  constructor
  · intro h
    refine ⟨(isKTestableSemigroup_iff.mp h).1,
      satisfiesAlphaAll_iff.mpr fun r hr1 _ => satisfiesAlpha_of_isKTestableSemigroup h hr1,
      satisfiesBeta_of_isKTestableSemigroup h⟩
  · rintro ⟨hk, hα, hβ⟩
    refine isKTestableSemigroup_iff.mpr
      ⟨hk, S, FreeSemigroup.lift id, fun s => ⟨FreeSemigroup.of s, rfl⟩, ?_⟩
    intro u v hloc
    exact map_eq_of_locallyEquiv_of_identities hk hα hβ (FreeSemigroup.lift id) hloc

/-- Any partial DFA whose transition semigroup satisfies `α_1, …, α_k` and `β` (`k ≥ 1`) is
`k`-testable. -/
theorem isKTestableAutomaton_of_identities {α : Type u} {Q : Type v} {k : ℕ}
    {A : PartialDFA α Q} (hk : 1 ≤ k)
    (hα : SatisfiesAlphaAll k (PartialDFA.TransitionSemigroup A))
    (hβ : SatisfiesBeta k (PartialDFA.TransitionSemigroup A)) :
    PartialDFA.IsKTestableAutomaton k A :=
  PartialDFA.isKTestableAutomaton_of_ofWord_loc hk fun _ _ hloc =>
    map_eq_of_locallyEquiv_of_identities hk hα hβ (PartialDFA.TransitionSemigroup.ofWord A) hloc

/-- For a reduced partial DFA `A`, `A` is `k`-testable if and only if its transition semigroup
satisfies `α_1, …, α_k` and `β`. -/
theorem isKTestableAutomaton_iff_identities {α : Type u} {Q : Type v} {k : ℕ}
    {A : PartialDFA α Q} (hred : A.IsReduced) :
    PartialDFA.IsKTestableAutomaton k A ↔
      1 ≤ k ∧ SatisfiesAlphaAll k (PartialDFA.TransitionSemigroup A) ∧
        SatisfiesBeta k (PartialDFA.TransitionSemigroup A) := by
  constructor
  · intro hk
    have hk1 : 1 ≤ k := hk.one_le
    have hloc : ∀ u v : FreeSemigroup α,
        LocallyEquiv k (freeWordToList u) (freeWordToList v) →
          PartialDFA.TransitionSemigroup.ofWord A u = PartialDFA.TransitionSemigroup.ofWord A v :=
      fun _ _ h => PartialDFA.ofWord_eq_of_isKTestableAutomaton hred hk h
    exact ⟨hk1,
      satisfiesAlphaAll_iff.mpr fun r hr1 _ => satisfiesAlpha_of_surj_loc hk1 hr1 _
        PartialDFA.TransitionSemigroup.ofWord_surjective hloc,
      satisfiesBeta_of_surj_loc hk1 _ PartialDFA.TransitionSemigroup.ofWord_surjective hloc⟩
  · rintro ⟨hk, hα, hβ⟩
    exact isKTestableAutomaton_of_identities hk hα hβ

/-- Equivalence between `k`-testability of a reduced partial DFA and `k`-testability of its
transition semigroup (valid across arbitrary universe levels of `α` and `Q`). -/
theorem isKTestableAutomaton_iff_semigroup {α : Type u} {Q : Type v} {k : ℕ}
    {A : PartialDFA α Q} (hred : A.IsReduced) :
    PartialDFA.IsKTestableAutomaton k A ↔
      IsKTestableSemigroup k (PartialDFA.TransitionSemigroup A) :=
  (isKTestableAutomaton_iff_identities hred).trans isKTestableSemigroup_iff_identities.symm

/-- Equivalence between local testability of a reduced partial DFA and local testability of its
transition semigroup. -/
theorem isLocallyTestableAutomaton_iff_semigroup {α : Type u} {Q : Type v}
    {A : PartialDFA α Q} (hred : A.IsReduced) :
    PartialDFA.IsLocallyTestableAutomaton A ↔
      IsLocallyTestableSemigroup (PartialDFA.TransitionSemigroup A) := by
  rw [PartialDFA.isLocallyTestableAutomaton_iff, isLocallyTestableSemigroup_iff]
  constructor <;> rintro ⟨k, hk⟩
  · exact ⟨k, (isKTestableAutomaton_iff_semigroup hred).mp hk⟩
  · exact ⟨k, (isKTestableAutomaton_iff_semigroup hred).mpr hk⟩

end Papers.arxiv_2011_06253
