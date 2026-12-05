module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agnishom Chattopadhyay, Filip Mazowiecki,
   Anca Muscholl, Cristian Riveros, "Pumping lemmas for weighted automata", arXiv:2001.06272,
   https://arxiv.org/abs/2001.06272. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2001_06272.Monoids

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared Polynomial-Ambiguity Machinery (Sections 5 and 6)

This module formalizes the shared lemmas underlying Sections 5 and 6 of `arXiv:2001.06272`
(*Pumping lemmas for weighted automata*):

* `no_nontrivial_cycle_of_polyAmbiguous` (EDA criterion): in a trim polynomially-ambiguous
  weighted automaton, no `𝔹`-idempotent word matrix contains a cycle between two distinct states.
* **Lemma 5.2** (`polymatrix_minPlus`, `lemma:polymatrix`) and its max-plus counterpart
  (`polymatrix_maxPlus`): for any `𝔹`-idempotent word matrix `D = M_y` of a trim PA-WA,
  `D^{b+i}(p, q)` is affine in `i` for `i ≥ 0`, with slope equal to the minimum (resp. maximum)
  self-loop weight `D(r, r)` reachable between `p` and `q`.
* `runAbstractions` (`\overline{\mathrm{Run}}_\mathcal{A}(w)`) and its polynomial size bound
  `card_runAbstractions_le_poly` (`|\overline{\mathrm{Run}}_\mathcal{A}(w)| ≤ P(n)`).
* `exists_selectionSet_covering`: greedy hitting-set / selection-set construction shared by
  Theorems 5.1 and 6.3.
-/

public section

namespace Papers.arxiv_2001_06272

/-! ### Exponential-vs-Polynomial Bounds and Greedy Selection Sets -/

section Combinatorics

private theorem exists_pow_two_gt_mul_pow :
    ∀ (d C : ℕ), ∃ t₀ : ℕ, ∀ t ≥ t₀, C * (t + 1) ^ d < 2 ^ t := by
  intro d
  induction d with
  | zero =>
    intro C
    refine ⟨C, fun t ht ↦ ?_⟩
    simpa using lt_of_le_of_lt ht Nat.lt_two_pow_self
  | succ d ih =>
    intro C
    obtain ⟨t₁, ht₁⟩ := ih (C * 2 ^ (d + 1))
    refine ⟨2 * t₁ + 2, fun t ht ↦ ?_⟩
    let u := t / 2
    have hu_ge : t₁ ≤ u := by omega
    have h2u_le : 2 * u ≤ t := Nat.mul_div_le t 2
    have ht_le : t + 1 ≤ 2 * (u + 1) := by omega
    have hu_pow : u + 1 ≤ 2 ^ u := Nat.succ_le_of_lt Nat.lt_two_pow_self
    have hih := ht₁ u hu_ge
    calc
      C * (t + 1) ^ (d + 1)
          ≤ C * (2 * (u + 1)) ^ (d + 1) :=
            Nat.mul_le_mul_left C (Nat.pow_le_pow_left ht_le _)
      _ = C * 2 ^ (d + 1) * (u + 1) ^ d * (u + 1) := by
            rw [mul_pow, pow_succ]; ring
      _ ≤ C * 2 ^ (d + 1) * (u + 1) ^ d * 2 ^ u :=
            Nat.mul_le_mul_left _ hu_pow
      _ < 2 ^ u * 2 ^ u :=
            Nat.mul_lt_mul_of_pos_right hih (Nat.two_pow_pos u)
      _ = 2 ^ (2 * u) := by rw [← pow_add, two_mul]
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) h2u_le

private theorem poly_eval_le_const_mul_pow (P : Polynomial ℕ) (x : ℕ) :
    P.eval x ≤ (∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i) * (x + 1) ^ P.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi_le : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hx_pow : x ^ i ≤ (x + 1) ^ P.natDegree :=
    le_trans (Nat.pow_le_pow_left (Nat.le_succ x) i)
      (Nat.pow_le_pow_right (Nat.succ_pos x) hi_le)
  exact Nat.mul_le_mul_left (P.coeff i) hx_pow

private theorem exists_pow_two_gt_poly_linear (P : Polynomial ℕ) (a b : ℕ) :
    ∃ k : ℕ, P.eval (a * k + b) < 2 ^ k := by
  let C := ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i
  let d := P.natDegree
  obtain ⟨t₀, ht₀⟩ := exists_pow_two_gt_mul_pow d (C * (a + b + 1) ^ d)
  refine ⟨t₀, ?_⟩
  have h1 := poly_eval_le_const_mul_pow P (a * t₀ + b)
  have h2 : a * t₀ + b + 1 ≤ (a + b + 1) * (t₀ + 1) := by nlinarith
  have h3 : (a * t₀ + b + 1) ^ d ≤ (a + b + 1) ^ d * (t₀ + 1) ^ d := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left h2 d
  calc
    P.eval (a * t₀ + b)
        ≤ C * (a * t₀ + b + 1) ^ d := h1
    _ ≤ C * ((a + b + 1) ^ d * (t₀ + 1) ^ d) := Nat.mul_le_mul_left C h3
    _ = C * (a + b + 1) ^ d * (t₀ + 1) ^ d := by ring
    _ < 2 ^ t₀ := ht₀ t₀ le_rfl

private theorem bernoulli_mul_pow (a k : ℕ) :
    a * (a + 1) ^ k ≥ (a + k) * a ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      a * (a + 1) ^ (k + 1) = a * (a + 1) ^ k * (a + 1) := by rw [pow_succ]; ring
      _ ≥ (a + k) * a ^ k * (a + 1) := Nat.mul_le_mul_right (a + 1) ih
      _ = (a + k) * a ^ (k + 1) + (a + k) * a ^ k := by rw [pow_succ]; ring
      _ ≥ (a + k) * a ^ (k + 1) + a * a ^ k :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right a k)) _
      _ = (a + (k + 1)) * a ^ (k + 1) := by rw [pow_succ]; ring

private theorem succ_pow_ge_two_mul_pow {a : ℕ} (ha : 1 ≤ a) :
    2 * a ^ a ≤ (a + 1) ^ a := by
  have h := bernoulli_mul_pow a a
  have h2 : a * (2 * a ^ a) ≤ a * (a + 1) ^ a := by
    calc
      a * (2 * a ^ a) = (a + a) * a ^ a := by ring
      _ ≤ a * (a + 1) ^ a := h
  exact Nat.le_of_mul_le_mul_left h2 (by omega)

/-- Given a polynomial `P`, there exists `φ : ℕ → ℕ` such that for all `L ≥ 2` and `m ≥ φ L`,
`L ^ m > (L - 1) ^ m * P.eval (L * m)`. -/
theorem exists_phi_for_poly (P : Polynomial ℕ) :
    ∃ φ : ℕ → ℕ, ∀ L ≥ 2, ∀ m ≥ φ L, (L - 1) ^ m * P.eval (L * m) < L ^ m := by
  classical
  have hex : ∀ L : ℕ, ∃ m₀ : ℕ, 2 ≤ L → ∀ m ≥ m₀, (L - 1) ^ m * P.eval (L * m) < L ^ m := by
    intro L
    by_cases hL : 2 ≤ L
    · let a := L - 1
      have ha : 1 ≤ a := by omega
      have hLa : a + 1 = L := by omega
      let C := ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i
      let d := P.natDegree
      obtain ⟨t₀, ht₀⟩ := exists_pow_two_gt_mul_pow d (C * (2 * L * a) ^ d)
      refine ⟨a * t₀, fun _ m hm ↦ ?_⟩
      let t := m / a
      let rem := m % a
      have hm_eq : m = a * t + rem := (Nat.div_add_mod m a).symm
      have ht_ge : t₀ ≤ t := by
        have := Nat.div_le_div_right (c := a) hm
        rwa [Nat.mul_div_cancel_left t₀ (by omega)] at this
      have hrem_lt : rem < a := Nat.mod_lt m (by omega)
      have hpow_ge : 2 ^ t * a ^ m ≤ L ^ m := by
        have hstep : 2 * a ^ a ≤ L ^ a := hLa ▸ succ_pow_ge_two_mul_pow ha
        have hpow_t : 2 ^ t * a ^ (a * t) ≤ L ^ (a * t) := by
          calc
            2 ^ t * a ^ (a * t) = (2 * a ^ a) ^ t := by rw [mul_pow, pow_mul]
            _ ≤ (L ^ a) ^ t := Nat.pow_le_pow_left hstep t
            _ = L ^ (a * t) := (pow_mul L a t).symm
        have hrem_le : a ^ rem ≤ L ^ rem := Nat.pow_le_pow_left (by omega) rem
        calc
          2 ^ t * a ^ m = 2 ^ t * a ^ (a * t) * a ^ rem := by
            rw [hm_eq, pow_add]; ring
          _ ≤ L ^ (a * t) * L ^ rem := Nat.mul_le_mul hpow_t hrem_le
          _ = L ^ m := by rw [hm_eq, pow_add]
      have hLm_le : L * m + 1 ≤ 2 * L * a * (t + 1) := by
        have hm_le : m ≤ a * (t + 1) := by nlinarith
        have h1 : L * m + 1 ≤ L * (a * (t + 1)) + L * (a * (t + 1)) := by nlinarith
        linarith
      have hP_lt : P.eval (L * m) < 2 ^ t := by
        calc
          P.eval (L * m) ≤ C * (L * m + 1) ^ d := poly_eval_le_const_mul_pow P (L * m)
          _ ≤ C * (2 * L * a * (t + 1)) ^ d :=
                Nat.mul_le_mul_left C (Nat.pow_le_pow_left hLm_le d)
          _ = C * (2 * L * a) ^ d * (t + 1) ^ d := by rw [mul_pow]; ring
          _ < 2 ^ t := ht₀ t ht_ge
      have ha_pos : 0 < a ^ m := Nat.pow_pos (by omega)
      calc
        a ^ m * P.eval (L * m) < a ^ m * 2 ^ t := Nat.mul_lt_mul_of_pos_left hP_lt ha_pos
        _ = 2 ^ t * a ^ m := mul_comm _ _
        _ ≤ L ^ m := hpow_ge
    · exact ⟨0, fun h ↦ absurd h hL⟩
  choose φ hφ using hex
  exact ⟨φ, fun L hL m hm ↦ hφ L hL m hm⟩

/-- **Shared Greedy Selection-Set Lemma (Sections 5 and 6)**: Given a partition `S₁, …, Sₘ` of
`Fin n` with max block size `L = maxBlockSize S ≥ 2`, a finite universe `U` of size
`|U| ≤ P.eval n`, and subsets `R k ⊆ U` such that `⋃_{k ∈ S_j} R k = U` for every `j : Fin m`,
if `(L - 1) ^ m * P.eval (L * m) < L ^ m` then there exists a selection set `T` for `S` whose
union covers `U`. -/
theorem exists_selectionSet_covering {U : Type*} {n m : ℕ}
    (S : Fin m → Finset (Fin n)) (hPart : IsPartition n m S)
    (P : Polynomial ℕ) (Uset : Finset U) (hUcard : Uset.card ≤ P.eval n)
    (R : Fin n → Finset U) (hcov : ∀ j : Fin m, ∀ u ∈ Uset, ∃ k ∈ S j, u ∈ R k)
    (hL2 : 2 ≤ maxBlockSize S)
    (hbound : (maxBlockSize S - 1) ^ m * P.eval (maxBlockSize S * m) < maxBlockSize S ^ m) :
    ∃ T : Finset (Fin n), IsSelectionSet S T ∧ ∀ u ∈ Uset, ∃ k ∈ T, u ∈ R k := by
  classical
  let L := maxBlockSize S
  obtain ⟨hSne, hSdisj, hSunion⟩ := (isPartition_iff n m S).mp hPart
  have hS_le_L : ∀ j : Fin m, (S j).card ≤ L := fun j ↦ by
    rw [show L = Finset.univ.sup (fun i ↦ (S i).card) from maxBlockSize_eq S]
    exact Finset.le_sup (f := fun i ↦ (S i).card) (Finset.mem_univ j)
  have hn_le_Lm : n ≤ L * m := by
    have hcard : n = (Finset.univ : Finset (Fin n)).card := by simp
    rw [hcard, ← hSunion, Finset.card_biUnion (fun i _ j _ hij ↦ hSdisj hij)]
    calc
      ∑ j : Fin m, (S j).card ≤ ∑ _j : Fin m, L := Finset.sum_le_sum fun j _ ↦ hS_le_L j
      _ = m * L := by simp
      _ = L * m := mul_comm m L
  have hP_mono : P.eval n ≤ P.eval (L * m) := by
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
    exact Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn_le_Lm i)
  have hstep : ∀ (j : Fin m) (G : Finset U), G ⊆ Uset →
      ∃ k ∈ S j, L * (G \ R k).card ≤ (L - 1) * G.card := by
    intro j G hGsub
    have hsum_ge : G.card ≤ ∑ k ∈ S j, (G ∩ R k).card := by
      have hsub : G ⊆ (S j).biUnion (fun k ↦ G ∩ R k) := by
        intro u hu
        obtain ⟨k, hkS, huR⟩ := hcov j u (hGsub hu)
        exact Finset.mem_biUnion.mpr ⟨k, hkS, Finset.mem_inter.mpr ⟨hu, huR⟩⟩
      exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    have hex_k : ∃ k ∈ S j, G.card ≤ (S j).card * (G ∩ R k).card := by
      by_contra hall
      push Not at hall
      have hlt : ∑ k ∈ S j, (S j).card * (G ∩ R k).card < ∑ _k ∈ S j, G.card :=
        Finset.sum_lt_sum_of_nonempty (hSne j) hall
      rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hlt
      have hle : (S j).card * G.card ≤ (S j).card * ∑ k ∈ S j, (G ∩ R k).card :=
        Nat.mul_le_mul_left _ hsum_ge
      omega
    obtain ⟨k, hkS, hk_ge⟩ := hex_k
    refine ⟨k, hkS, ?_⟩
    have hsplit : (G ∩ R k).card + (G \ R k).card = G.card :=
      Finset.card_inter_add_card_sdiff G (R k)
    have hcard_le : (S j).card ≤ L := hS_le_L j
    have hk_le_L : G.card ≤ L * (G ∩ R k).card :=
      le_trans hk_ge (Nat.mul_le_mul_right _ hcard_le)
    have h1 : L * (G ∩ R k).card + L * (G \ R k).card = L * G.card := by
      rw [← mul_add, hsplit]
    have h2 : (L - 1) * G.card + G.card = L * G.card := by
      have hL1 : 1 ≤ L := by omega
      have hsub := Nat.sub_add_cancel hL1
      calc
        (L - 1) * G.card + G.card = (L - 1 + 1) * G.card := by ring
        _ = L * G.card := by rw [hsub]
    nlinarith
  have hbuild : ∀ (r : ℕ) (hr : r ≤ m),
      ∃ pick : Fin r → Fin n,
        (∀ i : Fin r, pick i ∈ S ⟨i.1, by omega⟩) ∧
        L ^ r * (Uset \ Finset.univ.biUnion (fun i : Fin r ↦ R (pick i))).card ≤
          (L - 1) ^ r * Uset.card := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_⟩
      simp
    | succ r ih =>
      intro hr
      obtain ⟨pick0, hpick0_mem, hpick0_card⟩ := ih (by omega)
      let G := Uset \ Finset.univ.biUnion (fun i : Fin r ↦ R (pick0 i))
      have hGsub : G ⊆ Uset := Finset.sdiff_subset
      obtain ⟨kr, hkrS, hkr_le⟩ := hstep ⟨r, hr⟩ G hGsub
      let pick : Fin (r + 1) → Fin n := Fin.snoc pick0 kr
      refine ⟨pick, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simpa [pick] using hkrS
        · intro j
          simpa [pick] using hpick0_mem j
      · have hsdiff : Uset \ Finset.univ.biUnion (fun i : Fin (r + 1) ↦ R (pick i)) = G \ R kr := by
          ext u
          simp only [G, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and,
            not_exists]
          constructor
          · rintro ⟨huU, hall⟩
            refine ⟨⟨huU, fun j ↦ ?_⟩, ?_⟩
            · simpa [pick] using hall j.castSucc
            · simpa [pick] using hall (Fin.last r)
          · rintro ⟨⟨huU, hall0⟩, hukr⟩
            refine ⟨huU, fun i ↦ ?_⟩
            refine Fin.lastCases ?_ ?_ i
            · simpa [pick] using hukr
            · intro j; simpa [pick] using hall0 j
        rw [hsdiff, pow_succ, pow_succ]
        calc
          L ^ r * L * (G \ R kr).card = L ^ r * (L * (G \ R kr).card) := by ring
          _ ≤ L ^ r * ((L - 1) * G.card) := Nat.mul_le_mul_left _ hkr_le
          _ = (L - 1) * (L ^ r * G.card) := by ring
          _ ≤ (L - 1) * ((L - 1) ^ r * Uset.card) := Nat.mul_le_mul_left _ hpick0_card
          _ = (L - 1) ^ r * (L - 1) * Uset.card := by ring
  obtain ⟨pick, hpick_mem, hpick_card⟩ := hbuild m le_rfl
  let T : Finset (Fin n) := Finset.univ.image pick
  refine ⟨T, ?_, ?_⟩
  · rw [isSelectionSet_iff]
    intro j
    have hEq : T ∩ S j = {pick j} := by
      ext x
      simp only [T, Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨i, rfl⟩, hxSj⟩
        by_contra hne
        have hij : i ≠ j := fun h ↦ hne (congrArg pick h)
        exact Finset.disjoint_left.mp (hSdisj hij) (hpick_mem i) hxSj
      · rintro rfl
        exact ⟨⟨j, rfl⟩, hpick_mem j⟩
    rw [hEq, Finset.card_singleton]
  · have hrem_zero : (Uset \ Finset.univ.biUnion (fun i : Fin m ↦ R (pick i))).card = 0 := by
      by_contra hne
      have hpos : 1 ≤ (Uset \ Finset.univ.biUnion (fun i : Fin m ↦ R (pick i))).card := by omega
      have h1 : L ^ m ≤ L ^ m * (Uset \ Finset.univ.biUnion (fun i : Fin m ↦ R (pick i))).card :=
        Nat.le_mul_of_pos_right _ hpos
      have h2 : (L - 1) ^ m * Uset.card ≤ (L - 1) ^ m * P.eval (L * m) :=
        Nat.mul_le_mul_left _ (le_trans hUcard hP_mono)
      have h3 : L ^ m ≤ (L - 1) ^ m * P.eval (L * m) := le_trans h1 (le_trans hpick_card h2)
      exact absurd h3 (not_le.mpr hbound)
    intro u huU
    by_contra hnot
    push Not at hnot
    have hmem : u ∈ Uset \ Finset.univ.biUnion (fun i : Fin m ↦ R (pick i)) := by
      simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
      exact ⟨huU, fun i ↦ hnot (pick i) (Finset.mem_image_of_mem pick (Finset.mem_univ i))⟩
    have hpos : 0 < (Uset \ Finset.univ.biUnion (fun i : Fin m ↦ R (pick i))).card :=
      Finset.card_pos.mpr ⟨u, hmem⟩
    omega

end Combinatorics

/-! ### EDA Criterion for Trim Polynomially-Ambiguous Weighted Automata -/

section EDACriterion

variable {α S : Type*}

/-- **EDA Criterion (Section 5, proof of `lemma:polymatrix`)**: In any trim polynomially-ambiguous
weighted automaton, if a word `y` admits paths `r → s`, `s → r`, `r → r`, and `s → s`, then
`r = s`. -/
theorem no_nontrivial_cycle_of_polyAmbiguous [Zero S] {n : ℕ}
    (A : WeightedAutomaton (Fin n) α S) (hTrim : A.IsTrim) (hPA : A.IsPolynomiallyAmbiguous)
    {y : List α} {r s : Fin n}
    (hrs : A.HasPath y r s) (hsr : A.HasPath y s r)
    (hrr : A.HasPath y r r) (_hss : A.HasPath y s s) : r = s := by
  classical
  by_contra hne
  obtain ⟨P, hP⟩ := (WeightedAutomaton.isPolynomiallyAmbiguous_iff A).mp hPA
  obtain ⟨u, p₀, hp₀, hpu⟩ := (WeightedAutomaton.isAccessible_iff A r).mp
    ((WeightedAutomaton.isTrim_iff A).mp hTrim r).1
  obtain ⟨v, q₀, hqv, hq₀⟩ := (WeightedAutomaton.isCoaccessible_iff A r).mp
    ((WeightedAutomaton.isTrim_iff A).mp hTrim r).2
  obtain ⟨ρu, hρu0, hρul, hρuP⟩ := (WeightedAutomaton.hasPath_iff A u p₀ r).mp hpu
  obtain ⟨ρv, hρv0, hρvl, hρvP⟩ := (WeightedAutomaton.hasPath_iff A v r q₀).mp hqv
  obtain ⟨πrr, hπrr0, hπrrl, hπrrP⟩ := (WeightedAutomaton.hasPath_iff A y r r).mp hrr
  obtain ⟨πrs, hπrs0, hπrsl, hπrsP⟩ := (WeightedAutomaton.hasPath_iff A y r s).mp hrs
  obtain ⟨πsr, hπsr0, hπsrl, hπsrP⟩ := (WeightedAutomaton.hasPath_iff A y s r).mp hsr
  have hρuP' := (WeightedAutomaton.isPath_iff A u ρu).mp hρuP
  have hρvP' := (WeightedAutomaton.isPath_iff A v ρv).mp hρvP
  have hπrrP' := (WeightedAutomaton.isPath_iff A y πrr).mp hπrrP
  have hπrsP' := (WeightedAutomaton.isPath_iff A y πrs).mp hπrsP
  have hπsrP' := (WeightedAutomaton.isPath_iff A y πsr).mp hπsrP
  -- First, note `y ≠ []`, otherwise `r = s`.
  have hy_pos : 0 < y.length := by
    by_contra h0
    have hyl : y.length = 0 := by omega
    have h0eq : (0 : Fin (y.length + 1)) = Fin.last y.length := by ext; simp [hyl]
    have hrs_eq : r = s := by rw [← hπrs0, h0eq, hπrsl]
    exact hne hrs_eq
  let L := y.length
  let yy := y ++ y
  have hyy_len : yy.length = 2 * L := by simp [yy, L, two_mul]
  -- Two distinct paths on `y ++ y` from `r` to `r`: `seg false` visits `r` at midpoint `L`,
  -- `seg true` visits `s` at midpoint `L`.
  let seg : Bool → Fin (2 * L + 1) → Fin n := fun b i ↦
    if b then
      if h : i.1 ≤ L then πrs ⟨i.1, Nat.lt_succ_of_le h⟩
      else πsr ⟨i.1 - L, by omega⟩
    else
      if h : i.1 ≤ L then πrr ⟨i.1, Nat.lt_succ_of_le h⟩
      else πrr ⟨i.1 - L, by omega⟩
  have hseg_0 : ∀ b, seg b 0 = r := fun b ↦ by
    cases b <;> simp [seg, hπrs0, hπrr0]
  have hseg_last : ∀ b, seg b (Fin.last (2 * L)) = r := fun b ↦ by
    cases b
    · simp only [seg, Bool.false_eq_true, ↓reduceIte, Fin.val_last]
      have hn : ¬ (2 * L ≤ L) := by omega
      simp only [hn, ↓reduceDIte]
      have hidx : (⟨2 * L - L, by omega⟩ : Fin (y.length + 1)) = Fin.last y.length := by
        ext; simp [L]; omega
      rw [hidx, hπrrl]
    · simp only [seg, ↓reduceIte, Fin.val_last]
      have hn : ¬ (2 * L ≤ L) := by omega
      simp only [hn, ↓reduceDIte]
      have hidx : (⟨2 * L - L, by omega⟩ : Fin (y.length + 1)) = Fin.last y.length := by
        ext; simp [L]; omega
      rw [hidx, hπsrl]
  have hseg_mid : ∀ b, seg b ⟨L, by omega⟩ = if b then s else r := fun b ↦ by
    cases b
    · simp only [seg, Bool.false_eq_true, ↓reduceIte, le_rfl, ↓reduceDIte]
      exact hπrrl
    · simp only [seg, ↓reduceIte, le_rfl, ↓reduceDIte]
      exact hπrsl
  have hseg_step : ∀ (b : Bool) (t : Fin (2 * L)),
      A.trans (yy.get ⟨t.1, by omega⟩) (seg b t.castSucc) (seg b t.succ) ≠ 0 := by
    intro b t
    by_cases hlt : t.1 < L
    · have hget : yy.get ⟨t.1, by omega⟩ = y.get ⟨t.1, hlt⟩ := by
        simp [yy, List.getElem_append_left hlt]
      rw [hget]
      have h1 : t.castSucc.1 ≤ L := by simp; omega
      have h2 : t.succ.1 ≤ L := by simp; omega
      cases b
      · simp only [seg, Bool.false_eq_true, ↓reduceIte, h1, h2, ↓reduceDIte]
        exact hπrrP' ⟨t.1, hlt⟩
      · simp only [seg, ↓reduceIte, h1, h2, ↓reduceDIte]
        exact hπrsP' ⟨t.1, hlt⟩
    · have hge : L ≤ t.1 := by omega
      have hsub : t.1 - L < y.length := by omega
      have hget : yy.get ⟨t.1, by omega⟩ = y.get ⟨t.1 - L, hsub⟩ := by
        simp [yy, L, List.getElem_append_right hge]
      rw [hget]
      have h2 : ¬ t.succ.1 ≤ L := by simp; omega
      by_cases heq : t.1 = L
      · have h1 : t.castSucc.1 ≤ L := by simp; omega
        have hzero : (⟨t.1 - L, hsub⟩ : Fin y.length) = ⟨0, hy_pos⟩ := by ext; simp [heq]
        have hidx1 : (⟨t.succ.1 - L, by omega⟩ : Fin (y.length + 1)) =
            (⟨0, hy_pos⟩ : Fin y.length).succ := by ext; simp [heq]
        cases b
        · simp only [seg, Bool.false_eq_true, ↓reduceIte, h1, h2, ↓reduceDIte]
          have hidx0 : (⟨t.castSucc.1, Nat.lt_succ_of_le h1⟩ : Fin (y.length + 1)) =
              Fin.last y.length := by ext; simp [heq, L]
          rw [hidx0, hπrrl, ← hπrr0, hzero, hidx1]
          exact hπrrP' ⟨0, hy_pos⟩
        · simp only [seg, ↓reduceIte, h1, h2, ↓reduceDIte]
          have hidx0 : (⟨t.castSucc.1, Nat.lt_succ_of_le h1⟩ : Fin (y.length + 1)) =
              Fin.last y.length := by ext; simp [heq, L]
          rw [hidx0, hπrsl, ← hπsr0, hzero, hidx1]
          exact hπsrP' ⟨0, hy_pos⟩
      · have h1 : ¬ t.castSucc.1 ≤ L := by simp; omega
        have hidx0 : (⟨t.castSucc.1 - L, by omega⟩ : Fin (y.length + 1)) =
            (⟨t.1 - L, hsub⟩ : Fin y.length).castSucc := by ext; simp
        have hidx1 : (⟨t.succ.1 - L, by omega⟩ : Fin (y.length + 1)) =
            (⟨t.1 - L, hsub⟩ : Fin y.length).succ := by ext; simp; omega
        cases b
        · simp only [seg, Bool.false_eq_true, ↓reduceIte, h1, h2, ↓reduceDIte]
          rw [hidx0, hidx1]; exact hπrrP' ⟨t.1 - L, hsub⟩
        · simp only [seg, ↓reduceIte, h1, h2, ↓reduceDIte]
          rw [hidx0, hidx1]; exact hπsrP' ⟨t.1 - L, hsub⟩
  -- For any `k`, build `2^k` distinct accepting runs on `w k = u ++ wordPow yy k ++ v`.
  have hpow_le : ∀ k : ℕ, 2 ^ k ≤ P.eval (2 * L * k + (u.length + v.length)) := by
    intro k
    let wk := u ++ wordPow yy k ++ v
    have hwk_len : wk.length = u.length + k * (2 * L) + v.length := by
      simp [wk, hyy_len, Nat.add_assoc]
    have hget_wordPow : ∀ (m : ℕ) (idx : ℕ) (h : idx < m * (2 * L)),
        (wordPow yy m).get ⟨idx, by simp [hyy_len, h]⟩ =
          yy.get ⟨idx % (2 * L), by rw [hyy_len]; exact Nat.mod_lt _ (by omega)⟩ := by
      intro m
      induction m with
      | zero => intro idx h; omega
      | succ m ih =>
        intro idx h
        by_cases hlt : idx < 2 * L
        · have hlt' : idx < yy.length := by omega
          simp only [List.get_eq_getElem, wordPow_succ, List.getElem_append_left hlt',
            Nat.mod_eq_of_lt hlt]
        · have hge : yy.length ≤ idx := by omega
          have hsub : idx - 2 * L < m * (2 * L) := by
            rw [Nat.succ_mul] at h; omega
          have hmod : (idx - 2 * L) % (2 * L) = idx % (2 * L) := by
            have := Nat.add_mod_right (idx - 2 * L) (2 * L)
            rw [Nat.sub_add_cancel (by omega)] at this
            exact this.symm
          have h1 := ih (idx - 2 * L) hsub
          simp only [List.get_eq_getElem, wordPow_succ, List.getElem_append_right hge, hyy_len]
          simpa only [List.get_eq_getElem, hmod] using h1
    let mkRun : (Fin k → Bool) → Fin (wk.length + 1) → Fin n := fun bits i ↦
      if h1 : i.1 ≤ u.length then
        ρu ⟨i.1, Nat.lt_succ_of_le h1⟩
      else if h2 : i.1 ≤ u.length + k * (2 * L) then
        let off := i.1 - u.length
        if h3 : off < k * (2 * L) then
          seg (bits ⟨off / (2 * L), Nat.div_lt_of_lt_mul (by linarith)⟩)
            ⟨off % (2 * L), Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))⟩
        else r
      else
        ρv ⟨i.1 - (u.length + k * (2 * L)), by omega⟩
    have hmk_inj : Function.Injective mkRun := by
      intro b₁ b₂ heq
      funext j
      have hpos : u.length + j.1 * (2 * L) + L < wk.length + 1 := by
        have : j.1 * (2 * L) + 2 * L ≤ k * (2 * L) := by
          have := Nat.mul_le_mul_right (2 * L) (Nat.succ_le_of_lt j.2)
          rwa [Nat.succ_mul] at this
        omega
      have hi := congrFun heq ⟨u.length + j.1 * (2 * L) + L, hpos⟩
      have h1 : ¬ (u.length + j.1 * (2 * L) + L ≤ u.length) := by omega
      have h2 : u.length + j.1 * (2 * L) + L ≤ u.length + k * (2 * L) := by
        have := Nat.mul_le_mul_right (2 * L) (Nat.succ_le_of_lt j.2)
        rw [Nat.succ_mul] at this; omega
      have h3 : u.length + j.1 * (2 * L) + L - u.length < k * (2 * L) := by
        have := Nat.mul_le_mul_right (2 * L) (Nat.succ_le_of_lt j.2)
        rw [Nat.succ_mul] at this; omega
      have hoff : u.length + j.1 * (2 * L) + L - u.length = j.1 * (2 * L) + L := by omega
      have hdiv : (j.1 * (2 * L) + L) / (2 * L) = j.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
      have hmod : (j.1 * (2 * L) + L) % (2 * L) = L := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      simp only [mkRun, h1, h2, h3, ↓reduceDIte] at hi
      have hfin1 : (⟨(u.length + j.1 * (2 * L) + L - u.length) / (2 * L),
          Nat.div_lt_of_lt_mul (by linarith)⟩ : Fin k) = j := by
        apply Fin.ext; dsimp only; rw [hoff, hdiv]
      have hfin2 : (⟨(u.length + j.1 * (2 * L) + L - u.length) % (2 * L),
          Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))⟩ : Fin (2 * L + 1)) = ⟨L, by omega⟩ := by
        apply Fin.ext; dsimp only; rw [hoff, hmod]
      rw [hfin1, hfin2, hseg_mid, hseg_mid] at hi
      cases hb1 : b₁ j <;> cases hb2 : b₂ j <;>
        simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at hi <;>
        first | rfl | exact absurd hi hne | exact absurd hi.symm hne
    have hmk_acc : ∀ bits, mkRun bits ∈ A.acceptingRuns wk := by
      intro bits
      rw [WeightedAutomaton.mem_acceptingRuns, WeightedAutomaton.isAcceptingRun_iff,
        WeightedAutomaton.isPath_iff]
      refine ⟨?_, ?_, ?_⟩
      · have h0 : mkRun bits 0 = p₀ := by
          simp only [mkRun, Fin.val_zero, Nat.zero_le, ↓reduceDIte]
          exact hρu0
        rwa [h0]
      · intro i
        by_cases hlt1 : i.1 < u.length
        · have hget : wk.get i = u.get ⟨i.1, hlt1⟩ := by
            simp only [wk, List.get_eq_getElem, List.append_assoc,
              List.getElem_append_left hlt1]
          have hc1 : i.castSucc.1 ≤ u.length := by simp; omega
          have hs1 : i.succ.1 ≤ u.length := by simp; omega
          rw [hget]
          simp only [mkRun, hc1, hs1, ↓reduceDIte]
          exact hρuP' ⟨i.1, hlt1⟩
        · by_cases hlt2 : i.1 < u.length + k * (2 * L)
          · have hge1 : u.length ≤ i.1 := by omega
            have hoff_lt : i.1 - u.length < k * (2 * L) := by omega
            have hget : wk.get i = yy.get ⟨(i.1 - u.length) % (2 * L),
                by rw [hyy_len]; exact Nat.mod_lt _ (by omega)⟩ := by
              have h1 : i.1 < (u ++ wordPow yy k).length := by simp [hyy_len]; omega
              simp only [wk, List.get_eq_getElem, List.getElem_append_left h1,
                List.getElem_append_right hge1]
              simpa only [List.get_eq_getElem] using hget_wordPow k (i.1 - u.length) hoff_lt
            rw [hget]
            let off := i.1 - u.length
            let blk : Fin k := ⟨off / (2 * L), Nat.div_lt_of_lt_mul (by linarith)⟩
            let pos : Fin (2 * L) := ⟨off % (2 * L), Nat.mod_lt _ (by omega)⟩
            have hleft : mkRun bits i.castSucc = seg (bits blk) pos.castSucc := by
              by_cases heq1 : i.1 = u.length
              · have hc1 : i.castSucc.1 ≤ u.length := by simp; omega
                simp only [mkRun, hc1, ↓reduceDIte]
                have hidxu : (⟨i.castSucc.1, Nat.lt_succ_of_le hc1⟩ : Fin (u.length + 1)) =
                    Fin.last u.length := by ext; simp [heq1]
                have hpos0 : pos.castSucc = 0 := by ext; simp [pos, off, heq1]
                rw [hidxu, hρul, hpos0, hseg_0]
              · have hc1 : ¬ i.castSucc.1 ≤ u.length := by simp; omega
                have hc2 : i.castSucc.1 ≤ u.length + k * (2 * L) := by simp; omega
                have hc3 : i.castSucc.1 - u.length < k * (2 * L) := by simp; omega
                simp only [mkRun, hc1, hc2, hc3, ↓reduceDIte]
                rfl
            have hright : mkRun bits i.succ = seg (bits blk) pos.succ := by
              have hs1 : ¬ i.succ.1 ≤ u.length := by simp; omega
              have hs2 : i.succ.1 ≤ u.length + k * (2 * L) := by simp; omega
              simp only [mkRun, hs1, hs2, ↓reduceDIte]
              by_cases hend : off % (2 * L) + 1 = 2 * L
              · have hpos_last : pos.succ = Fin.last (2 * L) := by ext; simp [pos, hend]
                rw [hpos_last, hseg_last]
                by_cases hlast_blk : i.succ.1 - u.length < k * (2 * L)
                · simp only [hlast_blk, ↓reduceDIte]
                  have hmod0 : (i.succ.1 - u.length) % (2 * L) = 0 := by
                    have hsucc_eq : i.succ.1 - u.length = off + 1 := by simp [off]; omega
                    rw [hsucc_eq, Nat.add_mod,
                      show 1 % (2 * L) = 1 from Nat.mod_eq_of_lt (by omega),
                      hend, Nat.mod_self]
                  have hidx0 : (⟨(i.succ.1 - u.length) % (2 * L),
                      Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))⟩ : Fin (2 * L + 1)) = 0 := by
                    ext; exact hmod0
                  rw [hidx0, hseg_0]
                · simp only [hlast_blk, ↓reduceDIte]
              · have hmod_lt : off % (2 * L) + 1 < 2 * L := by
                  have := Nat.mod_lt off (show 0 < 2 * L by omega); omega
                have hsucc_eq : i.succ.1 - u.length = off + 1 := by simp [off]; omega
                have h3 : i.succ.1 - u.length < k * (2 * L) := by
                  have hdiv_lt : off / (2 * L) < k := Nat.div_lt_of_lt_mul (by linarith)
                  have hdm := Nat.div_add_mod off (2 * L)
                  have h1 : (off / (2 * L) + 1) * (2 * L) ≤ k * (2 * L) :=
                    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hdiv_lt)
                  rw [Nat.succ_mul] at h1
                  nlinarith
                simp only [h3, ↓reduceDIte]
                have hdiv_eq : (off + 1) / (2 * L) = off / (2 * L) := by
                  have hdm := Nat.div_add_mod off (2 * L)
                  have h1 : off + 1 = 2 * L * (off / (2 * L)) + (off % (2 * L) + 1) := by omega
                  rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hmod_lt, add_zero]
                have hmod_eq : (off + 1) % (2 * L) = off % (2 * L) + 1 := by
                  have hdm := Nat.div_add_mod off (2 * L)
                  have h1 : off + 1 = 2 * L * (off / (2 * L)) + (off % (2 * L) + 1) := by omega
                  rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod_lt]
                have hblk_eq : (⟨(i.succ.1 - u.length) / (2 * L),
                    Nat.div_lt_of_lt_mul (by linarith)⟩ : Fin k) = blk := by
                  apply Fin.ext; dsimp only; rw [hsucc_eq, hdiv_eq]
                have hpos_eq : (⟨(i.succ.1 - u.length) % (2 * L),
                    Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))⟩ : Fin (2 * L + 1)) = pos.succ := by
                  apply Fin.ext; dsimp only [pos]; rw [hsucc_eq, hmod_eq]; simp
                rw [hblk_eq, hpos_eq]
            rw [hleft, hright]
            exact hseg_step (bits blk) pos
          · have hge2 : u.length + k * (2 * L) ≤ i.1 := by omega
            have hv_idx : i.1 - (u.length + k * (2 * L)) < v.length := by omega
            have hget : wk.get i = v.get ⟨i.1 - (u.length + k * (2 * L)), hv_idx⟩ := by
              have hlen1 : (u ++ wordPow yy k).length = u.length + k * (2 * L) := by simp [hyy_len]
              simp only [wk, List.get_eq_getElem, List.getElem_append_right (hlen1 ▸ hge2), hlen1]
            rw [hget]
            have hright : mkRun bits i.succ =
                ρv (⟨i.1 - (u.length + k * (2 * L)), hv_idx⟩ : Fin v.length).succ := by
              have hs1 : ¬ i.succ.1 ≤ u.length := by simp; omega
              have hs2 : ¬ i.succ.1 ≤ u.length + k * (2 * L) := by simp; omega
              simp only [mkRun, hs1, hs2, ↓reduceDIte]
              congr 1; ext; simp; omega
            have hleft : mkRun bits i.castSucc =
                ρv (⟨i.1 - (u.length + k * (2 * L)), hv_idx⟩ : Fin v.length).castSucc := by
              by_cases heq2 : i.1 = u.length + k * (2 * L)
              · have h0v :
                    (⟨i.1 - (u.length + k * (2 * L)), hv_idx⟩ : Fin v.length).castSucc = 0 := by
                  ext; simp [heq2]
                rw [h0v, hρv0]
                by_cases hk0 : k = 0
                · have hc1 : i.castSucc.1 ≤ u.length := by simp [heq2, hk0]
                  simp only [mkRun, hc1, ↓reduceDIte]
                  have hidxu : (⟨i.castSucc.1, Nat.lt_succ_of_le hc1⟩ : Fin (u.length + 1)) =
                      Fin.last u.length := by ext; simp [heq2, hk0]
                  rw [hidxu, hρul]
                · have hc1 : ¬ i.castSucc.1 ≤ u.length := by
                    have : 0 < k * (2 * L) := Nat.mul_pos (by omega) (by omega)
                    simp [heq2]; omega
                  have hc2 : i.castSucc.1 ≤ u.length + k * (2 * L) := by simp [heq2]
                  have hc3 : ¬ i.castSucc.1 - u.length < k * (2 * L) := by simp [heq2]
                  simp only [mkRun, hc1, hc2, hc3, ↓reduceDIte]
              · have hc1 : ¬ i.castSucc.1 ≤ u.length := by simp; omega
                have hc2 : ¬ i.castSucc.1 ≤ u.length + k * (2 * L) := by simp; omega
                simp only [mkRun, hc1, hc2, ↓reduceDIte]
                congr 1
            rw [hleft, hright]
            exact hρvP' ⟨i.1 - (u.length + k * (2 * L)), hv_idx⟩
      · have hlast : mkRun bits (Fin.last wk.length) = q₀ := by
          by_cases hv0 : v.length = 0
          · have h0v : (0 : Fin (v.length + 1)) = Fin.last v.length := by ext; simp [hv0]
            have hrq : r = q₀ := by rw [← hρv0, h0v, hρvl]
            rw [← hrq]
            by_cases hk0 : k = 0
            · have h1 : (Fin.last wk.length).1 ≤ u.length := by simp [hwk_len, hv0, hk0]
              simp only [mkRun, h1, ↓reduceDIte]
              have hidx : (⟨(Fin.last wk.length).1, Nat.lt_succ_of_le h1⟩ : Fin (u.length + 1)) =
                  Fin.last u.length := by ext; simp [hwk_len, hv0, hk0]
              rw [hidx, hρul]
            · have hposk : 0 < k * (2 * L) := Nat.mul_pos (by omega) (by omega)
              have h1 : ¬ (Fin.last wk.length).1 ≤ u.length := by simp [hwk_len, hv0]; omega
              have h2 : (Fin.last wk.length).1 ≤ u.length + k * (2 * L) := by simp [hwk_len, hv0]
              have h3 : ¬ (Fin.last wk.length).1 - u.length < k * (2 * L) := by simp [hwk_len, hv0]
              simp only [mkRun, h1, h2, h3, ↓reduceDIte]
          · have h1 : ¬ (Fin.last wk.length).1 ≤ u.length := by
              simp only [Fin.val_last, hwk_len]; omega
            have h2 : ¬ (Fin.last wk.length).1 ≤ u.length + k * (2 * L) := by
              simp only [Fin.val_last, hwk_len]; omega
            simp only [mkRun, h1, h2, ↓reduceDIte]
            have hidx : (⟨(Fin.last wk.length).1 - (u.length + k * (2 * L)), by
                simp only [Fin.val_last, hwk_len]; omega⟩ :
                Fin (v.length + 1)) = Fin.last v.length := by ext; simp [hwk_len]
            rw [hidx, hρvl]
        rwa [hlast]
    have hcard : 2 ^ k ≤ (A.acceptingRuns wk).card := by
      have hcard_bool : (Finset.univ : Finset (Fin k → Bool)).card = 2 ^ k := by simp
      rw [← hcard_bool]
      exact Finset.card_le_card_of_injOn mkRun (fun bits _ ↦ hmk_acc bits)
        (fun b₁ _ b₂ _ h ↦ hmk_inj h)
    have hlen_eq : wk.length = 2 * L * k + (u.length + v.length) := by
      rw [hwk_len]; ring
    exact le_trans hcard (hlen_eq ▸ hP wk)
  obtain ⟨k, hk⟩ := exists_pow_two_gt_poly_linear P (2 * L) (u.length + v.length)
  exact absurd (hpow_le k) (not_le.mpr hk)

end EDACriterion

end Papers.arxiv_2001_06272
