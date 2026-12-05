module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Diego Jaramillo, "Hyperoperations in
   exponential fields", arXiv:2012.04093, https://arxiv.org/abs/2012.04093. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Digits.Lemmas
public import Papers.arxiv_2012_04093.Defs

/-!
# Power Series and Hereditary Representations of Natural Numbers

This module formalizes the base-`w₀` power series representation of natural numbers and level-`n`
natural numbers (`NatLevel w₀ n`) in terms of the commutative hyperoperations `F w₀ n`, the
inductive hereditary base-`w₀` representation (`HereditaryTree`), and the worked examples for
`266` in bases `3` and `2` under standard Lean axioms.

## Main declarations

- `seriesPartial`: Recursive partial sums `a_k` of the base-`w₀` power series via `F w₀ 0`,
  `F w₀ 1`, and `E w₀` (`eq:pwseries-0`, `eq:pwseries-1`).
- `levelSeriesPartial`, `levelSeriesEval`: Step-by-step partial sums and full evaluation of a
  level-`n` power series in `NatLevel w₀ n` (`eq:pwseries-2`), with existence and uniqueness
  (`natLevel_powerSeries_repr`, `natLevel_powerSeries_existsUnique`).
- `HereditaryTree`, `HereditaryTree.natVal`, `HereditaryTree.eval`, `HereditaryTree.isValid`,
  `toHereditaryTree`: Finite hereditary base-`w₀` trees, their canonical validity, soundness, and
  unique existence at level `0` and arbitrary level `n` (`exists_hereditaryTree`,
  `exists_level_hereditaryTree`).
- `example_266_base3_partial`, `example_266_base3_scale5`, `hereditary266Base3`,
  `example_266_base2_partial`, `example_266_base2_scale3`, `example_266_base2_scale8`,
  `example_266_base2_scale8_exp3`, `hereditary266Base2`: Worked examples (`eq:nasa`,
  `eq:spacex`, `eq:solaris`).

## Source correspondence

- `3-rep-numb.tex`: Equations `eq:pwseries-0`, `eq:pwseries-1`, `eq:pwseries-2`, hereditary
  base-`w` representation, and numerical examples `eq:nasa`, `eq:spacex`, `eq:solaris`.
- Preprint: `arXiv:2012.04093` (Juan D. Jaramillo, *Hyperoperations in Exponential Fields*).

## Formalization Notes

None for the declarations in this module.
-/

public section

namespace Papers.arxiv_2012_04093

/-! ### Power Series Representation on `ℕ` -/

/-- Recursive partial sums `a_k` of the base-`w₀` power series with digits `ds`, defined by
`a_0 = d_0` and `a_{k+1} = F w₀ 0 (F w₀ 1 d_{k+1} (E w₀ (k + 1))) a_k`. -/
def seriesPartial (w₀ : ℕ) (ds : List ℕ) : ℕ → ℕ
  | 0 => ds.getD 0 0
  | k + 1 =>
    F w₀ 0 (F w₀ 1 (ds.getD (k + 1) 0) (E w₀ (k + 1))) (seriesPartial w₀ ds k)

@[simp]
theorem seriesPartial_zero (w₀ : ℕ) (ds : List ℕ) :
    seriesPartial w₀ ds 0 = ds.getD 0 0 := by rfl

@[simp]
theorem seriesPartial_succ (w₀ : ℕ) (ds : List ℕ) (k : ℕ) :
    seriesPartial w₀ ds (k + 1) =
      F w₀ 0 (F w₀ 1 (ds.getD (k + 1) 0) (E w₀ (k + 1))) (seriesPartial w₀ ds k) := by rfl

theorem seriesPartial_succ_eq (w₀ : ℕ) (ds : List ℕ) (k : ℕ) :
    seriesPartial w₀ ds (k + 1) =
      ds.getD (k + 1) 0 * w₀ ^ (k + 1) + seriesPartial w₀ ds k := by
  simp

theorem seriesPartial_succ_of_zero_digit (w₀ : ℕ) (ds : List ℕ) {k : ℕ}
    (hk : ds.getD (k + 1) 0 = 0) :
    seriesPartial w₀ ds (k + 1) = seriesPartial w₀ ds k := by
  rw [seriesPartial_succ_eq, hk, Nat.zero_mul, Nat.zero_add]

theorem seriesPartial_succ_of_length_le (w₀ : ℕ) (ds : List ℕ) {k : ℕ}
    (hk : ds.length ≤ k + 1) :
    seriesPartial w₀ ds (k + 1) = seriesPartial w₀ ds k := by
  apply seriesPartial_succ_of_zero_digit
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk]

theorem seriesPartial_eq_sum (w₀ : ℕ) (ds : List ℕ) (k : ℕ) :
    seriesPartial w₀ ds k = ∑ i ∈ Finset.range (k + 1), ds.getD i 0 * w₀ ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [seriesPartial_succ_eq, ih, Nat.add_comm, ← Finset.sum_range_succ]

theorem seriesPartial_eq_ofDigits_take (w₀ : ℕ) (ds : List ℕ) (k : ℕ) :
    seriesPartial w₀ ds k = Nat.ofDigits w₀ (ds.take (k + 1)) := by
  induction k with
  | zero =>
    cases ds with
    | nil => simp
    | cons d tl => simp
  | succ k ih =>
    by_cases hk : k + 1 < ds.length
    · have hlen : (ds.take (k + 1)).length = k + 1 := List.length_take_of_le (Nat.le_of_lt hk)
      have htake : ds.take (k + 2) = ds.take (k + 1) ++ [ds[k + 1]] := by
        simp [List.take_add_one, hk]
      have hget : ds.getD (k + 1) 0 = ds[k + 1] := by
        simp [List.getD_eq_getElem?_getD, hk]
      rw [seriesPartial_succ_eq, ih, htake, Nat.ofDigits_append, Nat.ofDigits_singleton,
        hlen, hget, Nat.mul_comm, Nat.add_comm]
    · have hle : ds.length ≤ k + 1 := Nat.not_lt.mp hk
      have hget : ds.getD (k + 1) 0 = 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle]
      rw [seriesPartial_succ_of_zero_digit w₀ ds hget, ih, List.take_of_length_le hle,
        List.take_of_length_le (Nat.le_trans hle (Nat.le_succ _))]

theorem seriesPartial_eq_ofDigits (w₀ : ℕ) (ds : List ℕ) {k : ℕ}
    (hk : ds.length ≤ k + 1) :
    seriesPartial w₀ ds k = Nat.ofDigits w₀ ds := by
  rw [seriesPartial_eq_ofDigits_take, List.take_of_length_le hk]

theorem seriesPartial_digits (w₀ a : ℕ) {k : ℕ}
    (hk : (Nat.digits w₀ a).length ≤ k + 1) :
    seriesPartial w₀ (Nat.digits w₀ a) k = a := by
  rw [seriesPartial_eq_ofDigits w₀ (Nat.digits w₀ a) hk, Nat.ofDigits_digits]

theorem seriesPartial_digits_last (w₀ a : ℕ) :
    seriesPartial w₀ (Nat.digits w₀ a) ((Nat.digits w₀ a).length - 1) = a :=
  seriesPartial_digits w₀ a (by omega)

theorem seriesPartial_digits_log {w₀ : ℕ} (hw : 2 ≤ w₀) {a : ℕ} (ha : a ≠ 0) :
    seriesPartial w₀ (Nat.digits w₀ a) (Nat.log w₀ a) = a := by
  apply seriesPartial_digits w₀ a
  rw [Nat.length_digits w₀ a hw ha]

private theorem getLast!_eq_getLast {α : Type*} [Inhabited α] {l : List α} (hl : l ≠ []) :
    l.getLast! = l.getLast hl := by
  cases l with
  | nil => exact absurd rfl hl
  | cons _ _ => rfl

theorem nat_powerSeries_existsUnique {w₀ : ℕ} (hw : 2 ≤ w₀) (a : ℕ) :
    ∃! ds : List ℕ, (∀ d ∈ ds, d < w₀) ∧ (ds ≠ [] → ds.getLast! ≠ 0) ∧
      seriesPartial w₀ ds (ds.length - 1) = a := by
  refine ⟨Nat.digits w₀ a, ⟨?_, ?_, seriesPartial_digits_last w₀ a⟩, ?_⟩
  · intro d hd
    exact Nat.digits_lt_base hw hd
  · intro hne
    have ha : a ≠ 0 := Nat.digits_ne_nil_iff_ne_zero.mp hne
    rw [getLast!_eq_getLast hne]
    exact Nat.getLast_digit_ne_zero w₀ ha
  · rintro ds ⟨hd, hlast, hsum⟩
    have hof : Nat.ofDigits w₀ ds = a := by
      rw [← seriesPartial_eq_ofDigits w₀ ds (k := ds.length - 1) (by omega), hsum]
    rw [← hof]
    refine (Nat.digits_ofDigits w₀ hw ds hd ?_).symm
    intro hne
    rw [← getLast!_eq_getLast hne]
    exact hlast hne

/-! ### Level-`n` Power Series on `NatLevel w₀ n` -/

theorem NatLevel.castPred_toNatLevel (w₀ n k : ℕ) :
    (toNatLevel w₀ (n + 1) k).castPred = toNatLevel w₀ n (E w₀ k) := by
  ext
  simp [Function.iterate_succ_apply]

theorem NatLevel.castPred_toNatLevel_eq_pow (w₀ n k : ℕ) [Fact (2 ≤ w₀)] :
    (toNatLevel w₀ (n + 1) k).castPred = (toNatLevel w₀ n w₀) ^ k := by
  rw [NatLevel.castPred_toNatLevel, E_eq_pow, toNatLevel_npow]

/-- Step-by-step partial sums `b_k` of a level-`n` power series in `NatLevel w₀ n`, defined by
`b_0 = e_0` and `b_{k+1} = F_n(F_{n+1}(e_{k+1}, \stackrel{n+1}{k+1}), b_k)`. -/
def levelSeriesPartial (w₀ n : ℕ) [Fact (2 ≤ w₀)] (es : List (NatLevel w₀ n)) :
    ℕ → NatLevel w₀ n
  | 0 => es.getD 0 0
  | k + 1 =>
    (es.getD (k + 1) 0 * (toNatLevel w₀ (n + 1) (k + 1)).castPred) +
      levelSeriesPartial w₀ n es k

/-- Full evaluation of a level-`n` power series `es` in `NatLevel w₀ n`. -/
def levelSeriesEval (w₀ n : ℕ) [Fact (2 ≤ w₀)] (es : List (NatLevel w₀ n)) :
    NatLevel w₀ n :=
  levelSeriesPartial w₀ n es (es.length - 1)

@[simp]
theorem levelSeriesPartial_zero (w₀ n : ℕ) [Fact (2 ≤ w₀)] (es : List (NatLevel w₀ n)) :
    levelSeriesPartial w₀ n es 0 = es.getD 0 0 := by rfl

@[simp]
theorem levelSeriesPartial_succ (w₀ n : ℕ) [Fact (2 ≤ w₀)] (es : List (NatLevel w₀ n)) (k : ℕ) :
    levelSeriesPartial w₀ n es (k + 1) =
      (es.getD (k + 1) 0 * (toNatLevel w₀ (n + 1) (k + 1)).castPred) +
        levelSeriesPartial w₀ n es k := by rfl

theorem levelSeriesPartial_succ_val (w₀ n : ℕ) [Fact (2 ≤ w₀)]
    (es : List (NatLevel w₀ n)) (k : ℕ) :
    (levelSeriesPartial w₀ n es (k + 1)).val =
      F w₀ n (F w₀ (n + 1) (es.getD (k + 1) 0).val (toNatLevel w₀ (n + 1) (k + 1)).val)
        (levelSeriesPartial w₀ n es k).val := by
  simp

theorem levelSeriesPartial_succ_of_zero_coeff (w₀ n : ℕ) [Fact (2 ≤ w₀)]
    (es : List (NatLevel w₀ n)) {k : ℕ} (hk : es.getD (k + 1) 0 = 0) :
    levelSeriesPartial w₀ n es (k + 1) = levelSeriesPartial w₀ n es k := by
  rw [levelSeriesPartial_succ, hk, zero_mul, zero_add]

theorem levelSeriesPartial_succ_of_length_le (w₀ n : ℕ) [Fact (2 ≤ w₀)]
    (es : List (NatLevel w₀ n)) {k : ℕ} (hk : es.length ≤ k + 1) :
    levelSeriesPartial w₀ n es (k + 1) = levelSeriesPartial w₀ n es k := by
  apply levelSeriesPartial_succ_of_zero_coeff
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk]

theorem levelSeriesEval_def (w₀ n : ℕ) [Fact (2 ≤ w₀)] (es : List (NatLevel w₀ n)) :
    levelSeriesEval w₀ n es = levelSeriesPartial w₀ n es (es.length - 1) := by rfl

theorem levelSeriesPartial_of_length_le (w₀ n : ℕ) [Fact (2 ≤ w₀)]
    (es : List (NatLevel w₀ n)) {k : ℕ} (hk : es.length ≤ k + 1) :
    levelSeriesPartial w₀ n es k = levelSeriesEval w₀ n es := by
  rw [levelSeriesEval_def]
  have hle : es.length - 1 ≤ k := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
  have hconst : ∀ m,
      levelSeriesPartial w₀ n es (es.length - 1 + m) =
        levelSeriesPartial w₀ n es (es.length - 1) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← Nat.add_assoc, levelSeriesPartial_succ_of_length_le w₀ n es (by omega), ih]
  exact hconst m

@[simp]
theorem levelSeriesEval_nil (w₀ n : ℕ) [Fact (2 ≤ w₀)] :
    levelSeriesEval w₀ n [] = 0 := by
  simp [levelSeriesEval_def]

@[simp]
theorem levelSeriesEval_singleton (w₀ n : ℕ) [Fact (2 ≤ w₀)] (e : NatLevel w₀ n) :
    levelSeriesEval w₀ n [e] = e := by
  simp [levelSeriesEval_def]

private theorem getD_map_toNatLevel (w₀ n : ℕ) (ds : List ℕ) (k : ℕ) :
    (ds.map (toNatLevel w₀ n)).getD k 0 = toNatLevel w₀ n (ds.getD k 0) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ds[k]? <;> simp

theorem levelSeriesPartial_map_toNatLevel (w₀ n : ℕ) [Fact (2 ≤ w₀)]
    (ds : List ℕ) (k : ℕ) :
    levelSeriesPartial w₀ n (ds.map (toNatLevel w₀ n)) k =
      toNatLevel w₀ n (seriesPartial w₀ ds k) := by
  induction k with
  | zero =>
    rw [levelSeriesPartial_zero, seriesPartial_zero, getD_map_toNatLevel]
  | succ k ih =>
    rw [levelSeriesPartial_succ, getD_map_toNatLevel, NatLevel.castPred_toNatLevel, ih,
      ← toNatLevel_mul, ← toNatLevel_add, seriesPartial_succ_eq, E_eq_pow]

theorem levelSeriesPartial_stepE (w₀ n : ℕ) [Fact (2 ≤ w₀)]
    (es : List (NatLevel w₀ n)) (k : ℕ) :
    NatLevel.stepE (levelSeriesPartial w₀ n es k) =
      levelSeriesPartial w₀ (n + 1) (es.map NatLevel.stepE) k := by
  have hs0 : NatLevel.stepE (0 : NatLevel w₀ n) = 0 := NatLevel.stepE_toNatLevel w₀ n 0
  have hget : ∀ i, (es.map NatLevel.stepE).getD i 0 = NatLevel.stepE (es.getD i 0) := by
    intro i
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases es[i]? <;> simp [hs0]
  induction k with
  | zero =>
    rw [levelSeriesPartial_zero, levelSeriesPartial_zero, hget]
  | succ k ih =>
    have hcast : NatLevel.stepE (toNatLevel w₀ (n + 1) (k + 1)).castPred =
        (toNatLevel w₀ (n + 2) (k + 1)).castPred := by
      ext
      rw [NatLevel.castPred_val, NatLevel.stepE_val, NatLevel.castPred_val,
        toNatLevel_val, toNatLevel_val]
      exact (Function.iterate_succ_apply' (E w₀) (n + 1) (k + 1)).symm
    have hadd : ∀ a b : NatLevel w₀ n,
        NatLevel.stepE (a + b) = NatLevel.stepE a + NatLevel.stepE b := by
      intro a b
      ext
      rw [NatLevel.stepE_val, NatLevel.add_val, NatLevel.add_val, NatLevel.stepE_val,
        NatLevel.stepE_val, F_succ_E Fact.out n a.mem b.mem]
    have hmul : ∀ a b : NatLevel w₀ n,
        NatLevel.stepE (a * b) = NatLevel.stepE a * NatLevel.stepE b := by
      intro a b
      ext
      rw [NatLevel.stepE_val, NatLevel.mul_val, NatLevel.mul_val, NatLevel.stepE_val,
        NatLevel.stepE_val, F_add_two, L_E Fact.out, L_E Fact.out]
    rw [levelSeriesPartial_succ, hadd, hmul, ih, ← hget, hcast, levelSeriesPartial_succ]

theorem levelSeriesEval_map_toNatLevel (w₀ n : ℕ) [Fact (2 ≤ w₀)] (ds : List ℕ) :
    levelSeriesEval w₀ n (ds.map (toNatLevel w₀ n)) =
      toNatLevel w₀ n (Nat.ofDigits w₀ ds) := by
  rw [levelSeriesEval_def, List.length_map, levelSeriesPartial_map_toNatLevel,
    seriesPartial_eq_ofDigits w₀ ds (by omega)]

theorem levelSeriesEval_eq_ofDigits (w₀ n : ℕ) [Fact (2 ≤ w₀)] (es : List (NatLevel w₀ n)) :
    levelSeriesEval w₀ n es =
      toNatLevel w₀ n (Nat.ofDigits w₀ (es.map (ofNatLevel w₀ n))) := by
  have hes : es = (es.map (ofNatLevel w₀ n)).map (toNatLevel w₀ n) := by
    induction es with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, toNatLevel_ofNatLevel Fact.out]
      exact congrArg (x :: ·) ih
  conv_lhs => rw [hes]
  exact levelSeriesEval_map_toNatLevel w₀ n (es.map (ofNatLevel w₀ n))

theorem levelSeriesEval_cons (w₀ n : ℕ) [Fact (2 ≤ w₀)]
    (e : NatLevel w₀ n) (es : List (NatLevel w₀ n)) :
    levelSeriesEval w₀ n (e :: es) = e + toNatLevel w₀ n w₀ * levelSeriesEval w₀ n es := by
  rw [levelSeriesEval_eq_ofDigits, levelSeriesEval_eq_ofDigits, List.map_cons,
    Nat.ofDigits_cons, toNatLevel_add, toNatLevel_mul, toNatLevel_ofNatLevel Fact.out]

theorem natLevel_powerSeries_repr {w₀ n : ℕ} [Fact (2 ≤ w₀)] (b : NatLevel w₀ n) :
    ∃ ds : List ℕ, (∀ d ∈ ds, d < w₀) ∧ (ds ≠ [] → ds.getLast! ≠ 0) ∧
      levelSeriesEval w₀ n (ds.map (toNatLevel w₀ n)) = b := by
  have hw : 1 < w₀ := Nat.lt_of_lt_of_le (by decide) (Fact.out (p := 2 ≤ w₀))
  refine ⟨Nat.digits w₀ (ofNatLevel w₀ n b), ?_, ?_, ?_⟩
  · intro d hd
    exact Nat.digits_lt_base hw hd
  · intro hne
    have hb : ofNatLevel w₀ n b ≠ 0 := Nat.digits_ne_nil_iff_ne_zero.mp hne
    rw [getLast!_eq_getLast hne]
    exact Nat.getLast_digit_ne_zero w₀ hb
  · rw [levelSeriesEval_map_toNatLevel, Nat.ofDigits_digits, toNatLevel_ofNatLevel Fact.out]

theorem natLevel_powerSeries_unique {w₀ n : ℕ} [Fact (2 ≤ w₀)] {b : NatLevel w₀ n}
    {ds : List ℕ} (hd : ∀ d ∈ ds, d < w₀) (hlast : ds ≠ [] → ds.getLast! ≠ 0)
    (heval : levelSeriesEval w₀ n (ds.map (toNatLevel w₀ n)) = b) :
    ds = Nat.digits w₀ (ofNatLevel w₀ n b) := by
  have hw : 1 < w₀ := Nat.lt_of_lt_of_le (by decide) (Fact.out (p := 2 ≤ w₀))
  rw [levelSeriesEval_map_toNatLevel] at heval
  have hnat : Nat.ofDigits w₀ ds = ofNatLevel w₀ n b := by
    simpa [ofNatLevel_toNatLevel Fact.out] using congrArg (ofNatLevel w₀ n) heval
  rw [← hnat]
  refine (Nat.digits_ofDigits w₀ hw ds hd ?_).symm
  intro hne
  rw [← getLast!_eq_getLast hne]
  exact hlast hne

theorem natLevel_powerSeries_existsUnique {w₀ n : ℕ} [Fact (2 ≤ w₀)] (b : NatLevel w₀ n) :
    ∃! ds : List ℕ, (∀ d ∈ ds, d < w₀) ∧ (ds ≠ [] → ds.getLast! ≠ 0) ∧
      levelSeriesEval w₀ n (ds.map (toNatLevel w₀ n)) = b := by
  obtain ⟨ds, h1, h2, h3⟩ := natLevel_powerSeries_repr b
  refine ⟨ds, ⟨h1, h2, h3⟩, ?_⟩
  rintro ds' ⟨h1', h2', h3'⟩
  rw [natLevel_powerSeries_unique h1' h2' h3', natLevel_powerSeries_unique h1 h2 h3]

theorem natLevel_powerSeries_intrinsic_existsUnique {w₀ n : ℕ} [Fact (2 ≤ w₀)]
    (b : NatLevel w₀ n) :
    ∃! es : List (NatLevel w₀ n), (∀ e ∈ es, e < toNatLevel w₀ n w₀) ∧
      (∀ h : es ≠ [], es.getLast h ≠ 0) ∧ levelSeriesEval w₀ n es = b := by
  obtain ⟨ds, ⟨hd, hlast, heval⟩, huniq⟩ := natLevel_powerSeries_existsUnique b
  refine ⟨ds.map (toNatLevel w₀ n), ⟨?_, ?_, heval⟩, ?_⟩
  · rintro e he
    rcases List.mem_map.mp he with ⟨d, hmem, rfl⟩
    exact (toNatLevel_lt_iff d w₀).mpr (hd d hmem)
  · intro hne
    have hdne : ds ≠ [] := by
      intro hnil
      subst hnil
      exact hne rfl
    have hlast_ds : ds.getLast hdne ≠ 0 := by
      rw [← getLast!_eq_getLast hdne]
      exact hlast hdne
    rw [List.getLast_map]
    intro hz
    apply hlast_ds
    simpa [ofNatLevel_toNatLevel Fact.out, ofNatLevel_zero] using congrArg (ofNatLevel w₀ n) hz
  · rintro es ⟨he, helast, heeval⟩
    let ds' := es.map (ofNatLevel w₀ n)
    have hes : es = ds'.map (toNatLevel w₀ n) := by
      simp only [ds']
      clear he helast heeval
      induction es with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons, toNatLevel_ofNatLevel Fact.out]
        exact congrArg (x :: ·) ih
    have hds' : ds' = ds := by
      refine huniq ds' ⟨?_, ?_, ?_⟩
      · rintro d hd'
        rcases List.mem_map.mp hd' with ⟨e, hmem, rfl⟩
        exact (toNatLevel_lt_iff (w₀ := w₀) (n := n) (ofNatLevel w₀ n e) w₀).mp
          (by rw [toNatLevel_ofNatLevel Fact.out]; exact he e hmem)
      · intro hdne
        have hene : es ≠ [] := by
          intro hnil
          subst hnil
          exact hdne rfl
        have hlast_es : es.getLast hene ≠ 0 := helast hene
        rw [getLast!_eq_getLast hdne, List.getLast_map]
        intro hz
        apply hlast_es
        simpa [toNatLevel_ofNatLevel Fact.out, toNatLevel_zero] using
          congrArg (toNatLevel w₀ n) hz
      · rwa [← hes]
    rw [hes, hds']

/-! ### Hereditary Base-`w₀` Representation -/

/-- Finite hereditary base-`w₀` expression tree: `.node terms` holds positional `(digit, scale)`
pairs where at index `k`, `digit < w₀` is the coefficient and `scale` hereditarily represents
the exponent `k`. -/
inductive HereditaryTree : Type
  | node (terms : List (ℕ × HereditaryTree)) : HereditaryTree
  deriving Repr

mutual
  /-- Underlying natural number represented by a `HereditaryTree` in base `w₀`. -/
  def HereditaryTree.natVal (w₀ : ℕ) : HereditaryTree → ℕ
    | .node terms => HereditaryTree.natValTerms w₀ 0 terms

  /-- Accumulator helper evaluating a list of `(digit, scale)` pairs in `ℕ`. -/
  def HereditaryTree.natValTerms (w₀ acc : ℕ) : List (ℕ × HereditaryTree) → ℕ
    | [] => acc
    | (d, s) :: rest =>
      HereditaryTree.natValTerms w₀
        (F w₀ 0 (F w₀ 1 d (E w₀ (HereditaryTree.natVal w₀ s))) acc) rest
end

@[simp]
theorem HereditaryTree.natVal_node (w₀ : ℕ) (terms : List (ℕ × HereditaryTree)) :
    HereditaryTree.natVal w₀ (.node terms) = HereditaryTree.natValTerms w₀ 0 terms := by rfl

@[simp]
theorem HereditaryTree.natValTerms_nil (w₀ acc : ℕ) :
    HereditaryTree.natValTerms w₀ acc [] = acc := by rfl

@[simp]
theorem HereditaryTree.natValTerms_cons (w₀ acc d : ℕ) (s : HereditaryTree)
    (rest : List (ℕ × HereditaryTree)) :
    HereditaryTree.natValTerms w₀ acc ((d, s) :: rest) =
      HereditaryTree.natValTerms w₀ (d * w₀ ^ s.natVal w₀ + acc) rest := by
  simp [HereditaryTree.natValTerms]

mutual
  /-- Evaluate a `HereditaryTree` at level `n` in `NatLevel w₀ n` using `F_n`, `F_{n+1}`, and
  `E` (`castPred` from level `n + 1`). -/
  def HereditaryTree.eval (w₀ n : ℕ) [Fact (2 ≤ w₀)] : HereditaryTree → NatLevel w₀ n
    | .node terms => HereditaryTree.evalTerms w₀ n 0 terms

  /-- Accumulator helper evaluating a list of `(digit, scale)` pairs at level `n`. -/
  def HereditaryTree.evalTerms (w₀ n : ℕ) [Fact (2 ≤ w₀)]
      (acc : NatLevel w₀ n) : List (ℕ × HereditaryTree) → NatLevel w₀ n
    | [] => acc
    | (d, s) :: rest =>
      HereditaryTree.evalTerms w₀ n
        ((toNatLevel w₀ n d * (HereditaryTree.eval w₀ (n + 1) s).castPred) + acc) rest
end

@[simp]
theorem HereditaryTree.eval_node (w₀ n : ℕ) [Fact (2 ≤ w₀)] (terms : List (ℕ × HereditaryTree)) :
    HereditaryTree.eval w₀ n (.node terms) = HereditaryTree.evalTerms w₀ n 0 terms := by rfl

@[simp]
theorem HereditaryTree.evalTerms_nil (w₀ n : ℕ) [Fact (2 ≤ w₀)] (acc : NatLevel w₀ n) :
    HereditaryTree.evalTerms w₀ n acc [] = acc := by rfl

@[simp]
theorem HereditaryTree.evalTerms_cons (w₀ n : ℕ) [Fact (2 ≤ w₀)] (acc : NatLevel w₀ n)
    (d : ℕ) (s : HereditaryTree) (rest : List (ℕ × HereditaryTree)) :
    HereditaryTree.evalTerms w₀ n acc ((d, s) :: rest) =
      HereditaryTree.evalTerms w₀ n
        ((toNatLevel w₀ n d * (s.eval w₀ (n + 1)).castPred) + acc) rest := by rfl

mutual
  theorem HereditaryTree.eval_eq_toNatLevel (w₀ n : ℕ) [Fact (2 ≤ w₀)] :
      ∀ t : HereditaryTree, t.eval w₀ n = toNatLevel w₀ n (t.natVal w₀)
    | .node terms => by
      simpa using HereditaryTree.evalTerms_eq_toNatLevel w₀ n 0 terms

  theorem HereditaryTree.evalTerms_eq_toNatLevel (w₀ n : ℕ) [Fact (2 ≤ w₀)] (acc : ℕ) :
      ∀ terms : List (ℕ × HereditaryTree),
        HereditaryTree.evalTerms w₀ n (toNatLevel w₀ n acc) terms =
          toNatLevel w₀ n (HereditaryTree.natValTerms w₀ acc terms)
    | [] => by simp
    | (d, s) :: rest => by
      have hs := HereditaryTree.eval_eq_toNatLevel w₀ (n + 1) s
      rw [HereditaryTree.evalTerms_cons, hs, NatLevel.castPred_toNatLevel, E_eq_pow,
        ← toNatLevel_mul, ← toNatLevel_add, HereditaryTree.natValTerms_cons]
      exact HereditaryTree.evalTerms_eq_toNatLevel w₀ n (d * w₀ ^ s.natVal w₀ + acc) rest
end

mutual
  /-- Canonical validity of a hereditary base-`w₀` tree: every digit is `< w₀`, the leading
  digit (when nonempty) is nonzero, and the `k`-th scale subtree is valid with value `k`. -/
  def HereditaryTree.isValid (w₀ : ℕ) : HereditaryTree → Prop
    | .node terms =>
      (∀ h : terms ≠ [], (terms.getLast h).1 ≠ 0) ∧ HereditaryTree.isValidTerms w₀ 0 terms

  /-- Positional validity of a list of `(digit, scale)` pairs starting at exponent `k`. -/
  def HereditaryTree.isValidTerms (w₀ k : ℕ) : List (ℕ × HereditaryTree) → Prop
    | [] => True
    | (d, s) :: rest =>
      d < w₀ ∧ s.isValid w₀ ∧ s.natVal w₀ = k ∧ HereditaryTree.isValidTerms w₀ (k + 1) rest
end

@[simp]
theorem HereditaryTree.isValid_node (w₀ : ℕ) (terms : List (ℕ × HereditaryTree)) :
    HereditaryTree.isValid w₀ (.node terms) ↔
      (∀ h : terms ≠ [], (terms.getLast h).1 ≠ 0) ∧ HereditaryTree.isValidTerms w₀ 0 terms := by
  rfl

@[simp]
theorem HereditaryTree.isValidTerms_nil (w₀ k : ℕ) :
    HereditaryTree.isValidTerms w₀ k [] ↔ True := by rfl

@[simp]
theorem HereditaryTree.isValidTerms_cons (w₀ k d : ℕ) (s : HereditaryTree)
    (rest : List (ℕ × HereditaryTree)) :
    HereditaryTree.isValidTerms w₀ k ((d, s) :: rest) ↔
      d < w₀ ∧ s.isValid w₀ ∧ s.natVal w₀ = k ∧
        HereditaryTree.isValidTerms w₀ (k + 1) rest := by rfl

theorem HereditaryTree.isValidTerms_iff_getElem (w₀ k : ℕ) (terms : List (ℕ × HereditaryTree)) :
    HereditaryTree.isValidTerms w₀ k terms ↔
      ∀ (j : ℕ) (hj : j < terms.length),
        terms[j].1 < w₀ ∧ terms[j].2.isValid w₀ ∧ terms[j].2.natVal w₀ = k + j := by
  induction terms generalizing k with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨d, s⟩
    rw [HereditaryTree.isValidTerms_cons, ih (k + 1)]
    constructor
    · rintro ⟨hd, hs, hval, hrest⟩ j hj
      cases j with
      | zero => exact ⟨hd, hs, by simpa using hval⟩
      | succ j =>
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          hrest j (Nat.succ_lt_succ_iff.mp hj)
    · intro h
      have h0 := h 0 (Nat.zero_lt_succ _)
      refine ⟨h0.1, h0.2.1, by simpa using h0.2.2, ?_⟩
      intro j hj
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        h (j + 1) (Nat.succ_lt_succ hj)

private theorem natValTerms_of_isValidTerms (w₀ k acc : ℕ)
    (terms : List (ℕ × HereditaryTree)) (h : HereditaryTree.isValidTerms w₀ k terms) :
    HereditaryTree.natValTerms w₀ acc terms =
      acc + w₀ ^ k * Nat.ofDigits w₀ (terms.map Prod.fst) := by
  induction terms generalizing k acc with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨d, s⟩
    rw [HereditaryTree.isValidTerms_cons] at h
    rcases h with ⟨_, _, hval, hrest⟩
    rw [HereditaryTree.natValTerms_cons, hval, ih (k + 1) (d * w₀ ^ k + acc) hrest,
      List.map_cons, Nat.ofDigits_cons, Nat.pow_succ']
    ring

theorem HereditaryTree.natVal_of_isValid {w₀ : ℕ} {terms : List (ℕ × HereditaryTree)}
    (h : (HereditaryTree.node terms).isValid w₀) :
    (HereditaryTree.node terms).natVal w₀ = Nat.ofDigits w₀ (terms.map Prod.fst) := by
  rw [HereditaryTree.isValid_node] at h
  rw [HereditaryTree.natVal_node, natValTerms_of_isValidTerms w₀ 0 0 terms h.2]
  simp

private theorem digit_idx_lt {w₀ a : ℕ} (hw : 2 ≤ w₀) (ha : a ≠ 0)
    {k : ℕ} (hk : k < (Nat.digits w₀ a).length) : k < a := by
  rw [Nat.length_digits w₀ a hw ha] at hk
  have hk_le : k ≤ Nat.log w₀ a := Nat.lt_succ_iff.mp hk
  calc
    k < 2 ^ k := Nat.lt_two_pow_self
    _ ≤ w₀ ^ k := Nat.pow_le_pow_left hw k
    _ ≤ w₀ ^ Nat.log w₀ a := Nat.pow_le_pow_right (by omega) hk_le
    _ ≤ a := Nat.pow_log_le_self w₀ ha

/-- Construct the canonical valid hereditary base-`w₀` tree for `a : ℕ` when `2 ≤ w₀`. -/
def toHereditaryTree (w₀ : ℕ) (hw : 2 ≤ w₀) (a : ℕ) : HereditaryTree :=
  if ha : a = 0 then
    .node []
  else
    let ds := Nat.digits w₀ a
    .node <| (List.finRange ds.length).map fun i : Fin ds.length ↦
      have _hi : i.1 < a := digit_idx_lt hw ha i.isLt
      (ds[i], toHereditaryTree w₀ hw i.1)
termination_by a

theorem toHereditaryTree_zero (w₀ : ℕ) (hw : 2 ≤ w₀) :
    toHereditaryTree w₀ hw 0 = .node [] := by
  rw [toHereditaryTree, dite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

theorem toHereditaryTree_ne_zero {w₀ a : ℕ} (hw : 2 ≤ w₀) (ha : a ≠ 0) :
    toHereditaryTree w₀ hw a =
      .node ((List.finRange (Nat.digits w₀ a).length).map
        fun i : Fin (Nat.digits w₀ a).length ↦
          ((Nat.digits w₀ a)[i], toHereditaryTree w₀ hw i.1)) := by
  rw [toHereditaryTree]
  split_ifs with h
  · exact absurd h ha
  · rfl

theorem toHereditaryTree_isValid_and_natVal {w₀ : ℕ} (hw : 2 ≤ w₀) (a : ℕ) :
    (toHereditaryTree w₀ hw a).isValid w₀ ∧ (toHereditaryTree w₀ hw a).natVal w₀ = a := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases ha : a = 0
    · subst ha
      simp [toHereditaryTree_zero]
    · rw [toHereditaryTree_ne_zero hw ha]
      set ds := Nat.digits w₀ a
      set terms := (List.finRange ds.length).map fun i : Fin ds.length ↦
        (ds[i], toHereditaryTree w₀ hw i.1)
      have hfst : terms.map Prod.fst = ds := by
        refine List.ext_getElem (by simp [terms]) ?_
        intro j h1 h2
        simp [terms]
      have hvalidTerms : HereditaryTree.isValidTerms w₀ 0 terms := by
        rw [HereditaryTree.isValidTerms_iff_getElem]
        intro j hj
        have hj' : j < ds.length := by simpa [terms] using hj
        have hrec := ih j (digit_idx_lt hw ha hj')
        have hdj : ds[j] < w₀ := Nat.digits_lt_base hw (List.getElem_mem hj')
        simpa [terms, hj'] using And.intro hdj (And.intro hrec.1 hrec.2)
      have hvalid : (HereditaryTree.node terms).isValid w₀ := by
        rw [HereditaryTree.isValid_node]
        refine ⟨?_, hvalidTerms⟩
        intro hne
        have hdne : ds ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr ha
        have hlast_ds : ds.getLast hdne ≠ 0 := Nat.getLast_digit_ne_zero w₀ ha
        have hlast_fst : (terms.map Prod.fst).getLast (by simpa using hne) =
            ds.getLast hdne := by
          simp [hfst]
        rw [List.getLast_map] at hlast_fst
        rwa [hlast_fst]
      refine ⟨hvalid, ?_⟩
      rw [HereditaryTree.natVal_of_isValid hvalid, hfst]
      exact Nat.ofDigits_digits w₀ a

theorem toHereditaryTree_isValid {w₀ : ℕ} (hw : 2 ≤ w₀) (a : ℕ) :
    (toHereditaryTree w₀ hw a).isValid w₀ :=
  (toHereditaryTree_isValid_and_natVal hw a).1

theorem toHereditaryTree_natVal {w₀ : ℕ} (hw : 2 ≤ w₀) (a : ℕ) :
    (toHereditaryTree w₀ hw a).natVal w₀ = a :=
  (toHereditaryTree_isValid_and_natVal hw a).2

theorem toHereditaryTree_eval {w₀ : ℕ} [Fact (2 ≤ w₀)] (n a : ℕ) :
    (toHereditaryTree w₀ Fact.out a).eval w₀ n = toNatLevel w₀ n a := by
  rw [HereditaryTree.eval_eq_toNatLevel, toHereditaryTree_natVal Fact.out a]

theorem eq_toHereditaryTree_of_isValid {w₀ : ℕ} (hw : 2 ≤ w₀) :
    ∀ (a : ℕ) (t : HereditaryTree), t.isValid w₀ → t.natVal w₀ = a →
      t = toHereditaryTree w₀ hw a := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro t ht hval
    rcases t with ⟨terms⟩
    have hnat : (HereditaryTree.node terms).natVal w₀ =
        Nat.ofDigits w₀ (terms.map Prod.fst) :=
      HereditaryTree.natVal_of_isValid ht
    rw [HereditaryTree.isValid_node] at ht
    have hdigits : terms.map Prod.fst = Nat.digits w₀ a := by
      rw [← hval, hnat]
      refine (Nat.digits_ofDigits w₀ hw (terms.map Prod.fst) ?_ ?_).symm
      · intro d hd
        rcases List.mem_map.mp hd with ⟨p, hp, rfl⟩
        rcases List.mem_iff_getElem.mp hp with ⟨j, hj, hjp⟩
        have hget := (HereditaryTree.isValidTerms_iff_getElem w₀ 0 terms).mp ht.2 j hj
        rw [← hjp]
        exact hget.1
      · intro hne
        have htne : terms ≠ [] := by
          intro hnil
          subst hnil
          exact hne rfl
        rw [List.getLast_map]
        exact ht.1 htne
    by_cases ha : a = 0
    · subst ha
      have hnil_map : terms.map Prod.fst = [] := by simpa using hdigits
      have hnil : terms = [] := List.map_eq_nil_iff.mp hnil_map
      subst hnil
      exact (toHereditaryTree_zero w₀ hw).symm
    · rw [toHereditaryTree_ne_zero hw ha]
      congr 1
      have hlen : terms.length = (Nat.digits w₀ a).length := by
        simpa using congrArg List.length hdigits
      refine List.ext_getElem (by simp [hlen]) ?_
      intro j hj1 hj2
      have hj_ds : j < (Nat.digits w₀ a).length := by simpa [hlen] using hj1
      have hget := (HereditaryTree.isValidTerms_iff_getElem w₀ 0 terms).mp ht.2 j hj1
      have hfst : terms[j].1 = (Nat.digits w₀ a)[j] := by
        have := congrArg (fun l ↦ l[j]?) hdigits
        simpa [hj1, hj_ds] using this
      have hsnd : terms[j].2 = toHereditaryTree w₀ hw j :=
        ih j (digit_idx_lt hw ha hj_ds) terms[j].2 hget.2.1 (by simpa using hget.2.2)
      refine Prod.ext ?_ ?_
      · simpa [hj_ds] using hfst
      · simpa [hj_ds] using hsnd

theorem exists_hereditaryTree_nat {w₀ : ℕ} (hw : 2 ≤ w₀) (a : ℕ) :
    ∃ t : HereditaryTree, t.isValid w₀ ∧ t.natVal w₀ = a :=
  ⟨toHereditaryTree w₀ hw a, toHereditaryTree_isValid hw a, toHereditaryTree_natVal hw a⟩

theorem exists_hereditaryTree (w₀ : ℕ) [Fact (2 ≤ w₀)] (a : ℕ) :
    ∃ t : HereditaryTree, t.isValid w₀ ∧ t.eval w₀ 0 = toNatLevel w₀ 0 a :=
  ⟨toHereditaryTree w₀ Fact.out a, toHereditaryTree_isValid Fact.out a,
    toHereditaryTree_eval 0 a⟩

theorem existsUnique_hereditaryTree (w₀ : ℕ) [Fact (2 ≤ w₀)] (a : ℕ) :
    ∃! t : HereditaryTree, t.isValid w₀ ∧ t.eval w₀ 0 = toNatLevel w₀ 0 a := by
  refine ⟨toHereditaryTree w₀ Fact.out a,
    ⟨toHereditaryTree_isValid Fact.out a, toHereditaryTree_eval 0 a⟩, ?_⟩
  rintro t ⟨ht, heval⟩
  rw [HereditaryTree.eval_eq_toNatLevel] at heval
  have hnat : t.natVal w₀ = a := by
    simpa [ofNatLevel_toNatLevel Fact.out] using congrArg (ofNatLevel w₀ 0) heval
  exact eq_toHereditaryTree_of_isValid Fact.out a t ht hnat

theorem exists_level_hereditaryTree {w₀ n : ℕ} [Fact (2 ≤ w₀)] (b : NatLevel w₀ n) :
    ∃ t : HereditaryTree, t.isValid w₀ ∧ t.eval w₀ n = b := by
  refine ⟨toHereditaryTree w₀ Fact.out (ofNatLevel w₀ n b),
    toHereditaryTree_isValid Fact.out _, ?_⟩
  rw [toHereditaryTree_eval, toNatLevel_ofNatLevel Fact.out]

theorem existsUnique_level_hereditaryTree {w₀ n : ℕ} [Fact (2 ≤ w₀)] (b : NatLevel w₀ n) :
    ∃! t : HereditaryTree, t.isValid w₀ ∧ t.eval w₀ n = b := by
  refine ⟨toHereditaryTree w₀ Fact.out (ofNatLevel w₀ n b),
    ⟨toHereditaryTree_isValid Fact.out _, by
      rw [toHereditaryTree_eval, toNatLevel_ofNatLevel Fact.out]⟩, ?_⟩
  rintro t ⟨ht, heval⟩
  rw [HereditaryTree.eval_eq_toNatLevel] at heval
  have hnat : t.natVal w₀ = ofNatLevel w₀ n b := by
    simpa [ofNatLevel_toNatLevel Fact.out] using congrArg (ofNatLevel w₀ n) heval
  exact eq_toHereditaryTree_of_isValid Fact.out (ofNatLevel w₀ n b) t ht hnat

/-! ### Worked Numerical Examples (`266` in Bases `3` and `2`) -/

section WorkedExamples

local instance instFactTwoLeThree : Fact (2 ≤ 3) := ⟨by decide⟩
local instance instFactTwoLeTwo : Fact (2 ≤ 2) := ⟨by decide⟩

theorem example_266_base3_partial :
    let ds : List ℕ := [2, 1, 2, 0, 0, 1]
    Nat.digits 3 266 = ds ∧
      seriesPartial 3 ds 0 = 2 ∧
      seriesPartial 3 ds 1 = F 3 0 (F 3 1 1 (E 3 1)) (seriesPartial 3 ds 0) ∧
      seriesPartial 3 ds 2 = F 3 0 (F 3 1 2 (E 3 2)) (seriesPartial 3 ds 1) ∧
      seriesPartial 3 ds 3 = seriesPartial 3 ds 2 ∧
      seriesPartial 3 ds 4 = seriesPartial 3 ds 3 ∧
      seriesPartial 3 ds 5 = F 3 0 (F 3 1 1 (E 3 5)) (seriesPartial 3 ds 4) ∧
      seriesPartial 3 ds 5 = 266 := by
  simp only [seriesPartial, F_zero, F_one, E_eq_pow]
  decide

theorem example_266_base3_scale5 :
    let es := ([2, 1] : List ℕ).map (toNatLevel 3 1)
    levelSeriesPartial 3 1 es 0 = toNatLevel 3 1 2 ∧
      levelSeriesPartial 3 1 es 1 =
        (toNatLevel 3 1 1 * (toNatLevel 3 2 1).castPred) + levelSeriesPartial 3 1 es 0 ∧
      levelSeriesPartial 3 1 es 1 = toNatLevel 3 1 5 ∧
      F 3 1 (F 3 2 (toNatLevel 3 1 1).val (toNatLevel 3 2 1).val)
        (levelSeriesPartial 3 1 es 0).val = (toNatLevel 3 1 5).val := by
  let es := ([2, 1] : List ℕ).map (toNatLevel 3 1)
  have h2 : levelSeriesPartial 3 1 es 1 = toNatLevel 3 1 5 := by
    rw [levelSeriesPartial_map_toNatLevel]; simp [seriesPartial]
  exact ⟨by simp, by simp, h2, by
    simpa [es] using
      (levelSeriesPartial_succ_val 3 1 es 0).symm.trans (congrArg Order.NatLevel.val h2)⟩

/-- Explicit canonical hereditary tree for `5` in base `3`. -/
def hereditary5Base3 : HereditaryTree :=
  .node [(2, .node []), (1, .node [(1, .node [])])]

/-- Explicit canonical hereditary tree for `266` in base `3` (`eq:nasa`). -/
def hereditary266Base3 : HereditaryTree :=
  .node
    [ (2, .node []), (1, .node [(1, .node [])]), (2, .node [(2, .node [])])
    , (0, .node [(0, .node []), (1, .node [(1, .node [])])])
    , (0, .node [(1, .node []), (1, .node [(1, .node [])])]), (1, hereditary5Base3) ]

theorem hereditary266Base3_valid_and_eval :
    hereditary266Base3.isValid 3 ∧ hereditary266Base3.eval 3 0 = toNatLevel 3 0 266 := by
  have hvalid : hereditary266Base3.isValid 3 := by simp [hereditary266Base3, hereditary5Base3]
  have hval : hereditary266Base3.natVal 3 = 266 := by simp [hereditary266Base3, hereditary5Base3]
  exact ⟨hvalid, by rw [HereditaryTree.eval_eq_toNatLevel, hval]⟩

theorem toHereditaryTree_266_base3 :
    toHereditaryTree 3 (by decide) 266 = hereditary266Base3 := by
  have hval : hereditary266Base3.natVal 3 = 266 := by simp [hereditary266Base3, hereditary5Base3]
  exact (eq_toHereditaryTree_of_isValid (by decide) 266 hereditary266Base3
    hereditary266Base3_valid_and_eval.1 hval).symm

theorem example_266_base2_partial :
    let ds : List ℕ := [0, 1, 0, 1, 0, 0, 0, 0, 1]
    Nat.digits 2 266 = ds ∧
      seriesPartial 2 ds 0 = 0 ∧
      seriesPartial 2 ds 1 = F 2 0 (F 2 1 1 (E 2 1)) (seriesPartial 2 ds 0) ∧
      seriesPartial 2 ds 2 = seriesPartial 2 ds 1 ∧
      seriesPartial 2 ds 3 = F 2 0 (F 2 1 1 (E 2 3)) (seriesPartial 2 ds 2) ∧
      seriesPartial 2 ds 4 = seriesPartial 2 ds 3 ∧
      seriesPartial 2 ds 5 = seriesPartial 2 ds 4 ∧
      seriesPartial 2 ds 6 = seriesPartial 2 ds 5 ∧
      seriesPartial 2 ds 7 = seriesPartial 2 ds 6 ∧
      seriesPartial 2 ds 8 = F 2 0 (F 2 1 1 (E 2 8)) (seriesPartial 2 ds 7) ∧
      seriesPartial 2 ds 8 = 266 := by
  simp only [seriesPartial, F_zero, F_one, E_eq_pow]; decide

theorem example_266_base2_scale3 :
    let es := ([1, 1] : List ℕ).map (toNatLevel 2 1)
    levelSeriesPartial 2 1 es 0 = toNatLevel 2 1 1 ∧
      levelSeriesPartial 2 1 es 1 =
        (toNatLevel 2 1 1 * (toNatLevel 2 2 1).castPred) + levelSeriesPartial 2 1 es 0 ∧
      levelSeriesPartial 2 1 es 1 = toNatLevel 2 1 3 ∧
      F 2 1 (F 2 2 (toNatLevel 2 1 1).val (toNatLevel 2 2 1).val)
        (levelSeriesPartial 2 1 es 0).val = (toNatLevel 2 1 3).val := by
  let es := ([1, 1] : List ℕ).map (toNatLevel 2 1)
  have h2 : levelSeriesPartial 2 1 es 1 = toNatLevel 2 1 3 := by
    rw [levelSeriesPartial_map_toNatLevel]; simp [seriesPartial]
  exact ⟨by simp, by simp, h2, by
    simpa [es] using
      (levelSeriesPartial_succ_val 2 1 es 0).symm.trans (congrArg Order.NatLevel.val h2)⟩

theorem example_266_base2_scale8 :
    let es := ([0, 0, 0, 1] : List ℕ).map (toNatLevel 2 1)
    levelSeriesPartial 2 1 es 0 = toNatLevel 2 1 0 ∧
      levelSeriesPartial 2 1 es 1 = levelSeriesPartial 2 1 es 0 ∧
      levelSeriesPartial 2 1 es 2 = levelSeriesPartial 2 1 es 1 ∧
      levelSeriesPartial 2 1 es 3 =
        (toNatLevel 2 1 1 * (toNatLevel 2 2 3).castPred) + levelSeriesPartial 2 1 es 2 ∧
      levelSeriesPartial 2 1 es 3 = toNatLevel 2 1 8 ∧
      F 2 1 (F 2 2 (toNatLevel 2 1 1).val (toNatLevel 2 2 3).val)
        (levelSeriesPartial 2 1 es 2).val = (toNatLevel 2 1 8).val := by
  let es := ([0, 0, 0, 1] : List ℕ).map (toNatLevel 2 1)
  have h1 : levelSeriesPartial 2 1 es 1 = levelSeriesPartial 2 1 es 0 := by
    rw [levelSeriesPartial_map_toNatLevel, levelSeriesPartial_map_toNatLevel]
    simp [seriesPartial]
  have h2 : levelSeriesPartial 2 1 es 2 = levelSeriesPartial 2 1 es 1 := by
    rw [levelSeriesPartial_map_toNatLevel, levelSeriesPartial_map_toNatLevel]
    simp [seriesPartial]
  have h4 : levelSeriesPartial 2 1 es 3 = toNatLevel 2 1 8 := by
    rw [levelSeriesPartial_map_toNatLevel]; simp [seriesPartial]
  exact ⟨by simp, h1, h2, by simp, h4, by
    simpa [es] using
      (levelSeriesPartial_succ_val 2 1 es 2).symm.trans (congrArg Order.NatLevel.val h4)⟩

theorem example_266_base2_scale8_exp3 :
    let es := ([1, 1] : List ℕ).map (toNatLevel 2 2)
    levelSeriesPartial 2 2 es 0 = toNatLevel 2 2 1 ∧
      levelSeriesPartial 2 2 es 1 =
        (toNatLevel 2 2 1 * (toNatLevel 2 3 1).castPred) + levelSeriesPartial 2 2 es 0 ∧
      levelSeriesPartial 2 2 es 1 = toNatLevel 2 2 3 ∧
      F 2 2 (F 2 3 (toNatLevel 2 2 1).val (toNatLevel 2 3 1).val)
        (levelSeriesPartial 2 2 es 0).val = (toNatLevel 2 2 3).val := by
  let es := ([1, 1] : List ℕ).map (toNatLevel 2 2)
  have h2 : levelSeriesPartial 2 2 es 1 = toNatLevel 2 2 3 := by
    rw [levelSeriesPartial_map_toNatLevel]; simp [seriesPartial]
  exact ⟨by simp, by simp, h2, by
    simpa [es] using
      (levelSeriesPartial_succ_val 2 2 es 0).symm.trans (congrArg Order.NatLevel.val h2)⟩

/-- Explicit canonical hereditary tree for `3` in base `2`. -/
def hereditary3Base2 : HereditaryTree :=
  .node [(1, .node []), (1, .node [(1, .node [])])]

/-- Explicit canonical hereditary tree for `8` in base `2` (`eq:solaris`). -/
def hereditary8Base2 : HereditaryTree :=
  .node
    [ (0, .node []), (0, .node [(1, .node [])])
    , (0, .node [(0, .node []), (1, .node [(1, .node [])])]), (1, hereditary3Base2) ]

/-- Explicit canonical hereditary tree for `266` in base `2` (`eq:spacex`). -/
def hereditary266Base2 : HereditaryTree :=
  .node
    [ (0, .node []), (1, .node [(1, .node [])])
    , (0, .node [(0, .node []), (1, .node [(1, .node [])])]), (1, hereditary3Base2)
    , (0, .node [(0, .node []), (0, .node [(1, .node [])]),
        (1, .node [(0, .node []), (1, .node [(1, .node [])])])])
    , (0, .node [(1, .node []), (0, .node [(1, .node [])]),
        (1, .node [(0, .node []), (1, .node [(1, .node [])])])])
    , (0, .node [(0, .node []), (1, .node [(1, .node [])]),
        (1, .node [(0, .node []), (1, .node [(1, .node [])])])])
    , (0, .node [(1, .node []), (1, .node [(1, .node [])]),
        (1, .node [(0, .node []), (1, .node [(1, .node [])])])])
    , (1, hereditary8Base2) ]

theorem hereditary266Base2_valid_and_eval :
    hereditary266Base2.isValid 2 ∧ hereditary266Base2.eval 2 0 = toNatLevel 2 0 266 := by
  have hvalid : hereditary266Base2.isValid 2 := by
    simp [hereditary266Base2, hereditary8Base2, hereditary3Base2]
  have hval : hereditary266Base2.natVal 2 = 266 := by
    simp [hereditary266Base2, hereditary8Base2, hereditary3Base2]
  exact ⟨hvalid, by rw [HereditaryTree.eval_eq_toNatLevel, hval]⟩

theorem toHereditaryTree_266_base2 :
    toHereditaryTree 2 (by decide) 266 = hereditary266Base2 := by
  have hval : hereditary266Base2.natVal 2 = 266 := by
    simp [hereditary266Base2, hereditary8Base2, hereditary3Base2]
  exact (eq_toHereditaryTree_of_isValid (by decide) 266 hereditary266Base2
    hereditary266Base2_valid_and_eval.1 hval).symm

end WorkedExamples

end Papers.arxiv_2012_04093
