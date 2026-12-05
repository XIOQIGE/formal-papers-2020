module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Altug Alkan, Nathan Fox, Orhan Ozgur Aybar,
   Zehra Akdeniz, "On Some Solutions to Hofstadter's $V$-Recurrence", arXiv:2002.03396,
   https://arxiv.org/abs/2002.03396v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2002_03396.GolombSystems
public import Papers.arxiv_2002_03396.VFamily
public import Papers.arxiv_2002_03396.HFamily

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Concrete Golomb-Interleaved Solutions to the $V$- and $H$-Recurrences

This module formalizes under standard Lean axioms the four concrete period-$5$ Golomb-interleaved
solutions to Hofstadter's $V$-recurrence and its companion $H$-recurrence studied by Altug Alkan,
Nathan Fox, Orhan Ozgur Aybar, and Zehra Akdeniz in "On Some Solutions to Hofstadter's
$V$-Recurrence" (`arXiv:2002.03396v1`), deriving each closed form directly from `thm_infv_single`,
`thm_infv`, `thm_infh`, and `thm_infh_single` and establishing intended-domain non-vacuity of all
four general family theorems alongside complete slow-Golomb-backed counterexample witnesses.

## Main declarations

- `Papers.arxiv_2002_03396.vSol1`, `Papers.arxiv_2002_03396.prop_v1`: infinite liveness and
  period-$5$ closed form of `generateV [4, 2, 5, 3, 1]` in terms of `(golombF1, golombG1)` via
  `thm_infv_single` at `(10, 1, -1, 12, 13, 2, 3, 1)`.
- `Papers.arxiv_2002_03396.vSol2`, `Papers.arxiv_2002_03396.prop_v2`: infinite liveness and
  period-$5$ closed form of `generateV [3, 1, 4, 2, 5, 3]` in terms of `(golombF2, golombG2)` via
  `thm_infv` at `(22, 1, -1, 17, 23, 2, 8, 2)`.
- `Papers.arxiv_2002_03396.hSol1`, `Papers.arxiv_2002_03396.prop_h1`,
  `Papers.arxiv_2002_03396.thm_infh_single_hSol1`: infinite liveness and period-$5$ closed form
  of `generateH [3, 1, 4, 2]` in terms of `(golombF1, golombG1)` via both `thm_infh` at
  `(12, 11, 14, 2, -2, 4, 1, 1)` and `thm_infh_single` at `(7, 6, 9, 2, -2, 4, 1, 1)`.
- `Papers.arxiv_2002_03396.hSol2`,
  `Papers.arxiv_2002_03396.counterexample_prop_h2_unshifted`,
  `Papers.arxiv_2002_03396.prop_h2`: concrete witness at `k = 3` for the index shift `k + 1` and
  repaired period-$5$ closed form of `generateH [4, 2, 5, 3, 1, 4, 7, 5]` in terms of
  `(golombF3, golombG3)` via `thm_infh` at `(25, 16, 19, 2, -2, 9, 6, 2)`.
- `Papers.arxiv_2002_03396.counterexample_thm_infv_full`,
  `Papers.arxiv_2002_03396.counterexample_thm_infh_full`: complete slow-Golomb-backed
  counterexample witnesses combining `vCounterIc` and `hCounterIc` with the proved slowness,
  asymptotic growth, and linear upper bounds of `(golombF2, golombG2)` and `(golombF1, golombG1)`.

## Source correspondence

- `AANFOOAZA_Vpaper.tex`, Section 3.2.1:
  - Proposition 4 (, lines 847-882): `vSol1`, `prop_v1`.
  - Proposition 5 (, lines 884-923): `vSol2`, `prop_v2`.
- `AANFOOAZA_Vpaper.tex`, Section 3.4:
  - Proposition 6 (, lines 1081-1116): `hSol1`, `prop_h1`,
    `thm_infh_single_hSol1`.
  - Proposition 7 (, lines 1118-1157): `hSol2`,
    `counterexample_prop_h2_unshifted`, `prop_h2`.

## Formalization Notes

In `arXiv:2002.03396v1`, Section 3.4, Proposition 7 (, lines 1118-1157) writes
$H_G(5k + 2) = 5 f(k) + 2$ and $H_G(5k + 4) = 5 g(k) - 2$ for $k \ge 3$. Because the five initial
terms extracted at $K = 25$ ($n_0 = 5$) occupy 1-based indices $1, \dots, 5$ of $(f, g)$,
re-indexing $25 + 5k'$ to $5k$ shifts the argument by $1$ to $5 f(k + 1) + 2$ and $5 g(k + 1) - 2$.
At $k = 3$, `counterexample_prop_h2_unshifted` verifies that $H_G(17) = 12 \ne 5 f(3) + 2 = 7$ and
$H_G(19) = 13 \ne 5 g(3) - 2 = 8$, while `prop_h2` establishes the shifted closed form for all
$k \ge 3$. In addition, `counterexample_thm_infv_full` and `counterexample_thm_infh_full` pair
`vCounterIc` and `hCounterIc` with the proved slowness, $\sqrt{(d_f + d_g)n}$ asymptotic growth,
and linear index bounds of `(golombF2, golombG2)` and `(golombF1, golombG1)` to give self-contained
counterexamples to the unamended single-term residue-$K+3$ hypotheses in Section 3.2 and
Section 3.3.
-/

public section

namespace Papers.arxiv_2002_03396

/-! ### Private prefix-extension and Golomb cast-alignment helpers -/

private lemma getElem?_eq_some_getD {l : List ℤ} {i : ℕ} (hi : i < l.length) :
    l[i]? = some (l.getD i 0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private def checkQrsPrefix (r s : ℕ) (ic pref : List ℤ) : Bool :=
  decide (ic.length ≤ pref.length ∧ 0 < r ∧ 0 < s) &&
    (List.range pref.length).all fun idx =>
      let n := idx + 1
      if n ≤ ic.length then ic[idx]? == pref[idx]?
      else
        decide (r < n ∧ s < n) &&
          let v₁ := pref.getD (n - r - 1) 0
          let v₂ := pref.getD (n - s - 1) 0
          let p₁ : ℤ := (n : ℤ) - v₁
          let p₂ : ℤ := (n : ℤ) - v₂
          decide (1 ≤ p₁ ∧ p₁ < (n : ℤ) ∧ 1 ≤ p₂ ∧ p₂ < (n : ℤ)) &&
            (pref[idx]? == some (pref.getD (p₁.toNat - 1) 0 + pref.getD (p₂.toNat - 1) 0))

private lemma generateQrs_prefix_eq_of_check {r s : ℕ} {ic pref : List ℤ}
    (h : checkQrsPrefix r s ic pref = true) :
    ∀ n : ℕ, generateQrs r s ic n = generateQrs r s pref n := by
  unfold checkQrsPrefix at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hlen, hr0, hs0⟩, hall⟩ := h
  refine generateQrs_prefix_eq r s ic pref hlen fun k hk1 hkle => ?_
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hrow := hall (k - 1) (by omega)
    have hk_eq : k - 1 + 1 = k := by omega
    rw [hk_eq] at hrow
    by_cases hle : k ≤ ic.length
    · simp only [hle, ↓reduceIte, beq_iff_eq] at hrow
      rw [generateQrs_of_le_length r s ic hk1 hle, hrow]
    · simp only [hle, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrow
      obtain ⟨⟨hrk, hsk⟩, ⟨hp₁a, hp₁b, hp₂a, hp₂b⟩, hval⟩ := hrow
      have hv₁ : generateQrs r s ic (k - r) = some (pref.getD (k - r - 1) 0) := by
        rw [ih (k - r) (by omega) (by omega) (by omega), getElem?_eq_some_getD (by omega)]
      have hv₂ : generateQrs r s ic (k - s) = some (pref.getD (k - s - 1) 0) := by
        rw [ih (k - s) (by omega) (by omega) (by omega), getElem?_eq_some_getD (by omega)]
      let p₁ : ℤ := (k : ℤ) - pref.getD (k - r - 1) 0
      let p₂ : ℤ := (k : ℤ) - pref.getD (k - s - 1) 0
      have hp₁_lt : p₁.toNat < k := (Int.toNat_lt (by omega)).2 hp₁b
      have hp₂_lt : p₂.toNat < k := (Int.toNat_lt (by omega)).2 hp₂b
      have hp₁_lo : 1 ≤ p₁.toNat := by have := (Int.le_toNat (by omega)).2 hp₁a; omega
      have hp₂_lo : 1 ≤ p₂.toNat := by have := (Int.le_toNat (by omega)).2 hp₂a; omega
      have hu₁ : generateQrs r s ic p₁.toNat = some (pref.getD (p₁.toNat - 1) 0) := by
        rw [ih p₁.toNat hp₁_lt hp₁_lo (by omega), getElem?_eq_some_getD (by omega)]
      have hu₂ : generateQrs r s ic p₂.toNat = some (pref.getD (p₂.toNat - 1) 0) := by
        rw [ih p₂.toNat hp₂_lt hp₂_lo (by omega), getElem?_eq_some_getD (by omega)]
      rw [hval]
      exact generateQrs_eq_some_of_step (by omega) hr0 hs0 hrk hsk
        hv₁ hv₂ hp₁a hp₁b hp₂a hp₂b hu₁ hu₂

private lemma generateV_prefix_eq_of_check {ic pref : List ℤ}
    (h : checkQrsPrefix 1 4 ic pref = true) (n : ℕ) :
    generateV ic n = generateV pref n := by
  rw [generateV_apply, generateV_apply]
  exact generateQrs_prefix_eq_of_check h n

private lemma generateH_prefix_eq_of_check {ic pref : List ℤ}
    (h : checkQrsPrefix 2 3 ic pref = true) (n : ℕ) :
    generateH ic n = generateH pref n := by
  rw [generateH_apply, generateH_apply]
  exact generateQrs_prefix_eq_of_check h n

private lemma evalV_of_le {ic : List ℤ} {n : ℕ} {v : ℤ}
    (hn1 : 1 ≤ n) (hn : n ≤ ic.length) (hget : ic[n - 1]? = some v) :
    generateV ic n = some v := by
  rw [generateV_of_le_length ic hn1 hn, hget]

private lemma evalH_of_le {ic : List ℤ} {n : ℕ} {v : ℤ}
    (hn1 : 1 ≤ n) (hn : n ≤ ic.length) (hget : ic[n - 1]? = some v) :
    generateH ic n = some v := by
  rw [generateH_of_le_length ic hn1 hn, hget]

private lemma isInfiniteSeq_of_pointwise_eq {s₁ s₂ : ℕ → Option ℤ}
    (heq : ∀ n : ℕ, s₁ n = s₂ n) (h₂ : IsInfiniteSeq s₂) :
    IsInfiniteSeq s₁ := by
  rw [isInfiniteSeq_def] at h₂ ⊢
  intro n hn
  rw [heq n]
  exact h₂ n hn

private lemma golombFG_eq_map_of_prefix {cf df cg dg : ℤ} {F G : ℕ → Option ℤ}
    {fIc₀ gIc₀ fIc' gIc' : List ℤ} {fRat gRat : List ℚ}
    (hF_def : F = golombIntF cf df cg dg fIc₀ gIc₀)
    (hG_def : G = golombIntG cf df cg dg fIc₀ gIc₀)
    (hlenF : fIc₀.length ≤ fIc'.length) (hlenG : gIc₀.length ≤ gIc'.length)
    (hprefF : ∀ k : ℕ, 1 ≤ k → k ≤ fIc'.length → F k = fIc'[k - 1]?)
    (hprefG : ∀ k : ℕ, 1 ≤ k → k ≤ gIc'.length → G k = gIc'[k - 1]?)
    (hfRat : fRat = fIc'.map Int.cast) (hgRat : gRat = gIc'.map Int.cast) (n : ℕ) :
    golombF cf df cg dg fRat gRat n = (F n).map Int.cast ∧
    golombG cf df cg dg fRat gRat n = (G n).map Int.cast := by
  have hpref := golombIntFG_prefix_eq cf df cg dg fIc₀ gIc₀ fIc' gIc' hlenF hlenG
    (fun k hk1 hk => hF_def ▸ hprefF k hk1 hk)
    (fun k hk1 hk => hG_def ▸ hprefG k hk1 hk) n
  rw [hfRat, hgRat, golombF_map_intCast, golombG_map_intCast, ← hpref.1, ← hpref.2,
    ← hF_def, ← hG_def]
  exact ⟨rfl, rfl⟩

private lemma map_intCast_eq_some {o : Option ℤ} {z : ℤ} (h : o = some z) :
    o.map (Int.cast : ℤ → ℚ) = some (z : ℚ) := by
  rw [h]; rfl

private lemma of_map_intCast_eq_some {o : Option ℤ} {z : ℤ}
    (h : o.map (Int.cast : ℤ → ℚ) = some (z : ℚ)) : o = some z := by
  cases o with
  | none => cases h
  | some w =>
    simp only [Option.map_some, Option.some.injEq, Int.cast_inj] at h
    exact congrArg some h

private lemma golombF_eq_some_of_map {cf df cg dg : ℤ} {fRat gRat : List ℚ}
    {F : ℕ → Option ℤ} {n : ℕ} {z : ℤ}
    (hmap : golombF cf df cg dg fRat gRat n = (F n).map Int.cast) (hz : F n = some z) :
    golombF cf df cg dg fRat gRat n = some (z : ℚ) := by
  rw [hmap]; exact map_intCast_eq_some hz

private lemma golombG_eq_some_of_map {cf df cg dg : ℤ} {fRat gRat : List ℚ}
    {G : ℕ → Option ℤ} {n : ℕ} {z : ℤ}
    (hmap : golombG cf df cg dg fRat gRat n = (G n).map Int.cast) (hz : G n = some z) :
    golombG cf df cg dg fRat gRat n = some (z : ℚ) := by
  rw [hmap]; exact map_intCast_eq_some hz

private lemma eq_some_of_golombF_map {cf df cg dg : ℤ} {fRat gRat : List ℚ}
    {F : ℕ → Option ℤ} {n : ℕ} {z : ℤ}
    (hmap : golombF cf df cg dg fRat gRat n = (F n).map Int.cast)
    (hq : golombF cf df cg dg fRat gRat n = some (z : ℚ)) : F n = some z := by
  rw [hmap] at hq; exact of_map_intCast_eq_some hq

private lemma eq_some_of_golombG_map {cf df cg dg : ℤ} {fRat gRat : List ℚ}
    {G : ℕ → Option ℤ} {n : ℕ} {z : ℤ}
    (hmap : golombG cf df cg dg fRat gRat n = (G n).map Int.cast)
    (hq : golombG cf df cg dg fRat gRat n = some (z : ℚ)) : G n = some z := by
  rw [hmap] at hq; exact of_map_intCast_eq_some hq

private lemma golombF1_ge1_bounds {m : ℕ} (hm : 1 ≤ m) :
    ∃ v : ℤ, golombF1 m = some v ∧ 0 ≤ v ∧ v ≤ (m : ℤ) - 1 := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · exact ⟨0, golombF1_one, by omega, by omega⟩
  · exact golombF1_bounds hm2

private lemma golombG1_ge1_bounds {m : ℕ} (hm : 1 ≤ m) :
    ∃ v : ℤ, golombG1 m = some v ∧ 1 ≤ v ∧ v ≤ (m : ℤ) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · exact ⟨1, golombG1_one, by omega, by omega⟩
  · obtain ⟨v, hv, hlo, hhi⟩ := golombG1_bounds hm2
    exact ⟨v, hv, hlo, by omega⟩

private lemma golombG2_ge4_bounds {m : ℕ} (hm : 4 ≤ m) :
    ∃ v : ℤ, golombG2 m = some v ∧ 1 ≤ v ∧ v ≤ (m : ℤ) - 1 := by
  rcases eq_or_lt_of_le hm with rfl | hm5
  · exact ⟨3, golombG2_four, by omega, by omega⟩
  · obtain ⟨v, hv, hlo, hhi⟩ := golombG2_bounds hm5
    exact ⟨v, hv, hlo, by omega⟩

/-! ### First concrete $V$-solution: `[4, 2, 5, 3, 1]` -/

/-- First concrete Golomb-interleaved $V$-recurrence sequence, generated from initial condition
`[4, 2, 5, 3, 1]`. -/
def vSol1 : ℕ → Option ℤ := generateV [4, 2, 5, 3, 1]

/-- Unfolding identity for `vSol1`. -/
theorem vSol1_def : vSol1 = generateV [4, 2, 5, 3, 1] := by rfl

/-- Pointwise unfolding identity for `vSol1`. -/
theorem vSol1_apply (n : ℕ) : vSol1 n = generateV [4, 2, 5, 3, 1] n := by rfl

/-- `vSol1` evaluates to `none` at index `0`. -/
@[simp] theorem vSol1_zero : vSol1 0 = none := by
  rw [vSol1_apply, generateV_zero]

private def vProp4Prefix : List ℤ := [4, 2, 5, 3, 1, 4, 7, 5, 8]

private lemma vSol1_eq_prefix (n : ℕ) : vSol1 n = generateV vProp4Prefix n := by
  rw [vSol1_apply]
  exact generateV_prefix_eq_of_check (by decide) n

private lemma golombFG_vProp4Prefix (n : ℕ) :
    golombF 0 0 0 1 (vFamilyFIc 10 1 vProp4Prefix) (vFamilyGIc 10 (-1) vProp4Prefix) n =
      (golombF1 n).map Int.cast ∧
    golombG 0 0 0 1 (vFamilyFIc 10 1 vProp4Prefix) (vFamilyGIc 10 (-1) vProp4Prefix) n =
      (golombG1 n).map Int.cast := by
  have hr1 : List.range ((10 - 1 : ℤ) / 5).toNat = [0] := rfl
  have hfRat : vFamilyFIc 10 1 vProp4Prefix = ([0] : List ℤ).map Int.cast := by
    rw [vFamilyFIc_def, hr1]; dsimp [vProp4Prefix, List.getD]; norm_num
  have hgRat : vFamilyGIc 10 (-1) vProp4Prefix = ([1] : List ℤ).map Int.cast := by
    rw [vFamilyGIc_def, hr1]; dsimp [vProp4Prefix, List.getD]; norm_num
  refine golombFG_eq_map_of_prefix golombF1_def golombG1_def (by decide) (by decide)
    (fun k hk1 hk => ?_) (fun k hk1 hk => ?_) hfRat hgRat n
  · simp at hk; obtain rfl : k = 1 := by omega
    exact golombF1_one
  · simp at hk; obtain rfl : k = 1 := by omega
    exact golombG1_one

/-- The initial condition `[4, 2, 5, 3, 1]` generates an infinite $V$-sequence whose period-$5$
residue classes for `k ≥ 1` are `5 * f(k) + 1`, `5 * g(k) - 1`, `5 * k + 2`, `5`, and `5 * k + 3`,
where `(f, g) = (golombF1, golombG1)` is the `(0, 0, 0, 1)` Golomb-like solution from `f(1) = 0`. -/
theorem prop_v1 :
    IsInfiniteSeq vSol1 ∧
    ∀ k : ℕ, 1 ≤ k → ∃ fk gk : ℤ,
      golombF1 k = some fk ∧ golombG1 k = some gk ∧
      vSol1 (5 * k) = some (5 * fk + 1) ∧
      vSol1 (5 * k + 1) = some (5 * gk - 1) ∧
      vSol1 (5 * k + 2) = some (5 * (k : ℤ) + 2) ∧
      vSol1 (5 * k + 3) = some 5 ∧
      vSol1 (5 * k + 4) = some (5 * (k : ℤ) + 3) := by
  have hlen : vProp4Prefix.length = 9 := rfl
  have hfam := thm_infv_single
    (K := 10) (b₀ := 1) (b₁ := -1) (b₂ := 12) (b₄ := 13) (af := 2) (ag := 3) (m := 1)
    (ic := vProp4Prefix)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) rfl
    (evalV_of_le (by omega) (by omega) rfl)
    (evalV_of_le (by omega) (by omega) rfl)
    ⟨4, 1, evalV_of_le (by omega) (by omega) rfl, evalV_of_le (by omega) (by omega) rfl, rfl⟩
    (fun i hi1 hi => by
      obtain rfl : i = 1 := by omega
      exact evalV_of_le (by omega) (by omega) rfl)
    (evalV_of_le (by omega) (by omega) rfl)
    (fun i hi1 hi => by
      obtain rfl : i = 1 := by omega
      exact evalV_of_le (by omega) (by omega) rfl)
    (fun n hn => by
      have hn2 : 2 ≤ n := by omega
      obtain ⟨fn, hfn, hfn_lo, hfn_hi⟩ := golombF1_bounds hn2
      obtain ⟨gn1, hgn1, hgn1_lo, hgn1_hi⟩ := golombG1_ge1_bounds (m := n - 1) (by omega)
      obtain ⟨gn, hgn, hgn_lo, hgn_hi⟩ := golombG1_bounds hn2
      exact ⟨fn, gn1, gn,
        golombF_eq_some_of_map (golombFG_vProp4Prefix n).1 hfn,
        golombG_eq_some_of_map (golombFG_vProp4Prefix (n - 1)).2 hgn1,
        golombG_eq_some_of_map (golombFG_vProp4Prefix n).2 hgn,
        by omega, by omega, by omega, by omega, by omega, by omega⟩)
  refine ⟨isInfiniteSeq_of_pointwise_eq vSol1_eq_prefix hfam.1, fun k hk => ?_⟩
  rcases eq_or_lt_of_le hk with rfl | hk2
  · refine ⟨0, 1, golombF1_one, golombG1_one, ?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [vSol1_eq_prefix] <;> exact evalV_of_le (by omega) (by omega) rfl
  · obtain ⟨fk, gk, hfk, hgk, h0, h1, h2, h3, h4⟩ := hfam.2 (k - 2)
    have hidxG : k - 2 + ((10 - 1 : ℤ) / 5).toNat + 1 = k := by omega
    refine ⟨fk, gk,
      eq_some_of_golombF_map (golombFG_vProp4Prefix k).1 (hidxG ▸ hfk),
      eq_some_of_golombG_map (golombFG_vProp4Prefix k).2 (hidxG ▸ hgk),
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [vSol1_eq_prefix, show 5 * k = (10 : ℤ).toNat + 5 * (k - 2) by omega]
      exact h0
    · rw [vSol1_eq_prefix, show 5 * k + 1 = (10 : ℤ).toNat + 5 * (k - 2) + 1 by omega]
      exact h1.trans (congrArg some (by omega))
    · rw [vSol1_eq_prefix, show 5 * k + 2 = (10 : ℤ).toNat + 5 * (k - 2) + 2 by omega]
      exact h2.trans (congrArg some (by omega))
    · rw [vSol1_eq_prefix, show 5 * k + 3 = (10 : ℤ).toNat + 5 * (k - 2) + 3 by omega]
      exact h3
    · rw [vSol1_eq_prefix, show 5 * k + 4 = (10 : ℤ).toNat + 5 * (k - 2) + 4 by omega]
      exact h4.trans (congrArg some (by omega))

/-! ### Second concrete $V$-solution: `[3, 1, 4, 2, 5, 3]` -/

/-- Second concrete Golomb-interleaved $V$-recurrence sequence, generated from initial condition
`[3, 1, 4, 2, 5, 3]`. -/
def vSol2 : ℕ → Option ℤ := generateV [3, 1, 4, 2, 5, 3]

/-- Unfolding identity for `vSol2`. -/
theorem vSol2_def : vSol2 = generateV [3, 1, 4, 2, 5, 3] := by rfl

/-- Pointwise unfolding identity for `vSol2`. -/
theorem vSol2_apply (n : ℕ) : vSol2 n = generateV [3, 1, 4, 2, 5, 3] n := by rfl

/-- `vSol2` evaluates to `none` at index `0`. -/
@[simp] theorem vSol2_zero : vSol2 0 = none := by
  rw [vSol2_apply, generateV_zero]

private def vProp5Prefix : List ℤ :=
  [3, 1, 4, 2, 5, 3, 6, 4, 7, 10, 8, 6, 9, 7, 10, 13, 6, 14, 12, 10, 18]

private lemma vSol2_eq_prefix (n : ℕ) : vSol2 n = generateV vProp5Prefix n := by
  rw [vSol2_apply]
  exact generateV_prefix_eq_of_check (by decide) n

private lemma golombFG2_prefix_match {fRat gRat : List ℚ}
    (hfRat : fRat = ([0, 1, 1, 1] : List ℤ).map Int.cast)
    (hgRat : gRat = ([1, 1, 2, 3] : List ℤ).map Int.cast) (n : ℕ) :
    golombF 0 0 0 2 fRat gRat n = (golombF2 n).map Int.cast ∧
    golombG 0 0 0 2 fRat gRat n = (golombG2 n).map Int.cast := by
  refine golombFG_eq_map_of_prefix golombF2_def golombG2_def (by decide) (by decide)
    (fun k hk1 hk => ?_) (fun k hk1 hk => ?_) hfRat hgRat n
  · simp at hk; interval_cases k
    · exact golombF2_one
    · exact golombF2_two
    · exact golombF2_three
    · exact golombF2_four
  · simp at hk; interval_cases k
    · exact golombG2_one
    · exact golombG2_two
    · exact golombG2_three
    · exact golombG2_four

private lemma golombFG_vProp5Prefix (n : ℕ) :
    golombF 0 0 0 2 (vFamilyFIc 22 1 vProp5Prefix) (vFamilyGIc 22 (-1) vProp5Prefix) n =
      (golombF2 n).map Int.cast ∧
    golombG 0 0 0 2 (vFamilyFIc 22 1 vProp5Prefix) (vFamilyGIc 22 (-1) vProp5Prefix) n =
      (golombG2 n).map Int.cast := by
  have hr4 : List.range ((22 - 1 : ℤ) / 5).toNat = [0, 1, 2, 3] := rfl
  have hfRat : vFamilyFIc 22 1 vProp5Prefix = ([0, 1, 1, 1] : List ℤ).map Int.cast := by
    rw [vFamilyFIc_def, hr4]; dsimp [vProp5Prefix, List.getD]; norm_num
  have hgRat : vFamilyGIc 22 (-1) vProp5Prefix = ([1, 1, 2, 3] : List ℤ).map Int.cast := by
    rw [vFamilyGIc_def, hr4]; dsimp [vProp5Prefix, List.getD]; norm_num
  exact golombFG2_prefix_match hfRat hgRat n

/-- The initial condition `[3, 1, 4, 2, 5, 3]` generates an infinite $V$-sequence whose period-$5$
residue classes for `k ≥ 2` are `10`, `5 * k - 2`, `5 * f(k + 1) + 1`, `5 * g(k + 1) - 1`, and
`5 * k - 3`, where `(f, g) = (golombF2, golombG2)` is the `(0, 0, 0, 2)` Golomb-like solution with
initial conditions `[0, 1, 1]` and `[1, 1, 2]`. -/
theorem prop_v2 :
    IsInfiniteSeq vSol2 ∧
    ∀ k : ℕ, 2 ≤ k → ∃ fk1 gk1 : ℤ,
      golombF2 (k + 1) = some fk1 ∧ golombG2 (k + 1) = some gk1 ∧
      vSol2 (5 * k) = some 10 ∧
      vSol2 (5 * k + 1) = some (5 * (k : ℤ) - 2) ∧
      vSol2 (5 * k + 2) = some (5 * fk1 + 1) ∧
      vSol2 (5 * k + 3) = some (5 * gk1 - 1) ∧
      vSol2 (5 * k + 4) = some (5 * (k : ℤ) - 3) := by
  have hlen : vProp5Prefix.length = 21 := rfl
  have hfam := thm_infv
    (K := 22) (b₀ := 1) (b₁ := -1) (b₂ := 17) (b₄ := 23) (af := 2) (ag := 8) (m := 2)
    (ic := vProp5Prefix)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) rfl
    (evalV_of_le (by omega) (by omega) rfl)
    (evalV_of_le (by omega) (by omega) rfl)
    ⟨4, 6, evalV_of_le (by omega) (by omega) rfl, evalV_of_le (by omega) (by omega) rfl, rfl⟩
    (fun i hi1 hi2 => by
      have hcases : i = 1 ∨ i = 2 := by omega
      rcases hcases with rfl | rfl <;> exact evalV_of_le (by omega) (by omega) rfl)
    (fun i hi1 hi2 => by
      have hcases : i = 1 ∨ i = 2 := by omega
      rcases hcases with rfl | rfl <;> exact evalV_of_le (by omega) (by omega) rfl)
    ⟨3, by omega, by omega,
      fun i hi1 hi3 => by
        have hcases : i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases hcases with rfl | rfl | rfl <;> exact evalV_of_le (by omega) (by omega) rfl,
      fun n hn => by
        have hn5 : 5 ≤ n := by omega
        obtain ⟨fn, hfn, hfn_lo, hfn_hi⟩ := golombF2_bounds hn5
        obtain ⟨gn1, hgn1, hgn1_lo, hgn1_hi⟩ := golombG2_ge4_bounds (m := n - 1) (by omega)
        obtain ⟨gn, hgn, hgn_lo, hgn_hi⟩ := golombG2_bounds hn5
        exact ⟨fn, gn1, gn,
          golombF_eq_some_of_map (golombFG_vProp5Prefix n).1 hfn,
          golombG_eq_some_of_map (golombFG_vProp5Prefix (n - 1)).2 hgn1,
          golombG_eq_some_of_map (golombFG_vProp5Prefix n).2 hgn,
          by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩⟩
  refine ⟨isInfiniteSeq_of_pointwise_eq vSol2_eq_prefix hfam.1, fun k hk => ?_⟩
  by_cases hk4 : k < 4
  · interval_cases k
    · refine ⟨1, 2, golombF2_three, golombG2_three, ?_, ?_, ?_, ?_, ?_⟩ <;>
        rw [vSol2_eq_prefix] <;> exact evalV_of_le (by omega) (by omega) rfl
    · refine ⟨1, 3, golombF2_four, golombG2_four, ?_, ?_, ?_, ?_, ?_⟩ <;>
        rw [vSol2_eq_prefix] <;> exact evalV_of_le (by omega) (by omega) rfl
  · obtain ⟨fk1, gk1, hfk1, hgk1, h0, h1, h2, _, _⟩ := hfam.2 (k - 4)
    have hidxG : k - 4 + ((22 - 1 : ℤ) / 5).toNat + 1 = k + 1 := by omega
    have hfk1' := eq_some_of_golombF_map (golombFG_vProp5Prefix (k + 1)).1 (hidxG ▸ hfk1)
    have hgk1' := eq_some_of_golombG_map (golombFG_vProp5Prefix (k + 1)).2 (hidxG ▸ hgk1)
    have hv2 : vSol2 (5 * k + 2) = some (5 * fk1 + 1) := by
      rw [vSol2_eq_prefix, show 5 * k + 2 = (22 : ℤ).toNat + 5 * (k - 4) by omega]
      exact h0
    have hv3 : vSol2 (5 * k + 3) = some (5 * gk1 - 1) := by
      rw [vSol2_eq_prefix, show 5 * k + 3 = (22 : ℤ).toNat + 5 * (k - 4) + 1 by omega]
      exact h1.trans (congrArg some (by omega))
    have hv4 : vSol2 (5 * k + 4) = some (5 * (k : ℤ) - 3) := by
      rw [vSol2_eq_prefix, show 5 * k + 4 = (22 : ℤ).toNat + 5 * (k - 4) + 2 by omega]
      exact h2.trans (congrArg some (by omega))
    rcases eq_or_lt_of_le (Nat.not_lt.1 hk4) with rfl | hk5
    · refine ⟨fk1, gk1, hfk1', hgk1', ?_, ?_, hv2, hv3, hv4⟩
      · rw [vSol2_eq_prefix]; exact evalV_of_le (by omega) (by omega) rfl
      · rw [vSol2_eq_prefix]; exact evalV_of_le (by omega) (by omega) rfl
    · obtain ⟨_, _, _, _, _, _, _, h3_prev, h4_prev⟩ := hfam.2 (k - 5)
      refine ⟨fk1, gk1, hfk1', hgk1', ?_, ?_, hv2, hv3, hv4⟩
      · rw [vSol2_eq_prefix, show 5 * k = (22 : ℤ).toNat + 5 * (k - 5) + 3 by omega]
        exact h3_prev
      · rw [vSol2_eq_prefix, show 5 * k + 1 = (22 : ℤ).toNat + 5 * (k - 5) + 4 by omega]
        exact h4_prev.trans (congrArg some (by omega))

/-! ### First concrete $H$-solution: `[3, 1, 4, 2]` -/

/-- First concrete Golomb-interleaved $H$-recurrence sequence, generated from initial condition
`[3, 1, 4, 2]`. -/
def hSol1 : ℕ → Option ℤ := generateH [3, 1, 4, 2]

/-- Unfolding identity for `hSol1`. -/
theorem hSol1_def : hSol1 = generateH [3, 1, 4, 2] := by rfl

/-- Pointwise unfolding identity for `hSol1`. -/
theorem hSol1_apply (n : ℕ) : hSol1 n = generateH [3, 1, 4, 2] n := by rfl

/-- `hSol1` evaluates to `none` at index `0`. -/
@[simp] theorem hSol1_zero : hSol1 0 = none := by
  rw [hSol1_apply, generateH_zero]

private lemma hSol1_eq_hProp6Prefix (n : ℕ) : hSol1 n = generateH hProp6Prefix n := by
  rw [hSol1_apply, hProp6Prefix_def]
  exact generateH_prefix_eq_of_check (by decide) n

private lemma golombFG1_prefix2_match {fRat gRat : List ℚ}
    (hfRat : fRat = ([0, 1] : List ℤ).map Int.cast)
    (hgRat : gRat = ([1, 1] : List ℤ).map Int.cast) (n : ℕ) :
    golombF 0 0 0 1 fRat gRat n = (golombF1 n).map Int.cast ∧
    golombG 0 0 0 1 fRat gRat n = (golombG1 n).map Int.cast := by
  refine golombFG_eq_map_of_prefix golombF1_def golombG1_def (by decide) (by decide)
    (fun k hk1 hk => ?_) (fun k hk1 hk => ?_) hfRat hgRat n
  · simp at hk; interval_cases k
    · exact golombF1_one
    · exact golombF1_two
  · simp at hk; interval_cases k
    · exact golombG1_one
    · exact golombG1_two

private lemma golombFG_hProp6Prefix (n : ℕ) :
    golombF 0 0 0 1 (hFamilyFIc 12 2 hProp6Prefix) (hFamilyGIc 12 (-2) hProp6Prefix) n =
      (golombF1 n).map Int.cast ∧
    golombG 0 0 0 1 (hFamilyFIc 12 2 hProp6Prefix) (hFamilyGIc 12 (-2) hProp6Prefix) n =
      (golombG1 n).map Int.cast := by
  have hr2 : List.range ((12 + 1 : ℤ) / 5).toNat = [0, 1] := rfl
  have hfRat : hFamilyFIc 12 2 hProp6Prefix = ([0, 1] : List ℤ).map Int.cast := by
    rw [hFamilyFIc_def, hr2, hProp6Prefix_def]; norm_num
  have hgRat : hFamilyGIc 12 (-2) hProp6Prefix = ([1, 1] : List ℤ).map Int.cast := by
    rw [hFamilyGIc_def, hr2, hProp6Prefix_def]; norm_num
  exact golombFG1_prefix2_match hfRat hgRat n

/-- The initial condition `[3, 1, 4, 2]` generates an infinite $H$-sequence whose period-$5$
residue classes for `k ≥ 1` are `5`, `5 * g(k) - 2`, `5 * k + 1`, `5 * k + 4`, and
`5 * f(k + 1) + 2`, where `(f, g) = (golombF1, golombG1)` is the `(0, 0, 0, 1)` Golomb-like
solution from `f(1) = 0`. -/
theorem prop_h1 :
    IsInfiniteSeq hSol1 ∧
    ∀ k : ℕ, 1 ≤ k → ∃ gk fk1 : ℤ,
      golombG1 k = some gk ∧ golombF1 (k + 1) = some fk1 ∧
      hSol1 (5 * k) = some 5 ∧
      hSol1 (5 * k + 1) = some (5 * gk - 2) ∧
      hSol1 (5 * k + 2) = some (5 * (k : ℤ) + 1) ∧
      hSol1 (5 * k + 3) = some (5 * (k : ℤ) + 4) ∧
      hSol1 (5 * k + 4) = some (5 * fk1 + 2) := by
  have h11 : ∀ n : ℕ, {v : ℤ} → 1 ≤ n → n ≤ 11 →
      ([3, 1, 4, 2, 5, 3, 6, 9, 7, 5, 3] : List ℤ)[n - 1]? = some v →
      generateH hProp6Prefix n = some v := fun n {_} hn1 hn hget => by
    rw [hProp6Prefix_def]; exact evalH_of_le hn1 hn hget
  have hfam := thm_infh
    (K := 12) (b₀ := 11) (b₁ := 14) (b₂ := 2) (b₄ := -2) (af := 4) (ag := 1) (m := 1)
    (ic := hProp6Prefix)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by simp)
    (h11 3 (by omega) (by omega) rfl)
    (h11 2 (by omega) (by omega) rfl)
    ⟨2, 3, h11 4 (by omega) (by omega) rfl, h11 1 (by omega) (by omega) rfl, rfl⟩
    (fun i hi1 hi => by
      obtain rfl : i = 1 := by omega
      exact h11 7 (by omega) (by omega) rfl)
    (fun i hi1 hi => by
      obtain rfl : i = 1 := by omega
      exact h11 8 (by omega) (by omega) rfl)
    ⟨2, by omega, by omega,
      fun i hi1 hi2 => by
        have hcases : i = 1 ∨ i = 2 := by omega
        rcases hcases with rfl | rfl
        · exact h11 10 (by omega) (by omega) rfl
        · exact h11 5 (by omega) (by omega) rfl,
      fun n hn => by
        have hn3 : 3 ≤ n := by omega
        obtain ⟨fn1, hfn1, hfn1_lo, hfn1_hi⟩ := golombF1_prev_bounds hn3
        obtain ⟨fn, hfn, hfn_lo, hfn_hi⟩ := golombF1_bounds (n := n) (by omega)
        obtain ⟨gn1, hgn1, hgn1_lo, hgn1_hi⟩ := golombG1_bounds (n := n - 1) (by omega)
        obtain ⟨gn, hgn, _, _⟩ := golombG1_bounds (n := n) (by omega)
        exact ⟨fn1, fn, gn1, gn,
          golombF_eq_some_of_map (golombFG_hProp6Prefix (n - 1)).1 hfn1,
          golombF_eq_some_of_map (golombFG_hProp6Prefix n).1 hfn,
          golombG_eq_some_of_map (golombFG_hProp6Prefix (n - 1)).2 hgn1,
          golombG_eq_some_of_map (golombFG_hProp6Prefix n).2 hgn,
          by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩⟩
  refine ⟨isInfiniteSeq_of_pointwise_eq hSol1_eq_hProp6Prefix hfam.1, fun k hk => ?_⟩
  rcases eq_or_lt_of_le hk with rfl | hk2
  · refine ⟨1, 1, golombG1_one, golombF1_two, ?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [hSol1_eq_hProp6Prefix] <;> exact h11 _ (by omega) (by omega) rfl
  · obtain ⟨fk1, _, hfk1, _, h0, h1, h2, _, _⟩ := hfam.2 (k - 2)
    have hidxF : k - 2 + ((12 + 1 : ℤ) / 5).toNat + 1 = k + 1 := by omega
    have hfk1' := eq_some_of_golombF_map (golombFG_hProp6Prefix (k + 1)).1 (hidxF ▸ hfk1)
    have hh2 : hSol1 (5 * k + 2) = some (5 * (k : ℤ) + 1) := by
      rw [hSol1_eq_hProp6Prefix, show 5 * k + 2 = (12 : ℤ).toNat + 5 * (k - 2) by omega]
      exact h0.trans (congrArg some (by omega))
    have hh3 : hSol1 (5 * k + 3) = some (5 * (k : ℤ) + 4) := by
      rw [hSol1_eq_hProp6Prefix, show 5 * k + 3 = (12 : ℤ).toNat + 5 * (k - 2) + 1 by omega]
      exact h1.trans (congrArg some (by omega))
    have hh4 : hSol1 (5 * k + 4) = some (5 * fk1 + 2) := by
      rw [hSol1_eq_hProp6Prefix, show 5 * k + 4 = (12 : ℤ).toNat + 5 * (k - 2) + 2 by omega]
      exact h2
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk2) with rfl | hk3
    · refine ⟨1, fk1, golombG1_two, hfk1', ?_, ?_, hh2, hh3, hh4⟩ <;>
        rw [hSol1_eq_hProp6Prefix] <;> exact h11 _ (by omega) (by omega) rfl
    · obtain ⟨_, gk, _, hgk, _, _, _, h3_prev, h4_prev⟩ := hfam.2 (k - 3)
      have hidxG : k - 3 + ((12 + 1 : ℤ) / 5).toNat + 1 = k := by omega
      have hgk' := eq_some_of_golombG_map (golombFG_hProp6Prefix k).2 (hidxG ▸ hgk)
      refine ⟨gk, fk1, hgk', hfk1', ?_, ?_, hh2, hh3, hh4⟩
      · rw [hSol1_eq_hProp6Prefix, show 5 * k = (12 : ℤ).toNat + 5 * (k - 3) + 3 by omega]
        exact h3_prev
      · rw [hSol1_eq_hProp6Prefix, show 5 * k + 1 = (12 : ℤ).toNat + 5 * (k - 3) + 4 by omega]
        exact h4_prev.trans (congrArg some (by omega))

private def hProp6SinglePrefix : List ℤ := [3, 1, 4, 2, 5, 3]

private lemma hSol1_eq_singlePrefix (n : ℕ) : hSol1 n = generateH hProp6SinglePrefix n := by
  rw [hSol1_apply]
  exact generateH_prefix_eq_of_check (by decide) n

/-- Direct application of `thm_infh_single` (`r₃ = 1`) to `hSol1` on the 6-term prefix
`[3, 1, 4, 2, 5, 3]` at parameter tuple `(K, b₀, b₁, b₂, b₄, af, ag, m) =
(7, 6, 9, 2, -2, 4, 1, 1)`, witnessing intended-domain non-vacuity of the single-term
specialization `thm_infh_single`. -/
theorem thm_infh_single_hSol1 :
    IsInfiniteSeq hSol1 ∧
    ∀ k : ℕ, ∃ fk gk : ℤ,
      golombF1 (k + 2) = some fk ∧ golombG1 (k + 2) = some gk ∧
      hSol1 (7 + 5 * k) = some (5 * (k : ℤ) + 6) ∧
      hSol1 (7 + 5 * k + 1) = some (5 * (k : ℤ) + 9) ∧
      hSol1 (7 + 5 * k + 2) = some (5 * fk + 2) ∧
      hSol1 (7 + 5 * k + 3) = some 5 ∧
      hSol1 (7 + 5 * k + 4) = some (5 * gk - 2) := by
  have hlen : hProp6SinglePrefix.length = 6 := rfl
  have hr1 : List.range ((7 + 1 : ℤ) / 5).toNat = [0] := rfl
  have hfRat : hFamilyFIc 7 2 hProp6SinglePrefix = ([0] : List ℤ).map Int.cast := by
    rw [hFamilyFIc_def, hr1]; dsimp [hProp6SinglePrefix, List.getD]; norm_num
  have hgRat : hFamilyGIc 7 (-2) hProp6SinglePrefix = ([1] : List ℤ).map Int.cast := by
    rw [hFamilyGIc_def, hr1]; dsimp [hProp6SinglePrefix, List.getD]; norm_num
  have hFG : ∀ n : ℕ,
      golombF 0 0 0 1 (hFamilyFIc 7 2 hProp6SinglePrefix)
        (hFamilyGIc 7 (-2) hProp6SinglePrefix) n = (golombF1 n).map Int.cast ∧
      golombG 0 0 0 1 (hFamilyFIc 7 2 hProp6SinglePrefix)
        (hFamilyGIc 7 (-2) hProp6SinglePrefix) n = (golombG1 n).map Int.cast :=
    golombFG_eq_map_of_prefix golombF1_def golombG1_def (by decide) (by decide)
      (fun k hk1 hk => by simp at hk; obtain rfl : k = 1 := (by omega); exact golombF1_one)
      (fun k hk1 hk => by simp at hk; obtain rfl : k = 1 := (by omega); exact golombG1_one)
      hfRat hgRat
  have hfam := thm_infh_single
    (K := 7) (b₀ := 6) (b₁ := 9) (b₂ := 2) (b₄ := -2) (af := 4) (ag := 1) (m := 1)
    (ic := hProp6SinglePrefix)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) rfl
    (evalH_of_le (by omega) (by omega) rfl)
    (evalH_of_le (by omega) (by omega) rfl)
    ⟨2, 3, evalH_of_le (by omega) (by omega) rfl, evalH_of_le (by omega) (by omega) rfl, rfl⟩
    (fun i hi1 hi => by
      obtain rfl : i = 1 := by omega
      exact evalH_of_le (by omega) (by omega) rfl)
    (fun i hi1 hi => by
      obtain rfl : i = 1 := by omega
      exact evalH_of_le (by omega) (by omega) rfl)
    (evalH_of_le (by omega) (by omega) rfl)
    (fun n hn => by
      have hn2 : 2 ≤ n := by omega
      obtain ⟨fn1, hfn1, hfn1_lo, hfn1_hi⟩ := golombF1_ge1_bounds (m := n - 1) (by omega)
      obtain ⟨fn, hfn, hfn_lo, hfn_hi⟩ := golombF1_bounds hn2
      obtain ⟨gn1, hgn1, hgn1_lo, hgn1_hi⟩ := golombG1_ge1_bounds (m := n - 1) (by omega)
      obtain ⟨gn, hgn, _, _⟩ := golombG1_bounds hn2
      exact ⟨fn1, fn, gn1, gn,
        golombF_eq_some_of_map (hFG (n - 1)).1 hfn1,
        golombF_eq_some_of_map (hFG n).1 hfn,
        golombG_eq_some_of_map (hFG (n - 1)).2 hgn1,
        golombG_eq_some_of_map (hFG n).2 hgn,
        by omega, by omega, by omega, by omega, by omega, by omega⟩)
  refine ⟨isInfiniteSeq_of_pointwise_eq hSol1_eq_singlePrefix hfam.1, fun k => ?_⟩
  obtain ⟨fk, gk, hfk, hgk, h0, h1, h2, h3, h4⟩ := hfam.2 k
  have hidx : k + ((7 + 1 : ℤ) / 5).toNat + 1 = k + 2 := by omega
  refine ⟨fk, gk,
    eq_some_of_golombF_map (hFG (k + 2)).1 (hidx ▸ hfk),
    eq_some_of_golombG_map (hFG (k + 2)).2 (hidx ▸ hgk),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hSol1_eq_singlePrefix]; exact h0
  · rw [hSol1_eq_singlePrefix]; exact h1
  · rw [hSol1_eq_singlePrefix]; exact h2
  · rw [hSol1_eq_singlePrefix]; exact h3
  · rw [hSol1_eq_singlePrefix]; exact h4.trans (congrArg some (by omega))

/-! ### Second concrete $H$-solution: `[4, 2, 5, 3, 1, 4, 7, 5]` -/

/-- Second concrete Golomb-interleaved $H$-recurrence sequence, generated from initial condition
`[4, 2, 5, 3, 1, 4, 7, 5]`. -/
def hSol2 : ℕ → Option ℤ := generateH [4, 2, 5, 3, 1, 4, 7, 5]

/-- Unfolding identity for `hSol2`. -/
theorem hSol2_def : hSol2 = generateH [4, 2, 5, 3, 1, 4, 7, 5] := by rfl

/-- Pointwise unfolding identity for `hSol2`. -/
theorem hSol2_apply (n : ℕ) : hSol2 n = generateH [4, 2, 5, 3, 1, 4, 7, 5] n := by rfl

/-- `hSol2` evaluates to `none` at index `0`. -/
@[simp] theorem hSol2_zero : hSol2 0 = none := by
  rw [hSol2_apply, generateH_zero]

private def hProp7Prefix : List ℤ :=
  [4, 2, 5, 3, 1, 4, 7, 5, 3, 6, 9, 7, 10, 8, 6, 9, 12, 10, 13, 11, 14, 12, 10, 13]

private lemma hSol2_eq_prefix (n : ℕ) : hSol2 n = generateH hProp7Prefix n := by
  rw [hSol2_apply]
  exact generateH_prefix_eq_of_check (by decide) n

/-- Concrete witness at `k = 3` that the Golomb-governed branches `hSol2 (5 * k + 2)` and
`hSol2 (5 * k + 4)` evaluate `golombF3` and `golombG3` at `k + 1` rather than `k`:
`hSol2 17 = some 12 ≠ some (5 * f(3) + 2)` and `hSol2 19 = some 13 ≠ some (5 * g(3) - 2)`. -/
theorem counterexample_prop_h2_unshifted :
    hSol2 (5 * 3 + 2) = some 12 ∧
    golombF3 3 = some 1 ∧
    hSol2 (5 * 3 + 2) ≠ some (5 * (1 : ℤ) + 2) ∧
    hSol2 (5 * 3 + 4) = some 13 ∧
    golombG3 3 = some 2 ∧
    hSol2 (5 * 3 + 4) ≠ some (5 * (2 : ℤ) - 2) := by
  have h17 : hSol2 (5 * 3 + 2) = some 12 := by
    rw [hSol2_eq_prefix]; exact evalH_of_le (by omega) (by decide) rfl
  have h19 : hSol2 (5 * 3 + 4) = some 13 := by
    rw [hSol2_eq_prefix]; exact evalH_of_le (by omega) (by decide) rfl
  refine ⟨h17, golombF3_three, ?_, h19, golombG3_three, ?_⟩
  · rw [h17]; decide
  · rw [h19]; decide

private lemma golombFG_hProp7Prefix (n : ℕ) :
    golombF 0 1 0 2 (hFamilyFIc 25 2 hProp7Prefix) (hFamilyGIc 25 (-2) hProp7Prefix) n =
      (golombF3 n).map Int.cast ∧
    golombG 0 1 0 2 (hFamilyFIc 25 2 hProp7Prefix) (hFamilyGIc 25 (-2) hProp7Prefix) n =
      (golombG3 n).map Int.cast := by
  have hr5 : List.range ((25 + 1 : ℤ) / 5).toNat = [0, 1, 2, 3, 4] := rfl
  have hfRat : hFamilyFIc 25 2 hProp7Prefix = ([0, 1, 1, 2, 2] : List ℤ).map Int.cast := by
    rw [hFamilyFIc_def, hr5]; dsimp [hProp7Prefix, List.getD]; norm_num
  have hgRat : hFamilyGIc 25 (-2) hProp7Prefix = ([1, 1, 2, 3, 3] : List ℤ).map Int.cast := by
    rw [hFamilyGIc_def, hr5]; dsimp [hProp7Prefix, List.getD]; norm_num
  refine golombFG_eq_map_of_prefix golombF3_def golombG3_def (by decide) (by decide)
    (fun k hk1 hk => ?_) (fun k hk1 hk => ?_) hfRat hgRat n
  · simp at hk; interval_cases k
    · exact golombF3_one
    · exact golombF3_two
    · exact golombF3_three
    · exact golombF3_four
    · exact golombF3_five
  · simp at hk; interval_cases k
    · exact golombG3_one
    · exact golombG3_two
    · exact golombG3_three
    · exact golombG3_four
    · exact golombG3_five

/-- The initial condition `[4, 2, 5, 3, 1, 4, 7, 5]` generates an infinite $H$-sequence whose
period-$5$ residue classes for `k ≥ 3` are `5 * k - 9`, `5 * k - 6`, `5 * f(k + 1) + 2`, `10`, and
`5 * g(k + 1) - 2`, where `(f, g) = (golombF3, golombG3)` is the `(0, 1, 0, 2)` Golomb-like
solution with initial conditions `[0, 1, 1]` and `[1, 1, 2]`. -/
theorem prop_h2 :
    IsInfiniteSeq hSol2 ∧
    ∀ k : ℕ, 3 ≤ k → ∃ fk1 gk1 : ℤ,
      golombF3 (k + 1) = some fk1 ∧ golombG3 (k + 1) = some gk1 ∧
      hSol2 (5 * k) = some (5 * (k : ℤ) - 9) ∧
      hSol2 (5 * k + 1) = some (5 * (k : ℤ) - 6) ∧
      hSol2 (5 * k + 2) = some (5 * fk1 + 2) ∧
      hSol2 (5 * k + 3) = some 10 ∧
      hSol2 (5 * k + 4) = some (5 * gk1 - 2) := by
  have hlen : hProp7Prefix.length = 24 := rfl
  have hG3_inf : IsInfiniteSeq golombG3 := (isSlowSeq_iff _).1 isSlowSeq_golombG3 |>.1
  have hfam := thm_infh
    (K := 25) (b₀ := 16) (b₁ := 19) (b₂ := 2) (b₄ := -2) (af := 9) (ag := 6) (m := 2)
    (ic := hProp7Prefix)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) rfl
    (evalH_of_le (by omega) (by omega) rfl)
    (evalH_of_le (by omega) (by omega) rfl)
    ⟨7, 3, evalH_of_le (by omega) (by omega) rfl, evalH_of_le (by omega) (by omega) rfl, rfl⟩
    (fun i hi1 hi2 => by
      have hcases : i = 1 ∨ i = 2 := by omega
      rcases hcases with rfl | rfl <;> exact evalH_of_le (by omega) (by omega) rfl)
    (fun i hi1 hi2 => by
      have hcases : i = 1 ∨ i = 2 := by omega
      rcases hcases with rfl | rfl <;> exact evalH_of_le (by omega) (by omega) rfl)
    ⟨3, by omega, by omega,
      fun i hi1 hi3 => by
        have hcases : i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases hcases with rfl | rfl | rfl <;> exact evalH_of_le (by omega) (by omega) rfl,
      fun n hn => by
        have hn6 : 6 ≤ n := by omega
        obtain ⟨fn1, hfn1, hfn1_lo, hfn1_hi⟩ := golombF3_prev_bounds hn6
        obtain ⟨fn, hfn, hfn_lo, hfn_hi⟩ := golombF3_bounds hn6
        obtain ⟨gn1, hgn1, hgn1_lo, hgn1_hi⟩ := golombG3_prev_bounds hn6
        obtain ⟨gn, hgn⟩ := (isInfiniteSeq_iff _).1 hG3_inf n (by omega)
        exact ⟨fn1, fn, gn1, gn,
          golombF_eq_some_of_map (golombFG_hProp7Prefix (n - 1)).1 hfn1,
          golombF_eq_some_of_map (golombFG_hProp7Prefix n).1 hfn,
          golombG_eq_some_of_map (golombFG_hProp7Prefix (n - 1)).2 hgn1,
          golombG_eq_some_of_map (golombFG_hProp7Prefix n).2 hgn,
          by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩⟩
  refine ⟨isInfiniteSeq_of_pointwise_eq hSol2_eq_prefix hfam.1, fun k hk => ?_⟩
  by_cases hk5 : k < 5
  · interval_cases k
    · refine ⟨2, 3, golombF3_four, golombG3_four, ?_, ?_, ?_, ?_, ?_⟩ <;>
        rw [hSol2_eq_prefix] <;> exact evalH_of_le (by omega) (by omega) rfl
    · refine ⟨2, 3, golombF3_five, golombG3_five, ?_, ?_, ?_, ?_, ?_⟩ <;>
        rw [hSol2_eq_prefix] <;> exact evalH_of_le (by omega) (by omega) rfl
  · obtain ⟨fk1, gk1, hfk1, hgk1, h0, h1, h2, h3, h4⟩ := hfam.2 (k - 5)
    have hidx : k - 5 + ((25 + 1 : ℤ) / 5).toNat + 1 = k + 1 := by omega
    refine ⟨fk1, gk1,
      eq_some_of_golombF_map (golombFG_hProp7Prefix (k + 1)).1 (hidx ▸ hfk1),
      eq_some_of_golombG_map (golombFG_hProp7Prefix (k + 1)).2 (hidx ▸ hgk1),
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [hSol2_eq_prefix, show 5 * k = (25 : ℤ).toNat + 5 * (k - 5) by omega]
      exact h0.trans (congrArg some (by omega))
    · rw [hSol2_eq_prefix, show 5 * k + 1 = (25 : ℤ).toNat + 5 * (k - 5) + 1 by omega]
      exact h1.trans (congrArg some (by omega))
    · rw [hSol2_eq_prefix, show 5 * k + 2 = (25 : ℤ).toNat + 5 * (k - 5) + 2 by omega]
      exact h2
    · rw [hSol2_eq_prefix, show 5 * k + 3 = (25 : ℤ).toNat + 5 * (k - 5) + 3 by omega]
      exact h3
    · rw [hSol2_eq_prefix, show 5 * k + 4 = (25 : ℤ).toNat + 5 * (k - 5) + 4 by omega]
      exact h4.trans (congrArg some (by omega))

/-! ### Complete slow-Golomb-backed counterexamples for the $V$- and $H$-families -/

/-- Complete slow-Golomb-backed counterexample at `(K, b₀, b₁, b₂, b₄, af, ag, m) =
(22, 1, -1, 17, 23, 2, 8, 2)`: `vCounterIc` has length `21`, satisfies every parameter congruence
and inequality, satisfies all six initial-condition equations (including
`generateV vCounterIc 20 = some 10`), and yields extracted Golomb-like sequences identical to
`(golombF2, golombG2)`—which are slow, have asymptotic growth $\sqrt{2n}$, and satisfy
`fn ≤ n`, `gn1 ≤ n`, and `gn ≤ n` for all `n > 4`—yet produces
`generateV vCounterIc 24 = some 22 ≠ some 17`. -/
theorem counterexample_thm_infv_full :
    vCounterIc.length = (22 - 1 : ℤ).toNat ∧
    ((1 : ℤ) % 5 = 1 ∧ (-1 : ℤ) % 5 = 4 ∧
      (17 : ℤ) % 5 = 2 ∧ (7 : ℤ) ≤ 17 ∧ (17 : ℤ) < 22 + 3 ∧
      (23 : ℤ) % 5 = 3 ∧ (8 : ℤ) ≤ 23 ∧ (23 : ℤ) < 22 + 5 ∧
      (2 : ℤ) % 5 = 2 ∧ (8 : ℤ) % 5 = 3 ∧ (0 : ℤ) < 2 + 8 ∧ (1 : ℤ) ≤ 2) ∧
    generateV vCounterIc (22 + 5 - 23 : ℤ).toNat = some 2 ∧
    generateV vCounterIc (22 + 6 - 17 : ℤ).toNat = some 8 ∧
    (∃ u₁ u₂ : ℤ,
      generateV vCounterIc (22 + 3 - 17 : ℤ).toNat = some u₁ ∧
      generateV vCounterIc (22 + 8 - 23 : ℤ).toNat = some u₂ ∧ u₁ + u₂ = 5 * 2) ∧
    (∀ i : ℤ, 1 ≤ i → i ≤ 2 →
      generateV vCounterIc (22 + 2 - 5 * i).toNat = some (17 - 5 * i)) ∧
    generateV vCounterIc 20 = some 10 ∧
    (∀ i : ℤ, 1 ≤ i → i ≤ 2 →
      generateV vCounterIc (22 + 4 - 5 * i).toNat = some (23 - 5 * i)) ∧
    (∀ n : ℕ,
      golombF ((-1 + 1) / 5) ((-1 - 1 + 2) / 5) ((1 - 1) / 5) ((1 - (-1) + 8) / 5)
        (vFamilyFIc 22 1 vCounterIc) (vFamilyGIc 22 (-1) vCounterIc) n =
          (golombF2 n).map Int.cast ∧
      golombG ((-1 + 1) / 5) ((-1 - 1 + 2) / 5) ((1 - 1) / 5) ((1 - (-1) + 8) / 5)
        (vFamilyFIc 22 1 vCounterIc) (vFamilyGIc 22 (-1) vCounterIc) n =
          (golombG2 n).map Int.cast) ∧
    IsSlowSeq golombF2 ∧ IsSlowSeq golombG2 ∧
    HasGolombAsymptoticGrowth 0 2 golombF2 ∧ HasGolombAsymptoticGrowth 0 2 golombG2 ∧
    (∀ n : ℕ, 4 < n → ∃ fn gn1 gn : ℤ,
      golombF2 n = some fn ∧ golombG2 (n - 1) = some gn1 ∧ golombG2 n = some gn ∧
      fn ≤ (n : ℤ) ∧ gn1 ≤ (n : ℤ) ∧ gn ≤ (n : ℤ)) ∧
    generateV vCounterIc 24 = some 22 ∧
    generateV vCounterIc 24 ≠ some 17 := by
  obtain ⟨hlen, hparams, h1, h2, h3, h4, h5, h6, hfIc, hgIc, _, _, h24, h24_ne⟩ :=
    vCounterIc_conditions_and_refutation
  have hfRat : vFamilyFIc 22 1 vCounterIc = ([0, 1, 1, 1] : List ℤ).map Int.cast := by
    rw [hfIc]; norm_num
  have hgRat : vFamilyGIc 22 (-1) vCounterIc = ([1, 1, 2, 3] : List ℤ).map Int.cast := by
    rw [hgIc]; norm_num
  refine ⟨hlen, hparams, h1, h2, h3, h4, h5, h6,
    fun n => golombFG2_prefix_match hfRat hgRat n,
    isSlowSeq_golombF2, isSlowSeq_golombG2,
    hasGolombAsymptoticGrowth_fg2.1, hasGolombAsymptoticGrowth_fg2.2,
    fun n hn => ?_, h24, h24_ne⟩
  have hn5 : 5 ≤ n := by omega
  obtain ⟨fn, hfn, _, hfn_hi⟩ := golombF2_bounds hn5
  obtain ⟨gn1, hgn1, _, hgn1_hi⟩ := golombG2_ge4_bounds (m := n - 1) (by omega)
  obtain ⟨gn, hgn, _, hgn_hi⟩ := golombG2_bounds hn5
  exact ⟨fn, gn1, gn, hfn, hgn1, hgn, by omega, by omega, by omega⟩

/-- Complete slow-Golomb-backed counterexample at `(K, b₀, b₁, b₂, b₄, af, ag, m) =
(12, 11, 14, 2, -2, 4, 1, 1)`: `hCounterIc` has length `11`, satisfies every parameter congruence
and inequality, satisfies all six initial-condition equations (including
`generateH hCounterIc 10 = some 5`), and yields repaired-offset Golomb-like sequences identical to
`(golombF1, golombG1)`—which are slow, have asymptotic growth $\sqrt{n}$, and satisfy
`fn1 ≤ n + 1`, `fn ≤ n`, and `gn1 ≤ n` for all `n > 2`—yet produces
`generateH hCounterIc 12 = some 16 ≠ some 11` and terminates at index `14`
(`SeqDies (generateH hCounterIc)`). -/
theorem counterexample_thm_infh_full :
    hCounterIc.length = (12 - 1 : ℤ).toNat ∧
    ((11 : ℤ) % 5 = 1 ∧ (6 : ℤ) ≤ 11 ∧ (11 : ℤ) < 12 + 2 ∧
      (14 : ℤ) % 5 = 4 ∧ (9 : ℤ) ≤ 14 ∧ (14 : ℤ) < 12 + 3 ∧
      (2 : ℤ) % 5 = 2 ∧ (-2 : ℤ) % 5 = 3 ∧
      (4 : ℤ) % 5 = 4 ∧ (1 : ℤ) % 5 = 1 ∧ (0 : ℤ) < 4 + 1 ∧ (1 : ℤ) ≤ 1) ∧
    generateH hCounterIc (12 + 2 - 11 : ℤ).toNat = some 4 ∧
    generateH hCounterIc (12 + 4 - 14 : ℤ).toNat = some 1 ∧
    (∃ u₁ u₂ : ℤ,
      generateH hCounterIc (12 + 3 - 11 : ℤ).toNat = some u₁ ∧
      generateH hCounterIc (12 + 3 - 14 : ℤ).toNat = some u₂ ∧ u₁ + u₂ = 5 * 1) ∧
    (∀ i : ℤ, 1 ≤ i → i ≤ 1 →
      generateH hCounterIc (12 - 5 * i).toNat = some (11 - 5 * i)) ∧
    (∀ i : ℤ, 1 ≤ i → i ≤ 1 →
      generateH hCounterIc (12 + 1 - 5 * i).toNat = some (14 - 5 * i)) ∧
    generateH hCounterIc 10 = some 5 ∧
    (∀ n : ℕ,
      golombF ((-2 + 2) / 5) ((-2 - 2 + 4) / 5) ((2 - 2) / 5) ((2 - (-2) + 1) / 5)
        (hFamilyFIc 12 2 hCounterIc) (hFamilyGIc 12 (-2) hCounterIc) n =
          (golombF1 n).map Int.cast ∧
      golombG ((-2 + 2) / 5) ((-2 - 2 + 4) / 5) ((2 - 2) / 5) ((2 - (-2) + 1) / 5)
        (hFamilyFIc 12 2 hCounterIc) (hFamilyGIc 12 (-2) hCounterIc) n =
          (golombG1 n).map Int.cast) ∧
    IsSlowSeq golombF1 ∧ IsSlowSeq golombG1 ∧
    HasGolombAsymptoticGrowth 0 1 golombF1 ∧ HasGolombAsymptoticGrowth 0 1 golombG1 ∧
    (∀ n : ℕ, 2 < n → ∃ fn1 fn gn1 : ℤ,
      golombF1 (n - 1) = some fn1 ∧ golombF1 n = some fn ∧ golombG1 (n - 1) = some gn1 ∧
      fn1 ≤ (n : ℤ) + 1 ∧ fn ≤ (n : ℤ) ∧ gn1 ≤ (n : ℤ)) ∧
    generateH hCounterIc 12 = some 16 ∧
    generateH hCounterIc 12 ≠ some 11 ∧
    generateH hCounterIc 14 = none ∧
    SeqDies (generateH hCounterIc) := by
  obtain ⟨hlen, h1, h2, h3, h4, h5, h6, hfIc, hgIc, h12, h12_ne, _, h14, hdies⟩ :=
    hCounterIc_conditions_and_refutation
  have hfRat : hFamilyFIc 12 2 hCounterIc = ([0, 1] : List ℤ).map Int.cast := by
    rw [hfIc]; norm_num
  have hgRat : hFamilyGIc 12 (-2) hCounterIc = ([1, 1] : List ℤ).map Int.cast := by
    rw [hgIc]; norm_num
  refine ⟨hlen, by omega, h1, h2, h3, h4, h5, h6,
    fun n => golombFG1_prefix2_match hfRat hgRat n,
    isSlowSeq_golombF1, isSlowSeq_golombG1,
    hasGolombAsymptoticGrowth_fg1.1, hasGolombAsymptoticGrowth_fg1.2,
    fun n hn => ?_, h12, h12_ne, h14, hdies⟩
  have hn3 : 3 ≤ n := by omega
  obtain ⟨fn1, hfn1, _, hfn1_hi⟩ := golombF1_prev_bounds hn3
  obtain ⟨fn, hfn, _, hfn_hi⟩ := golombF1_bounds (n := n) (by omega)
  obtain ⟨gn1, hgn1, _, hgn1_hi⟩ := golombG1_bounds (n := n - 1) (by omega)
  exact ⟨fn1, fn, gn1, hfn1, hfn, hgn1, by omega, by omega, by omega⟩

end Papers.arxiv_2002_03396
end
