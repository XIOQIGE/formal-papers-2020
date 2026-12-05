module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.LinearMinTree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic `O(n)` AGSS Blue-Red Partition

This module implements `splitBlueRedM` (choosing the better parity of interior Red vertices)
and proves `splitBlueRedM_spec` and `badCavPairs_filter_bound`.

## Main definitions
* `badCavPairs`, `BlueRedSplit`, `splitBlueRedM`.

## Main results
* `badCavPairs_filter_bound`, `bad_consec_implies_FT`, `splitBlueRedM_spec`.
-/

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

public section

/-! ### Section 2: Deterministic `O(n)` Blue-Red split (`splitBlueRedM`) -/

/-- Number of adjacent pairs `(j₁, j₂)` in a list `L` whose cavities in `T_B` intersect. -/
@[expose] noncomputable def badCavPairs (H_B : Array Point2D) (T_B : ArcTri)
    (gapPt : ℕ → Point2D) : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | j₁ :: j₂ :: rest =>
      (by classical exact if (∃ a b c, T_B.HasTri a b c ∧
        inCavity H_B[a]! H_B[b]! H_B[c]! (gapPt j₁) ∧
        inCavity H_B[a]! H_B[b]! H_B[c]! (gapPt j₂)) then 1 else 0) +
      badCavPairs H_B T_B gapPt (j₂ :: rest)

/-- `badCavPairs` on `[]` is `0`. -/
theorem badCavPairs_nil (H_B : Array Point2D) (T_B : ArcTri) (gapPt : ℕ → Point2D) :
    badCavPairs H_B T_B gapPt [] = 0 := rfl

/-- `badCavPairs` on a singleton is `0`. -/
theorem badCavPairs_singleton (H_B : Array Point2D) (T_B : ArcTri) (gapPt : ℕ → Point2D) (j : ℕ) :
    badCavPairs H_B T_B gapPt [j] = 0 := rfl

/-- `badCavPairs` on a list with at least two elements. -/
theorem badCavPairs_cons2 (H_B : Array Point2D) (T_B : ArcTri) (gapPt : ℕ → Point2D)
    (j₁ j₂ : ℕ) (rest : List ℕ) :
    badCavPairs H_B T_B gapPt (j₁ :: j₂ :: rest) =
      (by classical exact if (∃ a b c, T_B.HasTri a b c ∧
        inCavity H_B[a]! H_B[b]! H_B[c]! (gapPt j₁) ∧
        inCavity H_B[a]! H_B[b]! H_B[c]! (gapPt j₂)) then 1 else 0) +
      badCavPairs H_B T_B gapPt (j₂ :: rest) := rfl

/-- Result of the deterministic `O(n)` Blue-Red partition on `H`. -/
structure BlueRedSplit where
  /-- Strictly increasing original indices of Blue vertices (`origB[0] = 0`, `origB[last] = n-1`).
  -/
  origB : Array ℕ
  /-- Sub-array of Blue points `H_B[j] = H[origB[j]]`. -/
  H_B : Array Point2D
  /-- For each Blue gap `j ∈ [0, |B| - 2]`, `some r` if original vertex `r = origB[j] + 1` is Red
  and `origB[j + 1] = r + 1`; `none` if `origB[j + 1] = origB[j] + 1`. -/
  gapRed : Array (Option ℕ)
  /-- Sorted list of gap indices `j` with `gapRed[j].isSome`. -/
  redGaps : List ℕ

private noncomputable def computeSigmaLoop (H : Array Point2D) (i len : ℕ) (acc : Array Bool) :
    TimeM ℕ (Array Bool) := do
  if h : i < len then
    TimeM.tick 1
    let b := lexPosBool (orient3D H[i]! H[i + 1]! H[i + 2]! H[i + 3]!)
    computeSigmaLoop H (i + 1) len (acc.push b)
  else pure acc
termination_by len - i

private def countFTLoop (σ : Array Bool) (i len : ℕ) (bOdd bEven : ℕ) : TimeM ℕ (ℕ × ℕ) := do
  if h : i < len then
    TimeM.tick 1
    let isFT := (!σ[i]!) && σ[i + 1]!
    if isFT then
      if i % 2 = 0 then countFTLoop σ (i + 1) len (bOdd + 1) bEven
      else countFTLoop σ (i + 1) len bOdd (bEven + 1)
    else countFTLoop σ (i + 1) len bOdd bEven
  else pure (bOdd, bEven)
termination_by len - i

private def buildSplitLoop (H : Array Point2D) (useOdd : Bool) (i n : ℕ)
    (origB : Array ℕ) (H_B : Array Point2D) (gapRed : Array (Option ℕ)) (redGapsRev : List ℕ) :
    TimeM ℕ BlueRedSplit := do
  if h : i < n then
    TimeM.tick 1
    let isRed := (0 < i) && (i + 1 < n) && ((i % 2 == 1) == useOdd)
    if isRed then
      -- `i` is Red: it sits in the gap right after the last pushed Blue vertex `i - 1`.
      let gapIdx := origB.size - 1
      buildSplitLoop H useOdd (i + 1) n origB H_B (gapRed.push (some i)) (gapIdx :: redGapsRev)
    else
      -- `i` is Blue: if previous index was also Blue (and `i > 0`), push `none` gap.
      let gapRed' := if origB.size > 0 && gapRed.size < origB.size then gapRed.push none else gapRed
      buildSplitLoop H useOdd (i + 1) n (origB.push i) (H_B.push H[i]!) gapRed' redGapsRev
  else pure { origB, H_B, gapRed, redGaps := redGapsRev.reverse }
termination_by n - i

/-- Deterministic `O(n)` Blue-Red split choosing whichever of `R_odd` or `R_even` maximizes
`|R| - b(R)`. -/
noncomputable def splitBlueRedM (H : Array Point2D) : TimeM ℕ BlueRedSplit := do
  let n := H.size
  let σ ← computeSigmaLoop H 0 (n - 3) #[]
  let (bOdd, bEven) ← countFTLoop σ 0 (n - 4) 0 0
  let cOdd := (n - 2 + 1) / 2
  let cEven := (n - 2) / 2
  let useOdd := decide (cEven + bOdd ≤ cOdd + bEven)
  buildSplitLoop H useOdd 0 n #[] #[] #[] []

/-- Pure helper: no two adjacent indices can both satisfy `isFT`, so the total count of `isFT`
positions in `0 .. m - 1` is at most `(m + 1) / 2`. -/
private theorem count_no_adj_true (f : ℕ → Bool) :
    (∀ k, f k = true → f (k + 1) = false) →
    ∀ m : ℕ, 2 * ((List.range m).countP f) ≤ m + 1 := by
  intro hno m
  suffices h : ∀ k : ℕ, 2 * ((List.range k).countP f) ≤ k + (if k =
    0 then 0 else if f (k - 1) then 1 else 0) by
    have := h m; split_ifs at this <;> omega
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil]
    cases hk : k with
    | zero =>
      subst hk; simp only [List.range_zero, List.countP_nil, Nat.zero_add,
        Nat.succ_ne_zero, ↓reduceIte]; cases f 0 <;> simp
    | succ k' =>
      subst hk
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at ih ⊢
      cases hf1 : f k' with
      | true =>
        have hf2 : f (k' + 1) = false := hno k' hf1
        simp only [hf1, hf2, ↓reduceIte, Bool.false_eq_true] at ih ⊢
        omega
      | false =>
        simp only [hf1, Bool.false_eq_true, ↓reduceIte] at ih ⊢
        cases hf2 : f (k' + 1) <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

/-- Pure helper: deleting `d` elements from a sorted list `L` drops `L.length - badCavPairs L`
by at most `2 * d`. -/
theorem badCavPairs_filter_bound (H_B : Array Point2D) (T_B : ArcTri) (gapPt : ℕ → Point2D)
    (P : ℕ → Bool) (L : List ℕ) :
    L.length + badCavPairs H_B T_B gapPt (L.filter P) ≤
      (L.filter P).length + badCavPairs H_B T_B gapPt L + 2 * (L.filter (fun x ↦ !P x)).length := by
  let dropHead : List ℕ → ℕ := fun xs ↦ match xs with | [] => 0 | y :: _ => if P y then 0 else 1
  suffices h : ∀ xs : List ℕ,
      xs.length + badCavPairs H_B T_B gapPt (xs.filter P) + dropHead xs ≤
        (xs.filter P).length + badCavPairs H_B T_B gapPt xs +
          2 * (xs.filter (fun x ↦ !P x)).length by
    have := h L; omega
  intro xs
  induction xs with
  | nil => simp [badCavPairs, dropHead]
  | cons x tl ih =>
    cases hx : P x with
    | false =>
      have hdrop : dropHead (x :: tl) = 1 := by simp [dropHead, hx]
      have hdh_tl : dropHead tl ≤ 1 := by
        cases tl with
        | nil => simp [dropHead]
        | cons y _ => simp only [dropHead]; split_ifs <;> omega
      have hbad_le : badCavPairs H_B T_B gapPt tl ≤ badCavPairs H_B T_B gapPt (x :: tl) := by
        cases tl with
        | nil => simp [badCavPairs]
        | cons y ys => simp only [badCavPairs]; omega
      simp only [List.length_cons, List.filter_cons, hx, Bool.not_false, ↓reduceIte,
        Bool.false_eq_true, hdrop] at ih ⊢
      omega
    | true =>
      have hdrop : dropHead (x :: tl) = 0 := by simp [dropHead, hx]
      cases tl with
      | nil => simp [badCavPairs, hx, hdrop]
      | cons y ys =>
        cases hy : P y with
        | true =>
          have hdh_tl : dropHead (y :: ys) = 0 := by simp [dropHead, hy]
          simp only [List.length_cons, List.filter_cons, hx, hy, Bool.not_true, ↓reduceIte,
            Bool.false_eq_true, hdrop, hdh_tl, badCavPairs] at ih ⊢
          omega
        | false =>
          have hdh_tl : dropHead (y :: ys) = 1 := by simp [dropHead, hy]
          have hbad_step : badCavPairs H_B T_B gapPt (x :: (y :: ys).filter P) ≤
              1 + badCavPairs H_B T_B gapPt ((y :: ys).filter P) := by
            cases hft : (y :: ys).filter P with
            | nil => simp [badCavPairs]
            | cons z zs =>
              simp only [badCavPairs]
              split_ifs <;> omega
          have hbad_orig : badCavPairs H_B T_B gapPt (y :: ys) ≤
              badCavPairs H_B T_B gapPt (x :: y :: ys) := by
            simp only [badCavPairs]; omega
          simp only [List.length_cons, List.filter_cons, hx, hy, Bool.not_true, Bool.not_false,
            ↓reduceIte, Bool.false_eq_true, hdrop, hdh_tl] at hbad_step ih ⊢
          omega

/-- Helper: if two Red vertices `r₁ = origB[j₁] + 1` and `r₂ = r₁ + 2` (with Blue neighbors
`r₁ - 1, r₁ + 1, r₁ + 3`) share a cavity triangle in `T_B`, then
`σ[r₁ - 1] = false ∧ σ[r₁] = true`. -/
theorem bad_consec_implies_FT {H : Array Point2D} (hH : IsLowerLeftConvexChain H.toList)
    {origB : Array ℕ} {H_B : Array Point2D} (hHB_sz : H_B.size = origB.size)
    (hHB_eq : ∀ k (hk : k < origB.size), H_B[k]! = H[origB[k]]!)
    (hmono : ∀ a b (ha : a < origB.size) (hb : b < origB.size), a < b → origB[a] < origB[b])
    (hbnd : ∀ k (hk : k < origB.size), origB[k] < H.size)
    {T_B : ArcTri} (hvt : T_B.Valid H_B.size 0 (H_B.size - 1)) (hlc : T_B.LocallyConvex H_B)
    {j₁ : ℕ} (hj2 : j₁ + 2 < origB.size)
    (hstep1 : origB[j₁ + 1] = origB[j₁] + 2) (hstep2 : origB[j₁ + 2] = origB[j₁] + 4)
    {a b c : ℕ} (ht : T_B.HasTri a b c)
    (hc1 : inCavity H_B[a]! H_B[b]! H_B[c]! H[origB[j₁] + 1]!)
    (hc2 : inCavity H_B[a]! H_B[b]! H_B[c]! H[origB[j₁] + 3]!) :
    lexPosBool (orient3D H[origB[j₁]]! H[origB[j₁] + 1]! H[origB[j₁] + 2]! H[origB[j₁] + 3]!) =
      false ∧
    lexPosBool (orient3D H[origB[j₁] + 1]! H[origB[j₁] + 2]! H[origB[j₁] + 3]! H[origB[j₁] + 4]!) =
      true := by
  have hHB_ch : IsLowerLeftConvexChain H_B.toList := by
    have hsub := isLowerLeftConvexChain_of_strictMono hH hmono hbnd
    have heq : (origB.map (fun k ↦ H[k]!)).toList = H_B.toList := by
      apply List.ext_getElem (by simp [hHB_sz])
      intro i hi1 hi2
      have hi : i < origB.size := by simpa using hi1
      simp only [Array.toList_map, List.getElem_map, Array.getElem_toList]
      rw [← hHB_eq i hi, getElem!_pos _ _ (by omega)]
    rwa [heq] at hsub
  have hbd := ArcTri.hasTri_bounds hvt ht
  have getH : ∀ {k : ℕ} (hk : k < H.size), H[k]! = H.toList[k]'(by simpa using hk) :=
    fun hk ↦ by simp [hk]
  have getHB : ∀ {k : ℕ} (hk : k < H_B.size), H_B[k]! = H_B.toList[k]'(by simpa using hk) :=
    fun hk ↦ by simp [hk]
  have hcr_t : 0 < cross2D H_B[a]! H_B[b]! H_B[c]! := by
    rw [getHB (by omega), getHB (by omega), getHB (by omega)]
    exact cross2D_pos_of_chain hHB_ch hbd.2.1 hbd.2.2.1 (by simpa using (by omega : c < H_B.size))
  have hle_B : ∀ k (hk : k < origB.size),
      lexLe (planeValLex H_B[a]! H_B[b]! H_B[c]! H[origB[k]]!) (zLex H[origB[k]]!) := by
    intro k hk
    rw [← hHB_eq k hk]
    by_cases h1 : k = a
    · subst h1; simp [planeValLex_eq, zLex_eq, planeVal_self1, lexLe_iff]
    · by_cases h2 : k = b
      · subst h2; simp [planeValLex_eq, zLex_eq, planeVal_self2 _ _ _ _ hcr_t.ne', lexLe_iff]
      · by_cases h3 : k = c
        · subst h3; simp [planeValLex_eq, zLex_eq, planeVal_self3 _ _ _ _ hcr_t.ne', lexLe_iff]
        · exact Or.inr ((planeValLex_lt_zLex_iff hcr_t).mpr
            (ArcTri.globalConvex hHB_ch hvt hlc ht (by omega) h1 h2 h3))
  have hr4 : origB[j₁] + 4 < H.size := by have := hbnd (j₁ + 2) hj2; omega
  have hne_r : ∀ r (hr : r < H.size), (∀ k (hk : k < origB.size), origB[k] ≠ r) →
      orient3D H_B[a]! H_B[b]! H_B[c]! H[r]! ≠ (0, 0) := by
    intro r hr hfr
    have ha' : a < origB.size := by omega
    have hb' : b < origB.size := by omega
    have hc' : c < origB.size := by omega
    rw [hHB_eq a ha', hHB_eq b hb', hHB_eq c hc',
      getH (hbnd a ha'), getH (hbnd b hb'), getH (hbnd c hc'), getH hr]
    have hab : origB[a] < origB[b] := hmono a b ha' hb' hbd.2.1
    have hbc : origB[b] < origB[c] := hmono b c hb' hc' hbd.2.2.1
    exact orient3D_ne_zero_of_distinct hH (by simpa using hbnd a ha') (by simpa using hbnd b hb')
      (by simpa using hbnd c hc') (by simpa using hr) (by omega) (by omega) (hfr a ha')
      (by omega) (hfr b hb') (hfr c hc')
  have hfr1 : ∀ k (hk : k < origB.size), origB[k] ≠ origB[j₁] + 1 := by
    intro k hk
    by_cases hkj : k ≤ j₁
    · rcases eq_or_lt_of_le hkj with rfl | hlt
      · omega
      · have := hmono k j₁ hk (by omega) hlt; omega
    · have hle : j₁ + 1 ≤ k := by omega
      rcases eq_or_lt_of_le hle with rfl | hlt
      · omega
      · have := hmono (j₁ + 1) k (by omega) hk hlt; omega
  have hfr2 : ∀ k (hk : k < origB.size), origB[k] ≠ origB[j₁] + 3 := by
    intro k hk
    by_cases hkj : k ≤ j₁ + 1
    · rcases eq_or_lt_of_le hkj with rfl | hlt
      · omega
      · have := hmono k (j₁ + 1) hk (by omega) hlt; omega
    · have hle : j₁ + 2 ≤ k := by omega
      rcases eq_or_lt_of_le hle with rfl | hlt
      · omega
      · have := hmono (j₁ + 2) k hj2 hk hlt; omega
  have hlt1 : lexLt (zLex H[origB[j₁] + 1]!) (planeValLex H_B[a]! H_B[b]! H_B[c]! H[origB[j₁] +
    1]!) :=
    (inCavity_iff_zLex_lt hcr_t (hne_r _ (by omega) hfr1)).mp hc1
  have hlt2 : lexLt (zLex H[origB[j₁] + 3]!) (planeValLex H_B[a]! H_B[b]! H_B[c]! H[origB[j₁] +
    3]!) :=
    (inCavity_iff_zLex_lt hcr_t (hne_r _ (by omega) hfr2)).mp hc2
  set p := origB[j₁]
  have hu0 : lexLe (planeValLex H_B[a]! H_B[b]! H_B[c]! H[p]!) (zLex H[p]!) :=
    hle_B j₁ (by omega)
  have hu2 : lexLe (planeValLex H_B[a]! H_B[b]! H_B[c]! H[p + 2]!) (zLex H[p + 2]!) := by
    simpa [hstep1, p] using hle_B (j₁ + 1) (by omega)
  have hu4 : lexLe (planeValLex H_B[a]! H_B[b]! H_B[c]! H[p + 4]!) (zLex H[p + 4]!) := by
    simpa [hstep2, p] using hle_B (j₁ + 2) hj2
  constructor
  · rw [Bool.eq_false_iff, ne_eq, lexPosBool_eq_true]
    intro hpos
    have hq := quad_cross2D_pos_of_chain hH (a := p) (b := p + 1) (c := p + 2) (d := p + 3)
      (by omega) (by omega) (by omega) (by simpa using (by omega : p + 3 < H.size))
    rw [← getH (by omega), ← getH (by omega), ← getH (by omega), ← getH (by omega)] at hq
    exact crossing_cavity_disjoint hcr_t hq.1 hq.2.1 hq.2.2.1 hq.2.2.2 hpos hu0 hu2 hlt1 hlt2
  · rw [lexPosBool_eq_true]
    by_contra hnot
    have hne : orient3D H[p + 1]! H[p + 2]! H[p + 3]! H[p + 4]! ≠ (0, 0) := by
      rw [getH (by omega), getH (by omega), getH (by omega), getH hr4]
      exact orient3D_ne_zero_of_chain hH (by omega) (by omega) (by omega) (by simpa using hr4)
    have hpos_rev : lexPos (orient3D H[p + 2]! H[p + 3]! H[p + 4]! H[p + 1]!) := by
      have hneg : orient3D H[p + 2]! H[p + 3]! H[p + 4]! H[p + 1]! =
          (-(orient3D H[p + 1]! H[p + 2]! H[p + 3]! H[p + 4]!).1,
           -(orient3D H[p + 1]! H[p + 2]! H[p + 3]! H[p + 4]!).2) := by
        simp only [orient3D_eq, det3D_eq, cross2D_eq]; exact Prod.ext (by ring) (by ring)
      rw [hneg]; exact (lexPos_neg_iff hne).mpr hnot
    have hq := quad_cross2D_pos_of_cyc hH (a := p + 2) (b := p + 3) (c := p + 4) (d := p + 1)
      (by simpa using (by omega : p + 2 < H.size)) (by simpa using (by omega : p + 3 < H.size))
      (by simpa using hr4) (by simpa using (by omega : p + 1 < H.size))
      (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)))
    rw [← getH (by omega), ← getH (by omega), ← getH hr4, ← getH (by omega)] at hq
    exact crossing_cavity_disjoint hcr_t hq.1 hq.2.1 hq.2.2.1 hq.2.2.2 hpos_rev hu2 hu4 hlt2 hlt1

private theorem computeSigmaLoop_spec (H : Array Point2D) (len : ℕ) :
    ∀ i, i ≤ len → ∀ (acc : Array Bool), acc.size = i →
      (∀ k < i, acc[k]! = lexPosBool (orient3D H[k]! H[k + 1]! H[k + 2]! H[k + 3]!)) →
      let res := (computeSigmaLoop H i len acc).ret
      (computeSigmaLoop H i len acc).time = len - i ∧
      res.size = len ∧
      (∀ k, k < len → res[k]! = lexPosBool (orient3D H[k]! H[k + 1]! H[k + 2]! H[k + 3]!)) := by
  intro i hi acc hsz hacc
  induction hrem : len - i generalizing i acc with
  | zero =>
    have heq : i = len := by omega
    subst heq
    unfold computeSigmaLoop
    simp only [lt_irrefl, ↓reduceDIte, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨trivial, hsz, fun k hk ↦ hacc k hk⟩
  | succ rem ih =>
    have hlt : i < len := by omega
    unfold computeSigmaLoop
    simp only [hlt, ↓reduceDIte, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
    have hrec := ih (i + 1) (by omega)
      (acc.push (lexPosBool (orient3D H[i]! H[i + 1]! H[i + 2]! H[i + 3]!)))
      (by simp [hsz])
      (fun k hk ↦ by
        by_cases hki : k < i
        · have h1 : k < acc.size := by omega
          rw [getElem!_pos _ _ (by simp [hsz]; omega), Array.getElem_push_lt h1]
          rw [← getElem!_pos acc k h1]; exact hacc k hki
        · have hkeq : k = i := by omega
          subst hkeq
          rw [getElem!_pos _ _ (by simp [hsz])]
          simp only [Array.getElem_push, hsz, lt_irrefl, ↓reduceDIte])
      (by omega)
    dsimp only at hrec
    exact ⟨by omega, hrec.2.1, hrec.2.2⟩

private theorem countFTLoop_spec (σ : Array Bool) (len : ℕ) :
    ∀ i, i ≤ len → ∀ (bO bE : ℕ),
      let r := (countFTLoop σ i len bO bE).ret
      (countFTLoop σ i len bO bE).time = len - i ∧
      r.1 = bO + ((List.range len).drop i).countP
        (fun k ↦ ((!σ[k]!) && σ[k + 1]!) && (k % 2 == 0)) ∧
      r.2 = bE + ((List.range len).drop i).countP
        (fun k ↦ ((!σ[k]!) && σ[k + 1]!) && (k % 2 == 1)) := by
  intro i hi bO bE
  induction hrem : len - i generalizing i bO bE with
  | zero =>
    have heq : i = len := by omega
    subst i
    unfold countFTLoop
    simp only [lt_irrefl, ↓reduceDIte, TimeM.ret_pure, TimeM.time_pure, List.drop_eq_nil_of_le
      (by simp : (List.range len).length ≤ len), List.countP_nil, add_zero]
    exact ⟨trivial, trivial, trivial⟩
  | succ rem ih =>
    have hlt : i < len := by omega
    have hdrop : (List.range len).drop i = i :: (List.range len).drop (i + 1) := by
      have hlen : i < (List.range len).length := by simp [hlt]
      rw [← List.cons_getElem_drop_succ (h := hlen)]
      simp
    unfold countFTLoop
    simp only [hlt, ↓reduceDIte, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
    rw [hdrop, List.countP_cons, List.countP_cons]
    by_cases hft : ((!σ[i]!) && σ[i + 1]!) = true
    · simp only [hft, ↓reduceIte, Bool.true_and]
      by_cases hmod : i % 2 = 0
      · have hrec := ih (i + 1) (by omega) (bO + 1) bE (by omega)
        dsimp only at hrec
        simp only [hmod, ↓reduceIte, beq_self_eq_true, show (0 == 1) = false from rfl,
          Bool.false_eq_true]
        exact ⟨by omega, by omega, by omega⟩
      · have hrec := ih (i + 1) (by omega) bO (bE + 1) (by omega)
        dsimp only at hrec
        have hm1 : (i % 2 == 0) = false := by simp; omega
        have hm2 : (i % 2 == 1) = true := by simp; omega
        simp only [hmod, hm1, hm2, ↓reduceIte, Bool.false_eq_true]
        exact ⟨by omega, by omega, by omega⟩
    · have hrec := ih (i + 1) (by omega) bO bE (by omega)
      dsimp only at hrec
      have hf' : ((!σ[i]!) && σ[i + 1]!) = false := by
        cases h : (!σ[i]!) && σ[i + 1]!
        · rfl
        · exact (hft h).elim
      simp only [hf', Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by omega, by omega, by omega⟩

private def isRedIdx (n : ℕ) (useOdd : Bool) (i : ℕ) : Bool :=
  (0 < i) && (i + 1 < n) && ((i % 2 == 1) == useOdd)

private theorem buildSplitLoop_end (H : Array Point2D) (useOdd : Bool) (n : ℕ)
    (origB : Array ℕ) (H_B : Array Point2D) (gapRed : Array (Option ℕ)) (redGapsRev : List ℕ) :
    buildSplitLoop H useOdd n n origB H_B gapRed redGapsRev =
      pure { origB, H_B, gapRed, redGaps := redGapsRev.reverse } := by
  rw [buildSplitLoop]; simp

private theorem buildSplitLoop_step (H : Array Point2D) (useOdd : Bool) (i n : ℕ) (hlt : i < n)
    (origB : Array ℕ) (H_B : Array Point2D) (gapRed : Array (Option ℕ)) (redGapsRev : List ℕ) :
    buildSplitLoop H useOdd i n origB H_B gapRed redGapsRev = (do
      TimeM.tick 1
      if isRedIdx n useOdd i then
        buildSplitLoop H useOdd (i + 1) n origB H_B (gapRed.push (some i))
          ((origB.size - 1) :: redGapsRev)
      else
        let gapRed' := if origB.size > 0 && gapRed.size < origB.size then gapRed.push none
          else gapRed
        buildSplitLoop H useOdd (i + 1) n (origB.push i) (H_B.push H[i]!) gapRed' redGapsRev) := by
  rw [buildSplitLoop]; simp [hlt, isRedIdx]

private theorem buildSplitLoop_spec (H : Array Point2D) (hn : 4 ≤ H.size) (useOdd : Bool) :
    ∀ i (hi : i ≤ H.size) (origB : Array ℕ) (H_B : Array Point2D)
      (gapRed : Array (Option ℕ)) (redGapsRev : List ℕ),
      H_B.size = origB.size →
      (∀ k (hk : k < origB.size), H_B[k]! = H[origB[k]]!) →
      (∀ k (hk : k < origB.size), origB[k] < i) →
      (∀ a b (ha : a < origB.size) (hb : b < origB.size), a < b → origB[a] < origB[b]) →
      (i = 0 → gapRed.size = 0) →
      (i > 0 → ∃ h0 : 0 < origB.size, origB[0] = 0) →
      (i > 0 → if isRedIdx H.size useOdd (i - 1) then
          gapRed.size = origB.size ∧ origB[origB.size - 1]! = i - 2 ∧
          gapRed[origB.size - 1]! = some (i - 1)
        else
          gapRed.size + 1 = origB.size ∧ origB[origB.size - 1]! = i - 1) →
      (∀ g (hg : g + 1 < origB.size),
        match gapRed[g]! with
        | none => origB[g + 1] = origB[g] + 1 ∧ isRedIdx H.size useOdd origB[g + 1] = false
        | some r => r = origB[g] + 1 ∧ origB[g + 1] = origB[g] + 2 ∧
          isRedIdx H.size useOdd r = true) →
      (∀ g, g ∈ redGapsRev ↔ g < gapRed.size ∧ (gapRed[g]!).isSome) →
      redGapsRev.Pairwise (· > ·) →
      (∀ g ∈ redGapsRev, g < gapRed.size) →
      (redGapsRev.length = ((List.range i).countP (isRedIdx H.size useOdd))) →
      let sp := (buildSplitLoop H useOdd i H.size origB H_B gapRed redGapsRev).ret
      (buildSplitLoop H useOdd i H.size origB H_B gapRed redGapsRev).time = H.size - i ∧
      sp.H_B.size = sp.origB.size ∧
      2 ≤ sp.origB.size ∧
      sp.origB[0]! = 0 ∧
      sp.origB[sp.origB.size - 1]! = H.size - 1 ∧
      sp.gapRed.size + 1 = sp.origB.size ∧
      (∀ k (hk : k < sp.origB.size), sp.H_B[k]! = H[sp.origB[k]]!) ∧
      (∀ k (hk : k < sp.origB.size), sp.origB[k] < H.size) ∧
      (∀ a b (ha : a < sp.origB.size) (hb : b < sp.origB.size), a < b → sp.origB[a] < sp.origB[b]) ∧
      (∀ g (hg : g + 1 < sp.origB.size),
        match sp.gapRed[g]! with
        | none => sp.origB[g + 1] = sp.origB[g] + 1 ∧ isRedIdx H.size useOdd sp.origB[g + 1] = false
        | some r => r = sp.origB[g] + 1 ∧ sp.origB[g + 1] = sp.origB[g] + 2 ∧
            isRedIdx H.size useOdd r = true) ∧
      (∀ g, g ∈ sp.redGaps ↔ g < sp.gapRed.size ∧ (sp.gapRed[g]!).isSome) ∧
      sp.redGaps.Pairwise (· < ·) ∧
      sp.redGaps.length = (List.range H.size).countP (isRedIdx H.size useOdd) := by
  intro i hi origB H_B gapRed redGapsRev hsz hHeq hlti hmono hgr0 hzero hlast hgap hmem hpw hgbnd
    hlen
  induction hrem : H.size - i generalizing i origB H_B gapRed redGapsRev with
  | zero =>
    have heq : i = H.size := by omega
    subst heq
    simp only [buildSplitLoop_end, TimeM.ret_pure, TimeM.time_pure]
    have hnotR : isRedIdx H.size useOdd (H.size - 1) = false := by
      simp [isRedIdx]; omega
    have hL := hlast (by omega)
    simp only [hnotR, Bool.false_eq_true, ↓reduceIte] at hL
    obtain ⟨h0pos, h0eq⟩ := hzero (by omega)
    have h2 : 2 ≤ origB.size := by
      by_contra hlt2
      have h1 : origB.size = 1 := by omega
      have h0e : origB[origB.size - 1]! = 0 := by
        rw [getElem!_pos _ _ (by omega)]; simp [h1, h0eq]
      omega
    refine ⟨trivial, hsz, h2, by rw [getElem!_pos origB 0 h0pos]; exact h0eq, hL.2, hL.1, hHeq,
      hlti, hmono, hgap, fun g ↦ by simpa [List.mem_reverse] using hmem g, ?_, by simpa using hlen⟩
    rw [List.pairwise_reverse]
    exact hpw.imp fun h ↦ h
  | succ rem ih =>
    have hlt : i < H.size := by omega
    simp only [buildSplitLoop_step H useOdd i H.size hlt, TimeM.ret_bind, TimeM.time_bind,
      TimeM.time_tick]
    have hcnt_step : (List.range (i + 1)).countP (isRedIdx H.size useOdd) =
        (List.range i).countP (isRedIdx H.size useOdd) +
          if isRedIdx H.size useOdd i then 1 else 0 := by
      rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil]; omega
    by_cases hir : isRedIdx H.size useOdd i = true
    · simp only [hir, ↓reduceIte]
      have hipos : 0 < i := by
        simp only [isRedIdx, Bool.and_eq_true, decide_eq_true_eq] at hir; omega
      have hprev_false : isRedIdx H.size useOdd (i - 1) = false := by
        simp only [isRedIdx, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hir
        simp only [isRedIdx, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        right; cases useOdd <;> simp at hir ⊢ <;> omega
      have hL := hlast hipos
      simp only [hprev_false, Bool.false_eq_true, ↓reduceIte] at hL
      have hobsz : 0 < origB.size := by omega
      have hpush_len : (gapRed.push (some i)).size = origB.size := by simp; omega
      have hrec := ih (i + 1) (by omega) origB H_B (gapRed.push (some i))
        ((origB.size - 1) :: redGapsRev) hsz hHeq
        (fun k hk ↦ by have := hlti k hk; omega) hmono (fun h ↦ by omega)
        (fun _ ↦ hzero hipos)
        (fun _ ↦ by
          have h1 : i + 1 - 1 = i := by omega
          have h2 : i + 1 - 2 = i - 1 := by omega
          simp only [h1, h2, hir, ↓reduceIte, hpush_len]
          refine ⟨trivial, hL.2, ?_⟩
          rw [getElem!_pos _ _ (by omega)]
          simp only [Array.getElem_push, show ¬(origB.size -
            1 < gapRed.size) by omega, ↓reduceDIte])
        (fun g hg ↦ by
          have h1 : g < gapRed.size := by omega
          rw [getElem!_pos _ _ (by simp; omega), Array.getElem_push_lt h1,
            ← getElem!_pos gapRed g h1]
          exact hgap g hg)
        (fun g ↦ by
          simp only [List.mem_cons, hmem g, hpush_len]
          constructor
          · rintro (rfl | ⟨hgl, hso⟩)
            · refine ⟨by omega, ?_⟩
              rw [getElem!_pos _ _ (by omega)]
              simp only [Array.getElem_push, show ¬(origB.size - 1 < gapRed.size) by omega,
                ↓reduceDIte]; rfl
            · refine ⟨by omega, ?_⟩
              rw [getElem!_pos _ _ (by omega), Array.getElem_push_lt hgl,
                ← getElem!_pos gapRed g hgl]
              exact hso
          · rintro ⟨hgl, hso⟩
            by_cases hge : g = origB.size - 1
            · exact Or.inl hge
            · right
              have hgl' : g < gapRed.size := by omega
              rw [getElem!_pos _ _ (by omega), Array.getElem_push_lt hgl',
                ← getElem!_pos gapRed g hgl'] at hso
              exact ⟨hgl', hso⟩)
        (List.pairwise_cons.mpr ⟨fun g hg ↦ by have := hgbnd g hg; omega, hpw⟩)
        (fun g hg ↦ by
          rcases List.mem_cons.mp hg with rfl | hg'
          · omega
          · have := hgbnd g hg'; omega)
        (by simp [hlen, hcnt_step, hir])
        (by omega)
      dsimp only at hrec
      exact ⟨by omega, hrec.2⟩
    · have hirF : isRedIdx H.size useOdd i = false := by
        cases h : isRedIdx H.size useOdd i
        · rfl
        · exact (hir h).elim
      simp only [hirF, Bool.false_eq_true, ↓reduceIte]
      set gapRed' := if origB.size > 0 && gapRed.size < origB.size then gapRed.push none else gapRed
      have hgap'_sz : gapRed'.size = origB.size := by
        by_cases hi0 : i = 0
        · subst hi0
          have hob0 : origB.size = 0 := by
            by_contra hne; have := hlti 0 (by omega); omega
          have hcond : (origB.size > 0 && gapRed.size < origB.size) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; left; omega
          simp [gapRed', hob0, hgr0 rfl]
        · have hL := hlast (by omega)
          obtain ⟨h0pos, _⟩ := hzero (by omega)
          cases hpr : isRedIdx H.size useOdd (i - 1) with
          | true =>
            simp only [hpr, ↓reduceIte] at hL
            have hcond : (origB.size > 0 && gapRed.size < origB.size) = false := by
              simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; omega
            simp [gapRed', hL.1]
          | false =>
            simp only [hpr, Bool.false_eq_true, ↓reduceIte] at hL
            have hcond : (origB.size > 0 && gapRed.size < origB.size) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
            simp [gapRed', hcond]; omega
      have hgap'_old : ∀ g (hg : g < gapRed.size), gapRed'[g]! = gapRed[g]! := by
        intro g hg
        simp only [gapRed']
        split_ifs
        · rw [getElem!_pos _ _ (by simp; omega), Array.getElem_push_lt hg,
            ← getElem!_pos gapRed g hg]
        · rfl
      have hrec := ih (i + 1) (by omega) (origB.push i) (H_B.push H[i]!) gapRed' redGapsRev
        (by simp [hsz])
        (fun k hk ↦ by
          simp only [Array.size_push] at hk
          by_cases hko : k < origB.size
          · rw [getElem!_pos _ _ (by simp [hsz]; omega), Array.getElem_push_lt (by omega),
              Array.getElem_push_lt hko, ← getElem!_pos H_B k (by omega)]
            exact hHeq k hko
          · have hkeq : k = origB.size := by omega
            subst hkeq
            rw [getElem!_pos _ _ (by simp [hsz]), Array.getElem_push_eq]
            simp only [Array.getElem_push, hsz, lt_irrefl, ↓reduceDIte])
        (fun k hk ↦ by
          simp only [Array.size_push] at hk
          by_cases hko : k < origB.size
          · rw [Array.getElem_push_lt hko]; have := hlti k hko; omega
          · have hkeq : k = origB.size := by omega
            subst hkeq; rw [Array.getElem_push_eq]; omega)
        (fun a b ha hb hab ↦ by
          simp only [Array.size_push] at ha hb
          by_cases hbo : b < origB.size
          · rw [Array.getElem_push_lt (by omega), Array.getElem_push_lt hbo]
            exact hmono a b (by omega) hbo hab
          · have hbeq : b = origB.size := by omega
            subst hbeq
            rw [Array.getElem_push_lt (by omega), Array.getElem_push_eq]
            exact hlti a (by omega))
        (fun h ↦ by omega)
        (fun _ ↦ by
          by_cases hi0 : i = 0
          · subst hi0
            have hob0 : origB.size = 0 := by
              by_contra hne; have := hlti 0 (by omega); omega
            refine ⟨by simp, ?_⟩
            simp only [Array.getElem_push, hob0, lt_irrefl, ↓reduceDIte]
          · obtain ⟨h0p, h0e⟩ := hzero (by omega)
            refine ⟨by simp, ?_⟩
            rw [Array.getElem_push_lt h0p]; exact h0e)
        (fun _ ↦ by
          have hs1 : i + 1 - 1 = i := by omega
          simp only [hs1, hirF, Bool.false_eq_true, ↓reduceIte, Array.size_push, hgap'_sz,
            Nat.add_sub_cancel]
          refine ⟨trivial, ?_⟩
          rw [getElem!_pos _ _ (by simp), Array.getElem_push_eq])
        (fun g hg ↦ by
          simp only [Array.size_push] at hg
          by_cases hgo : g + 1 < origB.size
          · have hg_lt : g < gapRed.size := by
              have hL := hlast (by
                by_contra hi0; have h0 : i = 0 := by omega
                subst h0; have := hlti 0 (by omega); omega)
              split_ifs at hL <;> omega
            simp only [hgap'_old g hg_lt, Array.getElem_push_lt (show g < origB.size by omega),
              Array.getElem_push_lt hgo]
            exact hgap g hgo
          · have hgeq : g = origB.size - 1 := by omega
            have hobsz : 0 < origB.size := by omega
            have hipos : 0 < i := by
              by_contra hi0; have h0 : i = 0 := by omega
              subst h0; have := hlti 0 (by omega); omega
            have hL := hlast hipos
            simp only [Array.getElem_push, show g < origB.size by omega,
              show ¬(g + 1 < origB.size) by omega, ↓reduceDIte]
            cases hpr : isRedIdx H.size useOdd (i - 1) with
            | true =>
              simp only [hpr, ↓reduceIte] at hL
              have hcond : (origB.size > 0 && gapRed.size < origB.size) = false := by
                simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; omega
              have hgr_eq : gapRed'[g]! = some (i - 1) := by
                simp only [gapRed', hcond, Bool.false_eq_true, ↓reduceIte, hgeq]; exact hL.2.2
              have hi2 : 2 ≤ i := by
                simp only [isRedIdx, Bool.and_eq_true, decide_eq_true_eq] at hpr; omega
              have hob_eq : origB[g]'(by omega) = i - 2 := by
                have := hL.2.1; rw [getElem!_pos _ _ (by omega)] at this; simpa [hgeq] using this
              rw [hgr_eq]
              exact ⟨by omega, by omega, hpr⟩
            | false =>
              simp only [hpr, Bool.false_eq_true, ↓reduceIte] at hL
              have hcond : (origB.size > 0 && gapRed.size < origB.size) = true := by
                simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
              have hgr_eq : gapRed'[g]! = none := by
                simp only [gapRed', hcond, ↓reduceIte]
                rw [getElem!_pos _ _ (by simp; omega)]
                simp only [Array.getElem_push, show ¬(g < gapRed.size) by omega, ↓reduceDIte]
              have hob_eq : origB[g]'(by omega) = i - 1 := by
                have := hL.2; rw [getElem!_pos _ _ (by omega)] at this; simpa [hgeq] using this
              rw [hgr_eq]; exact ⟨by omega, hirF⟩)
        (fun g ↦ by
          rw [hmem g]
          constructor
          · rintro ⟨hgl, hso⟩
            refine ⟨by
              have : gapRed.size ≤ gapRed'.size := by
                simp only [gapRed']; split_ifs <;> simp
              omega, ?_⟩
            rw [hgap'_old g hgl]; exact hso
          · rintro ⟨hgl, hso⟩
            by_cases hgl0 : g < gapRed.size
            · rw [hgap'_old g hgl0] at hso; exact ⟨hgl0, hso⟩
            · exfalso
              simp only [gapRed'] at hgl hso
              split_ifs at hgl hso with hc
              · have hge : g = gapRed.size := by simp at hgl; omega
                subst hge
                rw [getElem!_pos _ _ (by simp), Array.getElem_push_eq] at hso
                simp at hso
              · omega)
        hpw
        (fun g hg ↦ by
          have := hgbnd g hg
          have : gapRed.size ≤ gapRed'.size := by simp only [gapRed']; split_ifs <;> simp
          omega)
        (by simp [hlen, hcnt_step, hirF])
        (by omega)
      dsimp only [gapRed'] at hrec ⊢
      exact ⟨by omega, hrec.2⟩

private theorem countP_red_even_odd (n : ℕ) (hn : 4 ≤ n) :
    (List.range n).countP (isRedIdx n true) = (n - 2 + 1) / 2 ∧
    (List.range n).countP (isRedIdx n false) = (n - 2) / 2 := by
  have haux : ∀ (m : ℕ) (hm : m ≤ n - 1),
      (List.range m).countP (isRedIdx n true) = (m / 2) ∧
      (List.range m).countP (isRedIdx n false) = ((m - 1) / 2) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hrec := ih (by omega)
      simp only [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil]
      by_cases hm0 : m = 0
      · subst hm0; simp [isRedIdx]
      · have h1 : isRedIdx n true m = (m % 2 == 1) := by
          simp only [isRedIdx, decide_eq_true (show 0 < m by omega),
            decide_eq_true (show m + 1 < n by omega), Bool.true_and, beq_true]
        have h2 : isRedIdx n false m = (m % 2 == 0) := by
          simp only [isRedIdx, decide_eq_true (show 0 < m by omega),
            decide_eq_true (show m + 1 < n by omega), Bool.true_and, beq_false]
          cases hmod : m % 2 with
          | zero => rfl
          | succ k =>
            have : k = 0 := by omega
            subst this; rfl
        rw [h1, h2]
        by_cases hodd : m % 2 = 1
        · simp [hodd, hrec.1, hrec.2]; omega
        · have heven : m % 2 = 0 := by omega
          simp [heven, hrec.1, hrec.2]; omega
  have hlast : isRedIdx n true (n - 1) = false ∧ isRedIdx n false (n - 1) = false := by
    simp [isRedIdx]; omega
  have hsp : List.range n = List.range (n - 1) ++ [n - 1] := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this, List.range_succ]
  simp only [hsp, List.countP_append, List.countP_cons, List.countP_nil, hlast.1, hlast.2,
    Bool.false_eq_true, ↓reduceIte, add_zero]
  have h := haux (n - 1) le_rfl
  omega

/-- **Specification of `splitBlueRedM`**:
For any lower-left convex chain `H` of size `n ≥ 40`, `splitBlueRedM H` runs in `≤ 3 * n` ticks,
produces a valid lower-left convex sub-chain `H_B` of size `2 ≤ |B| ≤ (n + 3) / 2` with
`origB[0] = 0`, `origB[last] = n - 1`, and for ANY valid locally convex `T_B` on `H_B`:
`4 * (sp.redGaps.length - badCavPairs ...) ≥ n - 4`. -/
theorem splitBlueRedM_spec {H : Array Point2D} (hH : IsLowerLeftConvexChain H.toList)
    (hn : 40 ≤ H.size) :
    let sp := (splitBlueRedM H).ret
    (splitBlueRedM H).time ≤ 3 * H.size ∧
    sp.H_B.size = sp.origB.size ∧
    2 ≤ sp.H_B.size ∧
    2 * sp.H_B.size ≤ H.size + 4 ∧
    IsLowerLeftConvexChain sp.H_B.toList ∧
    sp.origB[0]! = 0 ∧
    sp.origB[sp.origB.size - 1]! = H.size - 1 ∧
    sp.gapRed.size + 1 = sp.origB.size ∧
    (∀ k (hk : k < sp.origB.size), sp.H_B[k]! = H[sp.origB[k]]!) ∧
    (∀ k (hk : k < sp.origB.size), sp.origB[k] < H.size) ∧
    (∀ a b (ha : a < sp.origB.size) (hb : b < sp.origB.size), a < b → sp.origB[a] < sp.origB[b]) ∧
    (∀ g (hg : g + 1 < sp.origB.size),
      match sp.gapRed[g]! with
      | none => sp.origB[g + 1] = sp.origB[g] + 1
      | some r => r = sp.origB[g] + 1 ∧ sp.origB[g + 1] = sp.origB[g] + 2) ∧
    (∀ g, g ∈ sp.redGaps ↔ g < sp.gapRed.size ∧ (sp.gapRed[g]!).isSome) ∧
    sp.redGaps.Pairwise (· < ·) ∧
    (∀ (T_B : ArcTri), T_B.Valid sp.H_B.size 0 (sp.H_B.size - 1) → T_B.LocallyConvex sp.H_B →
      let gapPt : ℕ → Point2D := fun g ↦ H[(sp.gapRed[g]!).getD 0]!
      H.size - 4 + 4 * badCavPairs sp.H_B T_B gapPt sp.redGaps ≤ 4 * sp.redGaps.length) := by
  have hsig := computeSigmaLoop_spec H (H.size - 3) 0 (Nat.zero_le _) #[] rfl (fun _ h ↦ by omega)
  dsimp only at hsig
  set σ := (computeSigmaLoop H 0 (H.size - 3) #[]).ret
  have hft := countFTLoop_spec σ (H.size - 4) 0 (Nat.zero_le _) 0 0
  dsimp only at hft
  set bOdd := (countFTLoop σ 0 (H.size - 4) 0 0).ret.1
  set bEven := (countFTLoop σ 0 (H.size - 4) 0 0).ret.2
  set cOdd := (H.size - 2 + 1) / 2
  set cEven := (H.size - 2) / 2
  set useOdd := decide (cEven + bOdd ≤ cOdd + bEven)
  set sp := (buildSplitLoop H useOdd 0 H.size #[] #[] #[] []).ret
  have hsp0 := buildSplitLoop_spec H (by omega) useOdd 0 (Nat.zero_le _) #[] #[] #[] []
    rfl (fun _ h ↦ by simp at h) (fun _ h ↦ by simp at h) (fun _ _ h _ _ ↦ by simp at h)
    (fun _ ↦ rfl) (fun h ↦ by omega) (fun h ↦ by omega) (fun _ h ↦ by simp at h)
    (fun _ ↦ by simp) List.Pairwise.nil (fun _ h ↦ by simp at h) (by simp)
  have hsp : (buildSplitLoop H useOdd 0 H.size #[] #[] #[] []).time = H.size - 0 ∧
      sp.H_B.size = sp.origB.size ∧
      2 ≤ sp.origB.size ∧
      sp.origB[0]! = 0 ∧
      sp.origB[sp.origB.size - 1]! = H.size - 1 ∧
      sp.gapRed.size + 1 = sp.origB.size ∧
      (∀ k (hk : k < sp.origB.size), sp.H_B[k]! = H[sp.origB[k]]!) ∧
      (∀ k (hk : k < sp.origB.size), sp.origB[k] < H.size) ∧
      (∀ a b (ha : a < sp.origB.size) (hb : b < sp.origB.size), a < b → sp.origB[a] < sp.origB[b]) ∧
      (∀ g (hg : g + 1 < sp.origB.size),
        match sp.gapRed[g]! with
        | none =>
            sp.origB[g + 1] = sp.origB[g] + 1 ∧ isRedIdx H.size useOdd sp.origB[g + 1] = false
        | some r => r = sp.origB[g] + 1 ∧ sp.origB[g + 1] = sp.origB[g] + 2 ∧
            isRedIdx H.size useOdd r = true) ∧
      (∀ g, g ∈ sp.redGaps ↔ g < sp.gapRed.size ∧ (sp.gapRed[g]!).isSome) ∧
      sp.redGaps.Pairwise (· < ·) ∧
      sp.redGaps.length = (List.range H.size).countP (isRedIdx H.size useOdd) := hsp0
  have hret_eq : (splitBlueRedM H).ret = sp := by
    simp only [splitBlueRedM, TimeM.ret_bind, σ, bOdd, bEven, cOdd, cEven, useOdd, sp]
  have htime_eq : (splitBlueRedM H).time =
      (computeSigmaLoop H 0 (H.size - 3) #[]).time +
      (countFTLoop σ 0 (H.size - 4) 0 0).time +
      (buildSplitLoop H useOdd 0 H.size #[] #[] #[] []).time := by
    simp only [splitBlueRedM, TimeM.time_bind, σ, bOdd, bEven, cOdd, cEven, useOdd]
    omega
  dsimp only
  simp only [hret_eq, htime_eq]
  have hHB_ch : IsLowerLeftConvexChain sp.H_B.toList := by
    have hsub := isLowerLeftConvexChain_of_strictMono hH hsp.2.2.2.2.2.2.2.2.1 hsp.2.2.2.2.2.2.2.1
    have heq : (sp.origB.map (fun k ↦ H[k]!)).toList = sp.H_B.toList := by
      apply List.ext_getElem (by simp [hsp.2.1])
      intro i hi1 hi2
      have hi : i < sp.origB.size := by simpa using hi1
      simp only [Array.toList_map, List.getElem_map, Array.getElem_toList]
      rw [← hsp.2.2.2.2.2.2.1 i hi, getElem!_pos _ _ (by omega)]
    rwa [heq] at hsub
  have hcnt := countP_red_even_odd H.size (by omega)
  have hred_len : sp.redGaps.length = if useOdd then cOdd else cEven := by
    rw [hsp.2.2.2.2.2.2.2.2.2.2.2.2]
    cases useOdd <;> simp [hcnt.1, hcnt.2, cOdd, cEven]
  have hB_sz_bound : 2 * sp.H_B.size ≤ H.size + 4 := by
    -- Every `g ∈ sp.redGaps` gives a step of `+2` in `origB`, and all other gaps give `+1`,
    -- so `origB[last] - origB[0] = (origB.size - 1) + sp.redGaps.length`!
    have hsum_step : ∀ k (hk : k < sp.origB.size),
        sp.origB[k] = k + ((List.range k).countP (fun g ↦ (sp.gapRed[g]!).isSome)) := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h0 := hsp.2.2.2.1
        rw [getElem!_pos sp.origB 0 hk] at h0
        simpa using h0
      | succ k ih =>
        intro hk
        have hrec := ih (by omega)
        have hg := hsp.2.2.2.2.2.2.2.2.2.1 k hk
        rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil]
        cases hval : sp.gapRed[k]! with
        | none =>
          rw [hval] at hg; simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]; omega
        | some r =>
          rw [hval] at hg; simp only [Option.isSome_some, ↓reduceIte]; omega
    have hlast_eq := hsum_step (sp.origB.size - 1) (by omega)
    have hlast_val := hsp.2.2.2.2.1
    rw [getElem!_pos sp.origB (sp.origB.size - 1) (by omega)] at hlast_val
    have hcnt_eq : (List.range (sp.origB.size - 1)).countP (fun g ↦ (sp.gapRed[g]!).isSome) =
        sp.redGaps.length := by
      have hnodup : sp.redGaps.Nodup := sp.redGaps.pairwise_iff_getElem.mpr
        (fun i j hi hj hij ↦ ne_of_lt (List.pairwise_iff_getElem.mp
          hsp.2.2.2.2.2.2.2.2.2.2.2.1 i j hi hj hij))
      have hfil_eq : ((List.range (sp.origB.size - 1)).filter
          (fun g ↦ (sp.gapRed[g]!).isSome)).length = sp.redGaps.length := by
        have hsub1 : ∀ x, x ∈ (List.range (sp.origB.size - 1)).filter
            (fun g ↦ (sp.gapRed[g]!).isSome) ↔ x ∈ sp.redGaps := by
          intro x
          rw [List.mem_filter, List.mem_range, hsp.2.2.2.2.2.2.2.2.2.2.1 x]
          have := hsp.2.2.2.2.2.1
          exact and_congr_left' (by omega)
        have hnd1 : ((List.range (sp.origB.size - 1)).filter
            (fun g ↦ (sp.gapRed[g]!).isSome)).Nodup :=
          (List.nodup_range).filter _
        exact le_antisymm
          (List.Nodup.length_le_of_subset hnd1 (fun x hx ↦ (hsub1 x).mp hx))
          (List.Nodup.length_le_of_subset hnodup (fun x hx ↦ (hsub1 x).mpr hx))
      rw [List.countP_eq_length_filter, hfil_eq]
    rw [hlast_val, hcnt_eq] at hlast_eq
    split_ifs at hred_len <;> omega
  refine ⟨by omega, hsp.2.1, by omega, hB_sz_bound, hHB_ch, hsp.2.2.2.1, hsp.2.2.2.2.1,
    hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.1, ?_,
    hsp.2.2.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
  · intro g hg
    have := hsp.2.2.2.2.2.2.2.2.2.1 g hg
    cases hval : sp.gapRed[g]! with
    | none => rw [hval] at this; exact this.1
    | some r => rw [hval] at this; exact ⟨this.1, this.2.1⟩
  · -- Bound `badCavPairs` by `bOdd` (if `useOdd`) or `bEven` (if `!useOdd`):
    intro T_B hvT hlcT
    let gapPt : ℕ → Point2D := fun g ↦ H[(sp.gapRed[g]!).getD 0]!
    let isFT : ℕ → Bool := fun k ↦ (!σ[k]!) && σ[k + 1]!
    have hno_adj : ∀ k, isFT k = true → isFT (k + 1) = false := by
      intro k hk
      simp only [isFT, Bool.and_eq_true, Bool.not_eq_true'] at hk
      simp only [isFT, hk.2, Bool.not_true, Bool.false_and]
    have hsum_ft : 2 * (bOdd + bEven) ≤ H.size - 3 := by
      have htot := count_no_adj_true isFT hno_adj (H.size - 4)
      have hsplit : ((List.range (H.size - 4)).countP (fun k ↦ isFT k && (k % 2 == 0))) +
          ((List.range (H.size - 4)).countP (fun k ↦ isFT k && (k % 2 == 1))) =
          (List.range (H.size - 4)).countP isFT := by
        clear htot
        induction (List.range (H.size - 4)) with
        | nil => simp
        | cons x xs ih =>
          simp only [List.countP_cons]
          cases hx : isFT x with
          | false => simp [ih]
          | true =>
            by_cases hmod : x % 2 = 0
            · have hm1 : (x % 2 == 0) = true := by simp [hmod]
              have hm2 : (x % 2 == 1) = false := by simp; omega
              simp only [hm1, hm2, Bool.and_true, Bool.and_false, ↓reduceIte, Bool.false_eq_true]
              omega
            · have hm1 : (x % 2 == 0) = false := by simp [hmod]
              have hm2 : (x % 2 == 1) = true := by simp; omega
              simp only [hm1, hm2, Bool.and_true, Bool.and_false, ↓reduceIte, Bool.false_eq_true]
              omega
      have hb1 : bOdd = (List.range (H.size - 4)).countP (fun k ↦ isFT k && (k % 2 == 0)) := by
        simpa [bOdd, isFT] using hft.2.1
      have hb2 : bEven = (List.range (H.size - 4)).countP (fun k ↦ isFT k && (k % 2 == 1)) := by
        simpa [bEven, isFT] using hft.2.2
      omega
    -- Every bad consecutive pair `(g₁, g₂)` in `sp.redGaps` maps injectively to
    -- `k = origB[g₁] < H.size - 4` satisfying `isFT k = true ∧ (k % 2 == if useOdd then 0 else 1)`:
    have hbad_le : badCavPairs sp.H_B T_B gapPt sp.redGaps ≤
        if useOdd then bOdd else bEven := by
      let targetPar : ℕ := if useOdd then 0 else 1
      -- First show consecutive entries in `sp.redGaps` differ by `1`:
      have hconsec : ∀ i (hi : i + 1 < sp.redGaps.length),
          sp.redGaps[i + 1] = sp.redGaps[i] + 1 := by
        intro i hi
        have hpw_r := hsp.2.2.2.2.2.2.2.2.2.2.2.1
        have hlt_g : sp.redGaps[i] < sp.redGaps[i + 1] :=
          List.pairwise_iff_getElem.mp hpw_r i (i + 1) (by omega) hi (by omega)
        by_contra hne
        have hg1_lt : sp.redGaps[i] + 1 < sp.redGaps[i + 1] := by omega
        have hg1_mem := (hsp.2.2.2.2.2.2.2.2.2.2.1 sp.redGaps[i]).mp (List.getElem_mem ..)
        have hg2_mem := (hsp.2.2.2.2.2.2.2.2.2.2.1 sp.redGaps[i + 1]).mp (List.getElem_mem ..)
        have hmid_lt : sp.redGaps[i] + 1 < sp.gapRed.size := by omega
        have hmid_notMem : sp.redGaps[i] + 1 ∉ sp.redGaps := by
          intro hmem
          obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem
          rcases lt_trichotomy k i with hki | rfl | hik
          · have := List.pairwise_iff_getElem.mp hpw_r k i hk (by omega) hki; omega
          · omega
          · rcases eq_or_lt_of_le (show i + 1 ≤ k by omega) with rfl | hik2
            · omega
            · have := List.pairwise_iff_getElem.mp hpw_r (i + 1) k hi hk hik2; omega
        have hmid_none : sp.gapRed[sp.redGaps[i] + 1]! = none := by
          cases hval : sp.gapRed[sp.redGaps[i] + 1]! with
          | none => rfl
          | some r =>
            exfalso; apply hmid_notMem
            exact (hsp.2.2.2.2.2.2.2.2.2.2.1 _).mpr ⟨hmid_lt, by simp [hval]⟩
        have hg1_spec := hsp.2.2.2.2.2.2.2.2.2.1 sp.redGaps[i] (by omega)
        cases hv1 : sp.gapRed[sp.redGaps[i]]! with
        | none => simp [hv1] at hg1_mem
        | some r₁ =>
          rw [hv1] at hg1_spec
          have hgmid_spec := hsp.2.2.2.2.2.2.2.2.2.1 (sp.redGaps[i] + 1) (by omega)
          rw [hmid_none] at hgmid_spec
          have hlt_r2 : sp.origB[sp.redGaps[i] + 2]'(by omega) + 1 < H.size := by
            have hg2_spec := hsp.2.2.2.2.2.2.2.2.2.1 sp.redGaps[i + 1] (by omega)
            cases hv2 : sp.gapRed[sp.redGaps[i + 1]]! with
            | none => simp [hv2] at hg2_mem
            | some r₂ =>
              rw [hv2] at hg2_spec
              have hmono2 : sp.origB[sp.redGaps[i] + 2]'(by omega) ≤
                  sp.origB[sp.redGaps[i + 1]]'(by omega) := by
                rcases eq_or_lt_of_le (show sp.redGaps[i] + 2 ≤ sp.redGaps[i + 1] by omega) with
                  heq | hlt2
                · simp [heq]
                · exact (hsp.2.2.2.2.2.2.2.2.1 _ _ (by omega) (by omega) hlt2).le
              have := hsp.2.2.2.2.2.2.2.1 (sp.redGaps[i + 1] + 1) (by omega)
              omega
          have hred_b : isRedIdx H.size useOdd (sp.origB[sp.redGaps[i] + 2]'(by omega)) = true := by
            have hr1 := hg1_spec.2.2
            have heq_idx : sp.origB[sp.redGaps[i] + 2]'(by omega) = r₁ + 2 := by
              have h1 := hgmid_spec.1; simp only [Nat.add_assoc, Nat.reduceAdd] at h1; omega
            simp only [isRedIdx, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr1 ⊢
            refine ⟨⟨by omega, by omega⟩, ?_⟩
            rw [heq_idx]; simpa [Nat.add_mod] using hr1.2
          have hbf := hgmid_spec.2
          simp only [Nat.add_assoc, Nat.reduceAdd] at hbf
          rw [hred_b] at hbf; simp at hbf
      have hbad_inj : ∀ (xs : List ℕ),
          xs.Pairwise (· < ·) →
          (∀ g ∈ xs, g ∈ sp.redGaps) →
          (∀ i (hi : i + 1 < xs.length), xs[i + 1] = xs[i] + 1) →
          ∃ ks : List ℕ, ks.Nodup ∧ ks.length = badCavPairs sp.H_B T_B gapPt xs ∧
            (∀ k ∈ ks, k < H.size - 4 ∧ isFT k = true ∧ k % 2 = targetPar) ∧
            (∀ k ∈ ks, match xs with | [] => True | g₀ :: _ => sp.origB[g₀]! ≤ k) := by
        intro xs
        induction xs with
        | nil => intro _ _ _; exact ⟨[], List.nodup_nil, rfl, fun _ h ↦ by simp at h,
          fun _ h ↦ by simp at h⟩
        | cons g₁ tl ih =>
          intro hpw hmem hstep
          cases tl with
          | nil => exact ⟨[], List.nodup_nil, rfl, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
          | cons g₂ rest =>
            have hpw_tl := (List.pairwise_cons.mp hpw).2
            have hg12 : g₂ = g₁ + 1 := hstep 0 (by simp)
            obtain ⟨ks, hnd, hlen_ks, hkmem, hkge⟩ := ih hpw_tl
              (fun g hg ↦ hmem g (List.mem_cons_of_mem _ hg))
              (fun i hi ↦ hstep (i + 1) (by simp at hi ⊢; omega))
            have hg1_mem := (hsp.2.2.2.2.2.2.2.2.2.2.1 g₁).mp (hmem g₁ (List.mem_cons_self ..))
            have hg2_mem := (hsp.2.2.2.2.2.2.2.2.2.2.1 g₂).mp
              (hmem g₂ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
            have hg1_spec := hsp.2.2.2.2.2.2.2.2.2.1 g₁ (by omega)
            have hg2_spec := hsp.2.2.2.2.2.2.2.2.2.1 g₂ (by omega)
            have hobsz := hsp.2.2.2.2.2.1
            have hg1_lt_g2 : sp.origB[g₁]! < sp.origB[g₂]! := by
              rw [getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega)]
              exact hsp.2.2.2.2.2.2.2.2.1 g₁ g₂ (by omega) (by omega) (by omega)
            simp only [badCavPairs]
            split_ifs with hex
            · obtain ⟨a, b, c, ht, hc1, hc2⟩ := hex
              cases hv1 : sp.gapRed[g₁]! with
              | none => simp [hv1] at hg1_mem
              | some r₁ =>
                cases hv2 : sp.gapRed[g₂]! with
                | none => simp [hv2] at hg2_mem
                | some r₂ =>
                  rw [hv1] at hg1_spec
                  rw [hv2] at hg2_spec
                  have hstep1 : sp.origB[g₁ + 1]'(by omega) = sp.origB[g₁]'(by omega) + 2 :=
                    hg1_spec.2.1
                  have hstep2 : sp.origB[g₁ + 2]'(by omega) = sp.origB[g₁]'(by omega) + 4 := by
                    have h2 := hg2_spec.2.1
                    simp only [hg12, Nat.add_assoc, Nat.reduceAdd] at h2
                    omega
                  have hgp1 : gapPt g₁ = H[sp.origB[g₁]'(by omega) + 1]! := by
                    simp [gapPt, hv1, hg1_spec.1]
                  have hgp2 : gapPt g₂ = H[sp.origB[g₁]'(by omega) + 3]! := by
                    have hr2_eq : r₂ = sp.origB[g₁]'(by omega) + 3 := by
                      have h1 := hg2_spec.1; simp only [hg12] at h1; omega
                    simp [gapPt, hv2, hr2_eq]
                  rw [hgp1] at hc1; rw [hgp2] at hc2
                  have hft_res := bad_consec_implies_FT hH hsp.2.1 hsp.2.2.2.2.2.2.1
                    hsp.2.2.2.2.2.2.2.2.1 hsp.2.2.2.2.2.2.2.1 hvT hlcT (by omega)
                    hstep1 hstep2 ht hc1 hc2
                  set k₀ := sp.origB[g₁]'(by omega)
                  have hk₀_eq : sp.origB[g₁]! = k₀ := getElem!_pos sp.origB g₁ (by omega)
                  have hk₀_lt4 : k₀ < H.size - 4 := by
                    have := hsp.2.2.2.2.2.2.2.1 (g₁ + 2) (by omega); omega
                  have hk₀_ft : isFT k₀ = true := by
                    have h1 : σ[k₀]! = false := by
                      rw [hsig.2.2 k₀ (by omega)]; exact hft_res.1
                    have h2 : σ[k₀ + 1]! = true := by
                      rw [hsig.2.2 (k₀ + 1) (by omega),
                        show k₀ + 1 + 1 = k₀ + 2 by omega,
                        show k₀ + 1 + 2 = k₀ + 3 by omega,
                        show k₀ + 1 + 3 = k₀ + 4 by omega]
                      exact hft_res.2
                    simp only [isFT, h1, h2]; rfl
                  have hk₀_par : k₀ % 2 = targetPar := by
                    have hr1 := hg1_spec.2.2
                    simp only [isRedIdx, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hr1
                    have hr1_eq : r₁ = k₀ + 1 := hg1_spec.1
                    cases huse : useOdd <;> simp [targetPar, huse] at hr1 ⊢ <;> omega
                  have hk₀_notMem : k₀ ∉ ks := by
                    intro hm; have := hkge k₀ hm; dsimp only at this; omega
                  refine ⟨k₀ :: ks, List.nodup_cons.mpr ⟨hk₀_notMem, hnd⟩, by simp [hlen_ks]; omega,
                    ?_, ?_⟩
                  · intro k hk
                    rcases List.mem_cons.mp hk with rfl | hk'
                    · exact ⟨hk₀_lt4, hk₀_ft, hk₀_par⟩
                    · exact hkmem k hk'
                  · intro k hk
                    rcases List.mem_cons.mp hk with rfl | hk'
                    · omega
                    · have := hkge k hk'; dsimp only at this; omega
            · refine ⟨ks, hnd, by omega, hkmem, fun k hk ↦ ?_⟩
              have := hkge k hk; dsimp only at this ⊢; omega
      obtain ⟨ks, hnd, hlen_ks, hkmem, _⟩ := hbad_inj sp.redGaps
        hsp.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ h ↦ h) hconsec
      have hsub : ks ⊆ (List.range (H.size - 4)).filter
          (fun k ↦ isFT k && (k % 2 == targetPar)) := by
        intro k hk
        obtain ⟨hlt4, hftk, hpark⟩ := hkmem k hk
        rw [List.mem_filter, List.mem_range]
        exact ⟨hlt4, by simp [hftk, hpark]⟩
      have hle_fil := List.Nodup.length_le_of_subset hnd hsub
      rw [← List.countP_eq_length_filter] at hle_fil
      have hb_eq : (if useOdd then bOdd else bEven) =
          (List.range (H.size - 4)).countP (fun k ↦ isFT k && (k % 2 == targetPar)) := by
        cases huse : useOdd
        · simp only [huse, Bool.false_eq_true, ↓reduceIte, targetPar]
          simpa [bEven, isFT] using hft.2.2
        · simp only [huse, ↓reduceIte, targetPar]
          simpa [bOdd, isFT] using hft.2.1
      omega
    have hchoose : H.size - 4 + 4 * (if useOdd then bOdd else bEven) ≤
        4 * (if useOdd then cOdd else cEven) := by
      simp only [useOdd, decide_eq_true_eq]
      split_ifs with hle <;> omega
    dsimp only [gapPt] at hbad_le
    omega

end

end Papers.arxiv_2007_08123


