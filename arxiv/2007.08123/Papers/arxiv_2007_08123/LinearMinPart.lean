module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.LinearMinSelect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic `O(n)` Partition Arrays (`P₁ = B ∪ C` and `G = R \ C`)

This module builds the `P₁ = B ∪ C` and `G = R \ C` partition arrays in `O(|B|)` ticks from the
Blue/Red split and Crimson selection flags, preserving chain monotonicity, Blue index shift maps,
and Green isolation (`g - 1, g + 1 ∈ P₁`).

## Main definitions
* `PartitionArrays`: partition arrays `origP1`, `H_P1`, `origG`, `H_G`, `shiftB`, `gapCrimIdx`.
* `buildPartitionArraysM`: linear-time construction of `P₁ = B ∪ C`, `G`, and `shiftB`.

## Main results
* `buildPartitionArraysM_spec`: `sp.origB.size` ticks, exact sizes, chain validity, strict
  monotonicity, Blue shift invariants, gap Crimson indices, Green isolation, and complementary
  coverage of `{0, ..., H.size - 1}`.
-/

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

public section

/-! ### Section 1: Partition array construction (`buildPartitionArraysM`) -/

/-- Partition arrays separating `H` into `P₁ = B ∪ C` and `G = R \ C` with index maps. -/
structure PartitionArrays where
  /-- Strictly increasing original indices of `P₁ = B ∪ C`. -/
  origP1 : Array ℕ
  /-- Points of `P₁ = B ∪ C`. -/
  H_P1 : Array Point2D
  /-- Strictly increasing original indices of `G = R \ C`. -/
  origG : Array ℕ
  /-- Points of `G = R \ C`. -/
  H_G : Array Point2D
  /-- Index of Blue vertex `k` inside `H_P1` (`shiftB.size = sp.origB.size`). -/
  shiftB : Array ℕ
  /-- For each Blue gap `g`, `some cIdx` (where `cIdx = shiftB[g] + 1`) if `g ∈ C`, else `none`. -/
  gapCrimIdx : Array (Option ℕ)

private def buildPartLoopM (H : Array Point2D) (sp : BlueRedSplit) (isCrim : Array Bool)
    (k : ℕ) (origP1 : Array ℕ) (H_P1 : Array Point2D) (origG : Array ℕ) (H_G : Array Point2D)
    (shiftB : Array ℕ) (gapCrimIdx : Array (Option ℕ)) : TimeM ℕ PartitionArrays := do
  if h : k < sp.origB.size then
    TimeM.tick 1
    let bIdx := sp.origB[k]
    let posB := origP1.size
    let origP1' := origP1.push bIdx
    let H_P1' := H_P1.push H[bIdx]!
    let shiftB' := shiftB.push posB
    if k < sp.gapRed.size then
      match sp.gapRed[k]! with
      | none =>
          buildPartLoopM H sp isCrim (k + 1) origP1' H_P1' origG H_G shiftB'
            (gapCrimIdx.push none)
      | some r =>
          if isCrim[k]! then
            buildPartLoopM H sp isCrim (k + 1) (origP1'.push r) (H_P1'.push H[r]!)
              origG H_G shiftB' (gapCrimIdx.push (some (posB + 1)))
          else
            buildPartLoopM H sp isCrim (k + 1) origP1' H_P1' (origG.push r) (H_G.push H[r]!)
              shiftB' (gapCrimIdx.push none)
    else
      buildPartLoopM H sp isCrim (k + 1) origP1' H_P1' origG H_G shiftB' gapCrimIdx
  else
    pure { origP1, H_P1, origG, H_G, shiftB, gapCrimIdx }
termination_by sp.origB.size - k

/-- Build the `P₁ = B ∪ C` and `G = R \ C` partition arrays in `O(|B|)` ticks. -/
def buildPartitionArraysM (H : Array Point2D) (sp : BlueRedSplit) (isCrim : Array Bool) :
    TimeM ℕ PartitionArrays :=
  buildPartLoopM H sp isCrim 0 #[] #[] #[] #[] #[] #[]

private theorem push_getElem!_eq {α : Type*} [Inhabited α] (a : Array α) (x : α)
    {i : ℕ} (hi : i = a.size) : (a.push x)[i]! = x := by
  subst hi; rw [getElem!_pos (a.push x) a.size (by simp), Array.getElem_push_eq]

private theorem push_getElem!_lt {α : Type*} [Inhabited α] (a : Array α) (x : α)
    {i : ℕ} (hi : i < a.size) : (a.push x)[i]! = a[i]! := by
  rw [getElem!_pos (a.push x) i (by rw [Array.size_push]; omega), Array.getElem_push_lt hi,
    ← getElem!_pos a i hi]

private theorem buildPartLoopM_spec {H : Array Point2D}
    {sp : BlueRedSplit} (hsp : sp.Valid H) {isCrim : Array Bool} :
    ∀ (m : ℕ) (k : ℕ), sp.origB.size - k = m → k ≤ sp.origB.size →
      ∀ (origP1 : Array ℕ) (H_P1 : Array Point2D) (origG : Array ℕ) (H_G : Array Point2D)
      (shiftB : Array ℕ) (gapCrimIdx : Array (Option ℕ)),
      H_P1.size = origP1.size →
      H_G.size = origG.size →
      shiftB.size = k →
      gapCrimIdx.size = min k sp.gapRed.size →
      (k = 0 → origP1.size = 0 ∧ origG.size = 0) →
      (0 < k → origP1[0]! = 0 ∧ origP1.size + origG.size =
        if k < sp.origB.size then sp.origB[k]! else H.size) →
      origP1.size = k + (List.range (min k sp.gapRed.size)).countP
        (fun g ↦ isCrim[g]! && (sp.gapRed[g]!).isSome) →
      (∀ i (hi : i < origP1.size), origP1[i] < H.size ∧ H_P1[i]! = H[origP1[i]]!) →
      (∀ a b (ha : a < origP1.size) (hb : b < origP1.size), a < b → origP1[a] < origP1[b]) →
      (∀ i (hi : i < origP1.size), k < sp.origB.size → origP1[i] < sp.origB[k]!) →
      (∀ i (hi : i < origG.size), origG[i] < H.size ∧ H_G[i]! = H[origG[i]]!) →
      (∀ a b (ha : a < origG.size) (hb : b < origG.size), a < b → origG[a] < origG[b]) →
      (∀ i (hi : i < origG.size), k < sp.origB.size → origG[i] < sp.origB[k]!) →
      (∀ i < k, shiftB[i]! < origP1.size ∧ origP1[shiftB[i]!]! = sp.origB[i]!) →
      (∀ a b, a < b → b < k → shiftB[a]! < shiftB[b]!) →
      (∀ g, g < min k sp.gapRed.size →
        match sp.gapRed[g]! with
        | none => gapCrimIdx[g]! = none ∧ (g + 1 < k → shiftB[g + 1]! = shiftB[g]! + 1) ∧
            (g + 1 = k → origP1.size = shiftB[g]! + 1)
        | some r =>
            if isCrim[g]! then
              gapCrimIdx[g]! = some (shiftB[g]! + 1) ∧
              shiftB[g]! + 1 < origP1.size ∧ origP1[shiftB[g]! + 1]! = r ∧
              (g + 1 < k → shiftB[g + 1]! = shiftB[g]! + 2) ∧
              (g + 1 = k → origP1.size = shiftB[g]! + 2)
            else
              gapCrimIdx[g]! = none ∧
              (g + 1 < k → shiftB[g + 1]! = shiftB[g]! + 1) ∧
              (g + 1 = k → origP1.size = shiftB[g]! + 1)) →
      (∀ i (hi : i < origG.size),
        0 < origG[i] ∧ origG[i] + 1 < H.size ∧
        (∃ a < origP1.size, origP1[a]! = origG[i] - 1) ∧
        (∃ g < k, sp.origB[g]! + 1 = origG[i] ∧ g + 1 < sp.origB.size)) →
      (∀ x < (if hlt : k < sp.origB.size then sp.origB[k] else H.size),
        (∃ a < origP1.size, origP1[a]! = x) ↔ ¬(∃ b < origG.size, origG[b]! = x)) →
      let pa := (buildPartLoopM H sp isCrim k origP1 H_P1 origG H_G shiftB gapCrimIdx).ret
      (buildPartLoopM H sp isCrim k origP1 H_P1 origG H_G shiftB gapCrimIdx).time = m ∧
      pa.H_P1.size = pa.origP1.size ∧
      pa.H_G.size = pa.origG.size ∧
      pa.origP1.size + pa.origG.size = H.size ∧
      pa.origP1.size = sp.origB.size + (List.range sp.gapRed.size).countP
        (fun g ↦ isCrim[g]! && (sp.gapRed[g]!).isSome) ∧
      pa.shiftB.size = sp.origB.size ∧
      pa.gapCrimIdx.size = sp.gapRed.size ∧
      pa.origP1[0]! = 0 ∧
      pa.origP1[pa.origP1.size - 1]! = H.size - 1 ∧
      (∀ i (hi : i < pa.origP1.size), pa.origP1[i] < H.size ∧ pa.H_P1[i]! = H[pa.origP1[i]]!) ∧
      (∀ a b (ha : a < pa.origP1.size) (hb : b < pa.origP1.size), a < b →
        pa.origP1[a] < pa.origP1[b]) ∧
      (∀ i (hi : i < pa.origG.size), pa.origG[i] < H.size ∧ pa.H_G[i]! = H[pa.origG[i]]!) ∧
      (∀ a b (ha : a < pa.origG.size) (hb : b < pa.origG.size), a < b →
        pa.origG[a] < pa.origG[b]) ∧
      (∀ i < sp.origB.size, pa.shiftB[i]! < pa.origP1.size ∧
        pa.origP1[pa.shiftB[i]!]! = sp.origB[i]! ∧ pa.H_P1[pa.shiftB[i]!]! = sp.H_B[i]!) ∧
      (∀ a b, a < b → b < sp.origB.size → pa.shiftB[a]! < pa.shiftB[b]!) ∧
      pa.shiftB[0]! = 0 ∧
      pa.shiftB[sp.origB.size - 1]! = pa.origP1.size - 1 ∧
      (∀ g < sp.gapRed.size,
        match sp.gapRed[g]! with
        | none => pa.gapCrimIdx[g]! = none ∧ pa.shiftB[g + 1]! = pa.shiftB[g]! + 1
        | some r =>
            if isCrim[g]! then
              pa.gapCrimIdx[g]! = some (pa.shiftB[g]! + 1) ∧
              pa.shiftB[g]! + 1 < pa.origP1.size ∧
              pa.origP1[pa.shiftB[g]! + 1]! = r ∧
              pa.H_P1[pa.shiftB[g]! + 1]! = H[r]! ∧
              pa.shiftB[g + 1]! = pa.shiftB[g]! + 2
            else
              pa.gapCrimIdx[g]! = none ∧ pa.shiftB[g + 1]! = pa.shiftB[g]! + 1) ∧
      (∀ i (hi : i < pa.origG.size),
        0 < pa.origG[i] ∧ pa.origG[i] + 1 < H.size ∧
        (∃ a < pa.origP1.size, pa.origP1[a]! = pa.origG[i] - 1) ∧
        (∃ a < pa.origP1.size, pa.origP1[a]! = pa.origG[i] + 1)) ∧
      (∀ x < H.size,
        (∃ a < pa.origP1.size, pa.origP1[a]! = x) ↔ ¬(∃ b < pa.origG.size, pa.origG[b]! = x)) := by
  intro m
  induction m with
  | zero =>
    intro k hm hk origP1 H_P1 origG H_G shiftB gapCrimIdx hszP hszG hszS hszC h0 hpos hcnt
      hPbnd hPmono hPlt hGbnd hGmono hGlt hS hSmono hGaps hGiso hcov
    have hkeq : k = sp.origB.size := by omega
    subst hkeq
    have hnot : ¬ sp.origB.size < sp.origB.size := Nat.lt_irrefl _
    dsimp only
    rw [buildPartLoopM]
    simp only [hnot, ↓reduceDIte, TimeM.ret_pure, TimeM.time_pure]
    have hpos_B : 0 < sp.origB.size := by have := hsp.1; have := hsp.2.1; omega
    have hmin_eq : min sp.origB.size sp.gapRed.size = sp.gapRed.size := by
      have := hsp.2.2.2.2.2.2.1; omega
    rw [hmin_eq] at hszC hcnt hGaps
    have hsum := (hpos hpos_B).2
    simp only [hnot, ↓reduceIte] at hsum
    have hS0 : shiftB[0]! = 0 := by
      have h0_lt := (hS 0 hpos_B).1
      have h0_eq := (hS 0 hpos_B).2
      have hb0 := hsp.2.2.2.2.1
      by_contra hne
      have hlt0 : origP1[0]'(by omega) < origP1[shiftB[0]!]'(by omega) :=
        hPmono 0 shiftB[0]! (by omega) h0_lt (by omega)
      have hp0 := (hpos hpos_B).1
      rw [getElem!_pos origP1 0 (by omega)] at hp0
      rw [getElem!_pos origP1 shiftB[0]! h0_lt] at h0_eq
      omega
    have hSlast : shiftB[sp.origB.size - 1]! = origP1.size - 1 := by
      have hl_lt := (hS (sp.origB.size - 1) (by omega)).1
      have hl_eq := (hS (sp.origB.size - 1) (by omega)).2
      have hbl := hsp.2.2.2.2.2.1
      by_contra hne
      have hlt : origP1[shiftB[sp.origB.size - 1]!]'(by omega) < origP1[origP1.size -
        1]'(by omega) :=
        hPmono _ _ hl_lt (by omega) (by omega)
      rw [getElem!_pos origP1 _ hl_lt] at hl_eq
      have hbd := (hPbnd (origP1.size - 1) (by omega)).1
      omega
    refine ⟨trivial, hszP, hszG, hsum, hcnt, hszS, hszC, (hpos hpos_B).1, ?_,
      hPbnd, hPmono, hGbnd, hGmono, ?_, hSmono, hS0, hSlast, ?_, ?_, ?_⟩
    · have hl := (hS (sp.origB.size - 1) (by omega)).2
      rw [hSlast, hsp.2.2.2.2.2.1] at hl; exact hl
    · intro i hi
      obtain ⟨hlt, heq⟩ := hS i hi
      refine ⟨hlt, heq, ?_⟩
      have h1 := (hPbnd shiftB[i]! hlt).2
      rw [← getElem!_pos origP1 shiftB[i]! hlt, heq, getElem!_pos sp.origB i hi] at h1
      rw [h1, hsp.2.2.2.2.2.2.2.1 i hi]
    · intro g hg
      have hgB : g + 1 < sp.origB.size := by have := hsp.2.2.2.2.2.2.1; omega
      have hspec := hGaps g hg
      cases hv : sp.gapRed[g]! with
      | none => rw [hv] at hspec; exact ⟨hspec.1, hspec.2.1 hgB⟩
      | some r =>
        rw [hv] at hspec
        by_cases hc : isCrim[g]! = true
        · simp only [hc, ↓reduceIte] at hspec ⊢
          have h1 := (hPbnd (shiftB[g]! + 1) hspec.2.1).2
          rw [← getElem!_pos origP1 _ hspec.2.1, hspec.2.2.1] at h1
          exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, h1, hspec.2.2.2.1 hgB⟩
        · simp only [hc] at hspec ⊢
          exact ⟨hspec.1, hspec.2.1 hgB⟩
    · intro i hi
      obtain ⟨hgt, hlt, hexL, g, hgk, hge, hg1⟩ := hGiso i hi
      refine ⟨hgt, hlt, hexL, ?_⟩
      have hgs := hsp.2.2.2.2.2.2.2.2.2.2.1 g hg1
      have h0 : sp.origB[g]! = sp.origB[g]'(by omega) := getElem!_pos sp.origB g (by omega)
      have h1 : sp.origB[g + 1]! = sp.origB[g + 1]'hg1 := getElem!_pos sp.origB (g + 1) hg1
      have hnext : sp.origB[g + 1]! = origG[i] + 1 := by
        cases hv : sp.gapRed[g]! with
        | none =>
          rw [hv] at hgs
          exfalso
          have hPmem : ∃ a < origP1.size, origP1[a]! = origG[i] := by
            refine ⟨shiftB[g + 1]!, (hS (g + 1) hg1).1, ?_⟩
            rw [(hS (g + 1) hg1).2]; omega
          have := (hcov origG[i] (by rw [dite_eq_right hnot]; exact (hGbnd i hi).1)).mp hPmem
          exact this ⟨i, hi, getElem!_pos origG i hi⟩
        | some r => rw [hv] at hgs; omega
      exact ⟨shiftB[g + 1]!, (hS (g + 1) hg1).1, by rw [(hS (g + 1) hg1).2, hnext]⟩
    · intro x hx; exact hcov x (by rw [dite_eq_right hnot]; exact hx)
  | succ m ih =>
    intro k hm hk origP1 H_P1 origG H_G shiftB gapCrimIdx hszP hszG hszS hszC h0 hpos hcnt
      hPbnd hPmono hPlt hGbnd hGmono hGlt hS hSmono hGaps hGiso hcov
    have hklt : k < sp.origB.size := by omega
    have hbk_lt : sp.origB[k] < H.size := hsp.2.2.2.2.2.2.2.2.1 k hklt
    have hbk_eq : sp.origB[k]! = sp.origB[k] := getElem!_pos sp.origB k hklt
    have hprev_sum : origP1.size + origG.size = sp.origB[k] := by
      cases k with
      | zero =>
        have h0' := h0 rfl; have hb0 := hsp.2.2.2.2.1; rw [hbk_eq] at hb0; omega
      | succ k' =>
        have hp := (hpos (Nat.succ_pos _)).2
        simp only [hklt, ↓reduceIte, hbk_eq] at hp; exact hp
    let posB := origP1.size
    set origP1' := origP1.push sp.origB[k]
    set H_P1' := H_P1.push H[sp.origB[k]]!
    set shiftB' := shiftB.push posB
    have hp0' : origP1'[0]! = 0 := by
      by_cases hk0 : k = 0
      · have h0' := h0 hk0
        have hb0 := hsp.2.2.2.2.1
        rw [show origP1' = origP1.push sp.origB[k] from rfl,
          push_getElem!_eq origP1 sp.origB[k] h0'.1.symm, ← hbk_eq, hk0]
        exact hb0
      · have hne0 : 0 < origP1.size := by
          have := (hS 0 (by omega)).1; omega
        rw [show origP1' = origP1.push sp.origB[k] from rfl,
          push_getElem!_lt origP1 sp.origB[k] hne0]
        exact (hpos (by omega)).1
    -- Helper: `shiftB'[i]!` for `i ≤ k`:
    have hS'_get : ∀ i, i ≤ k → shiftB'[i]! = if i < k then shiftB[i]! else posB := by
      intro i hi
      by_cases hilt : i < k
      · rw [show shiftB' = shiftB.push posB from rfl, push_getElem!_lt shiftB posB (by omega)]
        simp [hilt]
      · have hieq : i = k := by omega
        subst hieq
        rw [show shiftB' = shiftB.push posB from rfl,
          push_getElem!_eq shiftB posB hszS.symm]
        simp
    -- Helper: `shiftB'` is strictly monotone up to `k + 1`:
    have hS'_mono : ∀ a b, a < b → b < k + 1 → shiftB'[a]! < shiftB'[b]! := by
      intro a b hab hb
      rw [hS'_get a (by omega), hS'_get b (by omega)]
      split_ifs with h1 h2
      · exact hSmono a b hab h2
      · exact (hS a h1).1
      · omega
      · omega
    -- Helper: `origP1'` bounds & monotonicity:
    have hP'_bnd : ∀ i (hi : i < origP1'.size), origP1'[i] < H.size ∧
      H_P1'[i]! = H[origP1'[i]]! := by
      intro i hi
      by_cases hilt : i < origP1.size
      · rw [Array.getElem_push_lt hilt]
        have h1 := hPbnd i hilt
        refine ⟨h1.1, ?_⟩
        rw [show H_P1' = H_P1.push H[sp.origB[k]]! from rfl,
          push_getElem!_lt H_P1 H[sp.origB[k]]! (by omega)]
        exact h1.2
      · have hieq : i = origP1.size := by simp [origP1'] at hi; omega
        subst hieq
        simp only [origP1', H_P1', Array.getElem_push_eq]
        exact ⟨hbk_lt, push_getElem!_eq H_P1 H[sp.origB[k]]! hszP.symm⟩
    have hP'_mono : ∀ a b (ha : a < origP1'.size) (hb : b < origP1'.size),
        a < b → origP1'[a] < origP1'[b] := by
      intro a b ha hb hab
      by_cases hblt : b < origP1.size
      · rw [Array.getElem_push_lt (by omega), Array.getElem_push_lt hblt]
        exact hPmono a b (by omega) hblt hab
      · have hbeq : b = origP1.size := by simp [origP1'] at hb; omega
        subst hbeq
        rw [Array.getElem_push_lt (by omega), Array.getElem_push_eq]
        have := hPlt a (by omega) hklt; omega
    -- Unfold `buildPartLoopM`:
    rw [buildPartLoopM]
    simp only [hklt, ↓reduceDIte, TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind]
    by_cases hkg : k < sp.gapRed.size
    · simp only [hkg, ↓reduceIte]
      have hk1_lt : k + 1 < sp.origB.size := by have := hsp.2.2.2.2.2.2.1; omega
      have hbk1_eq : sp.origB[k + 1]! = sp.origB[k + 1] := getElem!_pos sp.origB (k + 1) hk1_lt
      have hgap_k := hsp.2.2.2.2.2.2.2.2.2.2.1 k hk1_lt
      have hmin1 : min (k + 1) sp.gapRed.size = k + 1 := by omega
      have hmin0 : min k sp.gapRed.size = k := by omega
      cases hv : sp.gapRed[k]! with
      | none =>
        rw [hv] at hgap_k
        have hrec := ih (k + 1) (by omega) (by omega) origP1' H_P1' origG H_G shiftB'
          (gapCrimIdx.push none)
          (by simp [origP1', H_P1', hszP]) hszG (by simp [shiftB', hszS])
          (by simp [hszC, hmin0, hmin1]) (fun h ↦ by omega)
          (fun _ ↦ ⟨hp0', by
            rw [ite_eq_left hk1_lt, hbk1_eq, hgap_k]; simp only [origP1', Array.size_push]; omega⟩)
          (by rw [hmin1, List.range_succ, List.countP_append, List.countP_cons, List.countP_nil]
              rw [hmin0] at hcnt
              simp [origP1', hv]; omega)
          hP'_bnd hP'_mono
          (fun i hi _ ↦ by
            by_cases hilt : i < origP1.size
            · rw [Array.getElem_push_lt hilt]; have := hPlt i hilt hklt; omega
            · have hieq : i = origP1.size := by simp [origP1'] at hi; omega
              subst hieq; simp [origP1', hgap_k, hbk1_eq])
          hGbnd hGmono (fun i hi _ ↦ by have := hGlt i hi hklt; omega)
          (fun i hi ↦ by
            rw [hS'_get i (by omega)]
            split_ifs with hilt
            · obtain ⟨h1, h2⟩ := hS i hilt
              refine ⟨by simp [origP1']; omega, ?_⟩
              rw [show origP1' = origP1.push sp.origB[k] from rfl,
                push_getElem!_lt origP1 sp.origB[k] h1]
              exact h2
            · have hieq : i = k := by omega
              refine ⟨by simp [origP1', posB], ?_⟩
              rw [show origP1' = origP1.push sp.origB[k] from rfl,
                push_getElem!_eq origP1 sp.origB[k] rfl, hieq, hbk_eq])
          hS'_mono
          (fun g hg ↦ by
            rw [hmin1] at hg
            by_cases hglt : g < k
            · have hgs := hGaps g (by omega)
              have hgc : (gapCrimIdx.push none)[g]! = gapCrimIdx[g]! :=
                push_getElem!_lt gapCrimIdx none (by omega)
              rw [hgc, hS'_get g (by omega), hS'_get (g + 1) (by omega)]
              simp only [hglt, ↓reduceIte]
              cases hgv : sp.gapRed[g]! with
              | none =>
                rw [hgv] at hgs
                refine ⟨hgs.1, fun _ ↦ ?_, fun h ↦ by omega⟩
                split_ifs with h1
                · exact hgs.2.1 h1
                · exact hgs.2.2 (by omega)
              | some r =>
                rw [hgv] at hgs
                by_cases hc : isCrim[g]! = true
                · simp only [hc, ↓reduceIte] at hgs ⊢
                  refine ⟨hgs.1, by simp [origP1']; omega, ?_, fun _ ↦ ?_, fun h ↦ by omega⟩
                  · rw [show origP1' = origP1.push sp.origB[k] from rfl,
                      push_getElem!_lt origP1 sp.origB[k] hgs.2.1]
                    exact hgs.2.2.1
                  · split_ifs with h1
                    · exact hgs.2.2.2.1 h1
                    · exact hgs.2.2.2.2 (by omega)
                · simp only [hc] at hgs ⊢
                  refine ⟨hgs.1, fun _ ↦ ?_, fun h ↦ by omega⟩
                  split_ifs with h1
                  · exact hgs.2.1 h1
                  · exact hgs.2.2 (by omega)
            · have hgeq : g = k := by omega
              subst hgeq
              rw [hv]
              refine ⟨push_getElem!_eq gapCrimIdx none (by omega), fun h ↦ by omega, fun _ ↦ ?_⟩
              rw [hS'_get g le_rfl]; simp [origP1', posB])
          (fun i hi ↦ by
            obtain ⟨h1, h2, ⟨a, ha, hae⟩, g, hgk, hg1, hg2⟩ := hGiso i hi
            exact ⟨h1, h2, ⟨a, by simp [origP1']; omega,
              by rw [show origP1' = origP1.push sp.origB[k] from rfl,
                push_getElem!_lt origP1 sp.origB[k] ha]; exact hae⟩,
              g, by omega, hg1, hg2⟩)
          (fun x hx ↦ by
            simp only [hk1_lt, ↓reduceDIte] at hx
            by_cases hxlt : x < sp.origB[k]
            · have hc := hcov x (by simp [hklt, hxlt])
              rw [← hc]
              constructor
              · rintro ⟨a, ha, hae⟩
                by_cases hal : a < origP1.size
                · exact ⟨a, hal, by
                    rwa [show origP1' = origP1.push sp.origB[k] from rfl,
                      push_getElem!_lt origP1 sp.origB[k] hal] at hae⟩
                · have haeq : a = origP1.size := by simp [origP1'] at ha; omega
                  rw [show origP1' = origP1.push sp.origB[k] from rfl,
                    push_getElem!_eq origP1 sp.origB[k] haeq] at hae
                  omega
              · rintro ⟨a, ha, hae⟩
                exact ⟨a, by simp [origP1']; omega,
                  by rw [show origP1' = origP1.push sp.origB[k] from rfl,
                    push_getElem!_lt origP1 sp.origB[k] ha]; exact hae⟩
            · have hxeq : x = sp.origB[k] := by omega
              subst hxeq
              constructor
              · intro _ ⟨b, hb, hbe⟩
                have := hGlt b hb hklt
                rw [getElem!_pos origG b hb] at hbe; omega
              · intro _
                exact ⟨origP1.size, by simp [origP1'],
                  push_getElem!_eq origP1 sp.origB[k] rfl⟩)
        dsimp only at hrec
        exact ⟨by rw [hrec.1]; omega, hrec.2⟩
      | some r =>
        rw [hv] at hgap_k
        have hr_lt : r < H.size := by have := hsp.2.2.2.2.2.2.2.2.1 (k + 1) hk1_lt; omega
        by_cases hck : isCrim[k]! = true
        · simp only [hck, ↓reduceIte]
          set origP1'' := origP1'.push r
          set H_P1'' := H_P1'.push H[r]!
          have hp0'' : origP1''[0]! = 0 := by
            rw [show origP1'' = origP1'.push r from rfl,
              push_getElem!_lt origP1' r (by simp [origP1'])]
            exact hp0'
          have hrec := ih (k + 1) (by omega) (by omega) origP1'' H_P1'' origG H_G shiftB'
            (gapCrimIdx.push (some (posB + 1)))
            (by simp [origP1'', H_P1'', origP1', H_P1', hszP]) hszG (by simp [shiftB', hszS])
            (by simp [hszC, hmin0, hmin1]) (fun h ↦ by omega)
            (fun _ ↦ ⟨hp0'', by
              rw [ite_eq_left hk1_lt, hbk1_eq, hgap_k.2]
              simp only [origP1'', origP1', Array.size_push]; omega⟩)
            (by rw [hmin1, List.range_succ, List.countP_append, List.countP_cons, List.countP_nil]
                rw [hmin0] at hcnt
                simp [origP1'', origP1', hv, hck]; omega)
            (fun i hi ↦ by
              by_cases hilt : i < origP1'.size
              · rw [Array.getElem_push_lt hilt]
                have h1 := hP'_bnd i hilt
                refine ⟨h1.1, ?_⟩
                have hsz' : H_P1'.size = origP1'.size := by simp [H_P1', origP1', hszP]
                rw [show H_P1'' = H_P1'.push H[r]! from rfl,
                  push_getElem!_lt H_P1' H[r]! (by omega)]
                exact h1.2
              · have hieq : i = origP1'.size := by simp [origP1''] at hi; omega
                subst hieq
                simp only [origP1'', H_P1'', Array.getElem_push_eq]
                have hsz' : H_P1'.size = origP1'.size := by simp [H_P1', origP1', hszP]
                exact ⟨hr_lt, push_getElem!_eq H_P1' H[r]! hsz'.symm⟩)
            (fun a b ha hb hab ↦ by
              by_cases hblt : b < origP1'.size
              · rw [Array.getElem_push_lt (by omega), Array.getElem_push_lt hblt]
                exact hP'_mono a b (by omega) hblt hab
              · have hbeq : b = origP1'.size := by simp [origP1''] at hb; omega
                subst hbeq
                rw [Array.getElem_push_lt (by omega), Array.getElem_push_eq]
                by_cases halt : a < origP1.size
                · rw [Array.getElem_push_lt halt]; have := hPlt a halt hklt; omega
                · have haeq : a = origP1.size := by simp [origP1'] at hab; omega
                  subst haeq; simp [origP1', hgap_k.1])
            (fun i hi _ ↦ by
              by_cases hilt : i < origP1'.size
              · rw [Array.getElem_push_lt hilt]
                by_cases hilt0 : i < origP1.size
                · rw [Array.getElem_push_lt hilt0]; have := hPlt i hilt0 hklt; omega
                · have hieq : i = origP1.size := by simp [origP1'] at hilt; omega
                  subst hieq; simp [origP1', hgap_k.2, hbk1_eq]
              · have hieq : i = origP1'.size := by simp [origP1''] at hi; omega
                subst hieq; simp [origP1'', hgap_k.1, hgap_k.2, hbk1_eq])
            hGbnd hGmono (fun i hi _ ↦ by have := hGlt i hi hklt; omega)
            (fun i hi ↦ by
              rw [hS'_get i (by omega)]
              split_ifs with hilt
              · obtain ⟨h1, h2⟩ := hS i hilt
                refine ⟨by simp [origP1'', origP1']; omega, ?_⟩
                rw [show origP1'' = origP1'.push r from rfl,
                  push_getElem!_lt origP1' r (by simp [origP1']; omega),
                  show origP1' = origP1.push sp.origB[k] from rfl,
                  push_getElem!_lt origP1 sp.origB[k] h1]
                exact h2
              · have hieq : i = k := by omega
                refine ⟨by simp [origP1'', origP1', posB]; omega, ?_⟩
                rw [show origP1'' = origP1'.push r from rfl,
                  push_getElem!_lt origP1' r (by simp [origP1', posB]),
                  show origP1' = origP1.push sp.origB[k] from rfl,
                  push_getElem!_eq origP1 sp.origB[k] rfl, hieq, hbk_eq])
            hS'_mono
            (fun g hg ↦ by
              rw [hmin1] at hg
              by_cases hglt : g < k
              · have hgs := hGaps g (by omega)
                have hgc : (gapCrimIdx.push (some (posB + 1)))[g]! = gapCrimIdx[g]! :=
                  push_getElem!_lt gapCrimIdx (some (posB + 1)) (by omega)
                rw [hgc, hS'_get g (by omega), hS'_get (g + 1) (by omega)]
                simp only [hglt, ↓reduceIte]
                cases hgv : sp.gapRed[g]! with
                | none =>
                  rw [hgv] at hgs
                  refine ⟨hgs.1, fun _ ↦ ?_, fun h ↦ by omega⟩
                  split_ifs with h1
                  · exact hgs.2.1 h1
                  · exact hgs.2.2 (by omega)
                | some r' =>
                  rw [hgv] at hgs
                  by_cases hc : isCrim[g]! = true
                  · simp only [hc, ↓reduceIte] at hgs ⊢
                    refine ⟨hgs.1, by simp [origP1'', origP1']; omega, ?_, fun _ ↦ ?_,
                      fun h ↦ by omega⟩
                    · rw [show origP1'' = origP1'.push r from rfl,
                        push_getElem!_lt origP1' r (by simp [origP1']; omega),
                        show origP1' = origP1.push sp.origB[k] from rfl,
                        push_getElem!_lt origP1 sp.origB[k] hgs.2.1]
                      exact hgs.2.2.1
                    · split_ifs with h1
                      · exact hgs.2.2.2.1 h1
                      · exact hgs.2.2.2.2 (by omega)
                  · simp only [hc] at hgs ⊢
                    refine ⟨hgs.1, fun _ ↦ ?_, fun h ↦ by omega⟩
                    split_ifs with h1
                    · exact hgs.2.1 h1
                    · exact hgs.2.2 (by omega)
              · have hgeq : g = k := by omega
                subst hgeq
                rw [hv]; simp only [hck, ↓reduceIte]
                rw [hS'_get g le_rfl]; simp only [lt_irrefl, ↓reduceIte]
                refine ⟨push_getElem!_eq gapCrimIdx (some (posB + 1)) (by omega),
                  by simp [origP1'', origP1', posB],
                  push_getElem!_eq origP1' r (by simp [origP1', posB]),
                  fun h ↦ h.elim, fun _ ↦ by simp [origP1'', origP1', posB]⟩)
            (fun i hi ↦ by
              obtain ⟨h1, h2, ⟨a, ha, hae⟩, g, hgk, hg1, hg2⟩ := hGiso i hi
              exact ⟨h1, h2, ⟨a, by simp [origP1'', origP1']; omega, by
                rw [show origP1'' = origP1'.push r from rfl,
                  push_getElem!_lt origP1' r (by simp [origP1']; omega),
                  show origP1' = origP1.push sp.origB[k] from rfl,
                  push_getElem!_lt origP1 sp.origB[k] ha]
                exact hae⟩, g, by omega, hg1, hg2⟩)
            (fun x hx ↦ by
              simp only [hk1_lt, ↓reduceDIte] at hx
              by_cases hxlt : x < sp.origB[k]
              · have hc := hcov x (by simp [hklt, hxlt])
                rw [← hc]
                constructor
                · rintro ⟨a, ha, hae⟩
                  by_cases hal : a < origP1.size
                  · exact ⟨a, hal, by
                      rwa [show origP1'' = origP1'.push r from rfl,
                        push_getElem!_lt origP1' r (by simp [origP1']; omega),
                        show origP1' = origP1.push sp.origB[k] from rfl,
                        push_getElem!_lt origP1 sp.origB[k] hal] at hae⟩
                  · by_cases hal' : a = origP1.size
                    · rw [show origP1'' = origP1'.push r from rfl,
                        push_getElem!_lt origP1' r (by simp [origP1']; omega),
                        show origP1' = origP1.push sp.origB[k] from rfl,
                        push_getElem!_eq origP1 sp.origB[k] hal'] at hae
                      omega
                    · have haeq : a = origP1'.size := by
                        simp [origP1'', origP1'] at ha ⊢; omega
                      rw [show origP1'' = origP1'.push r from rfl,
                        push_getElem!_eq origP1' r haeq] at hae
                      omega
                · rintro ⟨a, ha, hae⟩
                  exact ⟨a, by simp [origP1'', origP1']; omega, by
                    rw [show origP1'' = origP1'.push r from rfl,
                      push_getElem!_lt origP1' r (by simp [origP1']; omega),
                      show origP1' = origP1.push sp.origB[k] from rfl,
                      push_getElem!_lt origP1 sp.origB[k] ha]
                    exact hae⟩
              · by_cases hxeq : x = sp.origB[k]
                · subst hxeq
                  constructor
                  · intro _ ⟨b, hb, hbe⟩
                    have := hGlt b hb hklt; rw [getElem!_pos origG b hb] at hbe; omega
                  · intro _
                    exact ⟨origP1.size, by simp [origP1'', origP1']; omega, by
                      rw [show origP1'' = origP1'.push r from rfl,
                        push_getElem!_lt origP1' r (by simp [origP1']),
                        show origP1' = origP1.push sp.origB[k] from rfl,
                        push_getElem!_eq origP1 sp.origB[k] rfl]⟩
                · have hxr : x = r := by omega
                  constructor
                  · intro _ ⟨b, hb, hbe⟩
                    have := hGlt b hb hklt; rw [getElem!_pos origG b hb] at hbe; omega
                  · intro _
                    exact ⟨origP1'.size, by simp [origP1''], by
                      rw [show origP1'' = origP1'.push r from rfl,
                        push_getElem!_eq origP1' r rfl, hxr]⟩)
          dsimp only at hrec
          exact ⟨by rw [hrec.1]; omega, hrec.2⟩
        · have hckf : isCrim[k]! = false := Bool.eq_false_iff.mpr hck
          simp only [hckf, Bool.false_eq_true, ↓reduceIte]
          set origG' := origG.push r
          set H_G' := H_G.push H[r]!
          have hrec := ih (k + 1) (by omega) (by omega) origP1' H_P1' origG' H_G' shiftB'
            (gapCrimIdx.push none)
            (by simp [origP1', H_P1', hszP]) (by simp [origG', H_G', hszG])
            (by simp [shiftB', hszS]) (by simp [hszC, hmin0, hmin1]) (fun h ↦ by omega)
            (fun _ ↦ ⟨hp0', by
              rw [ite_eq_left hk1_lt, hbk1_eq, hgap_k.2]
              simp only [origP1', origG', Array.size_push]; omega⟩)
            (by rw [hmin1, List.range_succ, List.countP_append, List.countP_cons, List.countP_nil]
                rw [hmin0] at hcnt
                simp [origP1', hv, hck]; omega)
            hP'_bnd hP'_mono
            (fun i hi _ ↦ by
              by_cases hilt : i < origP1.size
              · rw [Array.getElem_push_lt hilt]; have := hPlt i hilt hklt; omega
              · have hieq : i = origP1.size := by simp [origP1'] at hi; omega
                subst hieq; simp [origP1', hgap_k.2, hbk1_eq])
            (fun i hi ↦ by
              by_cases hilt : i < origG.size
              · rw [Array.getElem_push_lt hilt]
                have h1 := hGbnd i hilt
                refine ⟨h1.1, ?_⟩
                rw [show H_G' = H_G.push H[r]! from rfl,
                  push_getElem!_lt H_G H[r]! (by omega)]
                exact h1.2
              · have hieq : i = origG.size := by simp [origG'] at hi; omega
                subst hieq
                simp only [origG', H_G', Array.getElem_push_eq]
                exact ⟨hr_lt, push_getElem!_eq H_G H[r]! hszG.symm⟩)
            (fun a b ha hb hab ↦ by
              by_cases hblt : b < origG.size
              · rw [Array.getElem_push_lt (by omega), Array.getElem_push_lt hblt]
                exact hGmono a b (by omega) hblt hab
              · have hbeq : b = origG.size := by simp [origG'] at hb; omega
                subst hbeq
                rw [Array.getElem_push_lt (by omega), Array.getElem_push_eq]
                have := hGlt a (by omega) hklt; omega)
            (fun i hi _ ↦ by
              by_cases hilt : i < origG.size
              · rw [Array.getElem_push_lt hilt]; have := hGlt i hilt hklt; omega
              · have hieq : i = origG.size := by simp [origG'] at hi; omega
                subst hieq; simp [origG', hgap_k.1, hgap_k.2, hbk1_eq])
            (fun i hi ↦ by
              rw [hS'_get i (by omega)]
              split_ifs with hilt
              · obtain ⟨h1, h2⟩ := hS i hilt
                refine ⟨by simp [origP1']; omega, ?_⟩
                rw [show origP1' = origP1.push sp.origB[k] from rfl,
                  push_getElem!_lt origP1 sp.origB[k] h1]
                exact h2
              · have hieq : i = k := by omega
                refine ⟨by simp [origP1', posB], ?_⟩
                rw [show origP1' = origP1.push sp.origB[k] from rfl,
                  push_getElem!_eq origP1 sp.origB[k] rfl, hieq, hbk_eq])
            hS'_mono
            (fun g hg ↦ by
              rw [hmin1] at hg
              by_cases hglt : g < k
              · have hgs := hGaps g (by omega)
                have hgc : (gapCrimIdx.push none)[g]! = gapCrimIdx[g]! :=
                  push_getElem!_lt gapCrimIdx none (by omega)
                rw [hgc, hS'_get g (by omega), hS'_get (g + 1) (by omega)]
                simp only [hglt, ↓reduceIte]
                cases hgv : sp.gapRed[g]! with
                | none =>
                  rw [hgv] at hgs
                  refine ⟨hgs.1, fun _ ↦ ?_, fun h ↦ by omega⟩
                  split_ifs with h1
                  · exact hgs.2.1 h1
                  · exact hgs.2.2 (by omega)
                | some r' =>
                  rw [hgv] at hgs
                  by_cases hc : isCrim[g]! = true
                  · simp only [hc, ↓reduceIte] at hgs ⊢
                    refine ⟨hgs.1, by simp [origP1']; omega, ?_, fun _ ↦ ?_, fun h ↦ by omega⟩
                    · rw [show origP1' = origP1.push sp.origB[k] from rfl,
                        push_getElem!_lt origP1 sp.origB[k] hgs.2.1]
                      exact hgs.2.2.1
                    · split_ifs with h1
                      · exact hgs.2.2.2.1 h1
                      · exact hgs.2.2.2.2 (by omega)
                  · simp only [hc] at hgs ⊢
                    refine ⟨hgs.1, fun _ ↦ ?_, fun h ↦ by omega⟩
                    split_ifs with h1
                    · exact hgs.2.1 h1
                    · exact hgs.2.2 (by omega)
              · have hgeq : g = k := by omega
                subst hgeq
                rw [hv]; simp only [hck]
                rw [hS'_get g le_rfl]; simp only [lt_irrefl, ↓reduceIte]
                exact ⟨push_getElem!_eq gapCrimIdx none (by omega),
                  fun h ↦ h.elim, fun _ ↦ by simp [origP1', posB]⟩)
            (fun i hi ↦ by
              by_cases hilt : i < origG.size
              · rw [Array.getElem_push_lt hilt]
                obtain ⟨h1, h2, ⟨a, ha, hae⟩, g, hgk, hg1, hg2⟩ := hGiso i hilt
                exact ⟨h1, h2, ⟨a, by simp [origP1']; omega, by
                  rw [show origP1' = origP1.push sp.origB[k] from rfl,
                    push_getElem!_lt origP1 sp.origB[k] ha]; exact hae⟩, g, by omega, hg1, hg2⟩
              · have hieq : i = origG.size := by simp [origG'] at hi; omega
                subst hieq
                simp only [origG', Array.getElem_push_eq]
                refine ⟨by omega, by have := hsp.2.2.2.2.2.2.2.2.1 (k + 1) hk1_lt; omega,
                  ⟨origP1.size, by simp [origP1'],
                    by rw [show origP1' = origP1.push sp.origB[k] from rfl,
                      push_getElem!_eq origP1 sp.origB[k] rfl]; omega⟩,
                  k, by omega, by omega, hk1_lt⟩)
            (fun x hx ↦ by
              simp only [hk1_lt, ↓reduceDIte] at hx
              by_cases hxlt : x < sp.origB[k]
              · have hc := hcov x (by simp [hklt, hxlt])
                constructor
                · rintro ⟨a, ha, hae⟩ ⟨b, hb, hbe⟩
                  have hpa : ∃ a' < origP1.size, origP1[a']! = x := by
                    by_cases hal : a < origP1.size
                    · exact ⟨a, hal, by
                        rwa [show origP1' = origP1.push sp.origB[k] from rfl,
                          push_getElem!_lt origP1 sp.origB[k] hal] at hae⟩
                    · have haeq : a = origP1.size := by simp [origP1'] at ha; omega
                      rw [show origP1' = origP1.push sp.origB[k] from rfl,
                        push_getElem!_eq origP1 sp.origB[k] haeq] at hae
                      omega
                  have hgb : ∃ b' < origG.size, origG[b']! = x := by
                    by_cases hbl : b < origG.size
                    · exact ⟨b, hbl, by
                        rwa [show origG' = origG.push r from rfl,
                          push_getElem!_lt origG r hbl] at hbe⟩
                    · have hbeq : b = origG.size := by simp [origG'] at hb; omega
                      rw [show origG' = origG.push r from rfl,
                        push_getElem!_eq origG r hbeq] at hbe
                      omega
                  exact hc.mp hpa hgb
                · intro hng
                  have hng0 : ¬ ∃ b < origG.size, origG[b]! = x := fun ⟨b, hb, hbe⟩ ↦
                    hng ⟨b, by simp [origG']; omega, by
                      rw [show origG' = origG.push r from rfl,
                        push_getElem!_lt origG r hb]; exact hbe⟩
                  obtain ⟨a, ha, hae⟩ := hc.mpr hng0
                  exact ⟨a, by simp [origP1']; omega, by
                    rw [show origP1' = origP1.push sp.origB[k] from rfl,
                      push_getElem!_lt origP1 sp.origB[k] ha]; exact hae⟩
              · by_cases hxeq : x = sp.origB[k]
                · subst hxeq
                  constructor
                  · intro _ ⟨b, hb, hbe⟩
                    by_cases hbl : b < origG.size
                    · rw [show origG' = origG.push r from rfl,
                        push_getElem!_lt origG r hbl, getElem!_pos origG b hbl] at hbe
                      have := hGlt b hbl hklt; omega
                    · have hbeq : b = origG.size := by simp [origG'] at hb; omega
                      rw [show origG' = origG.push r from rfl,
                        push_getElem!_eq origG r hbeq] at hbe
                      omega
                  · intro _
                    exact ⟨origP1.size, by simp [origP1'],
                      push_getElem!_eq origP1 sp.origB[k] rfl⟩
                · have hxr : x = r := by omega
                  constructor
                  · rintro ⟨a, ha, hae⟩ _
                    by_cases hal : a < origP1.size
                    · rw [show origP1' = origP1.push sp.origB[k] from rfl,
                        push_getElem!_lt origP1 sp.origB[k] hal,
                        getElem!_pos origP1 a hal] at hae
                      have := hPlt a hal hklt; omega
                    · have haeq : a = origP1.size := by simp [origP1'] at ha; omega
                      rw [show origP1' = origP1.push sp.origB[k] from rfl,
                        push_getElem!_eq origP1 sp.origB[k] haeq] at hae
                      omega
                  · intro hng
                    exact (hng ⟨origG.size, by simp [origG'], by
                      rw [show origG' = origG.push r from rfl,
                        push_getElem!_eq origG r rfl, hxr]⟩).elim)
          dsimp only at hrec
          exact ⟨by rw [hrec.1]; omega, hrec.2⟩
    · -- Last Blue vertex `k = sp.origB.size - 1` (`sp.origB[k] = H.size - 1`):
      simp only [hkg, ↓reduceIte]
      have hkeq : k + 1 = sp.origB.size := by have := hsp.2.2.2.2.2.2.1; omega
      have hbl : sp.origB[k] = H.size - 1 := by
        have := hsp.2.2.2.2.2.1; rw [show sp.origB.size - 1 =
          k by omega, hbk_eq] at this; exact this
      have hmin_eq : min (k + 1) sp.gapRed.size = min k sp.gapRed.size := by
        have := hsp.2.2.2.2.2.2.1; omega
      have hrec := ih (k + 1) (by omega) (by omega) origP1' H_P1' origG H_G shiftB' gapCrimIdx
        (by simp [origP1', H_P1', hszP]) hszG (by simp [shiftB', hszS])
        (by rw [hmin_eq]; exact hszC) (fun h ↦ by omega)
        (fun _ ↦ ⟨hp0', by simp [origP1', show ¬ k + 1 < sp.origB.size by omega]; omega⟩)
        (by rw [hmin_eq]; simp [origP1']; omega)
        hP'_bnd hP'_mono (fun _ _ h ↦ by omega)
        hGbnd hGmono (fun _ _ h ↦ by omega)
        (fun i hi ↦ by
          rw [hS'_get i (by omega)]
          split_ifs with hilt
          · obtain ⟨h1, h2⟩ := hS i hilt
            refine ⟨by simp [origP1']; omega, ?_⟩
            rw [show origP1' = origP1.push sp.origB[k] from rfl,
              push_getElem!_lt origP1 sp.origB[k] h1]
            exact h2
          · have hieq : i = k := by omega
            refine ⟨by simp [origP1', posB], ?_⟩
            rw [show origP1' = origP1.push sp.origB[k] from rfl,
              push_getElem!_eq origP1 sp.origB[k] rfl, hieq, hbk_eq])
        hS'_mono
        (fun g hg ↦ by
          rw [hmin_eq] at hg
          have hgs := hGaps g hg
          have hglt : g < k := by omega
          rw [hS'_get g (by omega), hS'_get (g + 1) (by omega)]
          simp only [hglt, ↓reduceIte]
          cases hgv : sp.gapRed[g]! with
          | none =>
            rw [hgv] at hgs
            refine ⟨hgs.1, fun _ ↦ ?_, fun h ↦ by omega⟩
            split_ifs with h1
            · exact hgs.2.1 h1
            · exact hgs.2.2 (by omega)
          | some r =>
            rw [hgv] at hgs
            by_cases hc : isCrim[g]! = true
            · simp only [hc, ↓reduceIte] at hgs ⊢
              refine ⟨hgs.1, by simp [origP1']; omega, ?_, fun _ ↦ ?_, fun h ↦ by omega⟩
              · rw [show origP1' = origP1.push sp.origB[k] from rfl,
                  push_getElem!_lt origP1 sp.origB[k] hgs.2.1]
                exact hgs.2.2.1
              · split_ifs with h1
                · exact hgs.2.2.2.1 h1
                · exact hgs.2.2.2.2 (by omega)
            · simp only [hc] at hgs ⊢
              refine ⟨hgs.1, fun _ ↦ ?_, fun h ↦ by omega⟩
              split_ifs with h1
              · exact hgs.2.1 h1
              · exact hgs.2.2 (by omega))
        (fun i hi ↦ by
          obtain ⟨h1, h2, ⟨a, ha, hae⟩, g, hgk, hg1, hg2⟩ := hGiso i hi
          exact ⟨h1, h2, ⟨a, by simp [origP1']; omega, by
            rw [show origP1' = origP1.push sp.origB[k] from rfl,
              push_getElem!_lt origP1 sp.origB[k] ha]; exact hae⟩,
            g, by omega, hg1, hg2⟩)
        (fun x hx ↦ by
          simp only [show ¬ k + 1 < sp.origB.size by omega, ↓reduceDIte] at hx
          by_cases hxlt : x < sp.origB[k]
          · have hc := hcov x (by simp [hklt, hxlt])
            rw [← hc]
            constructor
            · rintro ⟨a, ha, hae⟩
              by_cases hal : a < origP1.size
              · exact ⟨a, hal, by
                  rwa [show origP1' = origP1.push sp.origB[k] from rfl,
                    push_getElem!_lt origP1 sp.origB[k] hal] at hae⟩
              · have haeq : a = origP1.size := by simp [origP1'] at ha; omega
                rw [show origP1' = origP1.push sp.origB[k] from rfl,
                  push_getElem!_eq origP1 sp.origB[k] haeq] at hae
                omega
            · rintro ⟨a, ha, hae⟩
              exact ⟨a, by simp [origP1']; omega, by
                rw [show origP1' = origP1.push sp.origB[k] from rfl,
                  push_getElem!_lt origP1 sp.origB[k] ha]; exact hae⟩
          · have hxeq : x = sp.origB[k] := by omega
            subst hxeq
            constructor
            · intro _ ⟨b, hb, hbe⟩
              have := hGlt b hb hklt; rw [getElem!_pos origG b hb] at hbe; omega
            · intro _
              exact ⟨origP1.size, by simp [origP1'],
                push_getElem!_eq origP1 sp.origB[k] rfl⟩)
      dsimp only at hrec
      exact ⟨by rw [hrec.1]; omega, hrec.2⟩


/-- Full specification of `buildPartitionArraysM`: builds `P₁ = B ∪ C` and `G = R \ C` in
`sp.origB.size` ticks with exact monotonicity, chain validity, shift maps, and Green isolation. -/
theorem buildPartitionArraysM_spec {H : Array Point2D} (hH : IsLowerLeftConvexChain H.toList)
    {sp : BlueRedSplit} (hsp : sp.Valid H) {isCrim : Array Bool}
    (_hisz : isCrim.size = sp.gapRed.size) :
    let pa := (buildPartitionArraysM H sp isCrim).ret
    (buildPartitionArraysM H sp isCrim).time = sp.origB.size ∧
    pa.H_P1.size = pa.origP1.size ∧
    pa.H_G.size = pa.origG.size ∧
    pa.origP1.size + pa.origG.size = H.size ∧
    pa.origP1.size = sp.origB.size + (List.range sp.gapRed.size).countP
      (fun g ↦ isCrim[g]! && (sp.gapRed[g]!).isSome) ∧
    pa.shiftB.size = sp.origB.size ∧
    pa.gapCrimIdx.size = sp.gapRed.size ∧
    pa.origP1[0]! = 0 ∧
    pa.origP1[pa.origP1.size - 1]! = H.size - 1 ∧
    IsLowerLeftConvexChain pa.H_P1.toList ∧
    IsLowerLeftConvexChain pa.H_G.toList ∧
    (∀ i (hi : i < pa.origP1.size), pa.origP1[i] < H.size ∧ pa.H_P1[i]! = H[pa.origP1[i]]!) ∧
    (∀ a b (ha : a < pa.origP1.size) (hb : b < pa.origP1.size), a < b →
      pa.origP1[a] < pa.origP1[b]) ∧
    (∀ i (hi : i < pa.origG.size), pa.origG[i] < H.size ∧ pa.H_G[i]! = H[pa.origG[i]]!) ∧
    (∀ a b (ha : a < pa.origG.size) (hb : b < pa.origG.size), a < b →
      pa.origG[a] < pa.origG[b]) ∧
    (∀ i < sp.origB.size, pa.shiftB[i]! < pa.origP1.size ∧
      pa.origP1[pa.shiftB[i]!]! = sp.origB[i]! ∧ pa.H_P1[pa.shiftB[i]!]! = sp.H_B[i]!) ∧
    (∀ a b, a < b → b < sp.origB.size → pa.shiftB[a]! < pa.shiftB[b]!) ∧
    pa.shiftB[0]! = 0 ∧
    pa.shiftB[sp.origB.size - 1]! = pa.origP1.size - 1 ∧
    (∀ g < sp.gapRed.size,
      match sp.gapRed[g]! with
      | none => pa.gapCrimIdx[g]! = none ∧ pa.shiftB[g + 1]! = pa.shiftB[g]! + 1
      | some r =>
          if isCrim[g]! then
            pa.gapCrimIdx[g]! = some (pa.shiftB[g]! + 1) ∧
            pa.shiftB[g]! + 1 < pa.origP1.size ∧
            pa.origP1[pa.shiftB[g]! + 1]! = r ∧
            pa.H_P1[pa.shiftB[g]! + 1]! = H[r]! ∧
            pa.shiftB[g + 1]! = pa.shiftB[g]! + 2
          else
            pa.gapCrimIdx[g]! = none ∧ pa.shiftB[g + 1]! = pa.shiftB[g]! + 1) ∧
    (∀ i (hi : i < pa.origG.size),
      0 < pa.origG[i] ∧ pa.origG[i] + 1 < H.size ∧
      (∃ a < pa.origP1.size, pa.origP1[a]! = pa.origG[i] - 1) ∧
      (∃ a < pa.origP1.size, pa.origP1[a]! = pa.origG[i] + 1)) ∧
    (∀ x < H.size,
      (∃ a < pa.origP1.size, pa.origP1[a]! = x) ↔ ¬(∃ b < pa.origG.size, pa.origG[b]! = x)) := by
  have h := buildPartLoopM_spec (isCrim := isCrim) hsp sp.origB.size 0 (Nat.sub_zero _)
    (Nat.zero_le _)
    #[] #[] #[] #[] #[] #[] rfl rfl rfl (by simp) (fun _ ↦ ⟨rfl, rfl⟩) (fun h ↦ by omega)
    (by simp) (fun _ h ↦ by simp at h) (fun _ _ h _ _ ↦ by simp at h) (fun _ h _ ↦ by simp at h)
    (fun _ h ↦ by simp at h) (fun _ _ h _ _ ↦ by simp at h) (fun _ h _ ↦ by simp at h)
    (fun _ h ↦ by omega) (fun _ _ _ h ↦ by omega) (fun _ h ↦ by simp at h)
    (fun _ h ↦ by simp at h)
    (fun x hx ↦ by
      have h0 : 0 < sp.origB.size := by have := hsp.1; have := hsp.2.1; omega
      simp only [h0, ↓reduceDIte] at hx
      have hb0 := hsp.2.2.2.2.1; rw [getElem!_pos _ 0 h0] at hb0; omega)
  dsimp only at h
  set pa := (buildPartitionArraysM H sp isCrim).ret
  have hpa_def : (buildPartLoopM H sp isCrim 0 #[] #[] #[] #[] #[] #[]).ret = pa := rfl
  rw [hpa_def] at h
  have hchP1 : IsLowerLeftConvexChain pa.H_P1.toList := by
    have hsub := isLowerLeftConvexChain_of_strictMono hH h.2.2.2.2.2.2.2.2.2.2.1
      (fun i hi ↦ (h.2.2.2.2.2.2.2.2.2.1 i hi).1)
    have heq : (pa.origP1.map (fun k ↦ H[k]!)).toList = pa.H_P1.toList := by
      apply List.ext_getElem (by simp [h.2.1])
      intro i hi1 hi2
      have hi : i < pa.origP1.size := by simpa using hi1
      simp only [Array.toList_map, List.getElem_map, Array.getElem_toList]
      rw [← (h.2.2.2.2.2.2.2.2.2.1 i hi).2, getElem!_pos _ _ (by rw [h.2.1]; exact hi)]
    rwa [heq] at hsub
  have hchG : IsLowerLeftConvexChain pa.H_G.toList := by
    have hsub := isLowerLeftConvexChain_of_strictMono hH h.2.2.2.2.2.2.2.2.2.2.2.2.1
      (fun i hi ↦ (h.2.2.2.2.2.2.2.2.2.2.2.1 i hi).1)
    have heq : (pa.origG.map (fun k ↦ H[k]!)).toList = pa.H_G.toList := by
      apply List.ext_getElem (by simp [h.2.2.1])
      intro i hi1 hi2
      have hi : i < pa.origG.size := by simpa using hi1
      simp only [Array.toList_map, List.getElem_map, Array.getElem_toList]
      rw [← (h.2.2.2.2.2.2.2.2.2.2.2.1 i hi).2, getElem!_pos _ _ (by rw [h.2.2.1]; exact hi)]
    rwa [heq] at hsub
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, hchP1, hchG, h.2.2.2.2.2.2.2.2.2⟩

end

end Papers.arxiv_2007_08123
