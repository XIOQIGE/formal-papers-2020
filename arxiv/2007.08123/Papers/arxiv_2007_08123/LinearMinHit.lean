module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.LinearMinSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# AGSS LCA-Closure Hitting-Set Bound and Isolated Small Cavity Packing

This module proves the combinatorial packing core of Aggarwal–Guibas–Saxe–Shor (1989):
given `H` of size `n ≥ 40`, the Blue-Red partition `sp = (splitBlueRedM H).ret`, and the perturbed
lower-hull triangulation `T_B` of `sp.H_B`, either at least `n / 20` Red vertices have empty cavity
in `T_B`, or there exists a subset `I_small` of at least `n / 960` non-empty-cavity Red vertices
whose extended cavities `M(g) = K(g) ∪ {parent(h(g))}` are pairwise disjoint and satisfy
`|K(g)| ≤ 480`.

## Main definitions
* `BlueRedSplit.gapPt`, `BlueRedSplit.Valid`: gap point lookup and validity predicate for a
  Blue-Red split.
* `ArcTri.extCavMem`: membership in the extended cavity `M(g) = K(g) ∪ {parent(h(g))}`.

## Main results
* `list_length_le_three_add_bad_of_two_targets`: two-triangle coverage bound using
  `no_alternating_cavities`.
* `hitting_set_card_bound`: LCA-closure hitting-set bound `L.length ≤ 16 * W.length + badCavPairs`.
* `exists_small_isolated_cavities`: Fast Path A (`20 * |R_empty| ≥ n`) or isolated small packing
  `I_small` (`960 * |I_small| ≥ n`, `|K(g)| ≤ 480`, pairwise-disjoint `M(g)`).
-/

namespace Papers.arxiv_2007_08123

public section

/-! ### Section 1: `BlueRedSplit` helpers and gap geometry -/

/-- Original Red point sitting in Blue gap `g` (returns `H[0]!` if `gapRed[g]! = none`). -/
@[expose] def BlueRedSplit.gapPt (H : Array Point2D) (sp : BlueRedSplit) (g : ℕ) : Point2D :=
  H[(sp.gapRed[g]!).getD 0]!

/-- Array-lookup formula for `BlueRedSplit.gapPt H sp g`. -/
theorem BlueRedSplit.gapPt_eq (H : Array Point2D) (sp : BlueRedSplit) (g : ℕ) :
    BlueRedSplit.gapPt H sp g = H[(sp.gapRed[g]!).getD 0]! := rfl

/-- Structural validity invariants of a `BlueRedSplit` on `H`. -/
@[expose] def BlueRedSplit.Valid (H : Array Point2D) (sp : BlueRedSplit) : Prop :=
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
  sp.redGaps.Pairwise (· < ·)

theorem BlueRedSplit.valid_of_splitBlueRedM {H : Array Point2D}
    (hH : IsLowerLeftConvexChain H.toList) (hn : 40 ≤ H.size) :
    (splitBlueRedM H).ret.Valid H := by
  have hs := splitBlueRedM_spec hH hn
  dsimp only at hs
  exact ⟨hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

theorem BlueRedSplit.gap_mem_spec {H : Array Point2D} {sp : BlueRedSplit}
    (hsp : sp.Valid H) {g : ℕ} (hg : g ∈ sp.redGaps) :
    g + 1 < sp.origB.size ∧
    sp.gapRed[g]! = some (sp.origB[g]! + 1) ∧
    sp.origB[g + 1]! = sp.origB[g]! + 2 ∧
    sp.origB[g]! + 1 < H.size ∧
    sp.gapPt H g = H[sp.origB[g]! + 1]! := by
  have hm := (hsp.2.2.2.2.2.2.2.2.2.2.2.1 g).mp hg
  have hgsz : g + 1 < sp.origB.size := by have := hsp.2.2.2.2.2.2.1; omega
  have hspec := hsp.2.2.2.2.2.2.2.2.2.2.1 g hgsz
  cases hv : sp.gapRed[g]! with
  | none => simp [hv] at hm
  | some r =>
    rw [hv] at hspec
    have h0 : sp.origB[g]! = sp.origB[g]'(by omega) := getElem!_pos sp.origB g (by omega)
    have h1 : sp.origB[g + 1]! = sp.origB[g + 1]'hgsz := getElem!_pos sp.origB (g + 1) hgsz
    have hlt := hsp.2.2.2.2.2.2.2.2.1 (g + 1) hgsz
    refine ⟨hgsz, ?_, ?_, ?_, ?_⟩
    · simp [h0, hspec.1]
    · simp [h0, h1, hspec.2]
    · omega
    · simp [BlueRedSplit.gapPt, hv, h0, hspec.1]

/-- Inserting the Red point `sp.gapPt H g` into `sp.H_B` at gap `g` preserves lower-left
convexity because it is a strictly increasing subsequence of `H`. -/
theorem BlueRedSplit.insertGap_chain {H : Array Point2D} (hH : IsLowerLeftConvexChain H.toList)
    {sp : BlueRedSplit} (hsp : sp.Valid H) {g : ℕ} (hg : g ∈ sp.redGaps) :
    IsLowerLeftConvexChain (insertPointArr sp.H_B g (sp.gapPt H g)).toList := by
  have hgs := BlueRedSplit.gap_mem_spec hsp hg
  let idx : Array ℕ := Array.ofFn (n := sp.origB.size + 1) fun i ↦
    if h1 : i.1 ≤ g then sp.origB[i.1]'(by omega)
    else if i.1 = g + 1 then sp.origB[g]! + 1
    else sp.origB[i.1 - 1]'(by omega)
  have hidx_sz : idx.size = sp.origB.size + 1 := by simp [idx]
  have horig_g : sp.origB[g]! = sp.origB[g]'(by omega) := getElem!_pos sp.origB g (by omega)
  have horig_g1 : sp.origB[g + 1]! = sp.origB[g + 1]'(by omega) :=
    getElem!_pos sp.origB (g + 1) (by omega)
  have hmono : ∀ a b (ha : a < idx.size) (hb : b < idx.size), a < b → idx[a] < idx[b] := by
    intro a b ha hb hab
    have ha' : a < sp.origB.size + 1 := by omega
    have hb' : b < sp.origB.size + 1 := by omega
    simp only [idx, Array.getElem_ofFn]
    split_ifs with h1 h2 h3 h4 h5 h6
    · exact hsp.2.2.2.2.2.2.2.2.2.1 a b (by omega) (by omega) hab
    · have hle : sp.origB[a]'(by omega) ≤ sp.origB[g]'(by omega) := by
        rcases eq_or_lt_of_le h1 with rfl | hlt
        · exact le_rfl
        · exact (hsp.2.2.2.2.2.2.2.2.2.1 a g (by omega) (by omega) hlt).le
      omega
    · exact hsp.2.2.2.2.2.2.2.2.2.1 a (b - 1) (by omega) (by omega) (by omega)
    · omega
    · omega
    · have hle : sp.origB[g + 1]'(by omega) ≤ sp.origB[b - 1]'(by omega) := by
        rcases eq_or_lt_of_le (show g + 1 ≤ b - 1 by omega) with heq | hlt
        · simp [heq]
        · exact (hsp.2.2.2.2.2.2.2.2.2.1 (g + 1) (b - 1) (by omega) (by omega) hlt).le
      omega
    · omega
    · omega
    · exact hsp.2.2.2.2.2.2.2.2.2.1 (a - 1) (b - 1) (by omega) (by omega) (by omega)
  have hbnd : ∀ i (hi : i < idx.size), idx[i] < H.size := by
    intro i hi
    simp only [idx, Array.getElem_ofFn]
    split_ifs with h1 h2
    · exact hsp.2.2.2.2.2.2.2.2.1 i (by omega)
    · omega
    · exact hsp.2.2.2.2.2.2.2.2.1 (i - 1) (by omega)
  have hsub := isLowerLeftConvexChain_of_strictMono hH hmono hbnd
  have heq : (idx.map (fun k ↦ H[k]!)).toList =
    (insertPointArr sp.H_B g (sp.gapPt H g)).toList := by
    apply List.ext_getElem (by simp [hidx_sz, insertPointArr_size, hsp.1])
    intro i hi1 hi2
    have hi : i < sp.origB.size + 1 := by
      simp only [Array.length_toList, Array.size_map, hidx_sz] at hi1; exact hi1
    simp only [Array.toList_map, List.getElem_map, Array.getElem_toList]
    have hgetR : (insertPointArr sp.H_B g (sp.gapPt H g))[i]'(by
        simpa [Array.length_toList] using hi2) =
        (insertPointArr sp.H_B g (sp.gapPt H g))[i]! :=
      (getElem!_pos _ _ (by simpa [Array.length_toList] using hi2)).symm
    rw [hgetR]
    have hHB_sz : sp.H_B.size = sp.origB.size := hsp.1
    by_cases h1 : i ≤ g
    · have hshift : shiftIdx g i = i := by simp [shiftIdx_eq, h1]
      have hL : idx[i] = sp.origB[i]'(by omega) := by simp [idx, h1]
      rw [hL, ← hsp.2.2.2.2.2.2.2.1 i (by omega)]
      conv_rhs => rw [← hshift]
      rw [insertPointArr_shiftIdx sp.H_B g i (sp.gapPt H g) (by omega)]
    · by_cases h2 : i = g + 1
      · subst h2
        have hL : idx[g + 1] = sp.origB[g]! + 1 := by simp [idx, h1]
        rw [hL, ← hgs.2.2.2.2, insertPointArr_mid sp.H_B g (sp.gapPt H g) (by omega)]
      · have hshift : shiftIdx g (i - 1) = i := by simp only [shiftIdx_eq]; split_ifs <;> omega
        have hL : idx[i] = sp.origB[i - 1]'(by omega) := by simp [idx, h1, h2]
        rw [hL, ← hsp.2.2.2.2.2.2.2.1 (i - 1) (by omega)]
        conv_rhs => rw [← hshift]
        rw [insertPointArr_shiftIdx sp.H_B g (i - 1) (sp.gapPt H g) (by omega)]
  rwa [heq] at hsub

/-- Non-degeneracy: `orient3D` of any Blue triangle `(a, b, c)` and any Red gap point `gapPt g`
is non-zero. -/
theorem BlueRedSplit.orient3D_ne_zero_of_gap {H : Array Point2D}
    (hH : IsLowerLeftConvexChain H.toList) {sp : BlueRedSplit} (hsp : sp.Valid H)
    {T_B : ArcTri} (hvt : T_B.Valid sp.H_B.size 0 (sp.H_B.size - 1))
    {a b c g : ℕ} (ht : T_B.HasTri a b c) (hg : g ∈ sp.redGaps) :
    orient3D sp.H_B[a]! sp.H_B[b]! sp.H_B[c]! (sp.gapPt H g) ≠ (0, 0) := by
  have hbd := ArcTri.hasTri_bounds hvt ht
  have hgs := BlueRedSplit.gap_mem_spec hsp hg
  have hHB_sz : sp.H_B.size = sp.origB.size := hsp.1
  have ha : a < sp.origB.size := by omega
  have hb : b < sp.origB.size := by omega
  have hc : c < sp.origB.size := by omega
  have hne_orig : ∀ k (hk : k < sp.origB.size), sp.origB[k] ≠ sp.origB[g]! + 1 := by
    intro k hk
    have h0 : sp.origB[g]! = sp.origB[g]'(by omega) := getElem!_pos sp.origB g (by omega)
    have h1 : sp.origB[g + 1]! = sp.origB[g + 1]'(by omega) :=
      getElem!_pos sp.origB (g + 1) (by omega)
    by_cases hkg : k ≤ g
    · rcases eq_or_lt_of_le hkg with rfl | hlt
      · omega
      · have := hsp.2.2.2.2.2.2.2.2.2.1 k g hk (by omega) hlt; omega
    · rcases eq_or_lt_of_le (show g + 1 ≤ k by omega) with rfl | hlt
      · omega
      · have := hsp.2.2.2.2.2.2.2.2.2.1 (g + 1) k (by omega) hk hlt; omega
  have getH : ∀ {k : ℕ} (hk : k < H.size), H[k]! = H.toList[k]'(by simpa using hk) :=
    fun hk ↦ by simp [hk]
  rw [hsp.2.2.2.2.2.2.2.1 a ha, hsp.2.2.2.2.2.2.2.1 b hb, hsp.2.2.2.2.2.2.2.1 c hc,
    hgs.2.2.2.2, getH (hsp.2.2.2.2.2.2.2.2.1 a ha), getH (hsp.2.2.2.2.2.2.2.2.1 b hb),
    getH (hsp.2.2.2.2.2.2.2.2.1 c hc), getH hgs.2.2.2.1]
  exact orient3D_ne_zero_of_distinct hH
    (by simpa using hsp.2.2.2.2.2.2.2.2.1 a ha)
    (by simpa using hsp.2.2.2.2.2.2.2.2.1 b hb)
    (by simpa using hsp.2.2.2.2.2.2.2.2.1 c hc)
    (by simpa using hgs.2.2.2.1)
    (hsp.2.2.2.2.2.2.2.2.2.1 a b ha hb hbd.2.1).ne
    (hsp.2.2.2.2.2.2.2.2.2.1 a c ha hc (by omega)).ne
    (hne_orig a ha)
    (hsp.2.2.2.2.2.2.2.2.2.1 b c hb hc hbd.2.2.1).ne
    (hne_orig b hb)
    (hne_orig c hc)

/-! ### Section 2: Two-target coverage bound (`list_length_le_three_add_bad_of_two_targets`) -/

private noncomputable def extractGoodPairs (bad : ℕ → ℕ → Prop) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | [_] => []
  | x :: y :: rest =>
      (by classical exact if bad x y then extractGoodPairs bad (y :: rest)
        else (x, y) :: extractGoodPairs bad (y :: rest))

private noncomputable def badRelCount (bad : ℕ → ℕ → Prop) : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: rest =>
      (by classical exact if bad x y then 1 else 0) + badRelCount bad (y :: rest)

private theorem list_len_le_good_add_bad (bad : ℕ → ℕ → Prop) (L : List ℕ) :
    L.length ≤ 1 + (extractGoodPairs bad L).length + badRelCount bad L := by
  induction L with
  | nil => simp [extractGoodPairs, badRelCount]
  | cons x tl ih =>
    cases tl with
    | nil => simp [extractGoodPairs, badRelCount]
    | cons y rest =>
      simp only [extractGoodPairs, badRelCount, List.length_cons] at ih ⊢
      split_ifs
      · omega
      · simp only [List.length_cons]; omega

private theorem extractGoodPairs_spec (bad : ℕ → ℕ → Prop) :
    ∀ (L : List ℕ), L.Pairwise (· < ·) →
      (∀ p ∈ extractGoodPairs bad L, p.1 ∈ L ∧ p.2 ∈ L ∧ p.1 < p.2 ∧ ¬ bad p.1 p.2) ∧
      (∀ i (hi : i + 1 < (extractGoodPairs bad L).length),
        (extractGoodPairs bad L)[i].2 ≤ (extractGoodPairs bad L)[i + 1].1) ∧
      (match L with
       | [] => True
       | x :: _ => ∀ p ∈ extractGoodPairs bad L, x ≤ p.1) := by
  intro L
  induction L with
  | nil => intro _; exact ⟨fun _ h ↦ by simp [extractGoodPairs] at h,
      fun _ h ↦ by simp [extractGoodPairs] at h, trivial⟩
  | cons x tl ih =>
    intro hpw
    cases tl with
    | nil =>
      exact ⟨fun _ h ↦ by simp [extractGoodPairs] at h,
        fun _ h ↦ by simp [extractGoodPairs] at h, fun _ h ↦ by simp [extractGoodPairs] at h⟩
    | cons y rest =>
      have hpw_tl := (List.pairwise_cons.mp hpw).2
      have hxy : x < y := (List.pairwise_cons.mp hpw).1 y (List.mem_cons_self ..)
      obtain ⟨hmem_tl, hord_tl, hge_tl⟩ := ih hpw_tl
      simp only [extractGoodPairs]
      split_ifs with hbad
      · refine ⟨?_, hord_tl, ?_⟩
        · intro p hp
          obtain ⟨h1, h2, h3, h4⟩ := hmem_tl p hp
          exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2, h3, h4⟩
        · intro p hp; have := hge_tl p hp; omega
      · refine ⟨?_, ?_, ?_⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..), hxy, hbad⟩
          · obtain ⟨h1, h2, h3, h4⟩ := hmem_tl p hp'
            exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2, h3, h4⟩
        · intro i hi
          cases i with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            exact hge_tl _ (List.getElem_mem (by simp at hi; omega))
          | succ i' =>
            simp only [List.getElem_cons_succ]
            exact hord_tl i' (by simp at hi; omega)
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact le_rfl
          · have := hge_tl p hp'; omega

/-- **Two-Target Spine Bound**: if every Red gap in a strictly increasing list `L ⊆ sp.redGaps`
contains at least one of two fixed triangles `(a₁, b₁, c₁)` or `(a₂, b₂, c₂)` of `T_B` in its
cavity, then `L.length ≤ 3 + badCavPairs sp.H_B T_B (sp.gapPt H) L`. -/
theorem list_length_le_three_add_bad_of_two_targets {H : Array Point2D}
    (hH : IsLowerLeftConvexChain H.toList) {sp : BlueRedSplit} (hsp : sp.Valid H)
    {T_B : ArcTri} (hvt : T_B.Valid sp.H_B.size 0 (sp.H_B.size - 1))
    {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ} (ht1 : T_B.HasTri a₁ b₁ c₁) (ht2 : T_B.HasTri a₂ b₂ c₂)
    {L : List ℕ} (hpw : L.Pairwise (· < ·)) (hmem : ∀ g ∈ L, g ∈ sp.redGaps)
    (hcov : ∀ g ∈ L,
      inCavity sp.H_B[a₁]! sp.H_B[b₁]! sp.H_B[c₁]! (sp.gapPt H g) ∨
      inCavity sp.H_B[a₂]! sp.H_B[b₂]! sp.H_B[c₂]! (sp.gapPt H g)) :
    L.length ≤ 3 + badCavPairs sp.H_B T_B (sp.gapPt H) L := by
  let bad : ℕ → ℕ → Prop := fun g₁ g₂ ↦
    ∃ a b c, T_B.HasTri a b c ∧
      inCavity sp.H_B[a]! sp.H_B[b]! sp.H_B[c]! (sp.gapPt H g₁) ∧
      inCavity sp.H_B[a]! sp.H_B[b]! sp.H_B[c]! (sp.gapPt H g₂)
  have hbad_eq : ∀ xs : List ℕ, badRelCount bad xs = badCavPairs sp.H_B T_B (sp.gapPt H) xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x tl ih =>
      cases tl with
      | nil => rfl
      | cons y rest => simp only [badRelCount, badCavPairs_cons2, bad, ih]
  have hlen := list_len_le_good_add_bad bad L
  rw [hbad_eq] at hlen
  suffices hgp : (extractGoodPairs bad L).length ≤ 2 by omega
  by_contra hgt
  push Not at hgt
  set gp := extractGoodPairs bad L
  obtain ⟨hgp_mem, hgp_ord, _⟩ := extractGoodPairs_spec bad L hpw
  change ∀ p ∈ gp, p.1 ∈ L ∧ p.2 ∈ L ∧ p.1 < p.2 ∧ ¬ bad p.1 p.2 at hgp_mem
  change ∀ i (hi : i + 1 < gp.length), gp[i].2 ≤ gp[i + 1].1 at hgp_ord
  set p1 := gp[0]'(by omega)
  set p2 := gp[1]'(by omega)
  set p3 := gp[2]'(by omega)
  have hp1 := hgp_mem p1 (List.getElem_mem _)
  have hp2 := hgp_mem p2 (List.getElem_mem _)
  have hp3 := hgp_mem p3 (List.getElem_mem _)
  have ho12 : p1.2 ≤ p2.1 := hgp_ord 0 (by omega)
  have ho23 : p2.2 ≤ p3.1 := hgp_ord 1 (by omega)
  let in1 : ℕ → Prop := fun g ↦ inCavity sp.H_B[a₁]! sp.H_B[b₁]! sp.H_B[c₁]! (sp.gapPt H g)
  let in2 : ℕ → Prop := fun g ↦ inCavity sp.H_B[a₂]! sp.H_B[b₂]! sp.H_B[c₂]! (sp.gapPt H g)
  have hgood_type : ∀ p : ℕ × ℕ, p.1 ∈ L → p.2 ∈ L → ¬ bad p.1 p.2 →
      ((in1 p.1 ∧ ¬ in2 p.1) ∧ (¬ in1 p.2 ∧ in2 p.2)) ∨
      ((¬ in1 p.1 ∧ in2 p.1) ∧ (in1 p.2 ∧ ¬ in2 p.2)) := by
    intro p h1 h2 hnb
    rcases hcov p.1 h1 with ha1 | hb1
    · have hna2 : ¬ in1 p.2 := fun ha2 ↦ hnb ⟨a₁, b₁, c₁, ht1, ha1, ha2⟩
      have hb2 : in2 p.2 := (hcov p.2 h2).resolve_left hna2
      have hnb1 : ¬ in2 p.1 := fun hb1 ↦ hnb ⟨a₂, b₂, c₂, ht2, hb1, hb2⟩
      exact Or.inl ⟨⟨ha1, hnb1⟩, ⟨hna2, hb2⟩⟩
    · have hnb2 : ¬ in2 p.2 := fun hb2 ↦ hnb ⟨a₂, b₂, c₂, ht2, hb1, hb2⟩
      have ha2 : in1 p.2 := (hcov p.2 h2).resolve_right hnb2
      have hna1 : ¬ in1 p.1 := fun ha1 ↦ hnb ⟨a₁, b₁, c₁, ht1, ha1, ha2⟩
      exact Or.inr ⟨⟨hna1, hb1⟩, ⟨ha2, hnb2⟩⟩
  have hno4 : ∀ r₁ r₂ r₃ r₄ : ℕ,
      r₁ ∈ L → r₂ ∈ L → r₃ ∈ L → r₄ ∈ L →
      r₁ < r₂ → r₂ < r₃ → r₃ < r₄ →
      ((in1 r₁ ∧ ¬ in2 r₁ ∧ ¬ in1 r₂ ∧ in2 r₂ ∧ in1 r₃ ∧ ¬ in2 r₃ ∧ ¬ in1 r₄ ∧ in2 r₄) ∨
       (¬ in1 r₁ ∧ in2 r₁ ∧ in1 r₂ ∧ ¬ in2 r₂ ∧ ¬ in1 r₃ ∧ in2 r₃ ∧ in1 r₄ ∧ ¬ in2 r₄)) →
      False := by
    intro r₁ r₂ r₃ r₄ hr1 hr2 hr3 hr4 h12 h23 h34 halt
    have hs1 := BlueRedSplit.gap_mem_spec hsp (hmem r₁ hr1)
    have hs2 := BlueRedSplit.gap_mem_spec hsp (hmem r₂ hr2)
    have hs3 := BlueRedSplit.gap_mem_spec hsp (hmem r₃ hr3)
    have hs4 := BlueRedSplit.gap_mem_spec hsp (hmem r₄ hr4)
    have hbd1 := ArcTri.hasTri_bounds hvt ht1
    have hbd2 := ArcTri.hasTri_bounds hvt ht2
    have getHB : ∀ {k : ℕ} (hk : k < sp.H_B.size),
        sp.H_B[k]! = sp.H_B.toList[k]'(by simpa using hk) := fun hk ↦ by simp [hk]
    have getH : ∀ {k : ℕ} (hk : k < H.size),
        H[k]! = H.toList[k]'(by simpa using hk) := fun hk ↦ by simp [hk]
    have hcr1 : 0 < cross2D sp.H_B[a₁]! sp.H_B[b₁]! sp.H_B[c₁]! := by
      rw [getHB (by omega), getHB (by omega), getHB (by omega)]
      exact cross2D_pos_of_chain hsp.2.2.2.1 hbd1.2.1 hbd1.2.2.1
        (by simpa using (by omega : c₁ < sp.H_B.size))
    have hcr2 : 0 < cross2D sp.H_B[a₂]! sp.H_B[b₂]! sp.H_B[c₂]! := by
      rw [getHB (by omega), getHB (by omega), getHB (by omega)]
      exact cross2D_pos_of_chain hsp.2.2.2.1 hbd2.2.1 hbd2.2.2.1
        (by simpa using (by omega : c₂ < sp.H_B.size))
    have hi12 : sp.origB[r₁]! + 1 < sp.origB[r₂]! + 1 := by
      rw [getElem!_pos sp.origB r₁ (by omega), getElem!_pos sp.origB r₂ (by omega)]
      have := hsp.2.2.2.2.2.2.2.2.2.1 r₁ r₂ (by omega) (by omega) h12; omega
    have hi23 : sp.origB[r₂]! + 1 < sp.origB[r₃]! + 1 := by
      rw [getElem!_pos sp.origB r₂ (by omega), getElem!_pos sp.origB r₃ (by omega)]
      have := hsp.2.2.2.2.2.2.2.2.2.1 r₂ r₃ (by omega) (by omega) h23; omega
    have hi34 : sp.origB[r₃]! + 1 < sp.origB[r₄]! + 1 := by
      rw [getElem!_pos sp.origB r₃ (by omega), getElem!_pos sp.origB r₄ (by omega)]
      have := hsp.2.2.2.2.2.2.2.2.2.1 r₃ r₄ (by omega) (by omega) h34; omega
    have hq := quad_cross2D_pos_of_chain hH hi12 hi23 hi34 (by simpa using hs4.2.2.2.1)
    have hgp_eq : ∀ r (hr : r ∈ L),
        sp.gapPt H r = H.toList[sp.origB[r]! + 1]'(by
          simpa using (BlueRedSplit.gap_mem_spec hsp (hmem r hr)).2.2.2.1) := by
      intro r hr
      exact ((BlueRedSplit.gap_mem_spec hsp (hmem r hr)).2.2.2.2).trans
        (getH (BlueRedSplit.gap_mem_spec hsp (hmem r hr)).2.2.2.1)
    rw [← hgp_eq r₁ hr1, ← hgp_eq r₂ hr2, ← hgp_eq r₃ hr3, ← hgp_eq r₄ hr4] at hq
    have toIn1 : ∀ r (hr : r ∈ L), in1 r →
        lexLt (zLex (sp.gapPt H r)) (planeValLex sp.H_B[a₁]! sp.H_B[b₁]! sp.H_B[c₁]! (sp.gapPt H r))
          :=
      fun r hr h ↦ (inCavity_iff_zLex_lt hcr1
        (BlueRedSplit.orient3D_ne_zero_of_gap hH hsp hvt ht1 (hmem r hr))).mp h
    have toOut1 : ∀ r (hr : r ∈ L), ¬ in1 r →
        lexLt (planeValLex sp.H_B[a₁]! sp.H_B[b₁]! sp.H_B[c₁]! (sp.gapPt H r)) (zLex (sp.gapPt H r))
          :=
      fun r hr h ↦ (planeValLex_lt_zLex_iff hcr1).mpr (by simpa [in1, inCavity_iff] using h)
    have toIn2 : ∀ r (hr : r ∈ L), in2 r →
        lexLt (zLex (sp.gapPt H r)) (planeValLex sp.H_B[a₂]! sp.H_B[b₂]! sp.H_B[c₂]! (sp.gapPt H r))
          :=
      fun r hr h ↦ (inCavity_iff_zLex_lt hcr2
        (BlueRedSplit.orient3D_ne_zero_of_gap hH hsp hvt ht2 (hmem r hr))).mp h
    have toOut2 : ∀ r (hr : r ∈ L), ¬ in2 r →
        lexLt (planeValLex sp.H_B[a₂]! sp.H_B[b₂]! sp.H_B[c₂]! (sp.gapPt H r)) (zLex (sp.gapPt H r))
          :=
      fun r hr h ↦ (planeValLex_lt_zLex_iff hcr2).mpr (by simpa [in2, inCavity_iff] using h)
    rcases halt with ⟨h1a, h1b, h2a, h2b, h3a, h3b, h4a, h4b⟩ |
      ⟨h1a, h1b, h2a, h2b, h3a, h3b, h4a, h4b⟩
    · exact no_alternating_cavities hcr1 hcr2 hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
        (toIn1 r₁ hr1 h1a) (toOut2 r₁ hr1 h1b) (toOut1 r₂ hr2 h2a) (toIn2 r₂ hr2 h2b)
        (toIn1 r₃ hr3 h3a) (toOut2 r₃ hr3 h3b) (toOut1 r₄ hr4 h4a) (toIn2 r₄ hr4 h4b)
    · exact no_alternating_cavities hcr2 hcr1 hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
        (toIn2 r₁ hr1 h1b) (toOut1 r₁ hr1 h1a) (toOut2 r₂ hr2 h2b) (toIn1 r₂ hr2 h2a)
        (toIn2 r₃ hr3 h3b) (toOut1 r₃ hr3 h3a) (toOut2 r₄ hr4 h4b) (toIn1 r₄ hr4 h4a)
  have ht1' := hgood_type p1 hp1.1 hp1.2.1 hp1.2.2.2
  have ht2' := hgood_type p2 hp2.1 hp2.2.1 hp2.2.2.2
  have ht3' := hgood_type p3 hp3.1 hp3.2.1 hp3.2.2.2
  rcases ht1' with ⟨⟨a1, nb1⟩, ⟨na2, b2⟩⟩ | ⟨⟨na1, b1⟩, ⟨a2, nb2⟩⟩ <;>
  rcases ht2' with ⟨⟨c1, nd1⟩, ⟨nc2, d2⟩⟩ | ⟨⟨nc1, d1⟩, ⟨c2, nd2⟩⟩ <;>
  rcases ht3' with ⟨⟨e1, nf1⟩, ⟨ne2, f2⟩⟩ | ⟨⟨ne1, f1⟩, ⟨e2, nf2⟩⟩
  · -- (AB, AB, *)
    have hne : p1.2 ≠ p2.1 := fun h ↦ na2 (h ▸ c1)
    exact hno4 p1.1 p1.2 p2.1 p2.2 hp1.1 hp1.2.1 hp2.1 hp2.2.1 hp1.2.2.1 (by omega) hp2.2.2.1
      (Or.inl ⟨a1, nb1, na2, b2, c1, nd1, nc2, d2⟩)
  · have hne : p1.2 ≠ p2.1 := fun h ↦ na2 (h ▸ c1)
    exact hno4 p1.1 p1.2 p2.1 p2.2 hp1.1 hp1.2.1 hp2.1 hp2.2.1 hp1.2.2.1 (by omega) hp2.2.2.1
      (Or.inl ⟨a1, nb1, na2, b2, c1, nd1, nc2, d2⟩)
  · -- (AB, BA, AB): take (p1.1, p1.2, p2.2, p3.2)
    exact hno4 p1.1 p1.2 p2.2 p3.2 hp1.1 hp1.2.1 hp2.2.1 hp3.2.1 hp1.2.2.1
      (lt_of_le_of_lt ho12 hp2.2.2.1) (lt_of_le_of_lt ho23 hp3.2.2.1)
      (Or.inl ⟨a1, nb1, na2, b2, c2, nd2, ne2, f2⟩)
  · -- (AB, BA, BA): take (p2.1, p2.2, p3.1, p3.2)
    have hne : p2.2 ≠ p3.1 := fun h ↦ ne1 (h ▸ c2)
    exact hno4 p2.1 p2.2 p3.1 p3.2 hp2.1 hp2.2.1 hp3.1 hp3.2.1 hp2.2.2.1 (by omega) hp3.2.2.1
      (Or.inr ⟨nc1, d1, c2, nd2, ne1, f1, e2, nf2⟩)
  · -- (BA, AB, AB): take (p2.1, p2.2, p3.1, p3.2)
    have hne : p2.2 ≠ p3.1 := fun h ↦ nc2 (h ▸ e1)
    exact hno4 p2.1 p2.2 p3.1 p3.2 hp2.1 hp2.2.1 hp3.1 hp3.2.1 hp2.2.2.1 (by omega) hp3.2.2.1
      (Or.inl ⟨c1, nd1, nc2, d2, e1, nf1, ne2, f2⟩)
  · -- (BA, AB, BA): take (p1.1, p1.2, p2.2, p3.2)
    exact hno4 p1.1 p1.2 p2.2 p3.2 hp1.1 hp1.2.1 hp2.2.1 hp3.2.1 hp1.2.2.1
      (lt_of_le_of_lt ho12 hp2.2.2.1) (lt_of_le_of_lt ho23 hp3.2.2.1)
      (Or.inr ⟨na1, b1, a2, nb2, nc2, d2, e2, nf2⟩)
  · -- (BA, BA, *)
    have hne : p1.2 ≠ p2.1 := fun h ↦ nc1 (h ▸ a2)
    exact hno4 p1.1 p1.2 p2.1 p2.2 hp1.1 hp1.2.1 hp2.1 hp2.2.1 hp1.2.2.1 (by omega) hp2.2.2.1
      (Or.inr ⟨na1, b1, a2, nb2, nc1, d1, c2, nd2⟩)
  · have hne : p1.2 ≠ p2.1 := fun h ↦ nc1 (h ▸ a2)
    exact hno4 p1.1 p1.2 p2.1 p2.2 hp1.1 hp1.2.1 hp2.1 hp2.2.1 hp1.2.2.1 (by omega) hp2.2.2.1
      (Or.inr ⟨na1, b1, a2, nb2, nc1, d1, c2, nd2⟩)

/-! ### Section 3: Subtree containment and LCA-closure hitting-set bound -/

/-- Subtree relation on `ArcTri`. -/
@[expose] def ArcTri.HasSubtree : ArcTri → ArcTri → Prop
  | t, sub => t = sub ∨ match t with
      | .edge _ _ => False
      | .tri _ _ _ L R => L.HasSubtree sub ∨ R.HasSubtree sub

theorem ArcTri.hasSubtree_refl (t : ArcTri) : t.HasSubtree t := by cases t <;> exact Or.inl rfl

private theorem ArcTri.hasSubtree_trans :
    ∀ {t u v : ArcTri}, t.HasSubtree u → u.HasSubtree v → t.HasSubtree v := by
  intro t
  induction t with
  | edge l r =>
    intro u v h1 h2
    rcases h1 with rfl | h
    · exact h2
    · exact h.elim
  | tri l m r L R ihL ihR =>
    intro u v h1 h2
    rcases h1 with rfl | hL | hR
    · exact h2
    · exact Or.inr (Or.inl (ihL hL h2))
    · exact Or.inr (Or.inr (ihR hR h2))

theorem ArcTri.hasSubtree_props {k : ℕ} {H : Array Point2D} :
    ∀ {t sub : ArcTri} {l₀ r₀ : ℕ}, t.Valid k l₀ r₀ → t.LocallyConvex H → t.HasSubtree sub →
      ∃ l r, l₀ ≤ l ∧ r ≤ r₀ ∧ sub.Valid k l r ∧ sub.LocallyConvex H ∧
        (∀ a b c, sub.HasTri a b c → t.HasTri a b c) ∧
        (∀ a b c, t.HasTri a b c → l ≤ a → c ≤ r → sub.HasTri a b c) := by
  intro t
  induction t with
  | edge l' r' =>
    intro sub l₀ r₀ hv hloc hsub
    rcases hsub with rfl | h
    · exact ⟨l₀, r₀, le_rfl, le_rfl, hv, hloc, fun _ _ _ h ↦ h, fun _ _ _ h _ _ ↦ h⟩
    · exact h.elim
  | tri l' m' r' L R ihL ihR =>
    intro sub l₀ r₀ hv hloc hsub
    rcases hsub with rfl | hL | hR
    · exact ⟨l₀, r₀, le_rfl, le_rfl, hv, hloc, fun _ _ _ h ↦ h, fun _ _ _ h _ _ ↦ h⟩
    · rcases hv with ⟨rfl, rfl, hlm, hmr, hrk, hvL, hvR⟩
      rcases hloc with ⟨_, _, hlL, _⟩
      obtain ⟨l, r, hl1, hr1, hvsub, hlsub, hinc, hcap⟩ := ihL hvL hlL hL
      refine ⟨l, r, hl1, by omega, hvsub, hlsub, fun a b c h ↦ Or.inr (Or.inl (hinc a b c h)), ?_⟩
      intro a b c ht hla hcr
      rcases ht with ⟨rfl, rfl, rfl⟩ | htL | htR
      · omega
      · exact hcap a b c htL hla hcr
      · have := hasTri_bounds hvR htR; omega
    · rcases hv with ⟨rfl, rfl, hlm, hmr, hrk, hvL, hvR⟩
      rcases hloc with ⟨_, _, _, hlR⟩
      obtain ⟨l, r, hl1, hr1, hvsub, hlsub, hinc, hcap⟩ := ihR hvR hlR hR
      refine ⟨l, r, by omega, hr1, hvsub, hlsub, fun a b c h ↦ Or.inr (Or.inr (hinc a b c h)), ?_⟩
      intro a b c ht hla hcr
      rcases ht with ⟨rfl, rfl, rfl⟩ | htL | htR
      · omega
      · have := hasTri_bounds hvL htL; omega
      · exact hcap a b c htR hla hcr

private theorem root_inCavity_of_ancestor_inCavity {H : Array Point2D} {j : ℕ} {p : Point2D}
    (hj : j + 1 < H.size) (hH' : IsLowerLeftConvexChain (insertPointArr H j p).toList) :
    ∀ {t sub : ArcTri} {l₀ r₀ l r : ℕ}, t.Valid H.size l₀ r₀ → t.LocallyConvex H →
      t.HasSubtree sub → sub.Valid H.size l r → l ≤ j → j + 1 ≤ r →
      (match t with | .edge _ _ => False | .tri a b c _ _ => inCavity H[a]! H[b]! H[c]! p) →
      (match sub with | .edge _ _ => True | .tri a b c _ _ => inCavity H[a]! H[b]! H[c]! p) := by
  intro t
  induction t with
  | edge _ _ => intro _ _ _ _ _ _ _ _ _ _ _ h; exact h.elim
  | tri l' m' r' L R ihL ihR =>
    intro sub l₀ r₀ l r hv hloc hsub hvsub hlj hjr hroot
    rcases hsub with rfl | hL | hR
    · exact hroot
    · have hv0 := hv
      rcases hv with ⟨rfl, rfl, hlm, hmr, hrk, hvL, hvR⟩
      rcases hloc with ⟨hlocL, hlocR, hlL, hlR⟩
      obtain ⟨ls, rs, hls, hrs, hvsub', _, _, _⟩ := ArcTri.hasSubtree_props hvL hlL hL
      have hlr_eq : ls = l ∧ rs = r := by
        cases sub with
        | edge a b =>
          rcases hvsub with ⟨rfl, rfl, _⟩; rcases hvsub' with ⟨rfl, rfl, _⟩; exact ⟨rfl, rfl⟩
        | tri a b c _ _ =>
          rcases hvsub with ⟨rfl, rfl, _⟩; rcases hvsub' with ⟨rfl, rfl, _⟩; exact ⟨rfl, rfl⟩
      have hLroot := (gap_child_inCavity_of_root hj hH' hv0 ⟨hlocL, hlocR, hlL, hlR⟩ hroot).1
        ⟨by omega, by omega⟩
      cases L with
      | edge _ _ =>
        rcases hL with rfl | h
        · trivial
        · exact h.elim
      | tri _ _ _ _ _ => exact ihL hvL hlL hL hvsub hlj hjr hLroot
    · have hv0 := hv
      rcases hv with ⟨rfl, rfl, hlm, hmr, hrk, hvL, hvR⟩
      rcases hloc with ⟨hlocL, hlocR, hlL, hlR⟩
      obtain ⟨ls, rs, hls, hrs, hvsub', _, _, _⟩ := ArcTri.hasSubtree_props hvR hlR hR
      have hlr_eq : ls = l ∧ rs = r := by
        cases sub with
        | edge a b =>
          rcases hvsub with ⟨rfl, rfl, _⟩; rcases hvsub' with ⟨rfl, rfl, _⟩; exact ⟨rfl, rfl⟩
        | tri a b c _ _ =>
          rcases hvsub with ⟨rfl, rfl, _⟩; rcases hvsub' with ⟨rfl, rfl, _⟩; exact ⟨rfl, rfl⟩
      have hRroot := (gap_child_inCavity_of_root hj hH' hv0 ⟨hlocL, hlocR, hlL, hlR⟩ hroot).2
        ⟨by omega, by omega⟩
      cases R with
      | edge _ _ =>
        rcases hR with rfl | h
        · trivial
        · exact h.elim
      | tri _ _ _ _ _ => exact ihR hvR hlR hR hvsub hlj hjr hRroot

private theorem root_inCavity_of_outside_witness {H : Array Point2D} {j : ℕ} {p : Point2D}
    (hj : j + 1 < H.size) (hH' : IsLowerLeftConvexChain (insertPointArr H j p).toList) :
    ∀ {t sub : ArcTri} {l₀ r₀ l r : ℕ}, t.Valid H.size l₀ r₀ → t.LocallyConvex H →
      t.HasSubtree sub → sub.Valid H.size l r → l ≤ j → j + 1 ≤ r →
      (∃ wa wb wc, t.HasTri wa wb wc ∧ ¬ sub.HasTri wa wb wc ∧
        inCavity H[wa]! H[wb]! H[wc]! p) →
      (match sub with | .edge _ _ => True | .tri a b c _ _ => inCavity H[a]! H[b]! H[c]! p) := by
  intro t
  induction t with
  | edge _ _ =>
    rintro _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, _, ht, _, _⟩
    exact ht.elim
  | tri l' m' r' L R ihL ihR =>
    intro sub l₀ r₀ l r hv hloc hsub hvsub hlj hjr hw
    rcases hsub with rfl | hL | hR
    · rcases hw with ⟨_, _, _, ht, hnt, _⟩; exact (hnt ht).elim
    · have hv0 := hv
      rcases hv with ⟨rfl, rfl, hlm, hmr, hrk, hvL, hvR⟩
      rcases hloc with ⟨hlocL, hlocR, hlL, hlR⟩
      obtain ⟨ls, rs, hls, hrs, hvsub', _, _, _⟩ := ArcTri.hasSubtree_props hvL hlL hL
      have hlr_eq : ls = l ∧ rs = r := by
        cases sub with
        | edge a b =>
          rcases hvsub with ⟨rfl, rfl, _⟩; rcases hvsub' with ⟨rfl, rfl, _⟩; exact ⟨rfl, rfl⟩
        | tri a b c _ _ =>
          rcases hvsub with ⟨rfl, rfl, _⟩; rcases hvsub' with ⟨rfl, rfl, _⟩; exact ⟨rfl, rfl⟩
      by_cases hrt : inCavity H[l']! H[m']! H[r']! p
      · exact root_inCavity_of_ancestor_inCavity hj hH' hv0 ⟨hlocL, hlocR, hlL, hlR⟩
          (Or.inr (Or.inl hL)) hvsub hlj hjr hrt
      · rcases hw with ⟨wa, wb, wc, hwt, hwns, hwcav⟩
        have hcr_spec := ArcTri.cavRoot_spec hj hH' (.tri l' m' r' L R) l' r' hv0
          ⟨hlocL, hlocR, hlL, hlR⟩ (by omega) (by omega)
        have hhb : (!lexPosBool (orient3D H[l']! H[m']! H[r']! p)) = false := by
          simp [lexPosBool_eq_true, show lexPos (orient3D H[l']! H[m']! H[r']! p) by
            simpa [inCavity_iff] using hrt]
        have hjm : j < m' := by omega
        cases hcrL : L.cavRoot H p j with
        | none =>
          have hnone : (ArcTri.tri l' m' r' L R).cavRoot H p j = none := by
            simp [ArcTri.cavRoot_tri, hhb, hjm, hcrL]
          exact (hcr_spec.1 hnone wa wb wc hwt hwcav).elim
        | some u =>
          have hsome : (ArcTri.tri l' m' r' L R).cavRoot H p j = some u := by
            simp [ArcTri.cavRoot_tri, hhb, hjm, hcrL]
          have hL_spec := (ArcTri.cavRoot_spec hj hH' L l' m' hvL hlL (by omega) (by omega)).2
            u.1 u.2.1 u.2.2 hcrL
          have hu_bd := ArcTri.hasTri_bounds hvL hL_spec.1
          have hw_bd := (hcr_spec.2 u.1 u.2.1 u.2.2 hsome).2.2.1 wa wb wc hwt hwcav
          have hwtL : L.HasTri wa wb wc := by
            rcases hwt with ⟨rfl, rfl, rfl⟩ | htL | htR
            · exact (hrt hwcav).elim
            · exact htL
            · have := ArcTri.hasTri_bounds hvR htR; omega
          exact ihL hvL hlL hL hvsub hlj hjr ⟨wa, wb, wc, hwtL, hwns, hwcav⟩
    · have hv0 := hv
      rcases hv with ⟨rfl, rfl, hlm, hmr, hrk, hvL, hvR⟩
      rcases hloc with ⟨hlocL, hlocR, hlL, hlR⟩
      obtain ⟨ls, rs, hls, hrs, hvsub', _, _, _⟩ := ArcTri.hasSubtree_props hvR hlR hR
      have hlr_eq : ls = l ∧ rs = r := by
        cases sub with
        | edge a b =>
          rcases hvsub with ⟨rfl, rfl, _⟩; rcases hvsub' with ⟨rfl, rfl, _⟩; exact ⟨rfl, rfl⟩
        | tri a b c _ _ =>
          rcases hvsub with ⟨rfl, rfl, _⟩; rcases hvsub' with ⟨rfl, rfl, _⟩; exact ⟨rfl, rfl⟩
      by_cases hrt : inCavity H[l']! H[m']! H[r']! p
      · exact root_inCavity_of_ancestor_inCavity hj hH' hv0 ⟨hlocL, hlocR, hlL, hlR⟩
          (Or.inr (Or.inr hR)) hvsub hlj hjr hrt
      · rcases hw with ⟨wa, wb, wc, hwt, hwns, hwcav⟩
        have hcr_spec := ArcTri.cavRoot_spec hj hH' (.tri l' m' r' L R) l' r' hv0
          ⟨hlocL, hlocR, hlL, hlR⟩ (by omega) (by omega)
        have hhb : (!lexPosBool (orient3D H[l']! H[m']! H[r']! p)) = false := by
          simp [lexPosBool_eq_true, show lexPos (orient3D H[l']! H[m']! H[r']! p) by
            simpa [inCavity_iff] using hrt]
        have hjm : ¬ j < m' := by omega
        cases hcrR : R.cavRoot H p j with
        | none =>
          have hnone : (ArcTri.tri l' m' r' L R).cavRoot H p j = none := by
            simp [ArcTri.cavRoot_tri, hhb, hjm, hcrR]
          exact (hcr_spec.1 hnone wa wb wc hwt hwcav).elim
        | some u =>
          have hsome : (ArcTri.tri l' m' r' L R).cavRoot H p j = some u := by
            simp [ArcTri.cavRoot_tri, hhb, hjm, hcrR]
          have hR_spec := (ArcTri.cavRoot_spec hj hH' R m' r' hvR hlR (by omega) (by omega)).2
            u.1 u.2.1 u.2.2 hcrR
          have hu_bd := ArcTri.hasTri_bounds hvR hR_spec.1
          have hw_bd := (hcr_spec.2 u.1 u.2.1 u.2.2 hsome).2.2.1 wa wb wc hwt hwcav
          have hwtR : R.HasTri wa wb wc := by
            rcases hwt with ⟨rfl, rfl, rfl⟩ | htL | htR
            · exact (hrt hwcav).elim
            · have := ArcTri.hasTri_bounds hvL htL; omega
            · exact htR
          exact ihR hvR hlR hR hvsub hlj hjr ⟨wa, wb, wc, hwtR, hwns, hwcav⟩

/-- Whether any triangle in subtree `t` satisfies `inW`. -/
private def hasW (inW : ℕ × ℕ × ℕ → Prop) : ArcTri → Prop
  | .edge _ _ => False
  | .tri l m r L R => inW (l, m, r) ∨ hasW inW L ∨ hasW inW R

private theorem hasW_iff {inW : ℕ × ℕ × ℕ → Prop} :
    ∀ t : ArcTri, hasW inW t ↔ ∃ a b c, t.HasTri a b c ∧ inW (a, b, c) := by
  intro t
  induction t with
  | edge _ _ => simp [hasW, ArcTri.hasTri_edge]
  | tri l m r L R ihL ihR =>
    simp only [hasW, ArcTri.hasTri_tri, ihL, ihR]
    constructor
    · rintro (h | ⟨a, b, c, ht, hw⟩ | ⟨a, b, c, ht, hw⟩)
      · exact ⟨l, m, r, Or.inl ⟨rfl, rfl, rfl⟩, h⟩
      · exact ⟨a, b, c, Or.inr (Or.inl ht), hw⟩
      · exact ⟨a, b, c, Or.inr (Or.inr ht), hw⟩
    · rintro ⟨a, b, c, ⟨rfl, rfl, rfl⟩ | htL | htR, hw⟩
      · exact Or.inl hw
      · exact Or.inr (Or.inl ⟨a, b, c, htL, hw⟩)
      · exact Or.inr (Or.inr ⟨a, b, c, htR, hw⟩)

/-- Whether the root of `t` belongs to the LCA-closure `W'` of `W`. -/
private def isW' (inW : ℕ × ℕ × ℕ → Prop) : ArcTri → Prop
  | .edge _ _ => False
  | .tri l m r L R => inW (l, m, r) ∨ (hasW inW L ∧ hasW inW R)

/-- Number of nodes in `t` belonging to the LCA-closure `W'`. -/
private noncomputable def cntW' (inW : ℕ × ℕ × ℕ → Prop) : ArcTri → ℕ
  | .edge _ _ => 0
  | .tri l m r L R =>
      (by classical exact if isW' inW (.tri l m r L R) then 1 else 0) +
      cntW' inW L + cntW' inW R

/-- Number of nodes in `t` belonging directly to `W`. -/
private noncomputable def cntW (inW : ℕ × ℕ × ℕ → Prop) : ArcTri → ℕ
  | .edge _ _ => 0
  | .tri l m r L R =>
      (by classical exact if inW (l, m, r) then 1 else 0) + cntW inW L + cntW inW R

private theorem cntW'_eq_zero_of_not_hasW {inW : ℕ × ℕ × ℕ → Prop} :
    ∀ {t : ArcTri}, ¬ hasW inW t → cntW' inW t = 0 := by
  intro t
  induction t with
  | edge _ _ => intro _; rfl
  | tri l m r L R ihL ihR =>
    intro h
    simp only [hasW, not_or] at h
    have hnot : ¬ isW' inW (.tri l m r L R) := by simp [isW', h.1, h.2.1]
    simp only [cntW', hnot, ↓reduceIte, ihL h.2.1, ihR h.2.2]

private theorem cntW'_le_two_mul_cntW (inW : ℕ × ℕ × ℕ → Prop) (t : ArcTri) :
    (hasW inW t → cntW' inW t + 1 ≤ 2 * cntW inW t) ∧ cntW' inW t ≤ 2 * cntW inW t := by
  induction t with
  | edge _ _ => simp [hasW, cntW', cntW]
  | tri l m r L R ihL ihR =>
    by_cases hw : inW (l, m, r)
    · have his : isW' inW (.tri l m r L R) := Or.inl hw
      simp only [cntW', cntW, hw, his, ↓reduceIte]
      exact ⟨fun _ ↦ by omega, by omega⟩
    · by_cases hL : hasW inW L <;> by_cases hR : hasW inW R
      · have his : isW' inW (.tri l m r L R) := Or.inr ⟨hL, hR⟩
        have cL := ihL.1 hL
        have cR := ihR.1 hR
        simp only [cntW', cntW, hw, his, ↓reduceIte]
        exact ⟨fun _ ↦ by omega, by omega⟩
      · have hnot : ¬ isW' inW (.tri l m r L R) := by simp [isW', hw, hR]
        have cL := ihL.1 hL
        have cR := cntW'_eq_zero_of_not_hasW hR
        simp only [cntW', cntW, hw, hnot, ↓reduceIte, cR]
        exact ⟨fun _ ↦ by omega, by omega⟩
      · have hnot : ¬ isW' inW (.tri l m r L R) := by simp [isW', hw, hL]
        have cL := cntW'_eq_zero_of_not_hasW hL
        have cR := ihR.1 hR
        simp only [cntW', cntW, hw, hnot, ↓reduceIte, cL]
        exact ⟨fun _ ↦ by omega, by omega⟩
      · have hnotH : ¬ hasW inW (.tri l m r L R) := by simp [hasW, hw, hL, hR]
        have c0 := cntW'_eq_zero_of_not_hasW hnotH
        exact ⟨fun h ↦ (hnotH h).elim, by omega⟩

private theorem cntW_le_length {k l r : ℕ} {t : ArcTri} (hv : t.Valid k l r)
    (W : List (ℕ × ℕ × ℕ)) : cntW (· ∈ W) t ≤ W.length := by
  classical
  have hcnt_eq : ∀ u : ArcTri, cntW (· ∈ W) u =
    (u.triList.filter (fun x ↦ decide (x ∈ W))).length := by
    intro u
    induction u with
    | edge _ _ => simp [cntW, ArcTri.triList_edge]
    | tri a b c L R ihL ihR =>
      simp only [cntW, ArcTri.triList_tri, List.filter_cons,
        List.filter_append,
        ihL, ihR, decide_eq_true_eq]
      split_ifs <;> simp; omega
  rw [hcnt_eq]
  have hnd : (t.triList.filter (fun x ↦ decide (x ∈ W))).Nodup :=
    (ArcTri.triList_nodup hv).filter _
  have hsub : t.triList.filter (fun x ↦ decide (x ∈ W)) ⊆ W := by
    intro x hx; exact (List.mem_filter.mp hx).2 |> of_decide_eq_true
  exact List.Nodup.length_le_of_subset hnd hsub

private theorem find_top_W' (inW : ℕ × ℕ × ℕ → Prop) :
    ∀ t : ArcTri, hasW inW t →
      ∃ lv mv rv vL vR,
        let v := ArcTri.tri lv mv rv vL vR
        t.HasSubtree v ∧ isW' inW v ∧ cntW' inW v = cntW' inW t ∧
        (∀ a b c, t.HasTri a b c → inW (a, b, c) → v.HasTri a b c) := by
  intro t
  induction t with
  | edge _ _ => intro h; exact h.elim
  | tri l m r L R ihL ihR =>
    intro hhas
    by_cases his : isW' inW (.tri l m r L R)
    · exact ⟨l, m, r, L, R, ArcTri.hasSubtree_refl _, his, rfl, fun _ _ _ ht _ ↦ ht⟩
    · have hnotW : ¬ inW (l, m, r) := fun hw ↦ his (Or.inl hw)
      rcases hhas with hw | hL | hR
      · exact (hnotW hw).elim
      · have hnotR : ¬ hasW inW R := fun hR ↦ his (Or.inr ⟨hL, hR⟩)
        obtain ⟨lv, mv, rv, vL, vR, hsub, hisv, hcnt, hcov⟩ := ihL hL
        refine ⟨lv, mv, rv, vL, vR, Or.inr (Or.inl hsub), hisv, ?_, ?_⟩
        · have cR := cntW'_eq_zero_of_not_hasW hnotR
          simp only [cntW', his, ↓reduceIte, cR] at hcnt ⊢; omega
        · intro a b c ht hw
          rcases ht with ⟨rfl, rfl, rfl⟩ | htL | htR
          · exact (hnotW hw).elim
          · exact hcov a b c htL hw
          · exact (hnotR ((hasW_iff R).mpr ⟨a, b, c, htR, hw⟩)).elim
      · have hnotL : ¬ hasW inW L := fun hL ↦ his (Or.inr ⟨hL, hR⟩)
        obtain ⟨lv, mv, rv, vL, vR, hsub, hisv, hcnt, hcov⟩ := ihR hR
        refine ⟨lv, mv, rv, vL, vR, Or.inr (Or.inr hsub), hisv, ?_, ?_⟩
        · have cL := cntW'_eq_zero_of_not_hasW hnotL
          simp only [cntW', his, ↓reduceIte, cL] at hcnt ⊢; omega
        · intro a b c ht hw
          rcases ht with ⟨rfl, rfl, rfl⟩ | htL | htR
          · exact (hnotW hw).elim
          · exact (hnotL ((hasW_iff L).mpr ⟨a, b, c, htL, hw⟩)).elim
          · exact hcov a b c htR hw

private theorem badCavPairs_append_ge (H_B : Array Point2D) (T_B : ArcTri) (gapPt : ℕ → Point2D) :
    ∀ A B : List ℕ,
      badCavPairs H_B T_B gapPt A + badCavPairs H_B T_B gapPt B ≤
        badCavPairs H_B T_B gapPt (A ++ B) := by
  intro A
  induction A with
  | nil => intro B; simp [badCavPairs_nil]
  | cons x tl ih =>
    intro B
    cases tl with
    | nil =>
      cases B with
      | nil => simp [badCavPairs_nil, badCavPairs_singleton]
      | cons y ys => simp only [List.singleton_append, badCavPairs_singleton,
        badCavPairs_cons2]; omega
    | cons y ys =>
      have := ih B
      simp only [List.cons_append, badCavPairs_cons2] at this ⊢
      omega

private theorem filter_split_two (L : List ℕ) (hpw : L.Pairwise (· < ·)) (m : ℕ) :
    L = L.filter (fun g ↦ decide (g < m)) ++ L.filter (fun g ↦ decide (m ≤ g)) := by
  induction L with
  | nil => rfl
  | cons x tl ih =>
    have hpw_tl := (List.pairwise_cons.mp hpw).2
    have hlt_all := (List.pairwise_cons.mp hpw).1
    by_cases hxm : x < m
    · simp only [List.filter_cons, decide_eq_true hxm, decide_eq_false (show ¬ m ≤ x by omega)]
      exact congrArg (x :: ·) (ih hpw_tl)
    · have hnil : tl.filter (fun g ↦ decide (g < m)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        have := hlt_all y hy
        simp only [decide_eq_true_eq]; omega
      have hall : tl.filter (fun g ↦ decide (m ≤ g)) = tl := by
        rw [List.filter_eq_self]
        intro y hy
        have := hlt_all y hy
        simp only [decide_eq_true_eq]; omega
      simp [hxm, show m ≤ x by omega, hnil, hall]

private theorem badCavPairs_all_hit {H_B : Array Point2D} {T_B : ArcTri} {gapPt : ℕ → Point2D}
    {a b c : ℕ} (ht : T_B.HasTri a b c) :
    ∀ L : List ℕ, (∀ g ∈ L, inCavity H_B[a]! H_B[b]! H_B[c]! (gapPt g)) →
      L.length ≤ 1 + badCavPairs H_B T_B gapPt L := by
  intro L
  induction L with
  | nil => intro _; simp [badCavPairs_nil]
  | cons x tl ih =>
    intro hall
    cases tl with
    | nil => simp [badCavPairs_singleton]
    | cons y rest =>
      have hx := hall x (List.mem_cons_self ..)
      have hy := hall y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hih := ih (fun g hg ↦ hall g (List.mem_cons_of_mem _ hg))
      have hex : ∃ u v w, T_B.HasTri u v w ∧ inCavity H_B[u]! H_B[v]! H_B[w]! (gapPt x) ∧
          inCavity H_B[u]! H_B[v]! H_B[w]! (gapPt y) := ⟨a, b, c, ht, hx, hy⟩
      simp only [badCavPairs_cons2, hex, ↓reduceIte, List.length_cons] at hih ⊢
      omega

/-- **AGSS LCA-Closure Hitting-Set Bound**: if `W` hits the cavity `K(g)` of every Red gap `g`
in a strictly increasing list `L ⊆ sp.redGaps`, then
`L.length ≤ 16 * W.length + badCavPairs sp.H_B T_B (sp.gapPt H) L`. -/
theorem hitting_set_card_bound {H : Array Point2D} (hH : IsLowerLeftConvexChain H.toList)
    {sp : BlueRedSplit} (hsp : sp.Valid H)
    {T_B : ArcTri} (hvt : T_B.Valid sp.H_B.size 0 (sp.H_B.size - 1))
    (hlc : T_B.LocallyConvex sp.H_B)
    {L : List ℕ} (hpw : L.Pairwise (· < ·)) (hmem : ∀ g ∈ L, g ∈ sp.redGaps)
    {W : List (ℕ × ℕ × ℕ)}
    (hhit : ∀ g ∈ L, ∃ w ∈ W, T_B.HasTri w.1 w.2.1 w.2.2 ∧
      inCavity sp.H_B[w.1]! sp.H_B[w.2.1]! sp.H_B[w.2.2]! (sp.gapPt H g)) :
    L.length ≤ 16 * W.length + badCavPairs sp.H_B T_B (sp.gapPt H) L := by
  let inW : ℕ × ℕ × ℕ → Prop := (· ∈ W)
  let subL : ℕ → ℕ → List ℕ := fun l r ↦ L.filter (fun g ↦ decide (l ≤ g ∧ g + 1 ≤ r))
  have hsub_pw : ∀ l r, (subL l r).Pairwise (· < ·) := fun l r ↦ hpw.filter _
  have hsub_mem : ∀ l r g, g ∈ subL l r → g ∈ L ∧ l ≤ g ∧ g + 1 ≤ r := by
    intro l r g hg
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hg
    exact ⟨h1, of_decide_eq_true h2⟩
  have hzero : ∀ (sub : ArcTri) (l r : ℕ), T_B.HasSubtree sub → sub.Valid sp.H_B.size l r →
      ¬ hasW inW sub →
      (subL l r).length ≤ 1 + badCavPairs sp.H_B T_B (sp.gapPt H) (subL l r) := by
    intro sub l r hsub hvsub hnoW
    cases sub with
    | edge l' r' =>
      rcases hvsub with ⟨rfl, rfl, hstep, _⟩
      subst r'
      have hle1 : (subL l' (l' + 1)).length ≤ 1 := by
        cases hs : subL l' (l' + 1) with
        | nil => simp
        | cons x tl =>
          cases tl with
          | nil => simp
          | cons y ys =>
            have hp : (x :: y :: ys).Pairwise (· < ·) := hs ▸ hsub_pw l' (l' + 1)
            have hxy : x < y := (List.pairwise_cons.mp hp).1 y (List.mem_cons_self ..)
            have hx := hsub_mem l' (l' + 1) x (hs ▸ List.mem_cons_self ..)
            have hy := hsub_mem l' (l' + 1) y (hs ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
            omega
      omega
    | tri l' m' r' Lc Rc =>
      have hroot_mem : T_B.HasTri l' m' r' := by
        obtain ⟨_, _, _, _, _, _, hinc, _⟩ := ArcTri.hasSubtree_props hvt hlc hsub
        exact hinc l' m' r' (Or.inl ⟨rfl, rfl, rfl⟩)
      apply badCavPairs_all_hit hroot_mem
      intro g hg
      obtain ⟨hgL, hlg, hgr⟩ := hsub_mem l r g hg
      obtain ⟨w, hwW, hwt, hwcav⟩ := hhit g hgL
      have hnot_in : ¬ (ArcTri.tri l' m' r' Lc Rc).HasTri w.1 w.2.1 w.2.2 := by
        intro htin; exact hnoW ((hasW_iff _).mpr ⟨w.1, w.2.1, w.2.2, htin, hwW⟩)
      have hgs := BlueRedSplit.gap_mem_spec hsp (hmem g hgL)
      have hch := BlueRedSplit.insertGap_chain hH hsp (hmem g hgL)
      have hHB_sz : sp.H_B.size = sp.origB.size := hsp.1
      exact root_inCavity_of_outside_witness (by omega) hch hvt hlc hsub hvsub hlg hgr
        ⟨w.1, w.2.1, w.2.2, hwt, hnot_in, hwcav⟩
  have hmain : ∀ (N : ℕ) (sub : ArcTri) (l r : ℕ), sub.numTris ≤ N →
      T_B.HasSubtree sub → sub.Valid sp.H_B.size l r → hasW inW sub →
      (subL l r).length ≤ 8 * cntW' inW sub + badCavPairs sp.H_B T_B (sp.gapPt H) (subL l r) := by
    intro N
    induction N with
    | zero =>
      intro sub _ _ hN _ _ hhas
      cases sub with
      | edge _ _ => exact hhas.elim
      | tri _ _ _ _ _ => simp [ArcTri.numTris_tri] at hN
    | succ N ih =>
      intro sub l r hN hsub hvsub hhas
      obtain ⟨lv, mv, rv, vL, vR, hsub_v, hisv, hcnt_eq, hcov_v⟩ := find_top_W' inW sub hhas
      set v := ArcTri.tri lv mv rv vL vR
      have hTv : T_B.HasSubtree v := ArcTri.hasSubtree_trans hsub hsub_v
      obtain ⟨ls, rs, hls, hrs, hv_sub, hlc_sub, hinc_sub, _⟩ :=
        ArcTri.hasSubtree_props hvt hlc hsub
      have hlr_eq : l = ls ∧ r = rs := by
        cases sub with
        | edge _ _ => exact hhas.elim
        | tri _ _ _ _ _ =>
          rcases hvsub with ⟨rfl, rfl, _⟩; rcases hv_sub with ⟨rfl, rfl, _⟩; exact ⟨rfl, rfl⟩
      obtain ⟨l1, r1, hl1, hr1, hv_v, hlc_v, hinc_v, _⟩ :=
        ArcTri.hasSubtree_props hv_sub hlc_sub hsub_v
      have hv_lr : lv = l1 ∧ rv = r1 := by rcases hv_v with ⟨rfl, rfl, _⟩; exact ⟨rfl, rfl⟩
      rcases hv_lr with ⟨rfl, rfl⟩
      rcases hlr_eq with ⟨rfl, rfl⟩
      have hbounds : l ≤ lv ∧ lv < mv ∧ mv < rv ∧ rv ≤ r := by
        rcases hv_v with ⟨_, _, h1, h2, _, _, _⟩; omega
      -- Split `subL l r` into four contiguous pieces: `[l, lv)`, `[lv, mv)`, `[mv, rv)`, `[rv, r)`
      have hsp1 := filter_split_two (subL l r) (hsub_pw l r) lv
      have hsp2 := filter_split_two ((subL l r).filter (fun g ↦ decide (lv ≤ g)))
        ((hsub_pw l r).filter _) rv
      have hsp3 := filter_split_two
        (((subL l r).filter (fun g ↦ decide (lv ≤ g))).filter (fun g ↦ decide (g < rv)))
        (((hsub_pw l r).filter _).filter _) mv
      let A := (subL l r).filter (fun g ↦ decide (g < lv))
      let B := (((subL l r).filter (fun g ↦ decide (lv ≤ g))).filter
        (fun g ↦ decide (g < rv))).filter (fun g ↦ decide (g < mv))
      let C := (((subL l r).filter (fun g ↦ decide (lv ≤ g))).filter
        (fun g ↦ decide (g < rv))).filter (fun g ↦ decide (mv ≤ g))
      let D := ((subL l r).filter (fun g ↦ decide (lv ≤ g))).filter (fun g ↦ decide (rv ≤ g))
      have hsplit_eq : subL l r = A ++ (B ++ C) ++ D := by
        have h2 : (subL l r).filter (fun g ↦ decide (lv ≤ g)) = (B ++ C) ++ D := by
          rw [← hsp3]; exact hsp2
        rw [hsp1, h2]; simp only [A, List.append_assoc]
      have hB_eq : B = subL lv mv := by
        simp only [B, subL, List.filter_filter]
        congr 1; funext g
        apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      have hC_eq : C = subL mv rv := by
        simp only [C, subL, List.filter_filter]
        congr 1; funext g
        apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      -- Bound `A` and `D` by `3 + bad` using `list_length_le_three_add_bad_of_two_targets`:
      cases sub with
      | edge _ _ => exact hhas.elim
      | tri ls' ms' rs' subLch subRch =>
        have hsub_lr : ls' = l ∧ rs' = r := by rcases hvsub with ⟨rfl, rfl, _⟩; exact ⟨rfl, rfl⟩
        rcases hsub_lr with ⟨rfl, rfl⟩
        have hrt_sub : T_B.HasTri ls' ms' rs' := hinc_sub ls' ms' rs' (Or.inl ⟨rfl, rfl, rfl⟩)
        have hrt_v : T_B.HasTri lv mv rv :=
          hinc_sub lv mv rv (hinc_v lv mv rv (Or.inl ⟨rfl, rfl, rfl⟩))
        have hA_cov : ∀ g ∈ A,
            inCavity sp.H_B[ls']! sp.H_B[ms']! sp.H_B[rs']! (sp.gapPt H g) ∨
            inCavity sp.H_B[lv]! sp.H_B[mv]! sp.H_B[rv]! (sp.gapPt H g) := by
          intro g hg
          obtain ⟨hgS, hglv⟩ := List.mem_filter.mp hg
          have hglv' : g < lv := of_decide_eq_true hglv
          obtain ⟨hgL, hlg, hgr⟩ := hsub_mem ls' rs' g hgS
          obtain ⟨w, hwW, hwt, hwcav⟩ := hhit g hgL
          have hgs := BlueRedSplit.gap_mem_spec hsp (hmem g hgL)
          have hch := BlueRedSplit.insertGap_chain hH hsp (hmem g hgL)
          by_cases hwin : (ArcTri.tri ls' ms' rs' subLch subRch).HasTri w.1 w.2.1 w.2.2
          · right
            have hwin_v := hcov_v w.1 w.2.1 w.2.2 hwin hwW
            by_contra hnotv
            exact not_inCavity_of_root_not_inCavity (by omega) hch hv_v hlc_v
              (Or.inr (by omega)) hnotv hwin_v hwcav
          · left
            exact root_inCavity_of_outside_witness (by omega) hch hvt hlc hsub hvsub hlg hgr
              ⟨w.1, w.2.1, w.2.2, hwt, hwin, hwcav⟩
        have hD_cov : ∀ g ∈ D,
            inCavity sp.H_B[ls']! sp.H_B[ms']! sp.H_B[rs']! (sp.gapPt H g) ∨
            inCavity sp.H_B[lv]! sp.H_B[mv]! sp.H_B[rv]! (sp.gapPt H g) := by
          intro g hg
          obtain ⟨hg1, hgrv⟩ := List.mem_filter.mp hg
          have hgrv' : rv ≤ g := of_decide_eq_true hgrv
          obtain ⟨hgS, _⟩ := List.mem_filter.mp hg1
          obtain ⟨hgL, hlg, hgr⟩ := hsub_mem ls' rs' g hgS
          obtain ⟨w, hwW, hwt, hwcav⟩ := hhit g hgL
          have hgs := BlueRedSplit.gap_mem_spec hsp (hmem g hgL)
          have hch := BlueRedSplit.insertGap_chain hH hsp (hmem g hgL)
          by_cases hwin : (ArcTri.tri ls' ms' rs' subLch subRch).HasTri w.1 w.2.1 w.2.2
          · right
            have hwin_v := hcov_v w.1 w.2.1 w.2.2 hwin hwW
            by_contra hnotv
            exact not_inCavity_of_root_not_inCavity (by omega) hch hv_v hlc_v
              (Or.inl (by omega)) hnotv hwin_v hwcav
          · left
            exact root_inCavity_of_outside_witness (by omega) hch hvt hlc hsub hvsub hlg hgr
              ⟨w.1, w.2.1, w.2.2, hwt, hwin, hwcav⟩
        have hA_bnd := list_length_le_three_add_bad_of_two_targets hH hsp hvt hrt_sub hrt_v
          ((hsub_pw ls' rs').filter _)
          (fun g hg ↦ hmem g (hsub_mem ls' rs' g (List.mem_filter.mp hg).1).1) hA_cov
        have hD_bnd := list_length_le_three_add_bad_of_two_targets hH hsp hvt hrt_sub hrt_v
          (((hsub_pw ls' rs').filter _).filter _)
          (fun g hg ↦
            hmem g (hsub_mem ls' rs' g (List.mem_filter.mp (List.mem_filter.mp hg).1).1).1)
          hD_cov
        -- Bound `B = subL lv mv` and `C = subL mv rv`:
        have hv_numTris : v.numTris ≤ (ArcTri.tri ls' ms' rs' subLch subRch).numTris := by
          have hnt_le : ∀ {u w : ArcTri}, u.HasSubtree w → w.numTris ≤ u.numTris := by
            intro u
            induction u with
            | edge _ _ =>
              intro w h
              rcases h with rfl | h
              · exact le_rfl
              · exact h.elim
            | tri _ _ _ uL uR ihuL ihuR =>
              intro w h
              rcases h with rfl | hL | hR
              · exact le_rfl
              · have := ihuL hL; simp [ArcTri.numTris_tri]; omega
              · have := ihuR hR; simp [ArcTri.numTris_tri]; omega
          exact hnt_le hsub_v
        have hvL_valid : vL.Valid sp.H_B.size lv mv := hv_v.2.2.2.2.2.1
        have hvR_valid : vR.Valid sp.H_B.size mv rv := hv_v.2.2.2.2.2.2
        have hTvL : T_B.HasSubtree vL :=
          ArcTri.hasSubtree_trans hTv (Or.inr (Or.inl (ArcTri.hasSubtree_refl _)))
        have hTvR : T_B.HasSubtree vR :=
          ArcTri.hasSubtree_trans hTv (Or.inr (Or.inr (ArcTri.hasSubtree_refl _)))
        have hvn : v.numTris = 1 + vL.numTris + vR.numTris := rfl
        have hB_bnd : B.length ≤ 1 + 8 * cntW' inW vL +
            badCavPairs sp.H_B T_B (sp.gapPt H) B := by
          rw [hB_eq]
          by_cases hLv : hasW inW vL
          · have h1 := ih vL lv mv (by omega) hTvL hvL_valid hLv
            omega
          · have h1 := hzero vL lv mv hTvL hvL_valid hLv
            have h0 := cntW'_eq_zero_of_not_hasW hLv
            omega
        have hC_bnd : C.length ≤ 1 + 8 * cntW' inW vR +
            badCavPairs sp.H_B T_B (sp.gapPt H) C := by
          rw [hC_eq]
          by_cases hRv : hasW inW vR
          · have h1 := ih vR mv rv (by omega) hTvR hvR_valid hRv
            omega
          · have h1 := hzero vR mv rv hTvR hvR_valid hRv
            have h0 := cntW'_eq_zero_of_not_hasW hRv
            omega
        have hbad_sum :
            badCavPairs sp.H_B T_B (sp.gapPt H) A + badCavPairs sp.H_B T_B (sp.gapPt H) B +
            badCavPairs sp.H_B T_B (sp.gapPt H) C + badCavPairs sp.H_B T_B (sp.gapPt H) D ≤
            badCavPairs sp.H_B T_B (sp.gapPt H) (subL ls' rs') := by
          rw [hsplit_eq]
          have h1 := badCavPairs_append_ge sp.H_B T_B (sp.gapPt H) (A ++ (B ++ C)) D
          have h2 := badCavPairs_append_ge sp.H_B T_B (sp.gapPt H) A (B ++ C)
          have h3 := badCavPairs_append_ge sp.H_B T_B (sp.gapPt H) B C
          omega
        have hlen_sum : (subL ls' rs').length = A.length + B.length + C.length + D.length := by
          rw [hsplit_eq]; simp [List.length_append]; omega
        have hcnt_v : cntW' inW (ArcTri.tri ls' ms' rs' subLch subRch) =
            1 + cntW' inW vL + cntW' inW vR := by
          rw [← hcnt_eq]; simp [v, cntW', hisv]
        have hA_bnd' : A.length ≤ 3 + badCavPairs sp.H_B T_B (sp.gapPt H) A := hA_bnd
        have hD_bnd' : D.length ≤ 3 + badCavPairs sp.H_B T_B (sp.gapPt H) D := hD_bnd
        omega
  have hsubL_all : subL 0 (sp.H_B.size - 1) = L := by
    rw [List.filter_eq_self]
    intro g hg
    have hgs := BlueRedSplit.gap_mem_spec hsp (hmem g hg)
    have hHB_sz : sp.H_B.size = sp.origB.size := hsp.1
    simp only [decide_eq_true_eq]; omega
  cases L with
  | nil => simp
  | cons g₀ gs =>
    have hhasT : hasW inW T_B := by
      obtain ⟨w, hwW, hwt, _⟩ := hhit g₀ (List.mem_cons_self ..)
      exact (hasW_iff T_B).mpr ⟨w.1, w.2.1, w.2.2, hwt, hwW⟩
    have h1 := hmain T_B.numTris T_B 0 (sp.H_B.size - 1) le_rfl (ArcTri.hasSubtree_refl T_B)
      hvt hhasT
    rw [hsubL_all] at h1
    have h2 := (cntW'_le_two_mul_cntW inW T_B).2
    have h3 : cntW inW T_B ≤ W.length := cntW_le_length hvt W
    omega

/-! ### Section 4: Tree-parent closure, greedy hitting set `I`, 3-coloring `I₂`, and `I_small` -/

end

end Papers.arxiv_2007_08123
