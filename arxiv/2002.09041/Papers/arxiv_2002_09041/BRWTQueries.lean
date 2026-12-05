module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Quijada-Fuentes, Miguel R. Penabad,
   Susana Ladra, Gilberto Gutiérrez, "Compressed Data Structures for Binary Relations in
   Practice", arXiv:2002.09041, https://arxiv.org/abs/2002.09041, DOI:
   https://doi.org/10.1109/ACCESS.2020.2970983. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2002_09041.Defs

import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Positivity

/-!
# BRWT Canonicality, Level-Order Node Characterization, and Neighborhood Queries

This module proves the structural properties of the Binary Relation Wavelet Tree (BRWT) from
Section 2.2 (`main.tex:166-196`) and formalizes all four compressed neighborhood query algorithms
mentioned in Sections 1 and 4 (`main.tex:72-80, 121-124, 821-826`):

## Main definitions

- `nodeActive`, `nodeLeftBit`, `nodeRightBit`: global row-block predicates characterizing the exact
  bitmaps stored at depth `ℓ` and horizontal offset `j` in `buildBRWT M`.
- `levelWidth`: total bitmap width at level `ℓ`.
- `brwtIsRelatedSteps`: node-visit count of `brwtIsRelated` (early-termination analysis).
- `brwtSuccessors`, `brwtPredecessors`, `brwtRangeNeighborhood`: compressed neighborhood query
  algorithms operating directly on `BRWTTree` via `rank1` and `select1`.

## Main results

- `buildBRWT_isValid`, `brwtIsRelated_buildBRWT`, `buildBRWT_decodeBRWT`: canonical round-trip
  bijection between `2^(d+1) × n` Boolean matrices and valid height-`d` BRWTs.
- `levelNodes_buildBRWT_getElem`: exact characterization of every `(bl, br)` node bitmap at every
  level `ℓ ≤ d` of `buildBRWT M`.
- `levelWidth_buildBRWT_le`, `levelWidth_one_of_isValid`, and `exists_levelWidth_gt_width`:
  level-width bounds, depth-1 exact formula, and witness using the paper's Figure 1 root
  (`main.tex:188-190, 234-235`).
- `mem_brwtSuccessors_iff`, `mem_brwtPredecessors_iff`, `mem_brwtRangeNeighborhood_iff`, and
  `brwtIsRelatedSteps_eq_of_true`: exact correctness of all four compressed BRWT neighborhood
  queries and the leaf-depth property of `isRelated-True` (`main.tex:823-826`).
-/

public section

namespace Papers.arxiv_2002_09041

/-! ### Canonicality and Round-Trip Bijection of `BRWTTree` -/

/-- If every column of `M` contains at least one `true` entry, `buildBRWT M` satisfies the
non-root BRWT invariant. -/
theorem buildBRWT_isValidNonRoot : ∀ {d n : ℕ} (M : BinMatrix (2 ^ (d + 1)) n),
    (∀ j : Fin n, BinMatrix.colHasOne M j = true) → (buildBRWT M).IsValidNonRoot
  | 0, n, M, hcol => by
    rw [buildBRWT_zero, BRWTTree.isValidNonRoot_leaf_iff]
    refine ⟨by simp, ?_⟩
    intro j h1 h2
    have hj : j < n := by simpa using h1
    simp only [List.getElem_ofFn]
    have hc := (BinMatrix.colHasOne_eq_true_iff M ⟨j, hj⟩).mp (hcol ⟨j, hj⟩)
    rcases hc with ⟨i, hi⟩
    have hi2 : i.1 = 0 ∨ i.1 = 1 := by omega
    rcases hi2 with h0 | h1'
    · have : i = ⟨0, by decide⟩ := Fin.ext h0
      subst this
      exact Bool.or_eq_true_iff.mpr (Or.inl hi)
    · have : i = ⟨1, by decide⟩ := Fin.ext h1'
      subst this
      exact Bool.or_eq_true_iff.mpr (Or.inr hi)
  | d + 1, n, M, hcol => by
    rw [buildBRWT_succ, BRWTTree.isValidNonRoot_node_iff]
    set bl := List.ofFn fun j : Fin n ↦ BinMatrix.colHasOne (BinMatrix.topHalf M) j
    set br := List.ofFn fun j : Fin n ↦ BinMatrix.colHasOne (BinMatrix.botHalf M) j
    have hleft_col : ∀ k : Fin (bl.count true),
        BinMatrix.colHasOne (restrictCols bl List.length_ofFn (BinMatrix.topHalf M)) k = true := by
      intro k
      have hk : k.1 < (activeCols bl).length := by rw [length_activeCols]; exact k.2
      have hspec := activeCols_getElem_spec bl hk
      have hlt : (activeCols bl)[k.1] < n := by
        simpa [bl] using hspec.1
      have htrue :
          BinMatrix.colHasOne (BinMatrix.topHalf M) ⟨(activeCols bl)[k.1], hlt⟩ = true := by
        simpa [bl] using hspec.2
      rw [BinMatrix.colHasOne_eq_true_iff] at htrue ⊢
      rcases htrue with ⟨i, hi⟩
      exact ⟨i, by simpa [restrictCols_apply] using hi⟩
    have hright_col : ∀ k : Fin (br.count true),
        BinMatrix.colHasOne (restrictCols br List.length_ofFn (BinMatrix.botHalf M)) k = true := by
      intro k
      have hk : k.1 < (activeCols br).length := by rw [length_activeCols]; exact k.2
      have hspec := activeCols_getElem_spec br hk
      have hlt : (activeCols br)[k.1] < n := by
        simpa [br] using hspec.1
      have htrue :
          BinMatrix.colHasOne (BinMatrix.botHalf M) ⟨(activeCols br)[k.1], hlt⟩ = true := by
        simpa [br] using hspec.2
      rw [BinMatrix.colHasOne_eq_true_iff] at htrue ⊢
      rcases htrue with ⟨i, hi⟩
      exact ⟨i, by simpa [restrictCols_apply] using hi⟩
    refine ⟨by simp, ?_, by simp, by simp,
      buildBRWT_isValidNonRoot _ hleft_col, buildBRWT_isValidNonRoot _ hright_col⟩
    intro j h1 h2
    have hj : j < n := by simpa [bl] using h1
    simp only [List.getElem_ofFn]
    rw [← BinMatrix.colHasOne_halves]
    exact hcol ⟨j, hj⟩

/-- `buildBRWT M` always produces a valid root BRWT. -/
theorem buildBRWT_isValid : ∀ {d n : ℕ} (M : BinMatrix (2 ^ (d + 1)) n),
    (buildBRWT M).IsValid
  | 0, _, M => by
    rw [buildBRWT_zero, BRWTTree.isValid_leaf_iff]
    simp
  | d + 1, n, M => by
    rw [buildBRWT_succ, BRWTTree.isValid_node_iff]
    set bl := List.ofFn fun j : Fin n ↦ BinMatrix.colHasOne (BinMatrix.topHalf M) j
    set br := List.ofFn fun j : Fin n ↦ BinMatrix.colHasOne (BinMatrix.botHalf M) j
    have hleft_col : ∀ k : Fin (bl.count true),
        BinMatrix.colHasOne (restrictCols bl List.length_ofFn (BinMatrix.topHalf M)) k = true := by
      intro k
      have hk : k.1 < (activeCols bl).length := by rw [length_activeCols]; exact k.2
      have hspec := activeCols_getElem_spec bl hk
      have hlt : (activeCols bl)[k.1] < n := by simpa [bl] using hspec.1
      have htrue :
          BinMatrix.colHasOne (BinMatrix.topHalf M) ⟨(activeCols bl)[k.1], hlt⟩ = true := by
        simpa [bl] using hspec.2
      rw [BinMatrix.colHasOne_eq_true_iff] at htrue ⊢
      rcases htrue with ⟨i, hi⟩
      exact ⟨i, by simpa [restrictCols_apply] using hi⟩
    have hright_col : ∀ k : Fin (br.count true),
        BinMatrix.colHasOne (restrictCols br List.length_ofFn (BinMatrix.botHalf M)) k = true := by
      intro k
      have hk : k.1 < (activeCols br).length := by rw [length_activeCols]; exact k.2
      have hspec := activeCols_getElem_spec br hk
      have hlt : (activeCols br)[k.1] < n := by simpa [br] using hspec.1
      have htrue :
          BinMatrix.colHasOne (BinMatrix.botHalf M) ⟨(activeCols br)[k.1], hlt⟩ = true := by
        simpa [br] using hspec.2
      rw [BinMatrix.colHasOne_eq_true_iff] at htrue ⊢
      rcases htrue with ⟨i, hi⟩
      exact ⟨i, by simpa [restrictCols_apply] using hi⟩
    exact ⟨by simp, by simp, by simp,
      buildBRWT_isValidNonRoot _ hleft_col, buildBRWT_isValidNonRoot _ hright_col⟩

/-- `brwtIsRelated` on `buildBRWT M` agrees exactly with matrix entry `M r c`. -/
theorem brwtIsRelated_buildBRWT : ∀ {d n : ℕ} (M : BinMatrix (2 ^ (d + 1)) n)
    (r : Fin (2 ^ (d + 1))) (c : Fin n),
    brwtIsRelated (buildBRWT M) r c.1 = M r c
  | 0, n, M, r, c => by
    rw [buildBRWT_zero, brwtIsRelated_leaf]
    have hr : r.1 = 0 ∨ r.1 = 1 := by omega
    rcases hr with h0 | h1
    · have : r = ⟨0, by decide⟩ := Fin.ext h0
      subst this
      simp [List.getD_eq_getElem?_getD, c.2]
    · have : r = ⟨1, by decide⟩ := Fin.ext h1
      subst this
      simp [List.getD_eq_getElem?_getD, c.2]
  | d + 1, n, M, r, c => by
    rw [buildBRWT_succ]
    set bl := List.ofFn fun j : Fin n ↦ BinMatrix.colHasOne (BinMatrix.topHalf M) j
    set br := List.ofFn fun j : Fin n ↦ BinMatrix.colHasOne (BinMatrix.botHalf M) j
    by_cases hr : r.1 < 2 ^ (d + 1)
    · rw [brwtIsRelated_node_top _ _ _ _ r hr c.1]
      have hbl_len : bl.length = n := List.length_ofFn
      have hget : bl.getD c.1 false = BinMatrix.colHasOne (BinMatrix.topHalf M) c := by
        simp [bl, List.getD_eq_getElem?_getD, c.2]
      rw [hget]
      cases hhas : BinMatrix.colHasOne (BinMatrix.topHalf M) c with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hall := (BinMatrix.colHasOne_eq_false_iff (BinMatrix.topHalf M) c).mp hhas
        have htop := hall ⟨r.1, hr⟩
        simpa [BinMatrix.topHalf_apply] using htop.symm
      | true =>
        simp only [↓reduceIte]
        have hblc : bl[c.1]'(hbl_len.symm ▸ c.2) = true := by
          simpa [bl] using hhas
        have hlt := rank1_lt_count_of_getElem bl (hbl_len.symm ▸ c.2) hblc
        have ih := brwtIsRelated_buildBRWT (restrictCols bl hbl_len (BinMatrix.topHalf M))
          ⟨r.1, hr⟩ ⟨rank1 bl c.1, hlt⟩
        rw [ih, restrictCols_rank1 bl hbl_len (BinMatrix.topHalf M) ⟨r.1, hr⟩ c hblc]
        rfl
    · rw [brwtIsRelated_node_bot _ _ _ _ r hr c.1]
      have hbr_len : br.length = n := List.length_ofFn
      have hget : br.getD c.1 false = BinMatrix.colHasOne (BinMatrix.botHalf M) c := by
        simp [br, List.getD_eq_getElem?_getD, c.2]
      rw [hget]
      have hpow : 2 ^ (d + 2) = 2 ^ (d + 1) * 2 := Nat.pow_succ 2 (d + 1)
      set r' : Fin (2 ^ (d + 1)) := ⟨r.1 - 2 ^ (d + 1), by have := r.2; omega⟩
      cases hhas : BinMatrix.colHasOne (BinMatrix.botHalf M) c with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hall := (BinMatrix.colHasOne_eq_false_iff (BinMatrix.botHalf M) c).mp hhas
        have hbot := hall r'
        simp only [BinMatrix.botHalf_apply, r'] at hbot
        have hreq : (⟨2 ^ (d + 1) + (r.1 - 2 ^ (d + 1)), by omega⟩ : Fin (2 ^ (d + 2))) = r := by
          ext; dsimp only; omega
        rw [hreq] at hbot
        exact hbot.symm
      | true =>
        simp only [↓reduceIte]
        have hbrc : br[c.1]'(hbr_len.symm ▸ c.2) = true := by
          simpa [br] using hhas
        have hlt := rank1_lt_count_of_getElem br (hbr_len.symm ▸ c.2) hbrc
        have ih := brwtIsRelated_buildBRWT (restrictCols br hbr_len (BinMatrix.botHalf M))
          r' ⟨rank1 br c.1, hlt⟩
        rw [ih, restrictCols_rank1 br hbr_len (BinMatrix.botHalf M) r' c hbrc]
        simp only [BinMatrix.botHalf_apply, r']
        congr 1
        ext
        dsimp only
        omega

/-- Decoding `buildBRWT M` recovers every matrix entry `M r c`. -/
theorem decodeBRWT_buildBRWT {d n : ℕ} (M : BinMatrix (2 ^ (d + 1)) n)
    (r : Fin (2 ^ (d + 1))) (c : Fin n) :
    decodeBRWT (buildBRWT M) r ⟨c.1, by rw [buildBRWT_width]; exact c.2⟩ = M r c := by
  rw [decodeBRWT_apply]
  exact brwtIsRelated_buildBRWT M r c

/-- In any valid non-root BRWT, every column `c < t.width` has at least one `true` entry. -/
theorem exists_row_brwtIsRelated_of_isValidNonRoot : ∀ {d : ℕ} {t : BRWTTree d},
    t.IsValidNonRoot → ∀ {c : ℕ}, c < t.width → ∃ r : Fin (2 ^ (d + 1)), brwtIsRelated t r c = true
  | 0, .leaf bl br, hvalid, c, hc => by
    rw [BRWTTree.isValidNonRoot_leaf_iff] at hvalid
    have hc' : c < bl.length := hc
    have hbr : c < br.length := hvalid.1 ▸ hc'
    have hor := hvalid.2 c hc' hbr
    rcases Bool.or_eq_true_iff.mp hor with h1 | h2
    · exact ⟨⟨0, by decide⟩, by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc', h1]⟩
    · exact ⟨⟨1, by decide⟩, by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbr, h2]⟩
  | d + 1, .node bl br left right, hvalid, c, hc => by
    rw [BRWTTree.isValidNonRoot_node_iff] at hvalid
    rcases hvalid with ⟨hlen, hor_all, hlw, hrw, hlv, hrv⟩
    have hc' : c < bl.length := hc
    have hbr : c < br.length := hlen ▸ hc'
    have hor := hor_all c hc' hbr
    rcases Bool.or_eq_true_iff.mp hor with h1 | h2
    · have hlt : rank1 bl c < left.width := hlw.symm ▸ rank1_lt_count_of_getElem bl hc' h1
      rcases exists_row_brwtIsRelated_of_isValidNonRoot hlv hlt with ⟨r, hr⟩
      have hr2 : r.1 < 2 ^ (d + 2) :=
        lt_of_lt_of_le r.2 (Nat.pow_le_pow_right (by omega) (by omega))
      refine ⟨⟨r.1, hr2⟩, ?_⟩
      rw [brwtIsRelated_node_top _ _ _ _ _ r.2 c]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc', h1, hr]
    · have hlt : rank1 br c < right.width := hrw.symm ▸ rank1_lt_count_of_getElem br hbr h2
      rcases exists_row_brwtIsRelated_of_isValidNonRoot hrv hlt with ⟨r, hr⟩
      have hpow : 2 ^ (d + 2) = 2 ^ (d + 1) * 2 := Nat.pow_succ 2 (d + 1)
      have hr2 : 2 ^ (d + 1) + r.1 < 2 ^ (d + 2) := by have := r.2; omega
      refine ⟨⟨2 ^ (d + 1) + r.1, hr2⟩, ?_⟩
      rw [brwtIsRelated_node_bot _ _ _ _ _ (by dsimp only; omega) c]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbr, h2, hr]

/-- Canonical uniqueness: rebuilding a valid BRWT from its decoded matrix yields the exact same
`BRWTTree`. -/
theorem buildBRWT_decodeBRWT : ∀ {d : ℕ} {t : BRWTTree d},
    t.IsValid → buildBRWT (decodeBRWT t) = t
  | 0, .leaf bl br, hvalid => by
    rw [BRWTTree.isValid_leaf_iff] at hvalid
    rw [buildBRWT_zero]
    congr 1
    · apply List.ext_getElem (by simp)
      intro i hi1 hi2
      simp [List.getD_eq_getElem?_getD]
    · apply List.ext_getElem (by simp [hvalid])
      intro i hi1 hi2
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
  | d + 1, .node bl br left right, hvalid => by
    rw [BRWTTree.isValid_node_iff] at hvalid
    rcases hvalid with ⟨hlen, hlw, hrw, hlv, hrv⟩
    rw [buildBRWT_succ]
    have hbl_eq : (List.ofFn fun j : Fin (BRWTTree.node bl br left right).width ↦
        BinMatrix.colHasOne (BinMatrix.topHalf (decodeBRWT (BRWTTree.node bl br left right))) j) =
        bl := by
      apply List.ext_getElem (by simp)
      intro j hj1 hj2
      simp only [List.getElem_ofFn]
      apply Bool.eq_iff_iff.mpr
      rw [BinMatrix.colHasOne_eq_true_iff]
      constructor
      · rintro ⟨i, hi⟩
        simp only [BinMatrix.topHalf_apply, decodeBRWT_apply] at hi
        rw [brwtIsRelated_node_top _ _ _ _ _ i.2 j] at hi
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2] at hi
        cases hbj : bl[j] with
        | false => simp [hbj] at hi
        | true => rfl
      · intro hbj
        have hlt : rank1 bl j < left.width := hlw.symm ▸ rank1_lt_count_of_getElem bl hj2 hbj
        rcases exists_row_brwtIsRelated_of_isValidNonRoot hlv hlt with ⟨i, hi⟩
        refine ⟨i, ?_⟩
        simp only [BinMatrix.topHalf_apply, decodeBRWT_apply]
        rw [brwtIsRelated_node_top _ _ _ _ _ i.2 j]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2, hbj, hi]
    have hbr_eq : (List.ofFn fun j : Fin (BRWTTree.node bl br left right).width ↦
        BinMatrix.colHasOne (BinMatrix.botHalf (decodeBRWT (BRWTTree.node bl br left right))) j) =
        br := by
      apply List.ext_getElem (by simp [hlen])
      intro j hj1 hj2
      simp only [List.getElem_ofFn]
      apply Bool.eq_iff_iff.mpr
      rw [BinMatrix.colHasOne_eq_true_iff]
      constructor
      · rintro ⟨i, hi⟩
        simp only [BinMatrix.botHalf_apply, decodeBRWT_apply] at hi
        rw [brwtIsRelated_node_bot _ _ _ _ _ (by dsimp only; omega) j] at hi
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2] at hi
        cases hbj : br[j] with
        | false => simp [hbj] at hi
        | true => rfl
      · intro hbj
        have hlt : rank1 br j < right.width := hrw.symm ▸ rank1_lt_count_of_getElem br hj2 hbj
        rcases exists_row_brwtIsRelated_of_isValidNonRoot hrv hlt with ⟨i, hi⟩
        refine ⟨i, ?_⟩
        simp only [BinMatrix.botHalf_apply, decodeBRWT_apply]
        rw [brwtIsRelated_node_bot _ _ _ _ _ (by dsimp only; omega) j]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2, hbj, hi]
    set bl' := List.ofFn fun j : Fin (BRWTTree.node bl br left right).width ↦
      BinMatrix.colHasOne (BinMatrix.topHalf (decodeBRWT (BRWTTree.node bl br left right))) j
    set br' := List.ofFn fun j : Fin (BRWTTree.node bl br left right).width ↦
      BinMatrix.colHasOne (BinMatrix.botHalf (decodeBRWT (BRWTTree.node bl br left right))) j
    have hleft_eq : buildBRWT (restrictCols bl' List.length_ofFn
        (BinMatrix.topHalf (decodeBRWT (BRWTTree.node bl br left right)))) = left := by
      have hlen' : bl'.count true = left.width := by rw [hbl_eq, hlw]
      have hmat : ∀ (i : Fin (2 ^ (d + 1))) (k : Fin (bl'.count true)),
          restrictCols bl' List.length_ofFn
            (BinMatrix.topHalf (decodeBRWT (BRWTTree.node bl br left right))) i k =
          decodeBRWT left i ⟨k.1, hlen' ▸ k.2⟩ := by
        intro i k
        rw [restrictCols_apply, BinMatrix.topHalf_apply, decodeBRWT_apply, decodeBRWT_apply]
        rw [brwtIsRelated_node_top _ _ _ _ _ i.2]
        have hk : k.1 < (activeCols bl').length := by rw [length_activeCols]; exact k.2
        have hspec := activeCols_getElem_spec bl' hk
        have hact_eq : (activeCols bl')[k.1] = (activeCols bl)[k.1]'(by
            rw [← hbl_eq]; exact hk) := by
          simp [hbl_eq]
        have hbl_lt : (activeCols bl)[k.1]'(by rw [← hbl_eq]; exact hk) < bl.length := by
          simpa [hbl_eq] using hspec.1
        have hbl_true : bl[(activeCols bl)[k.1]'(by rw [← hbl_eq]; exact hk)] = true := by
          simpa [hbl_eq] using hspec.2
        have hrank : rank1 bl ((activeCols bl)[k.1]'(by rw [← hbl_eq]; exact hk)) = k.1 :=
          rank1_select1 bl (activeCols_getElem_eq_select1 bl (by rw [← hbl_eq]; exact hk))
        simp [hact_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbl_lt, hbl_true, hrank]
      have hcast : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (M₁ : BinMatrix (2 ^ (d + 1)) m₁)
          (M₂ : BinMatrix (2 ^ (d + 1)) m₂),
          (∀ i k, M₁ i k = M₂ i ⟨k.1, h ▸ k.2⟩) → buildBRWT M₁ = buildBRWT M₂ := by
        intro m₁ m₂ h M₁ M₂ hm
        subst h
        congr 1
        ext i k
        exact hm i k
      rw [hcast hlen' _ (decodeBRWT left) hmat]
      exact buildBRWT_decodeBRWT hlv.toIsValid
    have hright_eq : buildBRWT (restrictCols br' List.length_ofFn
        (BinMatrix.botHalf (decodeBRWT (BRWTTree.node bl br left right)))) = right := by
      have hlen' : br'.count true = right.width := by rw [hbr_eq, hrw]
      have hmat : ∀ (i : Fin (2 ^ (d + 1))) (k : Fin (br'.count true)),
          restrictCols br' List.length_ofFn
            (BinMatrix.botHalf (decodeBRWT (BRWTTree.node bl br left right))) i k =
          decodeBRWT right i ⟨k.1, hlen' ▸ k.2⟩ := by
        intro i k
        rw [restrictCols_apply, BinMatrix.botHalf_apply, decodeBRWT_apply, decodeBRWT_apply]
        rw [brwtIsRelated_node_bot _ _ _ _ _ (by dsimp only; omega)]
        have hk : k.1 < (activeCols br').length := by rw [length_activeCols]; exact k.2
        have hspec := activeCols_getElem_spec br' hk
        have hact_eq : (activeCols br')[k.1] = (activeCols br)[k.1]'(by
            rw [← hbr_eq]; exact hk) := by
          simp [hbr_eq]
        have hbr_lt : (activeCols br)[k.1]'(by rw [← hbr_eq]; exact hk) < br.length := by
          simpa [hbr_eq] using hspec.1
        have hbr_true : br[(activeCols br)[k.1]'(by rw [← hbr_eq]; exact hk)] = true := by
          simpa [hbr_eq] using hspec.2
        have hrank : rank1 br ((activeCols br)[k.1]'(by rw [← hbr_eq]; exact hk)) = k.1 :=
          rank1_select1 br (activeCols_getElem_eq_select1 br (by rw [← hbr_eq]; exact hk))
        simp [hact_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbr_lt, hbr_true,
          hrank]
      have hcast : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (M₁ : BinMatrix (2 ^ (d + 1)) m₁)
          (M₂ : BinMatrix (2 ^ (d + 1)) m₂),
          (∀ i k, M₁ i k = M₂ i ⟨k.1, h ▸ k.2⟩) → buildBRWT M₁ = buildBRWT M₂ := by
        intro m₁ m₂ h M₁ M₂ hm
        subst h
        congr 1
        ext i k
        exact hm i k
      rw [hcast hlen' _ (decodeBRWT right) hmat]
      exact buildBRWT_decodeBRWT hrv.toIsValid
    dsimp only
    congr 1

/-! ### Global Row-Block Characterization of Every Node in `buildBRWT M` -/

/-- Whether column `c` appears in the node at depth `ℓ` and horizontal offset `j` of `buildBRWT M`.
At the root (`ℓ = 0`), every column is active; at depth `ℓ > 0`, column `c` is active iff `M` has
at least one `1` in row block `r / 2^(d - ℓ + 1) = j`. -/
def nodeActive {d n : ℕ} (M : BinMatrix (2 ^ (d + 1)) n) (ℓ j : ℕ) (c : Fin n) : Bool :=
  if ℓ = 0 then true
  else (List.finRange (2 ^ (d + 1))).any fun r ↦ decide (r.1 / 2 ^ (d - ℓ + 1) = j) && M r c

/-- The `b_l` bit of column `c` at node `(ℓ, j)`: whether `M` has a `1` in the top half of row
block `(ℓ, j)`, i.e., `r / 2^(d - ℓ) = 2 * j`. -/
def nodeLeftBit {d n : ℕ} (M : BinMatrix (2 ^ (d + 1)) n) (ℓ j : ℕ) (c : Fin n) : Bool :=
  (List.finRange (2 ^ (d + 1))).any fun r ↦ decide (r.1 / 2 ^ (d - ℓ) = 2 * j) && M r c

/-- The `b_r` bit of column `c` at node `(ℓ, j)`: whether `M` has a `1` in the bottom half of row
block `(ℓ, j)`, i.e., `r / 2^(d - ℓ) = 2 * j + 1`. -/
def nodeRightBit {d n : ℕ} (M : BinMatrix (2 ^ (d + 1)) n) (ℓ j : ℕ) (c : Fin n) : Bool :=
  (List.finRange (2 ^ (d + 1))).any fun r ↦ decide (r.1 / 2 ^ (d - ℓ) = 2 * j + 1) && M r c

/-- At root (`ℓ = 0`), every column is active. -/
@[simp] theorem nodeActive_zero {d n : ℕ} (M : BinMatrix (2 ^ (d + 1)) n) (j : ℕ) (c : Fin n) :
    nodeActive M 0 j c = true := by
  simp [nodeActive]

/-- Characterization of `nodeActive` at non-root depth `ℓ + 1`. -/
theorem nodeActive_succ_eq_true_iff {d n : ℕ} (M : BinMatrix (2 ^ (d + 1)) n)
    (ℓ j : ℕ) (c : Fin n) :
    nodeActive M (ℓ + 1) j c = true ↔
      ∃ r : Fin (2 ^ (d + 1)), r.1 / 2 ^ (d - (ℓ + 1) + 1) = j ∧ M r c = true := by
  simp [nodeActive]

/-- Characterization of `nodeLeftBit`. -/
theorem nodeLeftBit_eq_true_iff {d n : ℕ} (M : BinMatrix (2 ^ (d + 1)) n)
    (ℓ j : ℕ) (c : Fin n) :
    nodeLeftBit M ℓ j c = true ↔
      ∃ r : Fin (2 ^ (d + 1)), r.1 / 2 ^ (d - ℓ) = 2 * j ∧ M r c = true := by
  simp [nodeLeftBit]

/-- Characterization of `nodeRightBit`. -/
theorem nodeRightBit_eq_true_iff {d n : ℕ} (M : BinMatrix (2 ^ (d + 1)) n)
    (ℓ j : ℕ) (c : Fin n) :
    nodeRightBit M ℓ j c = true ↔
      ∃ r : Fin (2 ^ (d + 1)), r.1 / 2 ^ (d - ℓ) = 2 * j + 1 ∧ M r c = true := by
  simp [nodeRightBit]

/-- For an internal node `(ℓ, j)` (`ℓ < d`), `nodeLeftBit` equals `nodeActive` of the left child
`(ℓ + 1, 2 * j)`. -/
theorem nodeLeftBit_eq_nodeActive_left {d n : ℕ} (M : BinMatrix (2 ^ (d + 1)) n)
    {ℓ : ℕ} (hℓ : ℓ < d) (j : ℕ) (c : Fin n) :
    nodeLeftBit M ℓ j c = nodeActive M (ℓ + 1) (2 * j) c := by
  apply Bool.eq_iff_iff.mpr
  rw [nodeLeftBit_eq_true_iff, nodeActive_succ_eq_true_iff]
  have heq : d - (ℓ + 1) + 1 = d - ℓ := by omega
  simp [heq]

/-- For an internal node `(ℓ, j)` (`ℓ < d`), `nodeRightBit` equals `nodeActive` of the right child
`(ℓ + 1, 2 * j + 1)`. -/
theorem nodeRightBit_eq_nodeActive_right {d n : ℕ} (M : BinMatrix (2 ^ (d + 1)) n)
    {ℓ : ℕ} (hℓ : ℓ < d) (j : ℕ) (c : Fin n) :
    nodeRightBit M ℓ j c = nodeActive M (ℓ + 1) (2 * j + 1) c := by
  apply Bool.eq_iff_iff.mpr
  rw [nodeRightBit_eq_true_iff, nodeActive_succ_eq_true_iff]
  have heq : d - (ℓ + 1) + 1 = d - ℓ := by omega
  simp [heq]

/-- For any non-root node `(ℓ + 1, j)`, column `c` is active iff either its `b_l` or `b_r` bit is
`true`. -/
theorem nodeActive_succ_eq_or {d n : ℕ} (M : BinMatrix (2 ^ (d + 1)) n)
    (ℓ j : ℕ) (c : Fin n) :
    nodeActive M (ℓ + 1) j c = (nodeLeftBit M (ℓ + 1) j c || nodeRightBit M (ℓ + 1) j c) := by
  apply Bool.eq_iff_iff.mpr
  rw [nodeActive_succ_eq_true_iff, Bool.or_eq_true, nodeLeftBit_eq_true_iff,
    nodeRightBit_eq_true_iff]
  have hpow : 2 ^ (d - (ℓ + 1) + 1) = 2 ^ (d - (ℓ + 1)) * 2 := Nat.pow_succ 2 (d - (ℓ + 1))
  constructor
  · rintro ⟨r, hdiv, hr⟩
    rw [hpow, ← Nat.div_div_eq_div_mul] at hdiv
    set q := r.1 / 2 ^ (d - (ℓ + 1))
    have hmod : q % 2 = 0 ∨ q % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · exact Or.inl ⟨r, by omega, hr⟩
    · exact Or.inr ⟨r, by omega, hr⟩
  · rintro (⟨r, hdiv, hr⟩ | ⟨r, hdiv, hr⟩)
    · refine ⟨r, ?_, hr⟩
      rw [hpow, ← Nat.div_div_eq_div_mul, hdiv]
      omega
    · refine ⟨r, ?_, hr⟩
      rw [hpow, ← Nat.div_div_eq_div_mul, hdiv]
      omega

/-- At a leaf (`ℓ = d`), `nodeLeftBit` is `M (2 * j) c`. -/
theorem nodeLeftBit_leaf {d n : ℕ} (M : BinMatrix (2 ^ (d + 1)) n)
    {j : ℕ} (hj : j < 2 ^ d) (c : Fin n) :
    nodeLeftBit M d j c = M ⟨2 * j, by rw [Nat.pow_succ]; omega⟩ c := by
  apply Bool.eq_iff_iff.mpr
  rw [nodeLeftBit_eq_true_iff]
  constructor
  · rintro ⟨r, hdiv, hr⟩
    simp only [Nat.sub_self, pow_zero, Nat.div_one] at hdiv
    have hreq : r = ⟨2 * j, by rw [Nat.pow_succ]; omega⟩ := Fin.ext hdiv
    rw [← hreq]
    exact hr
  · intro hm
    exact ⟨⟨2 * j, by rw [Nat.pow_succ]; omega⟩, by simp, hm⟩

/-- At a leaf (`ℓ = d`), `nodeRightBit` is `M (2 * j + 1) c`. -/
theorem nodeRightBit_leaf {d n : ℕ} (M : BinMatrix (2 ^ (d + 1)) n)
    {j : ℕ} (hj : j < 2 ^ d) (c : Fin n) :
    nodeRightBit M d j c = M ⟨2 * j + 1, by rw [Nat.pow_succ]; omega⟩ c := by
  apply Bool.eq_iff_iff.mpr
  rw [nodeRightBit_eq_true_iff]
  constructor
  · rintro ⟨r, hdiv, hr⟩
    simp only [Nat.sub_self, pow_zero, Nat.div_one] at hdiv
    have hreq : r = ⟨2 * j + 1, by rw [Nat.pow_succ]; omega⟩ := Fin.ext hdiv
    rw [← hreq]
    exact hr
  · intro hm
    exact ⟨⟨2 * j + 1, by rw [Nat.pow_succ]; omega⟩, by simp, hm⟩

private theorem map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp

private theorem filter_activeCols_finRange {n : ℕ} (bs : List Bool) (hbs : bs.length = n)
    (p : Fin n → Bool) :
    ((List.finRange (bs.count true)).filter fun k ↦
      p ⟨(activeCols bs)[k.1]'(by rw [length_activeCols]; exact k.2),
         hbs ▸ (activeCols_getElem_spec bs (by rw [length_activeCols]; exact k.2)).1⟩).map
      (fun k ↦ (⟨(activeCols bs)[k.1]'(by rw [length_activeCols]; exact k.2),
        hbs ▸ (activeCols_getElem_spec bs (by rw [length_activeCols]; exact k.2)).1⟩ : Fin n)) =
    (List.finRange n).filter fun c ↦ bs.getD c.1 false && p c := by
  have hval : ((List.finRange n).filter fun c ↦ bs.getD c.1 false).map Fin.val =
      activeCols bs := by
    rw [activeCols_eq_filter_range, hbs, ← map_val_finRange n, List.filter_map]
    rfl
  have hmap_all : (List.finRange (bs.count true)).map
      (fun k ↦ (⟨(activeCols bs)[k.1]'(by rw [length_activeCols]; exact k.2),
        hbs ▸ (activeCols_getElem_spec bs (by rw [length_activeCols]; exact k.2)).1⟩ : Fin n)) =
      (List.finRange n).filter fun c ↦ bs.getD c.1 false := by
    apply List.ext_getElem
    · rw [List.length_map, List.length_finRange, ← length_activeCols bs, ← hval, List.length_map]
    · intro k hk1 hk2
      rw [List.length_map, List.length_finRange] at hk1
      simp only [List.getElem_map, List.getElem_finRange]
      have hget : (((List.finRange n).filter fun c ↦ bs.getD c.1 false)[k]).1 =
          (activeCols bs)[k]'(by rw [length_activeCols]; exact hk1) := by
        have := congrArg (fun l ↦ l[k]?) hval
        simp only [List.getElem?_map, List.getElem?_eq_getElem hk2, Option.map_some,
          List.getElem?_eq_getElem (by rw [length_activeCols]; exact hk1),
          Option.some.injEq] at this
        exact this
      exact Fin.ext hget.symm
  have hfm : ((List.finRange (bs.count true)).map
      (fun k ↦ (⟨(activeCols bs)[k.1]'(by rw [length_activeCols]; exact k.2),
        hbs ▸ (activeCols_getElem_spec bs (by rw [length_activeCols]; exact k.2)).1⟩ :
        Fin n))).filter
      p = ((List.finRange (bs.count true)).filter fun k ↦
      p ⟨(activeCols bs)[k.1]'(by rw [length_activeCols]; exact k.2),
         hbs ▸ (activeCols_getElem_spec bs (by rw [length_activeCols]; exact k.2)).1⟩).map
      (fun k ↦ (⟨(activeCols bs)[k.1]'(by rw [length_activeCols]; exact k.2),
        hbs ▸ (activeCols_getElem_spec bs (by rw [length_activeCols]; exact k.2)).1⟩ : Fin n)) :=
    List.filter_map
  rw [← hfm, hmap_all, List.filter_filter]
  congr 1
  funext c
  exact Bool.and_comm _ _

private theorem levelNodes_getElem_congr {d : ℕ} {t₁ t₂ : BRWTTree d} (ht : t₁ = t₂)
    {ℓ j : ℕ} (h1 : j < (levelNodes t₁ ℓ).length) (h2 : j < (levelNodes t₂ ℓ).length) :
    (levelNodes t₁ ℓ)[j]'h1 = (levelNodes t₂ ℓ)[j]'h2 := by
  subst ht
  rfl

/-- Exact characterization of every `(bl, br)` pair at depth `ℓ ≤ d` and offset `j < 2^ℓ` of
`buildBRWT M`. -/
theorem levelNodes_buildBRWT_getElem : ∀ {d n : ℕ} (M : BinMatrix (2 ^ (d + 1)) n)
    {ℓ : ℕ} (hℓ : ℓ ≤ d) {j : ℕ} (hj : j < 2 ^ ℓ),
    (levelNodes (buildBRWT M) ℓ)[j]'(by rw [length_levelNodes _ hℓ]; exact hj) =
      (((List.finRange n).filter (nodeActive M ℓ j)).map (nodeLeftBit M ℓ j),
       ((List.finRange n).filter (nodeActive M ℓ j)).map (nodeRightBit M ℓ j))
  | 0, n, M, 0, _, j, hj => by
    have hj0 : j = 0 := by omega
    subst hj0
    rw [levelNodes_getElem_congr (buildBRWT_zero M) _ (by simp)]
    simp only [levelNodes_zero, List.getElem_cons_zero]
    have hfilt0 : (List.finRange n).filter (nodeActive M 0 0) = List.finRange n := by
      simp [List.filter_eq_self]
    rw [hfilt0]
    ext1
    · dsimp only
      rw [BRWTTree.bl_leaf, List.ofFn_eq_map]
      apply List.map_congr_left
      intro c _
      exact (nodeLeftBit_leaf M (j := 0) (by decide) c).symm
    · dsimp only
      rw [BRWTTree.br_leaf, List.ofFn_eq_map]
      apply List.map_congr_left
      intro c _
      exact (nodeRightBit_leaf M (j := 0) (by decide) c).symm
  | 0, _, _, _ + 1, hℓ, _, _ => by omega
  | d + 1, n, M, 0, _, j, hj => by
    have hj0 : j = 0 := by omega
    subst hj0
    rw [levelNodes_getElem_congr (buildBRWT_succ M) _ (by simp)]
    simp only [levelNodes_zero, List.getElem_cons_zero]
    have hfilt0 : (List.finRange n).filter (nodeActive M 0 0) = List.finRange n := by
      simp [List.filter_eq_self]
    rw [hfilt0]
    ext1
    · dsimp only
      rw [BRWTTree.bl_node, List.ofFn_eq_map]
      apply List.map_congr_left
      intro c _
      apply Bool.eq_iff_iff.mpr
      rw [BinMatrix.colHasOne_eq_true_iff, nodeLeftBit_eq_true_iff]
      simp only [Nat.sub_zero, Nat.mul_zero]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨⟨i.1, lt_of_lt_of_le i.2 (Nat.pow_le_pow_right (by omega) (by omega))⟩,
          Nat.div_eq_of_lt i.2, hi⟩
      · rintro ⟨r, hdiv, hr⟩
        have hlt : r.1 < 2 ^ (d + 1) := by
          by_contra hge
          have : 1 ≤ r.1 / 2 ^ (d + 1) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
          omega
        exact ⟨⟨r.1, hlt⟩, hr⟩
    · dsimp only
      rw [BRWTTree.br_node, List.ofFn_eq_map]
      apply List.map_congr_left
      intro c _
      apply Bool.eq_iff_iff.mpr
      rw [BinMatrix.colHasOne_eq_true_iff, nodeRightBit_eq_true_iff]
      simp only [Nat.sub_zero, Nat.mul_zero, Nat.zero_add]
      have hpow : 2 ^ (d + 2) = 2 ^ (d + 1) * 2 := Nat.pow_succ 2 (d + 1)
      constructor
      · rintro ⟨i, hi⟩
        refine ⟨⟨2 ^ (d + 1) + i.1, by have := i.2; omega⟩, ?_, hi⟩
        have h2 : 0 < 2 ^ (d + 1) := by positivity
        rw [Nat.add_div_left _ h2, Nat.div_eq_of_lt i.2]
      · rintro ⟨r, hdiv, hr⟩
        have hge : 2 ^ (d + 1) ≤ r.1 := by
          have := (Nat.le_div_iff_mul_le (by positivity)).mp (le_of_eq hdiv.symm)
          omega
        refine ⟨⟨r.1 - 2 ^ (d + 1), by have := r.2; omega⟩, ?_⟩
        simp only [BinMatrix.botHalf_apply]
        have hreq : (⟨2 ^ (d + 1) + (r.1 - 2 ^ (d + 1)), by omega⟩ : Fin (2 ^ (d + 2))) = r := by
          ext; dsimp only; omega
        rw [hreq]
        exact hr
  | d + 1, n, M, ℓ + 1, hℓ, j, hj => by
    rw [levelNodes_getElem_congr (buildBRWT_succ M) _ (by rw [length_levelNodes _ hℓ]; exact hj)]
    dsimp only
    set bl := List.ofFn fun c : Fin n ↦ BinMatrix.colHasOne (BinMatrix.topHalf M) c
    set br := List.ofFn fun c : Fin n ↦ BinMatrix.colHasOne (BinMatrix.botHalf M) c
    have hℓ' : ℓ ≤ d := by omega
    have hpow : 2 ^ (d + 2) = 2 ^ (d + 1) * 2 := Nat.pow_succ 2 (d + 1)
    have hsub : d + 1 - (ℓ + 1) = d - ℓ := by omega
    by_cases hjlt : j < 2 ^ ℓ
    · have hlenL : (levelNodes (buildBRWT (restrictCols bl List.length_ofFn
          (BinMatrix.topHalf M))) ℓ).length = 2 ^ ℓ := length_levelNodes _ hℓ'
      simp only [levelNodes_node_succ]
      rw [List.getElem_append_left (by rw [hlenL]; exact hjlt)]
      rw [levelNodes_buildBRWT_getElem (restrictCols bl List.length_ofFn (BinMatrix.topHalf M))
        hℓ' hjlt]
      have hactL : ∀ (c : Fin n),
          (bl.getD c.1 false && nodeActive (BinMatrix.topHalf M) ℓ j c) =
          nodeActive M (ℓ + 1) j c := by
        intro c
        have hblc : bl.getD c.1 false = BinMatrix.colHasOne (BinMatrix.topHalf M) c := by
          simp [bl, List.getD_eq_getElem?_getD, c.2]
        rw [hblc]
        apply Bool.eq_iff_iff.mpr
        rw [Bool.and_eq_true, BinMatrix.colHasOne_eq_true_iff, nodeActive_succ_eq_true_iff]
        cases ℓ with
        | zero =>
          have hj0 : j = 0 := by omega
          subst hj0
          simp only [nodeActive_zero, and_true, Nat.zero_add,
            BinMatrix.topHalf_apply]
          have hsub0 : d + 1 - 1 + 1 = d + 1 := by omega
          rw [hsub0]
          constructor
          · rintro ⟨i, hi⟩
            exact ⟨_, Nat.div_eq_of_lt i.2, hi⟩
          · rintro ⟨r, hdiv, hr⟩
            have hrlt : r.1 < 2 ^ (d + 1) := by
              by_contra hge
              have : 1 ≤ r.1 / 2 ^ (d + 1) :=
                (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
              omega
            exact ⟨⟨r.1, hrlt⟩, hr⟩
        | succ ℓ' =>
          rw [nodeActive_succ_eq_true_iff]
          have hsub1 : d + 1 - (ℓ' + 1 + 1) + 1 = d - (ℓ' + 1) + 1 := by omega
          rw [hsub1]
          constructor
          · rintro ⟨_, ⟨i, hdiv, hi⟩⟩
            exact ⟨⟨i.1, lt_of_lt_of_le i.2 (Nat.pow_le_pow_right (by omega) (by omega))⟩,
              hdiv, hi⟩
          · rintro ⟨r, hdiv, hr⟩
            have hrlt : r.1 < 2 ^ (d + 1) := by
              have hprod : 2 ^ (ℓ' + 1) * 2 ^ (d - (ℓ' + 1) + 1) = 2 ^ (d + 1) := by
                rw [← Nat.pow_add]; congr 1; omega
              have hle : r.1 < (j + 1) * 2 ^ (d - (ℓ' + 1) + 1) :=
                (Nat.div_lt_iff_lt_mul (by positivity)).mp (by omega)
              have hjle : j + 1 ≤ 2 ^ (ℓ' + 1) := hjlt
              exact lt_of_lt_of_le hle (hprod ▸ Nat.mul_le_mul_right _ hjle)
            exact ⟨⟨⟨r.1, hrlt⟩, hr⟩, ⟨⟨r.1, hrlt⟩, hdiv, hr⟩⟩
      have hleftL : ∀ (c : Fin n),
          nodeLeftBit (BinMatrix.topHalf M) ℓ j c = nodeLeftBit M (ℓ + 1) j c := by
        intro c
        apply Bool.eq_iff_iff.mpr
        rw [nodeLeftBit_eq_true_iff, nodeLeftBit_eq_true_iff, hsub]
        constructor
        · rintro ⟨i, hdiv, hi⟩
          exact ⟨⟨i.1, lt_of_lt_of_le i.2 (Nat.pow_le_pow_right (by omega) (by omega))⟩, hdiv, hi⟩
        · rintro ⟨r, hdiv, hr⟩
          have hrlt : r.1 < 2 ^ (d + 1) := by
            have hprod : 2 ^ (ℓ + 1) * 2 ^ (d - ℓ) = 2 ^ (d + 1) := by
              rw [← Nat.pow_add]; congr 1; omega
            have hle : r.1 < (2 * j + 1) * 2 ^ (d - ℓ) :=
              (Nat.div_lt_iff_lt_mul (by positivity)).mp (by omega)
            have hjle : 2 * j + 1 ≤ 2 ^ (ℓ + 1) := by rw [Nat.pow_succ]; omega
            exact lt_of_lt_of_le hle (hprod ▸ Nat.mul_le_mul_right _ hjle)
          exact ⟨⟨r.1, hrlt⟩, hdiv, hr⟩
      have hrightL : ∀ (c : Fin n),
          nodeRightBit (BinMatrix.topHalf M) ℓ j c = nodeRightBit M (ℓ + 1) j c := by
        intro c
        apply Bool.eq_iff_iff.mpr
        rw [nodeRightBit_eq_true_iff, nodeRightBit_eq_true_iff, hsub]
        constructor
        · rintro ⟨i, hdiv, hi⟩
          exact ⟨⟨i.1, lt_of_lt_of_le i.2 (Nat.pow_le_pow_right (by omega) (by omega))⟩, hdiv, hi⟩
        · rintro ⟨r, hdiv, hr⟩
          have hrlt : r.1 < 2 ^ (d + 1) := by
            have hprod : 2 ^ (ℓ + 1) * 2 ^ (d - ℓ) = 2 ^ (d + 1) := by
              rw [← Nat.pow_add]; congr 1; omega
            have hle : r.1 < (2 * j + 2) * 2 ^ (d - ℓ) :=
              (Nat.div_lt_iff_lt_mul (by positivity)).mp (by omega)
            have hjle : 2 * j + 2 ≤ 2 ^ (ℓ + 1) := by rw [Nat.pow_succ]; omega
            exact lt_of_lt_of_le hle (hprod ▸ Nat.mul_le_mul_right _ hjle)
          exact ⟨⟨r.1, hrlt⟩, hdiv, hr⟩
      have hfilt := filter_activeCols_finRange bl List.length_ofFn
        (nodeActive (BinMatrix.topHalf M) ℓ j)
      have hfilt_eq : ((List.finRange n).filter fun c ↦
          bl.getD c.1 false && nodeActive (BinMatrix.topHalf M) ℓ j c) =
          (List.finRange n).filter (nodeActive M (ℓ + 1) j) := by
        congr 1; funext c; exact hactL c
      ext1
      · have h1 : ((List.finRange (bl.count true)).filter
            (nodeActive (restrictCols bl List.length_ofFn (BinMatrix.topHalf M)) ℓ j)).map
            (nodeLeftBit (restrictCols bl List.length_ofFn (BinMatrix.topHalf M)) ℓ j) =
            (((List.finRange (bl.count true)).filter fun k ↦
              nodeActive (BinMatrix.topHalf M) ℓ j
                ⟨(activeCols bl)[k.1]'(by rw [length_activeCols]; exact k.2),
                  List.length_ofFn ▸
                    (activeCols_getElem_spec bl (by rw [length_activeCols]; exact k.2)).1⟩).map
              (fun k ↦ (⟨(activeCols bl)[k.1]'(by rw [length_activeCols]; exact k.2),
                List.length_ofFn ▸
                  (activeCols_getElem_spec bl
                    (by rw [length_activeCols]; exact k.2)).1⟩ : Fin n))).map
              (nodeLeftBit (BinMatrix.topHalf M) ℓ j) := by
          rw [List.map_map]
          congr 1
          · funext k; simp only [Function.comp_apply, nodeLeftBit, restrictCols_apply]
          · congr 1; funext k; simp only [nodeActive, restrictCols_apply]
        rw [h1, hfilt, hfilt_eq]
        exact List.map_congr_left fun c _ ↦ hleftL c
      · have h2 : ((List.finRange (bl.count true)).filter
            (nodeActive (restrictCols bl List.length_ofFn (BinMatrix.topHalf M)) ℓ j)).map
            (nodeRightBit (restrictCols bl List.length_ofFn (BinMatrix.topHalf M)) ℓ j) =
            (((List.finRange (bl.count true)).filter fun k ↦
              nodeActive (BinMatrix.topHalf M) ℓ j
                ⟨(activeCols bl)[k.1]'(by rw [length_activeCols]; exact k.2),
                  List.length_ofFn ▸
                    (activeCols_getElem_spec bl (by rw [length_activeCols]; exact k.2)).1⟩).map
              (fun k ↦ (⟨(activeCols bl)[k.1]'(by rw [length_activeCols]; exact k.2),
                List.length_ofFn ▸
                  (activeCols_getElem_spec bl
                    (by rw [length_activeCols]; exact k.2)).1⟩ : Fin n))).map
              (nodeRightBit (BinMatrix.topHalf M) ℓ j) := by
          rw [List.map_map]
          congr 1
          · funext k; simp only [Function.comp_apply, nodeRightBit, restrictCols_apply]
          · congr 1; funext k; simp only [nodeActive, restrictCols_apply]
        rw [h2, hfilt, hfilt_eq]
        exact List.map_congr_left fun c _ ↦ hrightL c
    · have hj' : j - 2 ^ ℓ < 2 ^ ℓ := by rw [Nat.pow_succ] at hj; omega
      have hlenL : (levelNodes (buildBRWT (restrictCols bl List.length_ofFn
          (BinMatrix.topHalf M))) ℓ).length = 2 ^ ℓ := length_levelNodes _ hℓ'
      simp only [levelNodes_node_succ]
      rw [List.getElem_append_right (by rw [hlenL]; omega)]
      have hidx : (levelNodes (buildBRWT (restrictCols br List.length_ofFn (BinMatrix.botHalf M)))
          ℓ)[j - (levelNodes (buildBRWT (restrictCols bl List.length_ofFn
            (BinMatrix.topHalf M))) ℓ).length]'(by
            rw [length_levelNodes _ hℓ', length_levelNodes _ hℓ']; exact hj') =
          (levelNodes (buildBRWT (restrictCols br List.length_ofFn (BinMatrix.botHalf M)))
            ℓ)[j - 2 ^ ℓ]'(by rw [length_levelNodes _ hℓ']; exact hj') := by
        congr 1
        rw [hlenL]
      rw [hidx]
      rw [levelNodes_buildBRWT_getElem (restrictCols br List.length_ofFn (BinMatrix.botHalf M))
        hℓ' hj']
      have hactR : ∀ (c : Fin n),
          (br.getD c.1 false && nodeActive (BinMatrix.botHalf M) ℓ (j - 2 ^ ℓ) c) =
          nodeActive M (ℓ + 1) j c := by
        intro c
        have hbrc : br.getD c.1 false = BinMatrix.colHasOne (BinMatrix.botHalf M) c := by
          simp [br, List.getD_eq_getElem?_getD, c.2]
        rw [hbrc]
        apply Bool.eq_iff_iff.mpr
        rw [Bool.and_eq_true, BinMatrix.colHasOne_eq_true_iff, nodeActive_succ_eq_true_iff]
        cases ℓ with
        | zero =>
          have hj1 : j = 1 := by simp at hj hjlt; omega
          subst hj1
          simp only [nodeActive_zero, and_true, Nat.zero_add,
            BinMatrix.botHalf_apply]
          have hsub0 : d + 1 - 1 + 1 = d + 1 := by omega
          rw [hsub0]
          constructor
          · rintro ⟨i, hi⟩
            refine ⟨⟨2 ^ (d + 1) + i.1, by have := i.2; omega⟩, ?_, hi⟩
            rw [Nat.add_div_left _ (by positivity), Nat.div_eq_of_lt i.2]
          · rintro ⟨r, hdiv, hr⟩
            have hrge : 2 ^ (d + 1) ≤ r.1 := by
              have := (Nat.le_div_iff_mul_le (by positivity)).mp (le_of_eq hdiv.symm)
              omega
            refine ⟨⟨r.1 - 2 ^ (d + 1), by have := r.2; omega⟩, ?_⟩
            have hreq :
                (⟨2 ^ (d + 1) + (r.1 - 2 ^ (d + 1)), by omega⟩ : Fin (2 ^ (d + 2))) = r := by
              ext; dsimp only; omega
            rw [hreq]
            exact hr
        | succ ℓ' =>
          rw [nodeActive_succ_eq_true_iff]
          have hsub1 : d + 1 - (ℓ' + 1 + 1) + 1 = d - (ℓ' + 1) + 1 := by omega
          rw [hsub1]
          have hprod : 2 ^ (d - (ℓ' + 1) + 1) * 2 ^ (ℓ' + 1) = 2 ^ (d + 1) := by
            rw [← Nat.pow_add]; congr 1; omega
          constructor
          · rintro ⟨_, ⟨i, hdiv, hi⟩⟩
            refine ⟨⟨2 ^ (d + 1) + i.1, by have := i.2; omega⟩, ?_, hi⟩
            dsimp only
            rw [show 2 ^ (d + 1) + i.1 = 2 ^ (d - (ℓ' + 1) + 1) * 2 ^ (ℓ' + 1) + i.1 by
              rw [hprod], Nat.mul_add_div (by positivity), hdiv]
            omega
          · rintro ⟨r, hdiv, hr⟩
            have hrge : 2 ^ (d + 1) ≤ r.1 := by
              have hle : 2 ^ (ℓ' + 1) ≤ r.1 / 2 ^ (d - (ℓ' + 1) + 1) := by omega
              have hmul := (Nat.le_div_iff_mul_le (by positivity)).mp hle
              rw [Nat.mul_comm] at hmul
              omega
            have hreq :
                (⟨2 ^ (d + 1) + (r.1 - 2 ^ (d + 1)), by omega⟩ : Fin (2 ^ (d + 2))) = r := by
              ext; dsimp only; omega
            refine ⟨⟨⟨r.1 - 2 ^ (d + 1), by have := r.2; omega⟩, ?_⟩,
              ⟨⟨r.1 - 2 ^ (d + 1), by have := r.2; omega⟩, ?_, ?_⟩⟩
            · simp only [BinMatrix.botHalf_apply]; rw [hreq]; exact hr
            · have hadd : r.1 = 2 ^ (d - (ℓ' + 1) + 1) * 2 ^ (ℓ' + 1) + (r.1 - 2 ^ (d + 1)) := by
                omega
              rw [hadd, Nat.mul_add_div (by positivity)] at hdiv
              dsimp only
              omega
            · simp only [BinMatrix.botHalf_apply]; rw [hreq]; exact hr
      have hleftR : ∀ (c : Fin n),
          nodeLeftBit (BinMatrix.botHalf M) ℓ (j - 2 ^ ℓ) c = nodeLeftBit M (ℓ + 1) j c := by
        intro c
        apply Bool.eq_iff_iff.mpr
        rw [nodeLeftBit_eq_true_iff, nodeLeftBit_eq_true_iff, hsub]
        have hprod : 2 ^ (d - ℓ) * 2 ^ (ℓ + 1) = 2 ^ (d + 1) := by
          rw [← Nat.pow_add]; congr 1; omega
        have hpow_l : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [Nat.pow_succ]; omega
        constructor
        · rintro ⟨i, hdiv, hi⟩
          refine ⟨⟨2 ^ (d + 1) + i.1, by have := i.2; omega⟩, ?_, hi⟩
          dsimp only
          rw [show 2 ^ (d + 1) + i.1 = 2 ^ (d - ℓ) * 2 ^ (ℓ + 1) + i.1 by rw [hprod],
            Nat.mul_add_div (by positivity), hdiv]
          omega
        · rintro ⟨r, hdiv, hr⟩
          have hrge : 2 ^ (d + 1) ≤ r.1 := by
            have hle : 2 ^ (ℓ + 1) ≤ r.1 / 2 ^ (d - ℓ) := by omega
            have hmul := (Nat.le_div_iff_mul_le (by positivity)).mp hle
            rw [Nat.mul_comm] at hmul
            omega
          have hreq : (⟨2 ^ (d + 1) + (r.1 - 2 ^ (d + 1)), by omega⟩ : Fin (2 ^ (d + 2))) = r := by
            ext; dsimp only; omega
          refine ⟨⟨r.1 - 2 ^ (d + 1), by have := r.2; omega⟩, ?_, ?_⟩
          · have hadd : r.1 = 2 ^ (d - ℓ) * 2 ^ (ℓ + 1) + (r.1 - 2 ^ (d + 1)) := by omega
            rw [hadd, Nat.mul_add_div (by positivity)] at hdiv
            dsimp only
            omega
          · simp only [BinMatrix.botHalf_apply]; rw [hreq]; exact hr
      have hrightR : ∀ (c : Fin n),
          nodeRightBit (BinMatrix.botHalf M) ℓ (j - 2 ^ ℓ) c = nodeRightBit M (ℓ + 1) j c := by
        intro c
        apply Bool.eq_iff_iff.mpr
        rw [nodeRightBit_eq_true_iff, nodeRightBit_eq_true_iff, hsub]
        have hprod : 2 ^ (d - ℓ) * 2 ^ (ℓ + 1) = 2 ^ (d + 1) := by
          rw [← Nat.pow_add]; congr 1; omega
        have hpow_l : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [Nat.pow_succ]; omega
        constructor
        · rintro ⟨i, hdiv, hi⟩
          refine ⟨⟨2 ^ (d + 1) + i.1, by have := i.2; omega⟩, ?_, hi⟩
          dsimp only
          rw [show 2 ^ (d + 1) + i.1 = 2 ^ (d - ℓ) * 2 ^ (ℓ + 1) + i.1 by rw [hprod],
            Nat.mul_add_div (by positivity), hdiv]
          omega
        · rintro ⟨r, hdiv, hr⟩
          have hrge : 2 ^ (d + 1) ≤ r.1 := by
            have hle : 2 ^ (ℓ + 1) ≤ r.1 / 2 ^ (d - ℓ) := by omega
            have hmul := (Nat.le_div_iff_mul_le (by positivity)).mp hle
            rw [Nat.mul_comm] at hmul
            omega
          have hreq : (⟨2 ^ (d + 1) + (r.1 - 2 ^ (d + 1)), by omega⟩ : Fin (2 ^ (d + 2))) = r := by
            ext; dsimp only; omega
          refine ⟨⟨r.1 - 2 ^ (d + 1), by have := r.2; omega⟩, ?_, ?_⟩
          · have hadd : r.1 = 2 ^ (d - ℓ) * 2 ^ (ℓ + 1) + (r.1 - 2 ^ (d + 1)) := by omega
            rw [hadd, Nat.mul_add_div (by positivity)] at hdiv
            dsimp only
            omega
          · simp only [BinMatrix.botHalf_apply]; rw [hreq]; exact hr
      have hfilt := filter_activeCols_finRange br List.length_ofFn
        (nodeActive (BinMatrix.botHalf M) ℓ (j - 2 ^ ℓ))
      have hfilt_eq : ((List.finRange n).filter fun c ↦
          br.getD c.1 false && nodeActive (BinMatrix.botHalf M) ℓ (j - 2 ^ ℓ) c) =
          (List.finRange n).filter (nodeActive M (ℓ + 1) j) := by
        congr 1; funext c; exact hactR c
      ext1
      · have h1 : ((List.finRange (br.count true)).filter
            (nodeActive (restrictCols br List.length_ofFn (BinMatrix.botHalf M)) ℓ
              (j - 2 ^ ℓ))).map
            (nodeLeftBit (restrictCols br List.length_ofFn (BinMatrix.botHalf M)) ℓ
              (j - 2 ^ ℓ)) =
            (((List.finRange (br.count true)).filter fun k ↦
              nodeActive (BinMatrix.botHalf M) ℓ (j - 2 ^ ℓ)
                ⟨(activeCols br)[k.1]'(by rw [length_activeCols]; exact k.2),
                  List.length_ofFn ▸
                    (activeCols_getElem_spec br (by rw [length_activeCols]; exact k.2)).1⟩).map
              (fun k ↦ (⟨(activeCols br)[k.1]'(by rw [length_activeCols]; exact k.2),
                List.length_ofFn ▸
                  (activeCols_getElem_spec br
                    (by rw [length_activeCols]; exact k.2)).1⟩ : Fin n))).map
              (nodeLeftBit (BinMatrix.botHalf M) ℓ (j - 2 ^ ℓ)) := by
          rw [List.map_map]
          congr 1
          · funext k; simp only [Function.comp_apply, nodeLeftBit, restrictCols_apply]
          · congr 1; funext k; simp only [nodeActive, restrictCols_apply]
        rw [h1, hfilt, hfilt_eq]
        exact List.map_congr_left fun c _ ↦ hleftR c
      · have h2 : ((List.finRange (br.count true)).filter
            (nodeActive (restrictCols br List.length_ofFn (BinMatrix.botHalf M)) ℓ
              (j - 2 ^ ℓ))).map
            (nodeRightBit (restrictCols br List.length_ofFn (BinMatrix.botHalf M)) ℓ
              (j - 2 ^ ℓ)) =
            (((List.finRange (br.count true)).filter fun k ↦
              nodeActive (BinMatrix.botHalf M) ℓ (j - 2 ^ ℓ)
                ⟨(activeCols br)[k.1]'(by rw [length_activeCols]; exact k.2),
                  List.length_ofFn ▸
                    (activeCols_getElem_spec br (by rw [length_activeCols]; exact k.2)).1⟩).map
              (fun k ↦ (⟨(activeCols br)[k.1]'(by rw [length_activeCols]; exact k.2),
                List.length_ofFn ▸
                  (activeCols_getElem_spec br
                    (by rw [length_activeCols]; exact k.2)).1⟩ : Fin n))).map
              (nodeRightBit (BinMatrix.botHalf M) ℓ (j - 2 ^ ℓ)) := by
          rw [List.map_map]
          congr 1
          · funext k; simp only [Function.comp_apply, nodeRightBit, restrictCols_apply]
          · congr 1; funext k; simp only [nodeActive, restrictCols_apply]
        rw [h2, hfilt, hfilt_eq]
        exact List.map_congr_left fun c _ ↦ hrightR c

/-! ### Level Width Properties (`main.tex:188-190, 234-235`) -/

/-- Total number of column entries summed across all nodes at depth `ℓ` of a `BRWTTree`. -/
def levelWidth {d : ℕ} (t : BRWTTree d) (ℓ : ℕ) : ℕ :=
  ((levelNodes t ℓ).map fun p ↦ p.1.length).sum

/-- At depth `0`, `levelWidth` equals `t.width`. -/
@[simp] theorem levelWidth_zero {d : ℕ} (t : BRWTTree d) :
    levelWidth t 0 = t.width := by
  cases t <;> simp [levelWidth]

/-- For any valid non-leaf BRWT, `levelWidth t 1` equals the sum of the `1`-counts of `t.bl`
and `t.br` (`main.tex:186-190`). -/
theorem levelWidth_one_of_isValid {d : ℕ} {t : BRWTTree (d + 1)} (ht : t.IsValid) :
    levelWidth t 1 = t.bl.count true + t.br.count true := by
  cases t with
  | node bl br left right =>
    rcases (BRWTTree.isValid_node_iff bl br left right).mp ht with ⟨_, hbl, hbr, _, _⟩
    simp only [levelWidth, levelNodes_node_succ, List.map_append, List.sum_append,
      levelNodes_zero, List.map_singleton, List.sum_singleton]
    exact congrArg₂ (· + ·) hbl hbr

/-- At any depth `ℓ ≤ d`, the total width across all `2^ℓ` nodes is at most `2^ℓ * n`. -/
theorem levelWidth_buildBRWT_le {d n : ℕ} (M : BinMatrix (2 ^ (d + 1)) n)
    {ℓ : ℕ} (hℓ : ℓ ≤ d) : levelWidth (buildBRWT M) ℓ ≤ 2 ^ ℓ * n := by
  unfold levelWidth
  have hlen : (levelNodes (buildBRWT M) ℓ).length = 2 ^ ℓ := length_levelNodes _ hℓ
  have hbound : ∀ p ∈ levelNodes (buildBRWT M) ℓ, p.1.length ≤ n := by
    intro p hp
    rcases List.mem_iff_getElem.mp hp with ⟨j, hj, rfl⟩
    have hj' : j < 2 ^ ℓ := hlen ▸ hj
    rw [levelNodes_buildBRWT_getElem M hℓ hj']
    calc (((List.finRange n).filter (nodeActive M ℓ j)).map (nodeLeftBit M ℓ j)).length
        = ((List.finRange n).filter (nodeActive M ℓ j)).length := List.length_map ..
      _ ≤ (List.finRange n).length := List.length_filter_le ..
      _ = n := List.length_finRange
  have hsum := List.sum_le_length_nsmul ((levelNodes (buildBRWT M) ℓ).map fun p ↦ p.1.length) n
    (by
      intro x hx
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
      exact hbound p hp)
  simpa [List.length_map, hlen, smul_eq_mul] using hsum

/-- Unlike classical wavelet trees, a BRWT level can have strictly more than `n` bits per half
(`main.tex:188-190`). Witnessed by the paper's Figure 1 root (`main.tex:234-235`):
`b_l = 01110111` (6 ones) and `b_r = 11011010` (5 ones) yield `levelWidth 1 = 11 > 8 = n`. -/
theorem exists_levelWidth_gt_width :
    ∃ (t : BRWTTree 2), t.IsValid ∧ t.width = 8 ∧
      t.bl = [false, true, true, true, false, true, true, true] ∧
      t.br = [true, true, false, true, true, false, true, false] ∧
      levelWidth t 1 = 11 ∧ t.width < levelWidth t 1 := by
  let bl : List Bool := [false, true, true, true, false, true, true, true]
  let br : List Bool := [true, true, false, true, true, false, true, false]
  let ll : BRWTTree 0 := .leaf (List.replicate 6 true) (List.replicate 6 false)
  let lr : BRWTTree 0 := .leaf [] []
  let rl : BRWTTree 0 := .leaf (List.replicate 5 true) (List.replicate 5 false)
  let rr : BRWTTree 0 := .leaf [] []
  let left : BRWTTree 1 := .node (List.replicate 6 true) (List.replicate 6 false) ll lr
  let right : BRWTTree 1 := .node (List.replicate 5 true) (List.replicate 5 false) rl rr
  let t : BRWTTree 2 := .node bl br left right
  have hll : ll.IsValidNonRoot := by
    rw [BRWTTree.isValidNonRoot_leaf_iff]
    exact ⟨rfl, fun j h1 _ ↦ by rw [List.getElem_replicate]; rfl⟩
  have hlr : lr.IsValidNonRoot := by
    rw [BRWTTree.isValidNonRoot_leaf_iff]
    exact ⟨rfl, fun j h1 _ ↦ by simp at h1⟩
  have hrl : rl.IsValidNonRoot := by
    rw [BRWTTree.isValidNonRoot_leaf_iff]
    exact ⟨rfl, fun j h1 _ ↦ by rw [List.getElem_replicate]; rfl⟩
  have hrr : rr.IsValidNonRoot := by
    rw [BRWTTree.isValidNonRoot_leaf_iff]
    exact ⟨rfl, fun j h1 _ ↦ by simp at h1⟩
  have hleft : left.IsValidNonRoot := by
    rw [BRWTTree.isValidNonRoot_node_iff]
    refine ⟨rfl, fun j h1 _ ↦ by rw [List.getElem_replicate]; rfl, rfl, rfl, hll, hlr⟩
  have hright : right.IsValidNonRoot := by
    rw [BRWTTree.isValidNonRoot_node_iff]
    refine ⟨rfl, fun j h1 _ ↦ by rw [List.getElem_replicate]; rfl, rfl, rfl, hrl, hrr⟩
  have ht : t.IsValid := by
    rw [BRWTTree.isValid_node_iff]
    refine ⟨rfl, rfl, rfl, hleft, hright⟩
  refine ⟨t, ht, rfl, rfl, rfl, ?_, ?_⟩
  · simp [t, left, right, levelWidth]
  · simp [t, left, right, levelWidth, bl]

/-! ### Compressed BRWT Neighborhood Queries (`main.tex:72-80, 121-124, 821-826`) -/

/-- Number of nodes visited by `brwtIsRelated` (1-indexed depth; reaches `d + 1` at leaves). -/
def brwtIsRelatedSteps : ∀ {d : ℕ}, BRWTTree d → Fin (2 ^ (d + 1)) → ℕ → ℕ
  | 0, .leaf _ _, _, _ => 1
  | d + 1, .node bl br left right, r, c =>
      if hr : r.1 < 2 ^ (d + 1) then
        if bl.getD c false then 1 + brwtIsRelatedSteps left ⟨r.1, hr⟩ (rank1 bl c) else 1
      else
        if br.getD c false then
          1 + brwtIsRelatedSteps right
            ⟨r.1 - 2 ^ (d + 1), by
              have hpow : 2 ^ (d + 2) = 2 ^ (d + 1) * 2 := Nat.pow_succ 2 (d + 1)
              omega⟩
            (rank1 br c)
        else 1

/-- Every `isRelated-True` query on a height-`d` BRWT must descend all `d + 1` levels to a leaf
(`main.tex:823-826`). -/
theorem brwtIsRelatedSteps_eq_of_true : ∀ {d : ℕ} (t : BRWTTree d)
    (r : Fin (2 ^ (d + 1))) (c : ℕ),
    brwtIsRelated t r c = true → brwtIsRelatedSteps t r c = d + 1
  | 0, .leaf _ _, _, _, _ => rfl
  | d + 1, .node bl br left right, r, c, htrue => by
    by_cases hr : r.1 < 2 ^ (d + 1)
    · rw [brwtIsRelated_node_top _ _ _ _ r hr c] at htrue
      simp only [brwtIsRelatedSteps, hr, ↓reduceDIte]
      cases hbl : bl.getD c false with
      | false =>
        rw [hbl] at htrue
        simp at htrue
      | true =>
        simp only [hbl, ↓reduceIte] at htrue ⊢
        rw [brwtIsRelatedSteps_eq_of_true left ⟨r.1, hr⟩ (rank1 bl c) htrue]
        omega
    · rw [brwtIsRelated_node_bot _ _ _ _ r hr c] at htrue
      simp only [brwtIsRelatedSteps, hr, ↓reduceDIte]
      cases hbr : br.getD c false with
      | false =>
        rw [hbr] at htrue
        simp at htrue
      | true =>
        simp only [hbr, ↓reduceIte] at htrue ⊢
        rw [brwtIsRelatedSteps_eq_of_true right _ (rank1 br c) htrue]
        omega

/-- Compressed `successors(r)` query directly on `BRWTTree`: descends to the single leaf for row `r`
and maps active leaf positions back to root column coordinates via `select1`. -/
def brwtSuccessors : ∀ {d : ℕ}, BRWTTree d → Fin (2 ^ (d + 1)) → List ℕ
  | 0, .leaf bl br, r =>
      if r.1 = 0 then activeCols bl else activeCols br
  | d + 1, .node bl br left right, r =>
      if hr : r.1 < 2 ^ (d + 1) then
        (brwtSuccessors left ⟨r.1, hr⟩).filterMap (select1 bl)
      else
        (brwtSuccessors right
          ⟨r.1 - 2 ^ (d + 1), by
            have hpow : 2 ^ (d + 2) = 2 ^ (d + 1) * 2 := Nat.pow_succ 2 (d + 1)
            omega⟩).filterMap (select1 br)

/-- Correctness of `brwtSuccessors` against `brwtIsRelated` on any valid BRWT. -/
theorem mem_brwtSuccessors_iff_brwtIsRelated : ∀ {d : ℕ} {t : BRWTTree d},
    t.IsValid → ∀ (r : Fin (2 ^ (d + 1))) (c : ℕ),
    c ∈ brwtSuccessors t r ↔ c < t.width ∧ brwtIsRelated t r c = true
  | 0, .leaf bl br, hvalid, r, c => by
    rw [BRWTTree.isValid_leaf_iff] at hvalid
    simp only [brwtSuccessors, brwtIsRelated_leaf, BRWTTree.width, BRWTTree.bl]
    by_cases hr : r.1 = 0
    · simp [hr, mem_activeCols_iff]
    · simp [hr, mem_activeCols_iff, hvalid]
  | d + 1, .node bl br left right, hvalid, r, c => by
    rw [BRWTTree.isValid_node_iff] at hvalid
    rcases hvalid with ⟨hlen, hlw, hrw, hlv, hrv⟩
    by_cases hr : r.1 < 2 ^ (d + 1)
    · simp only [brwtSuccessors, hr, ↓reduceDIte, List.mem_filterMap, BRWTTree.width_node]
      rw [brwtIsRelated_node_top _ _ _ _ r hr c]
      constructor
      · rintro ⟨k, hk, hsel⟩
        rcases select1_spec bl hsel with ⟨hclt, hblc⟩
        have hrk : rank1 bl c = k := rank1_select1 bl hsel
        have hrel := ((mem_brwtSuccessors_iff_brwtIsRelated hlv.toIsValid ⟨r.1, hr⟩ k).mp hk).2
        refine ⟨hclt, ?_⟩
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hclt, hblc, hrk, hrel]
      · rintro ⟨hclt, hrel⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hclt] at hrel
        cases hblc : bl[c] with
        | false => simp [hblc] at hrel
        | true =>
          simp only [Option.getD_some, hblc, ↓reduceIte] at hrel
          refine ⟨rank1 bl c, ?_, select1_rank1 bl hclt hblc⟩
          exact (mem_brwtSuccessors_iff_brwtIsRelated hlv.toIsValid ⟨r.1, hr⟩ (rank1 bl c)).mpr
            ⟨hlw.symm ▸ rank1_lt_count_of_getElem bl hclt hblc, hrel⟩
    · simp only [brwtSuccessors, hr, ↓reduceDIte, List.mem_filterMap, BRWTTree.width_node]
      rw [brwtIsRelated_node_bot _ _ _ _ r hr c]
      constructor
      · rintro ⟨k, hk, hsel⟩
        rcases select1_spec br hsel with ⟨hclt, hbrc⟩
        have hrk : rank1 br c = k := rank1_select1 br hsel
        have hrel := ((mem_brwtSuccessors_iff_brwtIsRelated hrv.toIsValid _ k).mp hk).2
        refine ⟨hlen ▸ hclt, ?_⟩
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hclt, hbrc, hrk, hrel]
      · rintro ⟨hclt, hrel⟩
        have hclt' : c < br.length := hlen ▸ hclt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hclt'] at hrel
        cases hbrc : br[c] with
        | false => simp [hbrc] at hrel
        | true =>
          simp only [Option.getD_some, hbrc, ↓reduceIte] at hrel
          refine ⟨rank1 br c, ?_, select1_rank1 br hclt' hbrc⟩
          exact (mem_brwtSuccessors_iff_brwtIsRelated hrv.toIsValid _ (rank1 br c)).mpr
            ⟨hrw.symm ▸ rank1_lt_count_of_getElem br hclt' hbrc, hrel⟩

/-- `brwtSuccessors` computes the exact Section 1 `successors` relation on `decodeBRWT t`. -/
theorem mem_brwtSuccessors_iff {d : ℕ} {t : BRWTTree d} (hvalid : t.IsValid)
    (r : Fin (2 ^ (d + 1))) (c : Fin t.width) :
    c.1 ∈ brwtSuccessors t r ↔ c ∈ successors (decodeBRWT t).toRel r := by
  rw [mem_brwtSuccessors_iff_brwtIsRelated hvalid r c.1]
  simp [c.2]

/-- Compressed `predecessors(c)` query directly on `BRWTTree`: descends recursively into each child
whose bitmap bit at column `c` is `true`, using `rank1`. -/
def brwtPredecessors : ∀ {d : ℕ}, BRWTTree d → ℕ → List (Fin (2 ^ (d + 1)))
  | 0, .leaf bl br, c =>
      (if bl.getD c false then [⟨0, by decide⟩] else []) ++
      (if br.getD c false then [⟨1, by decide⟩] else [])
  | d + 1, .node bl br left right, c =>
      let topList :=
        if bl.getD c false then
          (brwtPredecessors left (rank1 bl c)).map fun r ↦
            ⟨r.1, lt_of_lt_of_le r.2 (Nat.pow_le_pow_right (by omega) (by omega))⟩
        else []
      let botList :=
        if br.getD c false then
          (brwtPredecessors right (rank1 br c)).map fun r ↦
            ⟨2 ^ (d + 1) + r.1, by
              have hpow : 2 ^ (d + 2) = 2 ^ (d + 1) * 2 := Nat.pow_succ 2 (d + 1)
              omega⟩
        else []
      topList ++ botList

/-- Correctness of `brwtPredecessors` against `brwtIsRelated`. -/
theorem mem_brwtPredecessors_iff_brwtIsRelated : ∀ {d : ℕ} (t : BRWTTree d)
    (r : Fin (2 ^ (d + 1))) (c : ℕ),
    r ∈ brwtPredecessors t c ↔ brwtIsRelated t r c = true
  | 0, .leaf bl br, r, c => by
    simp only [brwtPredecessors, brwtIsRelated_leaf, List.mem_append]
    have hr : r.1 = 0 ∨ r.1 = 1 := by omega
    rcases hr with h0 | h1
    · have : r = ⟨0, by decide⟩ := Fin.ext h0
      subst this
      cases bl.getD c false <;> cases br.getD c false <;> decide
    · have : r = ⟨1, by decide⟩ := Fin.ext h1
      subst this
      cases bl.getD c false <;> cases br.getD c false <;> decide
  | d + 1, .node bl br left right, r, c => by
    simp only [brwtPredecessors, List.mem_append]
    by_cases hr : r.1 < 2 ^ (d + 1)
    · rw [brwtIsRelated_node_top _ _ _ _ r hr c]
      have hbot_not : r ∉ (if br.getD c false then
          (brwtPredecessors right (rank1 br c)).map fun r' ↦
            (⟨2 ^ (d + 1) + r'.1, by
              have hpow : 2 ^ (d + 2) = 2 ^ (d + 1) * 2 := Nat.pow_succ 2 (d + 1)
              omega⟩ : Fin (2 ^ (d + 2)))
          else []) := by
        cases br.getD c false with
        | false => simp
        | true =>
          simp only [↓reduceIte, List.mem_map]
          rintro ⟨r', _, heq⟩
          have hval := congrArg Fin.val heq
          dsimp only at hval
          omega
      simp only [hbot_not, or_false]
      cases hbl : bl.getD c false with
      | false => simp
      | true =>
        simp only [↓reduceIte, List.mem_map]
        constructor
        · rintro ⟨r', hr', heq⟩
          have hval := congrArg Fin.val heq
          dsimp only at hval
          have hreq : r' = ⟨r.1, hr⟩ := Fin.ext hval
          rw [← hreq]
          exact (mem_brwtPredecessors_iff_brwtIsRelated left r' (rank1 bl c)).mp hr'
        · intro hrel
          exact ⟨⟨r.1, hr⟩,
            (mem_brwtPredecessors_iff_brwtIsRelated left ⟨r.1, hr⟩ (rank1 bl c)).mpr hrel,
            Fin.ext rfl⟩
    · rw [brwtIsRelated_node_bot _ _ _ _ r hr c]
      have htop_not : r ∉ (if bl.getD c false then
          (brwtPredecessors left (rank1 bl c)).map fun r' ↦
            (⟨r'.1, lt_of_lt_of_le r'.2 (Nat.pow_le_pow_right (by omega) (by omega))⟩ :
              Fin (2 ^ (d + 2)))
          else []) := by
        cases bl.getD c false with
        | false => simp
        | true =>
          simp only [↓reduceIte, List.mem_map]
          rintro ⟨r', _, heq⟩
          have hval := congrArg Fin.val heq
          dsimp only at hval
          omega
      simp only [htop_not, false_or]
      cases hbr : br.getD c false with
      | false => simp
      | true =>
        simp only [↓reduceIte, List.mem_map]
        have hpow : 2 ^ (d + 2) = 2 ^ (d + 1) * 2 := Nat.pow_succ 2 (d + 1)
        constructor
        · rintro ⟨r', hr', heq⟩
          have hval := congrArg Fin.val heq
          dsimp only at hval
          have hreq : r' = ⟨r.1 - 2 ^ (d + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [← hreq]
          exact (mem_brwtPredecessors_iff_brwtIsRelated right r' (rank1 br c)).mp hr'
        · intro hrel
          refine ⟨⟨r.1 - 2 ^ (d + 1), by omega⟩,
            (mem_brwtPredecessors_iff_brwtIsRelated right _ (rank1 br c)).mpr hrel, ?_⟩
          ext
          dsimp only
          omega

/-- `brwtPredecessors` computes the exact Section 1 `predecessors` relation on `decodeBRWT t`. -/
theorem mem_brwtPredecessors_iff {d : ℕ} (t : BRWTTree d)
    (r : Fin (2 ^ (d + 1))) (c : Fin t.width) :
    r ∈ brwtPredecessors t c.1 ↔ r ∈ predecessors (decodeBRWT t).toRel c := by
  rw [mem_brwtPredecessors_iff_brwtIsRelated t r c.1]
  simp

/-- Compressed `rangeNeighborhood(r₁, c₁, r₂, c₂)` query directly on `BRWTTree`: prunes subtrees
disjoint from `[r₁, r₂]` and maps active column ranges `[c₁, c₂]` via `rank1`/`select1`.
Uses half-open column interval `[cLo, cHi)` internally to avoid underflow on empty ranges. -/
def brwtRangeAux : ∀ {d : ℕ}, BRWTTree d → ℕ → ℕ → ℕ → ℕ → List (Fin (2 ^ (d + 1)) × ℕ)
  | 0, .leaf bl br, r₁, r₂, cLo, cHi =>
      let topRes :=
        if r₁ ≤ 0 ∧ 0 ≤ r₂ then
          ((activeCols bl).filter fun c ↦ decide (cLo ≤ c ∧ c < cHi)).map fun c ↦
            (⟨0, by decide⟩, c)
        else []
      let botRes :=
        if r₁ ≤ 1 ∧ 1 ≤ r₂ then
          ((activeCols br).filter fun c ↦ decide (cLo ≤ c ∧ c < cHi)).map fun c ↦
            (⟨1, by decide⟩, c)
        else []
      topRes ++ botRes
  | d + 1, .node bl br left right, r₁, r₂, cLo, cHi =>
      let mid := 2 ^ (d + 1)
      let topRes :=
        if r₁ < mid then
          (brwtRangeAux left r₁ (min r₂ (mid - 1)) (rank1 bl cLo) (rank1 bl cHi)).filterMap
            fun p ↦ (select1 bl p.2).map fun c ↦
              (⟨p.1.1, lt_of_lt_of_le p.1.2 (Nat.pow_le_pow_right (by omega) (by omega))⟩, c)
        else []
      let botRes :=
        if mid ≤ r₂ then
          (brwtRangeAux right (r₁ - mid) (r₂ - mid) (rank1 br cLo) (rank1 br cHi)).filterMap
            fun p ↦ (select1 br p.2).map fun c ↦
              (⟨mid + p.1.1, by
                have hpow : 2 ^ (d + 2) = 2 ^ (d + 1) * 2 := Nat.pow_succ 2 (d + 1)
                omega⟩, c)
        else []
      topRes ++ botRes

/-- Compressed `rangeNeighborhood(r₁, c₁, r₂, c₂)` query on `BRWTTree` (`main.tex:79`). -/
def brwtRangeNeighborhood {d : ℕ} (t : BRWTTree d) (r₁ c₁ r₂ c₂ : ℕ) :
    List (Fin (2 ^ (d + 1)) × ℕ) :=
  brwtRangeAux t r₁ r₂ c₁ (c₂ + 1)

private theorem rank1_in_range_iff (bs : List Bool) {c cLo cHi : ℕ}
    (hc : c < bs.length) (hb : bs[c] = true) :
    (rank1 bs cLo ≤ rank1 bs c ∧ rank1 bs c < rank1 bs cHi) ↔ (cLo ≤ c ∧ c < cHi) := by
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · by_contra hlt
      have hgt : c < cLo := Nat.lt_of_not_le hlt
      have := rank1_strictMono_of_getElem bs hgt hc hb
      omega
    · by_contra hge
      have hle : cHi ≤ c := Nat.le_of_not_lt hge
      have := rank1_mono bs hle
      omega
  · rintro ⟨h1, h2⟩
    exact ⟨rank1_mono bs h1, rank1_strictMono_of_getElem bs h2 hc hb⟩

private theorem mem_brwtRangeAux_iff : ∀ {d : ℕ} {t : BRWTTree d},
    t.IsValid → ∀ (r₁ r₂ cLo cHi : ℕ) (r : Fin (2 ^ (d + 1))) (c : ℕ),
    (r, c) ∈ brwtRangeAux t r₁ r₂ cLo cHi ↔
      c < t.width ∧ brwtIsRelated t r c = true ∧ r₁ ≤ r.1 ∧ r.1 ≤ r₂ ∧ cLo ≤ c ∧ c < cHi
  | 0, .leaf bl br, hvalid, r₁, r₂, cLo, cHi, r, c => by
    rw [BRWTTree.isValid_leaf_iff] at hvalid
    simp only [brwtRangeAux, List.mem_append, BRWTTree.width, BRWTTree.bl, brwtIsRelated_leaf]
    have hr : r.1 = 0 ∨ r.1 = 1 := by omega
    rcases hr with h0 | h1
    · have : r = ⟨0, by decide⟩ := Fin.ext h0
      subst this
      have hbot : (⟨0, by decide⟩, c) ∉ (if r₁ ≤ 1 ∧ 1 ≤ r₂ then
          ((activeCols br).filter fun c' ↦ decide (cLo ≤ c' ∧ c' < cHi)).map
            fun c' ↦ ((⟨1, by decide⟩ : Fin 2), c')
          else []) := by
        split_ifs <;> simp
      simp only [hbot, or_false]
      by_cases hcond : r₁ ≤ 0 ∧ 0 ≤ r₂
      · simp [hcond, mem_activeCols_iff, List.mem_filter, and_assoc]
      · simp only [hcond, ↓reduceIte, List.not_mem_nil, false_iff]
        omega
    · have : r = ⟨1, by decide⟩ := Fin.ext h1
      subst this
      have htop : (⟨1, by decide⟩, c) ∉ (if r₁ ≤ 0 ∧ 0 ≤ r₂ then
          ((activeCols bl).filter fun c' ↦ decide (cLo ≤ c' ∧ c' < cHi)).map
            fun c' ↦ ((⟨0, by decide⟩ : Fin 2), c')
          else []) := by
        split_ifs <;> simp
      simp only [htop, false_or]
      by_cases hcond : r₁ ≤ 1 ∧ 1 ≤ r₂
      · simp [hcond, mem_activeCols_iff, hvalid, List.mem_filter, and_assoc]
      · simp only [hcond, ↓reduceIte, List.not_mem_nil, false_iff]
        omega
  | d + 1, .node bl br left right, hvalid, r₁, r₂, cLo, cHi, r, c => by
    rw [BRWTTree.isValid_node_iff] at hvalid
    rcases hvalid with ⟨hlen, hlw, hrw, hlv, hrv⟩
    simp only [brwtRangeAux, List.mem_append, BRWTTree.width_node]
    by_cases hr : r.1 < 2 ^ (d + 1)
    · rw [brwtIsRelated_node_top _ _ _ _ r hr c]
      have hbot_not : (r, c) ∉ (if 2 ^ (d + 1) ≤ r₂ then
          (brwtRangeAux right (r₁ - 2 ^ (d + 1)) (r₂ - 2 ^ (d + 1))
            (rank1 br cLo) (rank1 br cHi)).filterMap
            fun p ↦ (select1 br p.2).map fun c' ↦
              ((⟨2 ^ (d + 1) + p.1.1, by
                have hpow : 2 ^ (d + 2) = 2 ^ (d + 1) * 2 := Nat.pow_succ 2 (d + 1)
                omega⟩ : Fin (2 ^ (d + 2))), c')
          else []) := by
        split_ifs
        · simp only [List.mem_filterMap, Option.map_eq_some_iff]
          rintro ⟨p, _, c', _, heq⟩
          have hval := congrArg (fun x : Fin (2 ^ (d + 2)) × ℕ ↦ x.1.1) heq
          dsimp only at hval
          omega
        · simp
      simp only [hbot_not, or_false]
      by_cases hr1 : r₁ < 2 ^ (d + 1)
      · simp only [hr1, ↓reduceIte, List.mem_filterMap, Option.map_eq_some_iff]
        constructor
        · rintro ⟨⟨r', k⟩, hmem, c', hsel, heq⟩
          rcases Prod.mk.inj heq with ⟨hreq, rfl⟩
          have hval := congrArg Fin.val hreq
          dsimp only at hval
          have hrv' : r' = ⟨r.1, hr⟩ := Fin.ext hval
          rcases select1_spec bl hsel with ⟨hclt, hblc⟩
          have hrk : rank1 bl c' = k := rank1_select1 bl hsel
          have hrec := (mem_brwtRangeAux_iff hlv.toIsValid r₁ (min r₂ (2 ^ (d + 1) - 1))
            (rank1 bl cLo) (rank1 bl cHi) r' k).mp hmem
          have hcr := (rank1_in_range_iff bl (cLo := cLo) (cHi := cHi) hclt hblc).mp
            ⟨by rw [hrk]; exact hrec.2.2.2.2.1, by rw [hrk]; exact hrec.2.2.2.2.2⟩
          refine ⟨hclt, ?_, by rw [← hval]; exact hrec.2.2.1,
            by rw [← hval]; exact le_trans hrec.2.2.2.1 (Nat.min_le_left ..), hcr.1, hcr.2⟩
          rw [← hrv']
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hclt, hblc, hrk, hrec.2.1]
        · rintro ⟨hclt, hrel, hr1le, hrle2, hclo, hchi⟩
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hclt] at hrel
          cases hblc : bl[c] with
          | false => simp [hblc] at hrel
          | true =>
            simp only [Option.getD_some, hblc, ↓reduceIte] at hrel
            have hcr := (rank1_in_range_iff bl hclt hblc).mpr ⟨hclo, hchi⟩
            refine ⟨(⟨r.1, hr⟩, rank1 bl c), ?_, c, select1_rank1 bl hclt hblc,
              Prod.ext (Fin.ext rfl) rfl⟩
            exact (mem_brwtRangeAux_iff hlv.toIsValid r₁ (min r₂ (2 ^ (d + 1) - 1))
              (rank1 bl cLo) (rank1 bl cHi) ⟨r.1, hr⟩ (rank1 bl c)).mpr
              ⟨hlw.symm ▸ rank1_lt_count_of_getElem bl hclt hblc, hrel, hr1le,
                Nat.le_min.mpr ⟨hrle2, by omega⟩, hcr.1, hcr.2⟩
      · simp only [hr1, ↓reduceIte, List.not_mem_nil, false_iff]
        omega
    · rw [brwtIsRelated_node_bot _ _ _ _ r hr c]
      have htop_not : (r, c) ∉ (if r₁ < 2 ^ (d + 1) then
          (brwtRangeAux left r₁ (min r₂ (2 ^ (d + 1) - 1))
            (rank1 bl cLo) (rank1 bl cHi)).filterMap
            fun p ↦ (select1 bl p.2).map fun c' ↦
              ((⟨p.1.1, lt_of_lt_of_le p.1.2 (Nat.pow_le_pow_right (by omega) (by omega))⟩ :
                Fin (2 ^ (d + 2))), c')
          else []) := by
        split_ifs
        · simp only [List.mem_filterMap, Option.map_eq_some_iff]
          rintro ⟨p, _, c', _, heq⟩
          have hval := congrArg (fun x : Fin (2 ^ (d + 2)) × ℕ ↦ x.1.1) heq
          dsimp only at hval
          have := p.1.2
          omega
        · simp
      simp only [htop_not, false_or]
      have hpow : 2 ^ (d + 2) = 2 ^ (d + 1) * 2 := Nat.pow_succ 2 (d + 1)
      by_cases hr2 : 2 ^ (d + 1) ≤ r₂
      · simp only [hr2, ↓reduceIte, List.mem_filterMap, Option.map_eq_some_iff]
        constructor
        · rintro ⟨⟨r', k⟩, hmem, c', hsel, heq⟩
          rcases Prod.mk.inj heq with ⟨hreq, rfl⟩
          have hval := congrArg Fin.val hreq
          dsimp only at hval
          have hrv' : r' = ⟨r.1 - 2 ^ (d + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
          rcases select1_spec br hsel with ⟨hclt, hbrc⟩
          have hrk : rank1 br c' = k := rank1_select1 br hsel
          have hrec := (mem_brwtRangeAux_iff hrv.toIsValid (r₁ - 2 ^ (d + 1)) (r₂ - 2 ^ (d + 1))
            (rank1 br cLo) (rank1 br cHi) r' k).mp hmem
          have hcr := (rank1_in_range_iff br (cLo := cLo) (cHi := cHi) hclt hbrc).mp
            ⟨by rw [hrk]; exact hrec.2.2.2.2.1, by rw [hrk]; exact hrec.2.2.2.2.2⟩
          refine ⟨hlen ▸ hclt, ?_, by have := hrec.2.2.1; omega,
            by have := hrec.2.2.2.1; omega, hcr.1, hcr.2⟩
          rw [← hrv']
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hclt, hbrc, hrk, hrec.2.1]
        · rintro ⟨hclt, hrel, hr1le, hrle2, hclo, hchi⟩
          have hclt' : c < br.length := hlen ▸ hclt
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hclt'] at hrel
          cases hbrc : br[c] with
          | false => simp [hbrc] at hrel
          | true =>
            simp only [Option.getD_some, hbrc, ↓reduceIte] at hrel
            have hcr := (rank1_in_range_iff br hclt' hbrc).mpr ⟨hclo, hchi⟩
            refine ⟨(⟨r.1 - 2 ^ (d + 1), by omega⟩, rank1 br c), ?_, c,
              select1_rank1 br hclt' hbrc, Prod.ext (Fin.ext (by dsimp only; omega)) rfl⟩
            exact (mem_brwtRangeAux_iff hrv.toIsValid (r₁ - 2 ^ (d + 1)) (r₂ - 2 ^ (d + 1))
              (rank1 br cLo) (rank1 br cHi) ⟨r.1 - 2 ^ (d + 1), by omega⟩ (rank1 br c)).mpr
              ⟨hrw.symm ▸ rank1_lt_count_of_getElem br hclt' hbrc, hrel,
                by dsimp only; omega, by dsimp only; omega, hcr.1, hcr.2⟩
      · simp only [hr2, ↓reduceIte, List.not_mem_nil, false_iff]
        omega

/-- `brwtRangeNeighborhood` computes the exact Section 1 `rangeNeighborhood` relation on
`decodeBRWT t`. -/
theorem mem_brwtRangeNeighborhood_iff {d : ℕ} {t : BRWTTree d} (hvalid : t.IsValid)
    (r₁ r₂ : Fin (2 ^ (d + 1))) (c₁ c₂ : Fin t.width)
    (r : Fin (2 ^ (d + 1))) (c : Fin t.width) :
    (r, c.1) ∈ brwtRangeNeighborhood t r₁.1 c₁.1 r₂.1 c₂.1 ↔
      (r, c) ∈ rangeNeighborhood (decodeBRWT t).toRel r₁ c₁ r₂ c₂ := by
  rw [brwtRangeNeighborhood, mem_brwtRangeAux_iff hvalid, mem_rangeNeighborhood_iff]
  simp only [BinMatrix.mem_toRel_iff, decodeBRWT_apply, c.2, true_and, Fin.le_def]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4, by omega⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4, by omega⟩

end Papers.arxiv_2002_09041
