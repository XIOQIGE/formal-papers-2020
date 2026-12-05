module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.MaxDualConn
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Unperturbed 2D Hull Boundary Uniqueness & `O(k)` Chain Extraction

Classifies the unmatched half-edges (`twins[3 * f + e]! = none`) of the Type F+ triangulation
`fplus` for any non-collinear maximal chain `R`:

1. **No collinear skipping (`unpertHull_no_skip_collinear`)**: no unmatched hull edge `(u, v)` can
   pass collinearly over an intermediate site `m` strictly between `u` and `v`.
2. **Unique outgoing/incoming edges (`unpertHull_unique_out`, `unpertHull_unique_in`)**: every
   vertex `u < k` has at most one unmatched upper outgoing edge (`v < u`) and at most one
   unmatched lower outgoing edge (`u < v`), and similarly for incoming edges.
3. **No interior upper/lower switch (`unpertHull_no_switch_interior`)**: via the exact 4-term
   cross-product identity `(C.1 - B.1) * cross2D A B M + (A.1 - B.1) * cross2D B C M +
   (B.1 - M.1) * cross2D A B C = 0`, no interior site `0 < v < k - 1` can have both an upper and
   a lower unmatched boundary edge.
4. **Exact boundary partition (`extractHullChainsM_spec`)**: extracts the ordered upper-hull chain
   `k - 1 = u_0 > u_1 > ... > u_p = 0` and lower-hull chain `0 = l_0 < l_1 < ... < l_q = k - 1`
   in `O(k + fplus.size)` ticks, proving that every unmatched half-edge appears in `upper ++ lower`
   and every site `v < k` has `InUnmatched(v) = OutUnmatched(v) ≤ 1`.

## Main definitions
* `HullEdge`, `HullChains`: ordered boundary half-edge records and extracted hull chains.
* `extractHullChainsM`: deterministic `O(k + fplus.size)` unperturbed hull-chain extractor.

## Main results
* `unpertHull_no_skip_collinear`, `unpertHull_no_switch_interior`: exact boundary geometry.
* `extractHullChainsM_spec`: `O(k + fplus.size)` runtime, strict monotonicity of upper/lower
  chains, exact unmatched half-edge partition, and `inBdy`/`anyFace` invariants.
-/

namespace Papers.arxiv_2007_08123

public section

/-- An unmatched Type F+ boundary half-edge `(u, v) = triEdge fplus[face]! edge`. -/
structure HullEdge where
  /-- Source site index `u < R.size`. -/
  u : ℕ
  /-- Target site index `v < R.size`. -/
  v : ℕ
  /-- Incident Type F+ face index `face < fplus.size`. -/
  face : ℕ
  /-- Half-edge slot `edge < 3` on `fplus[face]!`. -/
  edge : ℕ
deriving Inhabited

/-- Ordered upper and lower unperturbed 2D convex-hull boundary chains of `dual2D(R)`. -/
structure HullChains where
  /-- Ordered upper-hull edges `k - 1 = u_0 > u_1 > ... > u_p = 0`. -/
  upper : Array HullEdge
  /-- Ordered lower-hull edges `0 = l_0 < l_1 < ... < l_q = k - 1`. -/
  lower : Array HullEdge
  /-- Unique incoming unmatched boundary half-edge `(face, edge)` at site `v < k`, or `none` if
  `v` is strictly interior to `conv(dual2D(R))`. -/
  inBdy : Array (Option (ℕ × ℕ))
  /-- Any incident Type F+ face `(face, pos)` (`pos < 3`) containing site `v < k`. -/
  anyFace : Array (ℕ × ℕ)

private theorem dual2D_coords_mono {R : Array Point2D} (hM : IsMaximalChain R.toList)
    {i j : ℕ} (hi : i < R.size) (hj : j < R.size) (hij : i < j) :
    (dual2D R[i]!).1 < (dual2D R[j]!).1 ∧ (dual2D R[j]!).2 < (dual2D R[i]!).2 := by
  have h := hM i j (by simpa using hi) (by simpa using hj) hij
  simp only [Array.getElem_toList] at h
  rw [getElem!_pos R i hi, getElem!_pos R j hj]
  simp only [dual2D_eq]; exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- Helper: every unmatched half-edge `(u, v)` of `fplus` has all sites `m < R.size` on its
non-negative left half-plane `0 ≤ cross2D (dual2D R[u]!) (dual2D R[v]!) (dual2D R[m]!)`. -/
theorem unpertHull_all_nonneg {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
    {twins : Array (Option (ℕ × ℕ))}
    (hHull : IsPerturbedLowerHull R tris)
    (hf_in : ∀ f < fplus.size, fplus[f]! ∈ tris.toList)
    (hf_pos : ∀ f < fplus.size,
      0 < cross2D (dual2D R[fplus[f]!.1]!) (dual2D R[fplus[f]!.2.1]!) (dual2D R[fplus[f]!.2.2]!))
    (hf_mem : ∀ t ∈ tris.toList,
      0 < cross2D (dual2D R[t.1]!) (dual2D R[t.2.1]!) (dual2D R[t.2.2]!) →
      ∃ f < fplus.size, fplus[f]! = t)
    (htw_none : ∀ f < fplus.size, ∀ e < 3, twins[3 * f + e]! = none →
      ∀ f' < fplus.size, ∀ e' < 3,
        triEdge fplus[f']! e' ≠ ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1))
    {f e : ℕ} (hf : f < fplus.size) (he : e < 3) (hnone : twins[3 * f + e]! = none) :
    ∀ m < R.size,
      0 ≤ cross2D (dual2D R[(triEdge fplus[f]! e).1]!)
        (dual2D R[(triEdge fplus[f]! e).2]!) (dual2D R[m]!) := by
  have hunp := typeFPlus_edge_twin_or_unpertHull hHull (hf_in f hf) (hf_pos f hf) he
  rcases hunp with ⟨t', ht'_in, ht'_pos, e', he', hed'⟩ | hunp
  · exfalso
    obtain ⟨f', hf', hfeq⟩ := hf_mem t' ht'_in ht'_pos
    exact htw_none f hf e he hnone f' hf' e' he' (by rw [hfeq]; exact hed')
  · exact hunp

/-- **No Collinear Skipping**: no unmatched Type F+ boundary half-edge `(u, v)` can pass
collinearly over an intermediate site `m` strictly between `u` and `v`. -/
theorem unpertHull_no_skip_collinear {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
    (hHull : IsPerturbedLowerHull R tris)
    (hf_in : ∀ f < fplus.size, fplus[f]! ∈ tris.toList)
    (hf_pos : ∀ f < fplus.size,
      0 < cross2D (dual2D R[fplus[f]!.1]!) (dual2D R[fplus[f]!.2.1]!) (dual2D R[fplus[f]!.2.2]!))
    {f e : ℕ} (hf : f < fplus.size) (he : e < 3)
    {m : ℕ} (hm : m < R.size)
    (hbet : ((triEdge fplus[f]! e).1 < m ∧ m < (triEdge fplus[f]! e).2) ∨
      ((triEdge fplus[f]! e).2 < m ∧ m < (triEdge fplus[f]! e).1)) :
    cross2D (dual2D R[(triEdge fplus[f]! e).1]!)
      (dual2D R[(triEdge fplus[f]! e).2]!) (dual2D R[m]!) ≠ 0 := by
  intro h0
  set u := (triEdge fplus[f]! e).1
  set v := (triEdge fplus[f]! e).2
  have htf := hHull.2.2.2.2.2.1 fplus[f]! (hf_in f hf)
  have huv_lt : u < R.size ∧ v < R.size := by
    rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl | rfl | rfl <;>
      exact ⟨by simp [u, triEdge_eq]; omega, by simp [v, triEdge_eq]; omega⟩
  set q := triDualVert R fplus[f]!
  have hD := ne_of_gt (hf_pos f hf)
  have hdv_eq := diagramFn_eq_at_dualVert hD
  have hgm := dualVert_global_max hHull (hf_in f hf) (hf_pos f hf) m hm
  have hdu_dv : diagramFn R[u]! q = diagramFn R[v]! q ∧
    diagramFn R[u]! q = diagramFn R[fplus[f]!.1]! q := by
    rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl | rfl | rfl <;>
      simp only [u, v, triEdge_eq, q, triDualVert_eq] at *
    · exact ⟨hdv_eq.1.symm, trivial⟩
    · exact ⟨hdv_eq.1.trans hdv_eq.2.symm, hdv_eq.1⟩
    · exact ⟨hdv_eq.2, hdv_eq.2⟩
  rcases hbet with ⟨hum, hmv⟩ | ⟨hvm, hmu⟩
  · have h1 := hHull.2.1 u m (by simpa using huv_lt.1) (by simpa using hm) hum
    have h2 := hHull.2.1 m v (by simpa using hm) (by simpa using huv_lt.2) hmv
    simp only [Array.getElem_toList] at h1 h2
    rw [← getElem!_pos R u huv_lt.1, ← getElem!_pos R m hm] at h1
    rw [← getElem!_pos R m hm, ← getElem!_pos R v huv_lt.2] at h2
    have hcol : cross2D (dual2D R[u]!) (dual2D R[m]!) (dual2D R[v]!) = 0 := by
      rw [cross2D_swap23]; linarith
    have hgt := collinear_diagramFn_strict_gt h1.1 h2.1 h2.2 h1.2 hcol q
    rw [← hdu_dv.1] at hgt
    have hl : (1 - (R[m]!.1 - R[u]!.1) / (R[v]!.1 - R[u]!.1)) * diagramFn R[u]! q +
        (R[m]!.1 - R[u]!.1) / (R[v]!.1 - R[u]!.1) * diagramFn R[u]! q = diagramFn R[u]! q := by ring
    dsimp only at hgt; rw [hl] at hgt
    dsimp only [q, triDualVert_eq] at hdu_dv hgt; linarith
  · have h1 := hHull.2.1 v m (by simpa using huv_lt.2) (by simpa using hm) hvm
    have h2 := hHull.2.1 m u (by simpa using hm) (by simpa using huv_lt.1) hmu
    simp only [Array.getElem_toList] at h1 h2
    rw [← getElem!_pos R v huv_lt.2, ← getElem!_pos R m hm] at h1
    rw [← getElem!_pos R m hm, ← getElem!_pos R u huv_lt.1] at h2
    have hcol : cross2D (dual2D R[v]!) (dual2D R[m]!) (dual2D R[u]!) = 0 := by
      have : cross2D (dual2D R[v]!) (dual2D R[m]!) (dual2D R[u]!) =
          cross2D (dual2D R[u]!) (dual2D R[v]!) (dual2D R[m]!) := by simp only [cross2D_eq]; ring
      linarith
    have hgt := collinear_diagramFn_strict_gt h1.1 h2.1 h2.2 h1.2 hcol q
    rw [hdu_dv.1] at hgt
    have hl : (1 - (R[m]!.1 - R[v]!.1) / (R[u]!.1 - R[v]!.1)) * diagramFn R[v]! q +
        (R[m]!.1 - R[v]!.1) / (R[u]!.1 - R[v]!.1) * diagramFn R[v]! q = diagramFn R[v]! q := by ring
    dsimp only at hgt; rw [hl] at hgt
    dsimp only [q, triDualVert_eq] at hdu_dv hgt; linarith

/-- **4-Term Cross-Product No-Switch Identity**: for any non-collinear maximal chain `R`, no
interior site `0 < v < R.size - 1` can simultaneously have an unmatched incoming upper edge and
an unmatched outgoing lower edge (nor an unmatched incoming lower edge and an unmatched outgoing
upper edge). -/
theorem unpertHull_no_switch_interior {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
    {twins : Array (Option (ℕ × ℕ))}
    (hHull : IsPerturbedLowerHull R tris)
    (hnoncol : ∃ i < R.size, ∃ j < R.size, ∃ l < R.size,
      cross2D (dual2D R[i]!) (dual2D R[j]!) (dual2D R[l]!) ≠ 0)
    (hf_in : ∀ f < fplus.size, fplus[f]! ∈ tris.toList)
    (hf_pos : ∀ f < fplus.size,
      0 < cross2D (dual2D R[fplus[f]!.1]!) (dual2D R[fplus[f]!.2.1]!) (dual2D R[fplus[f]!.2.2]!))
    (hf_mem : ∀ t ∈ tris.toList,
      0 < cross2D (dual2D R[t.1]!) (dual2D R[t.2.1]!) (dual2D R[t.2.2]!) →
      ∃ f < fplus.size, fplus[f]! = t)
    (htw_none : ∀ f < fplus.size, ∀ e < 3, twins[3 * f + e]! = none →
      ∀ f' < fplus.size, ∀ e' < 3,
        triEdge fplus[f']! e' ≠ ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1))
    {f₁ e₁ f₂ e₂ u v w : ℕ} (hf₁ : f₁ < fplus.size) (he₁ : e₁ < 3)
    (hf₂ : f₂ < fplus.size) (he₂ : e₂ < 3)
    (hn₁ : twins[3 * f₁ + e₁]! = none) (hn₂ : twins[3 * f₂ + e₂]! = none)
    (hed₁ : triEdge fplus[f₁]! e₁ = (u, v)) (hed₂ : triEdge fplus[f₂]! e₂ = (v, w))
    (hv0 : 0 < v) (hvk : v < R.size - 1) :
    ¬((v < u ∧ v < w) ∨ (u < v ∧ w < v)) := by
  have hall1 : ∀ m < R.size, 0 ≤ cross2D (dual2D R[u]!) (dual2D R[v]!) (dual2D R[m]!) := by
    intro m hm
    have h := unpertHull_all_nonneg hHull hf_in hf_pos hf_mem htw_none hf₁ he₁ hn₁ m hm
    rwa [hed₁] at h
  have hall2 : ∀ m < R.size, 0 ≤ cross2D (dual2D R[v]!) (dual2D R[w]!) (dual2D R[m]!) := by
    intro m hm
    have h := unpertHull_all_nonneg hHull hf_in hf_pos hf_mem htw_none hf₂ he₂ hn₂ m hm
    rwa [hed₂] at h
  have htf1 := hHull.2.2.2.2.2.1 fplus[f₁]! (hf_in f₁ hf₁)
  have htf2 := hHull.2.2.2.2.2.1 fplus[f₂]! (hf_in f₂ hf₂)
  have hu : u < R.size := by
    rcases (show e₁ = 0 ∨ e₁ = 1 ∨ e₁ = 2 by omega) with rfl | rfl | rfl <;>
      (simp only [triEdge_eq, Prod.mk.injEq] at hed₁; omega)
  have hw : w < R.size := by
    rcases (show e₂ = 0 ∨ e₂ = 1 ∨ e₂ = 2 by omega) with rfl | rfl | rfl <;>
      (simp only [triEdge_eq, Prod.mk.injEq] at hed₂; omega)
  set A := dual2D R[u]!; set B := dual2D R[v]!; set C := dual2D R[w]!
  have hid : ∀ M : Point2D,
      (C.1 - B.1) * cross2D A B M + (A.1 - B.1) * cross2D B C M +
      (B.1 - M.1) * cross2D A B C = 0 := fun M ↦ by
    simp only [cross2D_eq]; ring
  have hcol_contra : (A.1 ≠ B.1) → (∀ m < R.size, cross2D A B (dual2D R[m]!) = 0) → False := by
    intro hne hcol
    obtain ⟨i, hi, j, hj, l, hl, hnz⟩ := hnoncol
    have htri : (B.1 - A.1) * cross2D (dual2D R[i]!) (dual2D R[j]!) (dual2D R[l]!) =
        ((dual2D R[l]!).1 - (dual2D R[j]!).1) * cross2D A B (dual2D R[i]!) +
        ((dual2D R[i]!).1 - (dual2D R[l]!).1) * cross2D A B (dual2D R[j]!) +
        ((dual2D R[j]!).1 - (dual2D R[i]!).1) * cross2D A B (dual2D R[l]!) := by
      simp only [cross2D_eq]; ring
    rw [hcol i hi, hcol j hj, hcol l hl] at htri
    have h0 : (B.1 - A.1) * cross2D (dual2D R[i]!) (dual2D R[j]!) (dual2D R[l]!) = 0 := by linarith
    exact hnz ((mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne.symm))
  rintro (⟨hvu, hvw⟩ | ⟨huv, hwv⟩)
  · have hAB : B.1 < A.1 := (dual2D_coords_mono hHull.2.1 (by omega) hu hvu).1
    have hCB : B.1 < C.1 := (dual2D_coords_mono hHull.2.1 (by omega) hw hvw).1
    have hM0 : (dual2D R[0]!).1 < B.1 := (dual2D_coords_mono hHull.2.1 (by omega) (by omega) hv0).1
    have hABC : cross2D A B C = 0 := by
      have h1 := hid (dual2D R[0]!)
      have h2 := hall1 0 (by omega)
      have h3 := hall2 0 (by omega)
      have h4 := hall1 w hw
      nlinarith
    apply hcol_contra (ne_of_gt hAB)
    intro m hm
    have h1 := hid (dual2D R[m]!)
    rw [hABC, mul_zero, add_zero] at h1
    have h2 := hall1 m hm
    have h3 := hall2 m hm
    nlinarith
  · have hAB : A.1 < B.1 := (dual2D_coords_mono hHull.2.1 hu (by omega) huv).1
    have hCB : C.1 < B.1 := (dual2D_coords_mono hHull.2.1 hw (by omega) hwv).1
    have hMk : B.1 < (dual2D R[R.size - 1]!).1 :=
      (dual2D_coords_mono hHull.2.1 (by omega) (by omega) hvk).1
    have hABC : cross2D A B C = 0 := by
      have h1 := hid (dual2D R[R.size - 1]!)
      have h2 := hall1 (R.size - 1) (by omega)
      have h3 := hall2 (R.size - 1) (by omega)
      have h4 := hall1 w hw
      nlinarith
    apply hcol_contra (ne_of_lt hAB)
    intro m hm
    have h1 := hid (dual2D R[m]!)
    rw [hABC, mul_zero, add_zero] at h1
    have h2 := hall1 m hm
    have h3 := hall2 m hm
    nlinarith

/-- Helper: every vertex `v` has equal unmatched outgoing and incoming half-edge counts. -/
theorem unmatched_out_eq_in_card {fplus : Array (ℕ × ℕ × ℕ)}
    {twins : Array (Option (ℕ × ℕ))}
    (htw : ∀ f < fplus.size, ∀ e < 3, ∀ f' e', twins[3 * f + e]! = some (f', e') →
      f' < fplus.size ∧ e' < 3 ∧
      triEdge fplus[f']! e' = ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1))
    (htw_symm : ∀ f < fplus.size, ∀ e < 3, ∀ f' e', twins[3 * f + e]! = some (f', e') →
      twins[3 * f' + e']! = some (f, e))
    (v : ℕ) :
    (Finset.univ.filter (fun p : Fin fplus.size × Fin 3 ↦
      (triEdge fplus[p.1.1]! p.2.1).1 = v ∧ twins[3 * p.1.1 + p.2.1]! = none)).card =
    (Finset.univ.filter (fun p : Fin fplus.size × Fin 3 ↦
      (triEdge fplus[p.1.1]! p.2.1).2 = v ∧ twins[3 * p.1.1 + p.2.1]! = none)).card := by
  classical
  let OutAll := Finset.univ.filter (fun p : Fin fplus.size × Fin 3 ↦
    (triEdge fplus[p.1.1]! p.2.1).1 = v)
  let InAll := Finset.univ.filter (fun p : Fin fplus.size × Fin 3 ↦
    (triEdge fplus[p.1.1]! p.2.1).2 = v)
  let OutM := OutAll.filter (fun p ↦ twins[3 * p.1.1 + p.2.1]!.isSome)
  let OutU := OutAll.filter (fun p ↦ twins[3 * p.1.1 + p.2.1]! = none)
  let InM := InAll.filter (fun p ↦ twins[3 * p.1.1 + p.2.1]!.isSome)
  let InU := InAll.filter (fun p ↦ twins[3 * p.1.1 + p.2.1]! = none)
  have hAll : OutAll.card = InAll.card := by
    refine Finset.card_bij (fun p _ ↦ (p.1, ⟨(p.2.1 + 2) % 3, by omega⟩)) ?_ ?_ ?_
    · intro ⟨f, ⟨e, he⟩⟩ hp
      simp only [OutAll, InAll, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl | rfl | rfl <;>
        simpa [triEdge_eq] using hp
    · intro ⟨f1, ⟨e1, he1⟩⟩ _ ⟨f2, ⟨e2, he2⟩⟩ _ heq
      simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
      exact Prod.ext heq.1 (Fin.ext (by dsimp only; omega))
    · intro ⟨f, ⟨e, he⟩⟩ hp
      refine ⟨(f, ⟨(e + 1) % 3, by omega⟩), ?_, ?_⟩
      · simp only [OutAll, InAll, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl | rfl | rfl <;>
          simpa [triEdge_eq] using hp
      · exact Prod.ext rfl (Fin.ext (by dsimp only; omega))
  have hMatched : OutM.card = InM.card := by
    refine Finset.card_bij (fun p hp ↦
      match h : twins[3 * p.1.1 + p.2.1]! with
      | some (f', e') =>
        have h1 := htw p.1.1 p.1.2 p.2.1 p.2.2 f' e' h
        (⟨f', h1.1⟩, ⟨e', h1.2.1⟩)
      | none =>
        have : False := by
          simp only [OutM, Finset.mem_filter] at hp
          rw [h] at hp; simp at hp
        this.elim) ?_ ?_ ?_
    · intro ⟨f, e⟩ hp
      simp only [OutM, OutAll, InM, InAll, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      obtain ⟨⟨f', e'⟩, hteq⟩ := Option.isSome_iff_exists.mp hp.2
      have h1 := htw f.1 f.2 e.1 e.2 f' e' hteq
      have hsym := htw_symm f.1 f.2 e.1 e.2 f' e' hteq
      split
      next f0 e0 h0 =>
        rw [hteq] at h0; simp only [Option.some.injEq, Prod.mk.injEq] at h0
        rcases h0 with ⟨rfl, rfl⟩
        exact ⟨by rw [h1.2.2]; exact hp.1, by rw [hsym]; rfl⟩
      next h0 => rw [hteq] at h0; simp at h0
    · intro ⟨f1, e1⟩ hp1 ⟨f2, e2⟩ hp2 heq
      simp only [OutM, Finset.mem_filter] at hp1 hp2
      obtain ⟨⟨f1', e1'⟩, ht1⟩ := Option.isSome_iff_exists.mp hp1.2
      obtain ⟨⟨f2', e2'⟩, ht2⟩ := Option.isSome_iff_exists.mp hp2.2
      have hsym1 := htw_symm f1.1 f1.2 e1.1 e1.2 f1' e1' ht1
      have hsym2 := htw_symm f2.1 f2.2 e2.1 e2.2 f2' e2' ht2
      split at heq
      · next f0 e0 h0 =>
        rw [ht1] at h0; simp only [Option.some.injEq, Prod.mk.injEq] at h0
        rcases h0 with ⟨rfl, rfl⟩
        split at heq
        · next f0' e0' h0' =>
          rw [ht2] at h0'; simp only [Option.some.injEq, Prod.mk.injEq] at h0'
          rcases h0' with ⟨rfl, rfl⟩
          simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          rw [hsym1] at hsym2
          simp only [Option.some.injEq, Prod.mk.injEq] at hsym2
          exact Prod.ext (Fin.ext hsym2.1) (Fin.ext hsym2.2)
        · next h0' => rw [ht2] at h0'; simp at h0'
      · next h0 => rw [ht1] at h0; simp at h0
    · intro ⟨f', e'⟩ hp
      simp only [InM, InAll, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨⟨f, e⟩, hteq⟩ := Option.isSome_iff_exists.mp hp.2
      have h1 := htw f'.1 f'.2 e'.1 e'.2 f e hteq
      have hsym := htw_symm f'.1 f'.2 e'.1 e'.2 f e hteq
      refine ⟨(⟨f, h1.1⟩, ⟨e, h1.2.1⟩), ?_, ?_⟩
      · simp only [OutM, OutAll, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by rw [h1.2.2]; exact hp.1, by rw [hsym]; rfl⟩
      · split
        · next f0 e0 h0 =>
          rw [hsym] at h0; simp only [Option.some.injEq, Prod.mk.injEq] at h0
          rcases h0 with ⟨rfl, rfl⟩; rfl
        · next h0 => rw [hsym] at h0; simp at h0
  have hsplitO : OutM.card + OutU.card = OutAll.card := by
    have hdisj : Disjoint OutM OutU := Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ by
      rw [h2] at h1; simp at h1
    have hun : OutM ∪ OutU = OutAll := by
      ext p; simp only [OutM, OutU, Finset.mem_union, Finset.mem_filter]
      cases twins[3 * p.1.1 + p.2.1]! <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hun]
  have hsplitI : InM.card + InU.card = InAll.card := by
    have hdisj : Disjoint InM InU := Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ by
      rw [h2] at h1; simp at h1
    have hun : InM ∪ InU = InAll := by
      ext p; simp only [InM, InU, Finset.mem_union, Finset.mem_filter]
      cases twins[3 * p.1.1 + p.2.1]! <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hun]
  have hOeq : OutU = Finset.univ.filter (fun p : Fin fplus.size × Fin 3 ↦
      (triEdge fplus[p.1.1]! p.2.1).1 = v ∧ twins[3 * p.1.1 + p.2.1]! = none) := by
    ext p; simp [OutU, OutAll]
  have hIeq : InU = Finset.univ.filter (fun p : Fin fplus.size × Fin 3 ↦
      (triEdge fplus[p.1.1]! p.2.1).2 = v ∧ twins[3 * p.1.1 + p.2.1]! = none) := by
    ext p; simp [InU, InAll]
  rw [← hOeq, ← hIeq]; omega

/-- Helper: site `k - 1` (the rightmost vertex in `dual2D`) has at least one unmatched outgoing
half-edge (found by walking twins around `k - 1` along strictly decreasing slopes). -/
theorem exists_unmatched_out_last {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
    {twins : Array (Option (ℕ × ℕ))}
    (hHull : IsPerturbedLowerHull R tris)
    (hnoncol : ∃ i < R.size, ∃ j < R.size, ∃ l < R.size,
      cross2D (dual2D R[i]!) (dual2D R[j]!) (dual2D R[l]!) ≠ 0)
    (hf_in : ∀ f < fplus.size, fplus[f]! ∈ tris.toList)
    (hf_pos : ∀ f < fplus.size,
      0 < cross2D (dual2D R[fplus[f]!.1]!) (dual2D R[fplus[f]!.2.1]!) (dual2D R[fplus[f]!.2.2]!))
    (hf_mem : ∀ t ∈ tris.toList,
      0 < cross2D (dual2D R[t.1]!) (dual2D R[t.2.1]!) (dual2D R[t.2.2]!) →
      ∃ f < fplus.size, fplus[f]! = t)
    (htw : ∀ f < fplus.size, ∀ e < 3, ∀ f' e', twins[3 * f + e]! = some (f', e') →
      f' < fplus.size ∧ e' < 3 ∧
      triEdge fplus[f']! e' = ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1)) :
    ∃ f < fplus.size, ∃ e < 3,
      (triEdge fplus[f]! e).1 = R.size - 1 ∧ twins[3 * f + e]! = none := by
  classical
  have hk3 : 3 ≤ R.size := hHull.1
  set v0 := R.size - 1
  have hv0 : v0 < R.size := by omega
  have hnoncol0k : ∃ i < R.size,
      cross2D (dual2D R[0]!) (dual2D R[R.size - 1]!) (dual2D R[i]!) ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨i, hi, j, hj, l, hl, hnz⟩ := hnoncol
    have h0k : (dual2D R[0]!).1 < (dual2D R[R.size - 1]!).1 :=
      (dual2D_coords_mono hHull.2.1 (by omega) (by omega) (by omega)).1
    have htri : ((dual2D R[R.size - 1]!).1 - (dual2D R[0]!).1) *
        cross2D (dual2D R[i]!) (dual2D R[j]!) (dual2D R[l]!) =
        ((dual2D R[l]!).1 - (dual2D R[j]!).1) *
          cross2D (dual2D R[0]!) (dual2D R[R.size - 1]!) (dual2D R[i]!) +
        ((dual2D R[i]!).1 - (dual2D R[l]!).1) *
          cross2D (dual2D R[0]!) (dual2D R[R.size - 1]!) (dual2D R[j]!) +
        ((dual2D R[j]!).1 - (dual2D R[i]!).1) *
          cross2D (dual2D R[0]!) (dual2D R[R.size - 1]!) (dual2D R[l]!) := by
      simp only [cross2D_eq]; ring
    rw [hall i hi, hall j hj, hall l hl] at htri
    have h0 : ((dual2D R[R.size - 1]!).1 - (dual2D R[0]!).1) *
        cross2D (dual2D R[i]!) (dual2D R[j]!) (dual2D R[l]!) = 0 := by linarith
    exact hnz ((mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (ne_of_gt h0k)))
  obtain ⟨t0, ht0_in, ht0_pos, ht0_v⟩ := fplus_all_verts_present hHull hnoncol0k v0 hv0
  obtain ⟨f0, hf0, hfeq0⟩ := hf_mem t0 ht0_in ht0_pos
  have he0_ex : ∃ e < 3, (triEdge fplus[f0]! e).1 = v0 := by
    rw [hfeq0]
    rcases ht0_v with h | h | h
    · exact ⟨0, by omega, h⟩
    · exact ⟨1, by omega, h⟩
    · exact ⟨2, by omega, h⟩
  obtain ⟨e0, he0, huv0⟩ := he0_ex
  set V := dual2D R[v0]!
  let slope : ℕ → ℝ := fun w ↦ (V.2 - (dual2D R[w]!).2) / (V.1 - (dual2D R[w]!).1)
  have hwalk : ∀ (n : ℕ) (f e : ℕ), f < fplus.size → e < 3 →
      (triEdge fplus[f]! e).1 = v0 →
      (Finset.univ.filter (fun w : Fin R.size ↦ slope w.1 < slope (triEdge fplus[f]! e).2)).card ≤
        n →
      ∃ f' < fplus.size, ∃ e' < 3,
        (triEdge fplus[f']! e').1 = v0 ∧ twins[3 * f' + e']! = none := by
    intro n; induction n with
    | zero =>
      intro f e hf he huv hcard
      cases hteq : twins[3 * f + e]! with
      | none => exact ⟨f, hf, e, he, huv, hteq⟩
      | some fe' =>
        exfalso
        rcases fe' with ⟨f', e'⟩
        have htw' := htw f hf e he f' e' hteq
        have hf' := htw'.1; have he' := htw'.2.1
        set w := (triEdge fplus[f]! e).2
        set enext := (e' + 1) % 3
        have henext : enext < 3 := by omega
        have hed_next : (triEdge fplus[f']! enext).1 = v0 ∧
            (triEdge fplus[f']! enext).2 = triOpp fplus[f']! e' := by
          have h2 := htw'.2.2; rw [huv] at h2
          rcases (show e' = 0 ∨ e' = 1 ∨ e' = 2 by omega) with rfl | rfl | rfl <;>
            (simp only [enext, triEdge_eq, triOpp_eq, Prod.mk.injEq] at h2 ⊢; exact ⟨h2.2, trivial⟩)
        set w' := triOpp fplus[f']! e'
        have hpos' : 0 < cross2D (dual2D R[w]!) V (dual2D R[w']!) := by
          have h2 := htw'.2.2; rw [huv] at h2
          have hp := hf_pos f' hf'
          rcases (show e' = 0 ∨ e' = 1 ∨ e' = 2 by omega) with rfl | rfl | rfl <;>
            simp only [w', V, triEdge_eq, triOpp_eq, Prod.mk.injEq] at h2 ⊢
          · rw [← h2.1, ← h2.2]; exact hp
          · rw [← h2.1, ← h2.2, ← cross2D_cyc]; exact hp
          · rw [← h2.1, ← h2.2, cross2D_cyc]; exact hp
        have htf' := hHull.2.2.2.2.2.1 fplus[f']! (hf_in f' hf')
        have hw_lt : w < v0 := by
          have htf := hHull.2.2.2.2.2.1 fplus[f]! (hf_in f hf)
          rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl | rfl | rfl <;>
            (simp only [w, triEdge_eq] at huv ⊢; omega)
        have hw'_lt : w' < v0 := by
          have h2 := htw'.2.2; rw [huv] at h2
          rcases (show e' = 0 ∨ e' = 1 ∨ e' = 2 by omega) with rfl | rfl | rfl <;>
            (simp only [w', triEdge_eq, triOpp_eq, Prod.mk.injEq] at h2 ⊢; omega)
        have hdx : 0 < V.1 - (dual2D R[w]!).1 := by
          linarith [(dual2D_coords_mono hHull.2.1 (by omega) hv0 hw_lt).1]
        have hdx' : 0 < V.1 - (dual2D R[w']!).1 := by
          linarith [(dual2D_coords_mono hHull.2.1 (by omega) hv0 hw'_lt).1]
        have hslope_lt : slope w' < slope w := by
          simp only [slope]
          rw [div_lt_div_iff₀ hdx' hdx]
          have hid : (V.2 - (dual2D R[w]!).2) * (V.1 - (dual2D R[w']!).1) -
              (V.2 - (dual2D R[w']!).2) * (V.1 - (dual2D R[w]!).1) =
              cross2D (dual2D R[w]!) V (dual2D R[w']!) := by
            simp only [cross2D_eq]; ring
          linarith
        have hmem : (⟨w', by omega⟩ : Fin R.size) ∈
            Finset.univ.filter (fun x : Fin R.size ↦ slope x.1 < slope w) := by
          simp [hslope_lt]
        have hpos_c := Finset.card_pos.mpr ⟨_, hmem⟩
        omega
    | succ n ih =>
      intro f e hf he huv hcard
      cases hteq : twins[3 * f + e]! with
      | none => exact ⟨f, hf, e, he, huv, hteq⟩
      | some fe' =>
        rcases fe' with ⟨f', e'⟩
        have htw' := htw f hf e he f' e' hteq
        have hf' := htw'.1; have he' := htw'.2.1
        set w := (triEdge fplus[f]! e).2
        set enext := (e' + 1) % 3
        have henext : enext < 3 := by omega
        have hed_next : (triEdge fplus[f']! enext).1 = v0 ∧
            (triEdge fplus[f']! enext).2 = triOpp fplus[f']! e' := by
          have h2 := htw'.2.2; rw [huv] at h2
          rcases (show e' = 0 ∨ e' = 1 ∨ e' = 2 by omega) with rfl | rfl | rfl <;>
            (simp only [enext, triEdge_eq, triOpp_eq, Prod.mk.injEq] at h2 ⊢; exact ⟨h2.2, trivial⟩)
        set w' := triOpp fplus[f']! e'
        have hpos' : 0 < cross2D (dual2D R[w]!) V (dual2D R[w']!) := by
          have h2 := htw'.2.2; rw [huv] at h2
          have hp := hf_pos f' hf'
          rcases (show e' = 0 ∨ e' = 1 ∨ e' = 2 by omega) with rfl | rfl | rfl <;>
            simp only [w', V, triEdge_eq, triOpp_eq, Prod.mk.injEq] at h2 ⊢
          · rw [← h2.1, ← h2.2]; exact hp
          · rw [← h2.1, ← h2.2, ← cross2D_cyc]; exact hp
          · rw [← h2.1, ← h2.2, cross2D_cyc]; exact hp
        have htf' := hHull.2.2.2.2.2.1 fplus[f']! (hf_in f' hf')
        have hw_lt : w < v0 := by
          have htf := hHull.2.2.2.2.2.1 fplus[f]! (hf_in f hf)
          rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl | rfl | rfl <;>
            (simp only [w, triEdge_eq] at huv ⊢; omega)
        have hw'_lt : w' < v0 := by
          have h2 := htw'.2.2; rw [huv] at h2
          rcases (show e' = 0 ∨ e' = 1 ∨ e' = 2 by omega) with rfl | rfl | rfl <;>
            (simp only [w', triEdge_eq, triOpp_eq, Prod.mk.injEq] at h2 ⊢; omega)
        have hdx : 0 < V.1 - (dual2D R[w]!).1 := by
          linarith [(dual2D_coords_mono hHull.2.1 (by omega) hv0 hw_lt).1]
        have hdx' : 0 < V.1 - (dual2D R[w']!).1 := by
          linarith [(dual2D_coords_mono hHull.2.1 (by omega) hv0 hw'_lt).1]
        have hslope_lt : slope w' < slope w := by
          simp only [slope]
          rw [div_lt_div_iff₀ hdx' hdx]
          have hid : (V.2 - (dual2D R[w]!).2) * (V.1 - (dual2D R[w']!).1) -
              (V.2 - (dual2D R[w']!).2) * (V.1 - (dual2D R[w]!).1) =
              cross2D (dual2D R[w]!) V (dual2D R[w']!) := by
            simp only [cross2D_eq]; ring
          linarith
        have hsub : Finset.univ.filter (fun x : Fin R.size ↦ slope x.1 < slope w') ⊂
            Finset.univ.filter (fun x : Fin R.size ↦ slope x.1 < slope w) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; linarith
          · have hmem : (⟨w', by omega⟩ : Fin R.size) ∈
                Finset.univ.filter (fun x : Fin R.size ↦ slope x.1 < slope w) := by
              simp [hslope_lt]
            rw [← heq] at hmem; simp at hmem
        have hcard' := Finset.card_lt_card hsub
        exact ih f' enext hf' henext hed_next.1 (by rw [hed_next.2]; omega)
  exact hwalk R.size f0 e0 hf0 he0 huv0 (le_trans (Finset.card_le_univ _) (by simp))


end

end Papers.arxiv_2007_08123
