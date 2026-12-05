module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.MaxDiagramProjBuild
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Geometric & Combinatorial Validity of Projective Max Power Diagram Cells

Verifies the structural vertex and hull-chain invariants linking `MaxDiagramProjBuild.lean` to
a conforming `PlanarTri`:
1. **`hullChains_bdy_tables_valid`**: strict monotonicity, disjointness of interior upper/lower
   hull vertices, and anti-monotonicity of `lowerHypPt`.
2. **`projVerts_valid`**: coordinate injectivity of `verts`, interiority in `OpenTri Ω`, and all
   `outerAnnulusTris_spec` / `outerAnnulusTris_edge_count_eq` preconditions on `botChain` and
   `hypChain`.
3. **`ellMax_dualVert_opt`**: global `ellMax` optimality of every dual vertex `projQ(q_f)`.

## Main definitions
* `projBotChain`, `projHypChain`: canonical boundary vertex chains `[3, 6, ..., 4]` and
  `[4, 6+p, ..., 5]`.

## Main results
* `hullChains_bdy_tables_valid`, `projVerts_valid`, `ellMax_dualVert_opt`.
-/

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

public section

/-- Canonical bottom boundary chain `[3, 6, 7, ..., 6 + p - 1, 4]` along `E_bot`. -/
@[expose] def projBotChain (p : ℕ) : List ℕ :=
  3 :: (List.range p).map (fun j ↦ 6 + j) ++ [4]

/-- Canonical hypotenuse boundary chain `[4, 6 + p, ..., 6 + p + q' - 1, 5]` along `E_hyp`. -/
@[expose] def projHypChain (p q' : ℕ) : List ℕ :=
  4 :: (List.range q').map (fun m ↦ 6 + p + m) ++ [5]

/-- List formula for `projBotChain p`. -/
theorem projBotChain_eq (p : ℕ) :
    projBotChain p = 3 :: (List.range p).map (fun j ↦ 6 + j) ++ [4] := rfl

/-- List formula for `projHypChain p q'`. -/
theorem projHypChain_eq (p q' : ℕ) :
    projHypChain p q' = 4 :: (List.range q').map (fun m ↦ 6 + p + m) ++ [5] := rfl

/-! ### Section 1: Hull-chain monotonicity, boundary tables & lower-hypotenuse anti-monotonicity -/

/-- Exact structural properties of `extractHullChainsM`, `dedupLowerHypM`, and `buildBdyTablesM`
on any non-collinear maximal chain `R`. -/
theorem hullChains_bdy_tables_valid {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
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
    (hf_nodup : ∀ f₁ < fplus.size, ∀ f₂ < fplus.size, f₁ ≠ f₂ → ¬triCycEq fplus[f₁]! fplus[f₂]!)
    (htw : ∀ f < fplus.size, ∀ e < 3,
      (∀ f' e', twins[3 * f + e]! = some (f', e') ↔
        f' < fplus.size ∧ e' < 3 ∧
        triEdge fplus[f']! e' = ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1)) ∧
      (twins[3 * f + e]! = none ↔
        ∀ f' < fplus.size, ∀ e' < 3,
          triEdge fplus[f']! e' ≠ ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1))) :
    let hc := (extractHullChainsM R.size fplus twins).ret
    -- 1. Strict chain ordering & injectivity:
    (∀ j₁ j₂, j₁ < j₂ → j₂ < hc.upper.size →
      hc.upper[j₂]!.u < hc.upper[j₁]!.u ∧ hc.upper[j₂]!.v < hc.upper[j₁]!.v) ∧
    (∀ j₁ j₂, j₁ < j₂ → j₂ < hc.lower.size →
      hc.lower[j₁]!.u < hc.lower[j₂]!.u ∧ hc.lower[j₁]!.v < hc.lower[j₂]!.v) ∧
    -- 2. Disjointness of outgoing and incoming vertex sets between `upper` and `lower`:
    (∀ j₁ < hc.upper.size, ∀ j₂ < hc.lower.size, hc.upper[j₁]!.u ≠ hc.lower[j₂]!.u) ∧
    (∀ j₁ < hc.upper.size, ∀ j₂ < hc.lower.size, hc.upper[j₁]!.v ≠ hc.lower[j₂]!.v) ∧
    -- 3. Anti-monotonicity of `lowerHypPt` along `hc.lower`:
    (∀ j, j + 1 < hc.lower.size →
      (lowerHypPt R[hc.lower[j + 1]!.u]! R[hc.lower[j + 1]!.v]!).1 ≤
        (lowerHypPt R[hc.lower[j]!.u]! R[hc.lower[j]!.v]!).1 ∧
      ((lowerHypPt R[hc.lower[j + 1]!.u]! R[hc.lower[j + 1]!.v]!).1 =
        (lowerHypPt R[hc.lower[j]!.u]! R[hc.lower[j]!.v]!).1 →
        lowerHypPt R[hc.lower[j + 1]!.u]! R[hc.lower[j + 1]!.v]! =
          lowerHypPt R[hc.lower[j]!.u]! R[hc.lower[j]!.v]!)) := by
  have htw_none : ∀ f < fplus.size, ∀ e < 3, twins[3 * f + e]! = none →
      ∀ f' < fplus.size, ∀ e' < 3,
        triEdge fplus[f']! e' ≠ ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1) :=
    fun f hf e he h ↦ (htw f hf e he).2.mp h
  have hhc := extractHullChainsM_spec hHull hnoncol hf_in hf_pos hf_mem hf_nodup htw
  set hc := (extractHullChainsM R.size fplus twins).ret
  have hu_pos := hhc.2.1
  have hu_0 := hhc.2.2.2.1
  have hu_last := hhc.2.2.2.2.1
  have hu_el := hhc.2.2.2.2.2.1
  have hu_adj := hhc.2.2.2.2.2.2.1
  have hl_pos := hhc.2.2.2.2.2.2.2.1
  have hl_0 := hhc.2.2.2.2.2.2.2.2.2.1
  have hl_last := hhc.2.2.2.2.2.2.2.2.2.2.1
  have hl_el := hhc.2.2.2.2.2.2.2.2.2.2.2.1
  have hl_adj := hhc.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hu_dec : ∀ j₁ j₂, j₁ < j₂ → j₂ < hc.upper.size →
      hc.upper[j₂]!.u < hc.upper[j₁]!.u ∧ hc.upper[j₂]!.v < hc.upper[j₁]!.v := by
    intro j₁ j₂ h12 h2
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show j₁ + 1 ≤ j₂ by omega)
    have hstep : ∀ d, j₁ + 1 + d < hc.upper.size →
        hc.upper[j₁ + 1 + d]!.u < hc.upper[j₁]!.u ∧
        hc.upper[j₁ + 1 + d]!.v < hc.upper[j₁]!.v := by
      intro d; induction d with
      | zero =>
        intro hd
        have ha := hu_adj j₁ hd
        have he1 := (hu_el j₁ (by omega)).1
        have he2 := (hu_el (j₁ + 1) hd).1
        simp only [Nat.add_zero]
        exact ⟨by omega, by omega⟩
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have ha := hu_adj (j₁ + 1 + d) (by omega)
        have he1 := (hu_el j₁ (by omega)).1
        have he2 := (hu_el (j₁ + 1 + d + 1) hd).1
        rw [show j₁ + 1 + (d + 1) = j₁ + 1 + d + 1 by omega]
        exact ⟨by omega, by omega⟩
    exact hstep d h2
  have hl_inc : ∀ j₁ j₂, j₁ < j₂ → j₂ < hc.lower.size →
      hc.lower[j₁]!.u < hc.lower[j₂]!.u ∧ hc.lower[j₁]!.v < hc.lower[j₂]!.v := by
    intro j₁ j₂ h12 h2
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show j₁ + 1 ≤ j₂ by omega)
    have hstep : ∀ d, j₁ + 1 + d < hc.lower.size →
        hc.lower[j₁]!.u < hc.lower[j₁ + 1 + d]!.u ∧
        hc.lower[j₁]!.v < hc.lower[j₁ + 1 + d]!.v := by
      intro d; induction d with
      | zero =>
        intro hd
        have ha := hl_adj j₁ hd
        have he1 := (hl_el j₁ (by omega)).1
        have he2 := (hl_el (j₁ + 1) hd).1
        simp only [Nat.add_zero]
        exact ⟨by omega, by omega⟩
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have ha := hl_adj (j₁ + 1 + d) (by omega)
        have he1 := (hl_el j₁ (by omega)).1
        have he2 := (hl_el (j₁ + 1 + d + 1) hd).1
        rw [show j₁ + 1 + (d + 1) = j₁ + 1 + d + 1 by omega]
        exact ⟨by omega, by omega⟩
    exact hstep d h2
  dsimp only
  refine ⟨hu_dec, hl_inc, ?_, ?_, ?_⟩
  · -- Disjointness of outgoing vertices `upper[j₁].u ≠ lower[j₂].u`:
    intro j₁ hj₁ j₂ hj₂ heq
    have hu1 := hu_el j₁ hj₁
    have hl2 := hl_el j₂ hj₂
    have hj1_pos : 0 < j₁ := by
      by_contra h0; push Not at h0
      have hj0 : j₁ = 0 := by omega
      subst hj0; rw [hu_0] at heq; omega
    have hu0 := hu_el (j₁ - 1) (by omega)
    have hadj := hu_adj (j₁ - 1) (by omega)
    have hsub : j₁ - 1 + 1 = j₁ := by omega
    rw [hsub] at hadj
    have hns := unpertHull_no_switch_interior hHull hnoncol hf_in hf_pos hf_mem htw_none
      hu0.2.2.1 hu0.2.2.2.1 hl2.2.2.1 hl2.2.2.2.1 hu0.2.2.2.2.2 hl2.2.2.2.2.2
      (by rw [hu0.2.2.2.2.1, hadj]) (by rw [hl2.2.2.2.2.1, ← heq])
      (by omega) (by omega)
    exact hns (Or.inl ⟨by omega, by omega⟩)
  · -- Disjointness of incoming vertices `upper[j₁].v ≠ lower[j₂].v`:
    intro j₁ hj₁ j₂ hj₂ heq
    have hu1 := hu_el j₁ hj₁
    have hl2 := hl_el j₂ hj₂
    have hj1_lt : j₁ + 1 < hc.upper.size := by
      by_contra h0; push Not at h0
      have hjl : j₁ = hc.upper.size - 1 := by omega
      subst hjl; rw [hu_last] at heq; omega
    have hu2 := hu_el (j₁ + 1) hj1_lt
    have hadj := hu_adj j₁ hj1_lt
    have hns := unpertHull_no_switch_interior hHull hnoncol hf_in hf_pos hf_mem htw_none
      hl2.2.2.1 hl2.2.2.2.1 hu2.2.2.1 hu2.2.2.2.1 hl2.2.2.2.2.2 hu2.2.2.2.2.2
      (by rw [hl2.2.2.2.2.1, ← heq]) (by rw [hu2.2.2.2.2.1, ← hadj])
      (by omega) (by omega)
    exact hns (Or.inr ⟨by omega, by omega⟩)
  · -- Anti-monotonicity of `lowerHypPt` along `hc.lower`:
    intro j hj
    have he1 := hl_el j (by omega)
    have he2 := hl_el (j + 1) hj
    have hadj := hl_adj j hj
    set u := hc.lower[j]!.u; set v := hc.lower[j]!.v; set w := hc.lower[j + 1]!.v
    have hmc1 := hHull.2.1 u v (by simpa using (by omega : u < R.size))
      (by simpa using he1.2.1) he1.1
    have hmc2 := hHull.2.1 v w (by simpa using he1.2.1)
      (by simpa using he2.2.1) (by rw [hadj]; exact he2.1)
    simp only [Array.getElem_toList] at hmc1 hmc2
    rw [← getElem!_pos R u (by omega), ← getElem!_pos R v he1.2.1] at hmc1
    rw [← getElem!_pos R v he1.2.1, ← getElem!_pos R w he2.2.1] at hmc2
    have hconv : 0 ≤ cross2D (dual2D R[u]!) (dual2D R[v]!) (dual2D R[w]!) := by
      have h := unpertHull_all_nonneg hHull hf_in hf_pos hf_mem htw_none
        he1.2.2.1 he1.2.2.2.1 he1.2.2.2.2.2 w he2.2.1
      rwa [he1.2.2.2.2.1] at h
    have ha := lowerHypPt_anti hmc1.1 hmc2.1 hmc1.2 hmc2.2 hconv
    rw [← hadj]
    refine ⟨ha.1, fun hxeq ↦ ?_⟩
    have hS1 : 0 < (R[v]!.1 - R[u]!.1) + (R[u]!.2 - R[v]!.2) := by linarith [hmc1.1, hmc1.2]
    have hS2 : 0 < (R[w]!.1 - R[v]!.1) + (R[v]!.2 - R[w]!.2) := by linarith [hmc2.1, hmc2.2]
    have hs1 : (lowerHypPt R[u]! R[v]!).1 + (lowerHypPt R[u]! R[v]!).2 = 1 := by
      simp only [lowerHypPt_eq]; rw [← add_div, div_self hS1.ne']
    have hs2 : (lowerHypPt R[v]! R[w]!).1 + (lowerHypPt R[v]! R[w]!).2 = 1 := by
      simp only [lowerHypPt_eq]; rw [← add_div, div_self hS2.ne']
    exact Prod.ext hxeq (by linarith)

/-! ### Section 2: Projective vertex injectivity, interiority & annulus preconditions -/

/-- Coordinate injectivity, `OpenTri Ω` interiority for `v ≥ 3`, and `outerAnnulusTris_spec`
preconditions on `projBotChain` and `projHypChain`. -/
theorem projVerts_valid {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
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
    (hf_nodup : ∀ f₁ < fplus.size, ∀ f₂ < fplus.size, f₁ ≠ f₂ → ¬triCycEq fplus[f₁]! fplus[f₂]!)
    (htw : ∀ f < fplus.size, ∀ e < 3,
      (∀ f' e', twins[3 * f + e]! = some (f', e') ↔
        f' < fplus.size ∧ e' < 3 ∧
        triEdge fplus[f']! e' = ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1)) ∧
      (twins[3 * f + e]! = none ↔
        ∀ f' < fplus.size, ∀ e' < 3,
          triEdge fplus[f']! e' ≠ ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1))) :
    let cc := (buildCoplanarCompsM R fplus twins).ret
    let hc := (extractHullChainsM R.size fplus twins).ret
    let B_top := (computeBTopM R cc.compVerts).ret
    let hits := (computeUpperHitsM R hc.upper B_top).ret
    let A_top := (computeATopM R cc.compVerts hits).ret
    let hyp := (dedupLowerHypM R hc.lower).ret
    let V := (assembleVertsM A_top B_top R hc.upper hyp.1 cc.compVerts).ret
    let p := hc.upper.size
    let q' := hyp.1.size
    let botChain := projBotChain p
    let hypChain := projHypChain p q'
    -- 1. Injectivity of vertex coordinates:
    (∀ u < V.size, ∀ v < V.size, V[u]! = V[v]! → u = v) ∧
    -- 2. Every vertex `v ≥ 3` lies in `ClosedTri Δ₁` (hence `OpenTri Ω`):
    (∀ v < V.size, 3 ≤ v → V[v]! ∈ ClosedTri (0, 0) (1, 0) (0, 1)) ∧
    -- 3. All `outerAnnulusTris_spec` / `outerAnnulusTris_edge_count_eq` preconditions:
    2 ≤ botChain.length ∧ 2 ≤ hypChain.length ∧
    botChain[0]'(by simp [botChain, projBotChain]) = 3 ∧
    botChain[botChain.length - 1]'(by simp [botChain, projBotChain]) = 4 ∧
    hypChain[0]'(by simp [hypChain, projHypChain]) = 4 ∧
    hypChain[hypChain.length - 1]'(by simp [hypChain, projHypChain]) = 5 ∧
    (∀ j < botChain.length, botChain[j]! < V.size ∧ (V[botChain[j]!]!).2 = 0) ∧
    (∀ j, j + 1 < botChain.length → (V[botChain[j]!]!).1 < (V[botChain[j + 1]!]!).1) ∧
    (∀ j < hypChain.length, hypChain[j]! < V.size ∧
      (V[hypChain[j]!]!).1 + (V[hypChain[j]!]!).2 = 1) ∧
    (∀ j, j + 1 < hypChain.length → (V[hypChain[j + 1]!]!).1 < (V[hypChain[j]!]!).1) := by
  have htw_fwd : ∀ f < fplus.size, ∀ e < 3, ∀ f' e', twins[3 * f + e]! = some (f', e') →
      f' < fplus.size ∧ e' < 3 ∧
      triEdge fplus[f']! e' = ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1) :=
    fun f hf e he f' e' h ↦ (htw f hf e he).1 f' e' |>.mp h
  have htw_symm : ∀ f < fplus.size, ∀ e < 3, ∀ f' e', twins[3 * f + e]! = some (f', e') →
      twins[3 * f' + e']! = some (f, e) := by
    intro f hf e he f' e' h
    have h1 := htw_fwd f hf e he f' e' h
    exact (htw f' h1.1 e' h1.2.1).1 f e |>.mpr ⟨hf, he, by rw [h1.2.2]⟩
  have htw_none : ∀ f < fplus.size, ∀ e < 3, twins[3 * f + e]! = none →
      ∀ f' < fplus.size, ∀ e' < 3,
        triEdge fplus[f']! e' ≠ ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1) :=
    fun f hf e he h ↦ (htw f hf e he).2.mp h
  dsimp only
  have hcc := buildCoplanarCompsM_spec R fplus twins hf_pos htw_fwd htw_symm
  have hinj_c := compVerts_injective hHull hf_in hf_pos hf_mem hf_nodup htw
  have hhc := extractHullChainsM_spec hHull hnoncol hf_in hf_pos hf_mem hf_nodup htw
  have hbt := hullChains_bdy_tables_valid hHull hnoncol hf_in hf_pos hf_mem hf_nodup htw
  set cc := (buildCoplanarCompsM R fplus twins).ret
  set hc := (extractHullChainsM R.size fplus twins).ret
  have hB := computeBTopM_spec R cc.compVerts
  set B_top := (computeBTopM R cc.compVerts).ret
  have hH := computeUpperHitsM_spec R hc.upper B_top
  set hits := (computeUpperHitsM R hc.upper B_top).ret
  have hA := computeATopM_spec R cc.compVerts hits
  set A_top := (computeATopM R cc.compVerts hits).ret
  have hD := dedupLowerHypM_spec hHull.2.1 hhc.2.2.2.2.2.2.2.1
    (fun j hj ↦ ⟨(hhc.2.2.2.2.2.2.2.2.2.2.2.1 j hj).1,
      (hhc.2.2.2.2.2.2.2.2.2.2.2.1 j hj).2.1⟩) hbt.2.2.2.2
  set hyp := (dedupLowerHypM R hc.lower).ret
  have hV := assembleVertsM_spec A_top B_top R hc.upper hyp.1 cc.compVerts
  set V := (assembleVertsM A_top B_top R hc.upper hyp.1 cc.compVerts).ret
  set p := hc.upper.size
  set q' := hyp.1.size
  -- Band coordinate properties:
  have hB_band : ∀ j < p, 0 < (V[6 + j]!).1 ∧ (V[6 + j]!).1 < 1 ∧ (V[6 + j]!).2 = 0 := by
    intro j hj
    rw [hV.2.2.2.2.2.2.2.2.1 j hj]
    have ha : upperHitA R[hc.upper[j]!.u]! R[hc.upper[j]!.v]! B_top < A_top + 1 := by
      have h1 := hA.2.2.2 j (by rw [hH.2.1]; exact hj)
      rwa [hH.2.2 j hj] at h1
    have hc1 := upperBdyPt_coords (B := B_top) ha
    exact ⟨hc1.2.1, hc1.2.2.1, hc1.1⟩
  have hB_inc : ∀ j, j + 1 < p → (V[6 + j]!).1 < (V[6 + (j + 1)]!).1 := by
    intro j hj
    rw [hV.2.2.2.2.2.2.2.2.1 j (by omega), hV.2.2.2.2.2.2.2.2.1 (j + 1) hj]
    have he1 := hhc.2.2.2.2.2.1 j (by omega)
    have he2 := hhc.2.2.2.2.2.1 (j + 1) hj
    have hadj := hhc.2.2.2.2.2.2.1 j hj
    have hq1B : (triDualVert R fplus[hc.upper[j]!.face]!).2 < B_top + 1 := by
      have h1 := hcc.2.2.2.1 hc.upper[j]!.face he1.2.2.1
      rw [← h1.2]; exact hB.2.2 _ h1.1
    have hq2B : (triDualVert R fplus[hc.upper[j + 1]!.face]!).2 < B_top + 1 := by
      have h1 := hcc.2.2.2.1 hc.upper[j + 1]!.face he2.2.2.1
      rw [← h1.2]; exact hB.2.2 _ h1.1
    have hanti := upperHitA_strict_anti hHull hf_in hf_pos hf_mem htw_none
      he1.2.2.1 he1.2.2.2.1 he2.2.2.1 he2.2.2.2.1 (by rw [hadj]; exact he2.1) he1.1 he1.2.1
      he1.2.2.2.2.1 he1.2.2.2.2.2 (by rw [he2.2.2.2.2.1, hadj]) he2.2.2.2.2.2 hq1B hq2B
    have hanti' : upperHitA R[hc.upper[j + 1]!.u]! R[hc.upper[j + 1]!.v]! B_top <
        upperHitA R[hc.upper[j]!.u]! R[hc.upper[j]!.v]! B_top := by
      rw [← hadj]; exact hanti
    have ha1 : upperHitA R[hc.upper[j]!.u]! R[hc.upper[j]!.v]! B_top < A_top + 1 := by
      have h1 := hA.2.2.2 j (by rw [hH.2.1]; omega); rwa [hH.2.2 j (by omega)] at h1
    have ha2 : upperHitA R[hc.upper[j + 1]!.u]! R[hc.upper[j + 1]!.v]! B_top < A_top + 1 := by
      have h1 := hA.2.2.2 (j + 1) (by rw [hH.2.1]; exact hj); rwa [hH.2.2 (j + 1) hj] at h1
    exact upperBdyPt_fst_lt ha1 ha2 hanti'
  have hB_mono : ∀ j₁ j₂, j₁ < j₂ → j₂ < p → (V[6 + j₁]!).1 < (V[6 + j₂]!).1 := by
    intro j₁ j₂ h12 h2
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show j₁ + 1 ≤ j₂ by omega)
    have hstep : ∀ d, j₁ + 1 + d < p → (V[6 + j₁]!).1 < (V[6 + (j₁ + 1 + d)]!).1 := by
      intro d; induction d with
      | zero => intro hd; exact hB_inc j₁ hd
      | succ d ih => intro hd; exact lt_trans (ih (by omega)) (hB_inc (j₁ + 1 + d) (by omega))
    exact hstep d h2
  have hH_band : ∀ m < q', 0 < (V[6 + p + m]!).1 ∧ (V[6 + p + m]!).1 < 1 ∧
      (V[6 + p + m]!).1 + (V[6 + p + m]!).2 = 1 := by
    intro m hm; rw [hV.2.2.2.2.2.2.2.2.2.1 m hm]; exact hD.2.2.2.2.2.2.2.2.2.2 m hm
  have hH_dec : ∀ m, m + 1 < q' → (V[6 + p + (m + 1)]!).1 < (V[6 + p + m]!).1 := by
    intro m hm
    rw [hV.2.2.2.2.2.2.2.2.2.1 (m + 1) hm, hV.2.2.2.2.2.2.2.2.2.1 m (by omega)]
    exact hD.2.2.2.2.2.2.2.2.2.1 m hm
  have hH_mono : ∀ m₁ m₂, m₁ < m₂ → m₂ < q' → (V[6 + p + m₂]!).1 < (V[6 + p + m₁]!).1 := by
    intro m₁ m₂ h12 h2
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show m₁ + 1 ≤ m₂ by omega)
    have hstep : ∀ d, m₁ + 1 + d < q' → (V[6 + p + (m₁ + 1 + d)]!).1 < (V[6 + p + m₁]!).1 := by
      intro d; induction d with
      | zero => intro hd; exact hH_dec m₁ hd
      | succ d ih => intro hd; exact lt_trans (hH_dec (m₁ + 1 + d) (by omega)) (ih (by omega))
    exact hstep d h2
  have hP_open : ∀ c < cc.compVerts.size,
      V[6 + p + q' + c]! ∈ OpenTri (0, 0) (1, 0) (0, 1) := by
    intro c hc'
    rw [hV.2.2.2.2.2.2.2.2.2.2 c hc']
    exact projQ_mem_openDelta_lt (hA.2.2.1 c hc') (hB.2.2 c hc')
  -- Helper: classify coordinate signatures of every index `v < V.size`:
  have hV_cl : ∀ v < V.size, 3 ≤ v → V[v]! ∈ ClosedTri (0, 0) (1, 0) (0, 1) := by
    intro v hv hv3
    have hsz : V.size = 6 + p + q' + cc.compVerts.size := hV.2.1
    by_cases h3 : v = 3
    · subst h3; rw [hV.2.2.2.2.2.1]; simp [closedTri_eq, cross2D_eq]
    · by_cases h4 : v = 4
      · subst h4; rw [hV.2.2.2.2.2.2.1]; simp [closedTri_eq, cross2D_eq]
      · by_cases h5 : v = 5
        · subst h5; rw [hV.2.2.2.2.2.2.2.1]; simp [closedTri_eq, cross2D_eq]
        · by_cases hB' : v < 6 + p
          · have hb := hB_band (v - 6) (by omega)
            have heq : 6 + (v - 6) = v := by omega
            rw [heq] at hb
            exact ⟨by simp only [cross2D_eq]; linarith, by simp only [cross2D_eq]; linarith,
              by simp only [cross2D_eq]; linarith⟩
          · by_cases hH' : v < 6 + p + q'
            · have hh := hH_band (v - (6 + p)) (by omega)
              have heq : 6 + p + (v - (6 + p)) = v := by omega
              rw [heq] at hh
              exact ⟨by simp only [cross2D_eq]; linarith, by simp only [cross2D_eq]; linarith,
                by simp only [cross2D_eq]; linarith⟩
            · have hp := hP_open (v - (6 + p + q')) (by omega)
              have heq : 6 + p + q' + (v - (6 + p + q')) = v := by omega
              rw [heq] at hp
              exact ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
  change (∀ u < V.size, ∀ v < V.size, V[u]! = V[v]! → u = v) ∧
    (∀ v < V.size, 3 ≤ v → V[v]! ∈ ClosedTri (0, 0) (1, 0) (0, 1)) ∧
    2 ≤ (projBotChain p).length ∧ 2 ≤ (projHypChain p q').length ∧
    (projBotChain p)[0]'(by simp [projBotChain]) = 3 ∧
    (projBotChain p)[(projBotChain p).length - 1]'(by simp [projBotChain]) = 4 ∧
    (projHypChain p q')[0]'(by simp [projHypChain]) = 4 ∧
    (projHypChain p q')[(projHypChain p q').length - 1]'(by simp [projHypChain]) = 5 ∧
    (∀ j < (projBotChain p).length, (projBotChain p)[j]! < V.size ∧
      (V[(projBotChain p)[j]!]!).2 = 0) ∧
    (∀ j, j + 1 < (projBotChain p).length →
      (V[(projBotChain p)[j]!]!).1 < (V[(projBotChain p)[j + 1]!]!).1) ∧
    (∀ j < (projHypChain p q').length, (projHypChain p q')[j]! < V.size ∧
      (V[(projHypChain p q')[j]!]!).1 + (V[(projHypChain p q')[j]!]!).2 = 1) ∧
    (∀ j, j + 1 < (projHypChain p q').length →
      (V[(projHypChain p q')[j + 1]!]!).1 < (V[(projHypChain p q')[j]!]!).1)
  refine ⟨?_, hV_cl, by simp [projBotChain], by simp [projHypChain], rfl, ?_, rfl, ?_,
    ?_, ?_, ?_, ?_⟩
  · -- 1. Coordinate injectivity across all bands:
    have hlt_ne : ∀ u v, u < v → v < V.size → V[u]! ≠ V[v]! := by
      intro u v huv hv heq
      have hsz : V.size = 6 + p + q' + cc.compVerts.size := hV.2.1
      have hcl_coords : ∀ w < V.size, 3 ≤ w →
          0 ≤ (V[w]!).1 ∧ 0 ≤ (V[w]!).2 ∧ (V[w]!).1 + (V[w]!).2 ≤ 1 := by
        intro w hw hw3
        have hc := hV_cl w hw hw3
        exact ⟨by have := hc.2.2; simp only [cross2D_eq] at this; linarith,
          by have := hc.1; simp only [cross2D_eq] at this; linarith,
          by have := hc.2.1; simp only [cross2D_eq] at this; linarith⟩
      by_cases hu3 : u < 3
      · by_cases hv3 : v < 3
        · rcases (show (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) by omega) with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hV.2.2.1, hV.2.2.2.1] at heq; have := congrArg Prod.fst heq; norm_num at this
          · rw [hV.2.2.1, hV.2.2.2.2.1] at heq; have := congrArg Prod.snd heq; norm_num at this
          · rw [hV.2.2.2.1, hV.2.2.2.2.1] at heq; have := congrArg Prod.fst heq; norm_num at this
        · have hv' := hcl_coords v hv (by omega)
          rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl | rfl | rfl
          · rw [hV.2.2.1] at heq; rw [← heq] at hv'; norm_num at hv'
          · rw [hV.2.2.2.1] at heq; rw [← heq] at hv'; norm_num at hv'
          · rw [hV.2.2.2.2.1] at heq; rw [← heq] at hv'; norm_num at hv'
      · -- Both `u, v ≥ 3`:
        have hopen_xy : ∀ w, 6 + p + q' ≤ w → w < V.size →
            0 < (V[w]!).1 ∧ 0 < (V[w]!).2 ∧ (V[w]!).1 + (V[w]!).2 < 1 := by
          intro w hw1 hw2
          have ho := hP_open (w - (6 + p + q')) (by omega)
          have he : 6 + p + q' + (w - (6 + p + q')) = w := by omega
          rw [he] at ho
          exact ⟨by have := ho.2.2; simp only [cross2D_eq] at this; linarith,
            by have := ho.1; simp only [cross2D_eq] at this; linarith,
            by have := ho.2.1; simp only [cross2D_eq] at this; linarith⟩
        by_cases hu6 : u < 6
        · -- `u ∈ {3, 4, 5}`:
          by_cases hv6 : v < 6
          · rcases (show (u = 3 ∧ v = 4) ∨ (u = 3 ∧ v = 5) ∨ (u = 4 ∧ v = 5) by omega) with
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [hV.2.2.2.2.2.1, hV.2.2.2.2.2.2.1] at heq
              have := congrArg Prod.fst heq; norm_num at this
            · rw [hV.2.2.2.2.2.1, hV.2.2.2.2.2.2.2.1] at heq
              have := congrArg Prod.snd heq; norm_num at this
            · rw [hV.2.2.2.2.2.2.1, hV.2.2.2.2.2.2.2.1] at heq
              have := congrArg Prod.fst heq; norm_num at this
          · -- `u ∈ {3, 4, 5}` vs `v ≥ 6`: every `v ≥ 6` has `0 < V[v].1 < 1`!
            have hv01 : 0 < (V[v]!).1 ∧ (V[v]!).1 < 1 := by
              by_cases hvB : v < 6 + p
              · have hb := hB_band (v - 6) (by omega)
                rw [show 6 + (v - 6) = v by omega] at hb; exact ⟨hb.1, hb.2.1⟩
              · by_cases hvH : v < 6 + p + q'
                · have hh := hH_band (v - (6 + p)) (by omega)
                  rw [show 6 + p + (v - (6 + p)) = v by omega] at hh; exact ⟨hh.1, hh.2.1⟩
                · have hp := hopen_xy v (by omega) hv; exact ⟨hp.1, by linarith⟩
            rcases (show u = 3 ∨ u = 4 ∨ u = 5 by omega) with rfl | rfl | rfl
            · rw [hV.2.2.2.2.2.1] at heq; rw [← heq] at hv01; norm_num at hv01
            · rw [hV.2.2.2.2.2.2.1] at heq; rw [← heq] at hv01; norm_num at hv01
            · rw [hV.2.2.2.2.2.2.2.1] at heq; rw [← heq] at hv01; norm_num at hv01
        · -- Both `u, v ≥ 6`:
          by_cases huB : u < 6 + p
          · have hbu := hB_band (u - 6) (by omega)
            rw [show 6 + (u - 6) = u by omega] at hbu
            by_cases hvB : v < 6 + p
            · have hm := hB_mono (u - 6) (v - 6) (by omega) (by omega)
              rw [show 6 + (u - 6) = u by omega, show 6 + (v - 6) = v by omega, heq] at hm
              exact lt_irrefl _ hm
            · by_cases hvH : v < 6 + p + q'
              · have hhv := hH_band (v - (6 + p)) (by omega)
                rw [show 6 + p + (v - (6 + p)) = v by omega, ← heq] at hhv; linarith
              · have hpv := hopen_xy v (by omega) hv; rw [← heq] at hpv; linarith
          · by_cases huH : u < 6 + p + q'
            · have hhu := hH_band (u - (6 + p)) (by omega)
              rw [show 6 + p + (u - (6 + p)) = u by omega] at hhu
              by_cases hvH : v < 6 + p + q'
              · have hm := hH_mono (u - (6 + p)) (v - (6 + p)) (by omega) (by omega)
                rw [show 6 + p + (u - (6 + p)) = u by omega,
                  show 6 + p + (v - (6 + p)) = v by omega, heq] at hm
                exact lt_irrefl _ hm
              · have hpv := hopen_xy v (by omega) hv; rw [← heq] at hpv; linarith
            · -- Both in component band `≥ 6 + p + q'`:
              set c1 := u - (6 + p + q'); set c2 := v - (6 + p + q')
              have hc1 : c1 < cc.compVerts.size := by omega
              have hc2 : c2 < cc.compVerts.size := by omega
              have he1 : 6 + p + q' + c1 = u := by omega
              have he2 : 6 + p + q' + c2 = v := by omega
              rw [← he1, ← he2, hV.2.2.2.2.2.2.2.2.2.2 c1 hc1, hV.2.2.2.2.2.2.2.2.2.2 c2 hc2] at heq
              have hd1 := (projDenom_pos (hA.2.2.1 c1 hc1) (hB.2.2 c1 hc1).le).ne'
              have hd2 := (projDenom_pos (hA.2.2.1 c2 hc2) (hB.2.2 c2 hc2).le).ne'
              have hceq := hinj_c c1 hc1 c2 hc2 (projQ_inj hd1 hd2 heq)
              omega
    intro u hu v hv heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt_ne u v hlt hv heq
    · exact hlt_ne v u hgt hu heq.symm
  · -- `botChain[last] = 4`:
    have hidx : (projBotChain p).length - 1 = p + 1 := by simp [projBotChain]
    calc (projBotChain p)[(projBotChain p).length - 1]'(by simp [projBotChain])
        = (projBotChain p)[p + 1]'(by simp [projBotChain]) := by congr 1
      _ = 4 := by
          simp only [projBotChain]
          rw [List.getElem_append_right (by simp)]; simp
  · -- `hypChain[last] = 5`:
    have hidx : (projHypChain p q').length - 1 = q' + 1 := by simp [projHypChain]
    calc (projHypChain p q')[(projHypChain p q').length - 1]'(by simp [projHypChain])
        = (projHypChain p q')[q' + 1]'(by simp [projHypChain]) := by congr 1
      _ = 5 := by
          simp only [projHypChain]
          rw [List.getElem_append_right (by simp)]; simp
  · -- `botChain` bounds and `y = 0`:
    intro j hj
    have hbl : (projBotChain p).length = p + 2 := by simp [projBotChain]
    have hget : (projBotChain p)[j]! = if j = 0 then 3 else if j ≤ p then 6 + (j - 1) else 4 := by
      rw [getElem!_pos (projBotChain p) j hj]
      cases j with
      | zero => rfl
      | succ m =>
        simp only [projBotChain, Nat.succ_ne_zero, ↓reduceIte]
        by_cases hm : m < p
        · rw [List.getElem_append_left (by simp [hm])]
          simp [show m + 1 ≤ p by omega]
        · rw [List.getElem_append_right (by simp; omega)]
          have hmeq : m = p := by omega
          simp [hmeq]
    rw [hget]
    split_ifs with h0 hle
    · exact ⟨by rw [hV.2.1]; omega, by rw [hV.2.2.2.2.2.1]⟩
    · exact ⟨by rw [hV.2.1]; omega, (hB_band (j - 1) (by omega)).2.2⟩
    · exact ⟨by rw [hV.2.1]; omega, by rw [hV.2.2.2.2.2.2.1]⟩
  · -- `botChain` strictly increasing `x`:
    intro j hj
    have hbl : (projBotChain p).length = p + 2 := by simp [projBotChain]
    have hget : ∀ r < p + 2,
        (projBotChain p)[r]! = if r = 0 then 3 else if r ≤ p then 6 + (r - 1) else 4 := by
      intro r hr
      rw [getElem!_pos (projBotChain p) r (by omega)]
      cases r with
      | zero => rfl
      | succ m =>
        simp only [projBotChain, Nat.succ_ne_zero, ↓reduceIte]
        by_cases hm : m < p
        · rw [List.getElem_append_left (by simp [hm])]; simp [show m + 1 ≤ p by omega]
        · rw [List.getElem_append_right (by simp; omega)]
          have hmeq : m = p := by omega
          simp [hmeq]
    rw [hget j (by omega), hget (j + 1) (by omega)]
    have hp_pos : 0 < p := hhc.2.1
    by_cases h0 : j = 0
    · subst h0
      simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        show 1 ≤ p by omega, Nat.sub_self, Nat.add_zero]
      rw [hV.2.2.2.2.2.1]; exact (hB_band 0 hp_pos).1
    · by_cases hjp : j < p
      · simp only [h0, show j ≤ p by omega, show ¬(j + 1 = 0) by omega,
          show j + 1 ≤ p by omega, ↓reduceIte]
        have hsub : j + 1 - 1 = (j - 1) + 1 := by omega
        rw [hsub]; exact hB_inc (j - 1) (by omega)
      · have hjeq : j = p := by omega
        subst hjeq
        simp only [h0, le_refl, show ¬(p + 1 = 0) by omega, show ¬(p + 1 ≤ p) by omega,
          ↓reduceIte]
        rw [hV.2.2.2.2.2.2.1]; exact (hB_band (p - 1) (by omega)).2.1
  · -- `hypChain` bounds and `x + y = 1`:
    intro j hj
    have hhl : (projHypChain p q').length = q' + 2 := by simp [projHypChain]
    have hget : (projHypChain p q')[j]! =
        if j = 0 then 4 else if j ≤ q' then 6 + p + (j - 1) else 5 := by
      rw [getElem!_pos (projHypChain p q') j hj]
      cases j with
      | zero => rfl
      | succ m =>
        simp only [projHypChain, Nat.succ_ne_zero, ↓reduceIte]
        by_cases hm : m < q'
        · rw [List.getElem_append_left (by simp [hm])]; simp [show m + 1 ≤ q' by omega]
        · rw [List.getElem_append_right (by simp; omega)]
          have hmeq : m = q' := by omega
          simp [hmeq]
    rw [hget]
    split_ifs with h0 hle
    · exact ⟨by rw [hV.2.1]; omega, by rw [hV.2.2.2.2.2.2.1]; norm_num⟩
    · exact ⟨by rw [hV.2.1]; omega, (hH_band (j - 1) (by omega)).2.2⟩
    · exact ⟨by rw [hV.2.1]; omega, by rw [hV.2.2.2.2.2.2.2.1]; norm_num⟩
  · -- `hypChain` strictly decreasing `x`:
    intro j hj
    have hhl : (projHypChain p q').length = q' + 2 := by simp [projHypChain]
    have hget : ∀ r < q' + 2, (projHypChain p q')[r]! =
        if r = 0 then 4 else if r ≤ q' then 6 + p + (r - 1) else 5 := by
      intro r hr
      rw [getElem!_pos (projHypChain p q') r (by omega)]
      cases r with
      | zero => rfl
      | succ m =>
        simp only [projHypChain, Nat.succ_ne_zero, ↓reduceIte]
        by_cases hm : m < q'
        · rw [List.getElem_append_left (by simp [hm])]; simp [show m + 1 ≤ q' by omega]
        · rw [List.getElem_append_right (by simp; omega)]
          have hmeq : m = q' := by omega
          simp [hmeq]
    rw [hget j (by omega), hget (j + 1) (by omega)]
    have hq_pos : 0 < q' := hD.2.2.1
    by_cases h0 : j = 0
    · subst h0
      simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        show 1 ≤ q' by omega, Nat.sub_self, Nat.add_zero]
      rw [hV.2.2.2.2.2.2.1]; exact (hH_band 0 hq_pos).2.1
    · by_cases hjq : j < q'
      · simp only [h0, show j ≤ q' by omega, show ¬(j + 1 = 0) by omega,
          show j + 1 ≤ q' by omega, ↓reduceIte]
        have hsub : j + 1 - 1 = (j - 1) + 1 := by omega
        rw [hsub]; exact hH_dec (j - 1) (by omega)
      · have hjeq : j = q' := by omega
        subst hjeq
        simp only [h0, le_refl, show ¬(q' + 1 = 0) by omega, show ¬(q' + 1 ≤ q') by omega,
          ↓reduceIte]
        rw [hV.2.2.2.2.2.2.2.1]; exact (hH_band (q' - 1) (by omega)).1

/-! ### Section 3: Dual-vertex global `ellMax` optimality & ring-edge indexing -/

/-- Global `ellMax` optimality of `projQ A B (triDualVert R fplus[f]!)` for any vertex `i`
of face `f`. -/
theorem ellMax_dualVert_opt {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
    (hHull : IsPerturbedLowerHull R tris)
    (hf_in : ∀ f < fplus.size, fplus[f]! ∈ tris.toList)
    (hf_pos : ∀ f < fplus.size,
      0 < cross2D (dual2D R[fplus[f]!.1]!) (dual2D R[fplus[f]!.2.1]!) (dual2D R[fplus[f]!.2.2]!))
    {A B : ℝ} {i f e : ℕ} (hf : f < fplus.size) (he : e < 3)
    (hi : (triEdge fplus[f]! e).1 = i)
    (hqA : (triDualVert R fplus[f]!).1 < A + 1) (hqB : (triDualVert R fplus[f]!).2 < B + 1) :
    ∀ m < R.size,
      ellMax A B R[m]! (projQ A B (triDualVert R fplus[f]!)) ≤
        ellMax A B R[i]! (projQ A B (triDualVert R fplus[f]!)) := by
  intro m hm
  have hdm := dualVert_global_max hHull (hf_in f hf) (hf_pos f hf) m hm
  change diagramFn R[m]! (triDualVert R fplus[f]!) ≤
    diagramFn R[fplus[f]!.1]! (triDualVert R fplus[f]!) at hdm
  have heq := diagramFn_eq_at_dualVert (ne_of_gt (hf_pos f hf))
  change diagramFn R[fplus[f]!.2.1]! (triDualVert R fplus[f]!) =
    diagramFn R[fplus[f]!.1]! (triDualVert R fplus[f]!) ∧
    diagramFn R[fplus[f]!.2.2]! (triDualVert R fplus[f]!) =
    diagramFn R[fplus[f]!.1]! (triDualVert R fplus[f]!) at heq
  have hieq : diagramFn R[i]! (triDualVert R fplus[f]!) =
      diagramFn R[fplus[f]!.1]! (triDualVert R fplus[f]!) := by
    rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl | rfl | rfl
    · simp only [triEdge_eq] at hi; rw [← hi]
    · simp only [triEdge_eq] at hi; rw [← hi]; exact heq.1
    · simp only [triEdge_eq] at hi; rw [← hi]; exact heq.2
  have hd := projDenom_pos hqA hqB.le
  have hsub := ellMax_sub_eq_diagramFn_sub (A := A) (B := B) R[m]! R[i]!
    (triDualVert R fplus[f]!) hd.ne'
  nlinarith

/-- Helper: `ringDirectedEdges` of `ps ++ suffix` (`ps` nonempty). -/
theorem ringDirectedEdges_getElem_eq (L : List ℕ) (r : ℕ) (hr : r < L.length) :
    (ringDirectedEdges L)[r]'(by simpa [ringDirectedEdges] using hr) =
      (L[r], L[(r + 1) % L.length]'(Nat.mod_lt _ (by omega))) := by
  simp only [ringDirectedEdges_eq, List.getElem_map, List.getElem_range]
  rw [getElem!_pos L r hr, getElem!_pos L ((r + 1) % L.length) (Nat.mod_lt _ (by omega))]

end

end Papers.arxiv_2007_08123
