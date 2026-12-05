module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Dynamic Products of
   Ranks", arXiv:2007.08123, https://arxiv.org/abs/2007.08123. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_08123.MaxDiagramProjEdgeAux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three-Band Directed Half-Edge Balance for Projective Max Power Diagram Cells

Proves `allCellPolys_edge_balance`: across all `k = R.size` cell polygons emitted by
`buildAllCellPolysM`, every interior bisector edge and every boundary ray edge cancels in exact
1-to-1 reversed pairs, leaving precisely the CCW boundary `∂Δ₁` matching `outerAnnulusTris`.

## Main results
* `allCellPolys_edge_balance`: exact `ℕ` directed-edge balance of `polys.toList.flatMap
  ringDirectedEdges` against `(projBotChain p).zip ... ++ (projHypChain p q').zip ... ++ [(5, 3)]`.
-/

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

public section

private theorem bdyTables_spec_of_hull {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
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
    let hyp := (dedupLowerHypM R hc.lower).ret
    let res := (buildBdyTablesM R.size hc.upper hc.lower hyp.2).ret
    (buildBdyTablesM R.size hc.upper hc.lower hyp.2).time =
      2 * R.size + 2 * hc.upper.size + 2 * hc.lower.size ∧
    res.1.size = R.size ∧ res.2.size = R.size ∧
    (∀ j < hc.upper.size,
      res.1[hc.upper[j]!.u]! = some (hc.upper[j]!.face, hc.upper[j]!.edge, 6 + j) ∧
      res.2[hc.upper[j]!.v]! = some (6 + j)) ∧
    (∀ j < hc.lower.size,
      res.1[hc.lower[j]!.u]! =
        some (hc.lower[j]!.face, hc.lower[j]!.edge, 6 + hc.upper.size + hyp.2[j]!) ∧
      res.2[hc.lower[j]!.v]! = some (6 + hc.upper.size + hyp.2[j]!)) ∧
    (∀ i < R.size,
      (∀ j < hc.upper.size, hc.upper[j]!.u ≠ i) →
      (∀ j < hc.lower.size, hc.lower[j]!.u ≠ i) → res.1[i]! = none) ∧
    (∀ i < R.size,
      (∀ j < hc.upper.size, hc.upper[j]!.v ≠ i) →
      (∀ j < hc.lower.size, hc.lower[j]!.v ≠ i) → res.2[i]! = none) := by
  have hhc := extractHullChainsM_spec hHull hnoncol hf_in hf_pos hf_mem hf_nodup htw
  have hbt_val := hullChains_bdy_tables_valid hHull hnoncol hf_in hf_pos hf_mem hf_nodup htw
  set hc := (extractHullChainsM R.size fplus twins).ret
  set hyp := (dedupLowerHypM R hc.lower).ret
  exact buildBdyTablesM_spec (k := R.size) (upper := hc.upper) (lower := hc.lower)
    (lowerHypIdx := hyp.2)
    (fun j hj ↦ ⟨(hhc.2.2.2.2.2.1 j hj).2.1, by have := hhc.2.2.2.2.2.1 j hj; omega⟩)
    (fun j hj ↦ ⟨by have := hhc.2.2.2.2.2.2.2.2.2.2.2.1 j hj; omega,
      (hhc.2.2.2.2.2.2.2.2.2.2.2.1 j hj).2.1⟩)
    (fun j₁ h1 j₂ h2 h ↦ by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd h (ne_of_gt (hbt_val.1 j₁ j₂ hlt h2).1)
      · exact absurd h (ne_of_lt (hbt_val.1 j₂ j₁ hgt h1).1))
    (fun j₁ h1 j₂ h2 h ↦ by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd h (ne_of_gt (hbt_val.1 j₁ j₂ hlt h2).2)
      · exact absurd h (ne_of_lt (hbt_val.1 j₂ j₁ hgt h1).2))
    (fun j₁ h1 j₂ h2 h ↦ by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd h (ne_of_lt (hbt_val.2.1 j₁ j₂ hlt h2).1)
      · exact absurd h (ne_of_gt (hbt_val.2.1 j₂ j₁ hgt h1).1))
    (fun j₁ h1 j₂ h2 h ↦ by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd h (ne_of_lt (hbt_val.2.1 j₁ j₂ hlt h2).2)
      · exact absurd h (ne_of_gt (hbt_val.2.1 j₂ j₁ hgt h1).2))
    hbt_val.2.2.1 hbt_val.2.2.2.1

/-- Per-site interior/boundary decomposition of `polys[i]!` emitted by `buildAllCellPolysM`. -/
private theorem cellPoly_desc {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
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
    let hyp := (dedupLowerHypM R hc.lower).ret
    let compOff := 6 + hc.upper.size + hyp.1.size
    let bt := (buildBdyTablesM R.size hc.upper hc.lower hyp.2).ret
    let polys := (buildAllCellPolysM R.size fplus.size compOff twins cc.compId hc.anyFace
      bt.1 bt.2).ret
    ∀ i < R.size,
      (bt.1[i]! = none ∧
        (∀ j < hc.upper.size, hc.upper[j]!.u ≠ i) ∧ (∀ j < hc.lower.size, hc.lower[j]!.u ≠ i) ∧
        (∀ j < hc.upper.size, hc.upper[j]!.v ≠ i) ∧ (∀ j < hc.lower.size, hc.lower[j]!.v ≠ i) ∧
        (∀ v ∈ polys[i]!, compOff ≤ v) ∧
        ∀ c₁ c₂, c₁ ≠ c₂ → ((compOff + c₁, compOff + c₂) ∈ ringDirectedEdges polys[i]! →
          ∃ f e f' e', f < fplus.size ∧ e < 3 ∧ (triEdge fplus[f]! e).1 = i ∧
            starStep twins f e = some (f', e') ∧ cc.compId[f]! = c₁ ∧ cc.compId[f']! = c₂)) ∨
      (∃ sf se v_out v_in, bt.1[i]! = some (sf, se, v_out) ∧ bt.2[i]! = some v_in ∧
        let cs := (walkCellCompsM twins cc.compId true sf se fplus.size).ret
        let ps := (shiftCompsM compOff cs).ret
        let suf := if i = 0 then [v_in, 4, v_out]
                   else if i = R.size - 1 then [v_in, 5, 3, v_out]
                   else if v_in = v_out then [v_in]
                   else [v_in, v_out]
        polys[i]! = ps ++ suf ∧ 0 < ps.length ∧ 0 < suf.length ∧
        (∀ v ∈ ps, compOff ≤ v) ∧ (∀ v ∈ suf, v < compOff) ∧
        ps[0]! = compOff + cc.compId[sf]! ∧
        (∃ f_in e_in, f_in < fplus.size ∧ e_in < 3 ∧
          (triEdge fplus[f_in]! ((e_in + 2) % 3)).2 = i ∧
          twins[3 * f_in + (e_in + 2) % 3]! = none ∧
          ps[ps.length - 1]! = compOff + cc.compId[f_in]!) ∧
        ∀ c₁ c₂, c₁ ≠ c₂ → ((compOff + c₁, compOff + c₂) ∈ ringDirectedEdges polys[i]! →
          ∃ f e f' e', f < fplus.size ∧ e < 3 ∧ (triEdge fplus[f]! e).1 = i ∧
            starStep twins f e = some (f', e') ∧ cc.compId[f]! = c₁ ∧ cc.compId[f']! = c₂)) := by
  have htw_fwd : ∀ f < fplus.size, ∀ e < 3, ∀ f' e', twins[3 * f + e]! = some (f', e') →
      f' < fplus.size ∧ e' < 3 ∧
      triEdge fplus[f']! e' = ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1) :=
    fun f hf e he f' e' h ↦ (htw f hf e he).1 f' e' |>.mp h
  have htw_symm : ∀ f < fplus.size, ∀ e < 3, ∀ f' e', twins[3 * f + e]! = some (f', e') →
      twins[3 * f' + e']! = some (f, e) := by
    intro f hf e he f' e' h
    have h1 := htw_fwd f hf e he f' e' h
    exact (htw f' h1.1 e' h1.2.1).1 f e |>.mpr ⟨hf, he, by rw [h1.2.2]⟩
  have hhc := extractHullChainsM_spec hHull hnoncol hf_in hf_pos hf_mem hf_nodup htw
  have hbt_val := hullChains_bdy_tables_valid hHull hnoncol hf_in hf_pos hf_mem hf_nodup htw
  have hbt := bdyTables_spec_of_hull hHull hnoncol hf_in hf_pos hf_mem hf_nodup htw
  dsimp only at hbt ⊢
  set cc := (buildCoplanarCompsM R fplus twins).ret
  set hc := (extractHullChainsM R.size fplus twins).ret
  have hD := dedupLowerHypM_spec hHull.2.1 hhc.2.2.2.2.2.2.2.1
    (fun j hj ↦ ⟨(hhc.2.2.2.2.2.2.2.2.2.2.2.1 j hj).1,
      (hhc.2.2.2.2.2.2.2.2.2.2.2.1 j hj).2.1⟩) hbt_val.2.2.2.2
  set hyp := (dedupLowerHypM R hc.lower).ret
  set p := hc.upper.size
  set q := hc.lower.size
  set q' := hyp.1.size
  set compOff := 6 + p + q'
  set bt := (buildBdyTablesM R.size hc.upper hc.lower hyp.2).ret
  have hall := buildAllCellPolysM_time_ret R.size fplus.size compOff twins cc.compId hc.anyFace
    bt.1 bt.2
  dsimp only at hall
  set polys := (buildAllCellPolysM R.size fplus.size compOff twins cc.compId hc.anyFace
    bt.1 bt.2).ret
  have hp_pos : 0 < p := hhc.2.1
  have hq_pos : 0 < q := hhc.2.2.2.2.2.2.2.1
  have hq'_pos : 0 < q' := hD.2.2.1
  intro i hi
  by_cases hu_ex : ∃ j < p, hc.upper[j]!.u = i
  · obtain ⟨ju, hju, hju_u⟩ := hu_ex
    have heu := hhc.2.2.2.2.2.1 ju hju
    have hob : bt.1[i]! = some (hc.upper[ju]!.face, hc.upper[ju]!.edge, 6 + ju) := by
      rw [← hju_u]; exact (hbt.2.2.2.1 ju hju).1
    have hv_in_ex : ∃ v_in < compOff, bt.2[i]! = some v_in := by
      by_cases h0 : ju = 0
      · refine ⟨6 + p + (q' - 1), by omega, ?_⟩
        have h := (hbt.2.2.2.2.1 (q - 1) (by omega)).2
        rw [hhc.2.2.2.2.2.2.2.2.2.2.1, ← hhc.2.2.2.1, ← h0, hju_u, hD.2.2.2.2.2.2.1] at h
        exact h
      · refine ⟨6 + (ju - 1), by omega, ?_⟩
        have hadj := hhc.2.2.2.2.2.2.1 (ju - 1) (by omega)
        rw [show ju - 1 + 1 = ju by omega, hju_u] at hadj
        have h := (hbt.2.2.2.1 (ju - 1) (by omega)).2; rw [hadj] at h; exact h
    obtain ⟨v_in, hv_in_lt, hib⟩ := hv_in_ex
    have huniq_sl : ∀ sl ∈ starSlots fplus i, twins[3 * sl.1.1 + sl.2.1]! = none →
        sl = (⟨hc.upper[ju]!.face, heu.2.2.1⟩, ⟨hc.upper[ju]!.edge, heu.2.2.2.1⟩) := by
      intro sl hsl hnone
      rcases hhc.2.2.2.2.2.2.2.2.2.2.2.2.2.1 sl.1.1 sl.1.2 sl.2.1 sl.2.2 hnone with
        ⟨j', hj', hf', he'⟩ | ⟨j', hj', hf', he'⟩
      · have hsrc := (Finset.mem_filter.mp hsl).2
        have hed := (hhc.2.2.2.2.2.1 j' hj').2.2.2.2.1; rw [hf', he'] at hed
        have hu_eq : hc.upper[j']!.u = hc.upper[ju]!.u := by
          have h := congrArg Prod.fst hed; rw [hsrc, ← hju_u] at h; exact h.symm
        have hjj : j' = ju := by
          by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact absurd hu_eq (ne_of_gt (hbt_val.1 j' ju hlt hju).1)
          · exact absurd hu_eq (ne_of_lt (hbt_val.1 ju j' hgt hj').1)
        subst hjj; exact Prod.ext (Fin.ext hf'.symm) (Fin.ext he'.symm)
      · have hsrc := (Finset.mem_filter.mp hsl).2
        have hed := (hhc.2.2.2.2.2.2.2.2.2.2.2.1 j' hj').2.2.2.2.1; rw [hf', he'] at hed
        have hu_eq : hc.upper[ju]!.u = hc.lower[j']!.u := by
          have h := congrArg Prod.fst hed; rw [hsrc, ← hju_u] at h; exact h
        exact (hbt_val.2.2.1 ju hju j' hj' hu_eq).elim
    have hwc := walkCellCompsM_spec hHull hf_in hf_pos hf_mem hf_nodup htw hi
      heu.2.2.1 heu.2.2.2.1 (by rw [heu.2.2.2.2.1]; exact hju_u) le_rfl true
      ⟨heu.2.2.2.2.2, huniq_sl⟩
    set cs := (walkCellCompsM twins cc.compId true hc.upper[ju]!.face hc.upper[ju]!.edge
      fplus.size).ret
    have hsh := shiftCompsM_spec compOff cs
    set ps := (shiftCompsM compOff cs).ret
    have hps_eq : ps = cs.toList.map (fun c ↦ compOff + c) := hsh.2
    have hps_len : ps.length = cs.size := by rw [hps_eq, List.length_map]; rfl
    have hps_pos : 0 < ps.length := by rw [hps_len]; exact hwc.2.2.1
    have hps_ge : ∀ v ∈ ps, compOff ≤ v := fun v hv ↦ by
      rw [hps_eq] at hv; obtain ⟨c, _, rfl⟩ := List.mem_map.mp hv; omega
    have hps_get : ∀ r (hr : r < ps.length), ps[r]! = compOff + cs[r]! := fun r hr ↦ by
      rw [getElem!_pos ps r hr]
      simp only [hps_eq, List.getElem_map, Array.getElem_toList, getElem!_pos cs r (by omega)]
    obtain ⟨hcs0, f_in, hf_in_lt, e_in, he_in_lt, hsi_in, hst_none, hcs_last⟩ := hwc.2.2.2.2.2.1 rfl
    have hbp := buildCellPolyM_some R.size fplus.size compOff twins cc.compId hc.anyFace
      bt.1 bt.2 hob hib
    set suf : List ℕ := if i = 0 then [v_in, 4, 6 + ju]
        else if i = R.size - 1 then [v_in, 5, 3, 6 + ju]
        else if v_in = 6 + ju then [v_in] else [v_in, 6 + ju]
    have hpeq : polys[i]! = ps ++ suf := by
      rw [hall.2.2 i hi, hbp.2]; dsimp only [suf, ps, cs]; split_ifs <;> rfl
    have hsuf_pos : 0 < suf.length := by dsimp only [suf]; split_ifs <;> simp
    have hsuf_lt : ∀ v ∈ suf, v < compOff := fun v hv ↦ by
      dsimp only [suf] at hv
      split_ifs at hv <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv <;>
        rcases hv with rfl | rfl | rfl | rfl <;> omega
    right
    refine ⟨hc.upper[ju]!.face, hc.upper[ju]!.edge, 6 + ju, v_in, hob, hib, hpeq, hps_pos,
      hsuf_pos, hps_ge, hsuf_lt,
      by rw [hps_get 0 hps_pos, hcs0],
      ⟨f_in, e_in, hf_in_lt, he_in_lt, ?_, hst_none,
        by rw [hps_get (ps.length - 1) (by omega), hps_len, hcs_last]⟩,
      fun c₁ c₂ hne hmem ↦ ?_⟩
    · have h := (starTri_geom R fplus f_in he_in_lt).2.2.1; simp only [starTri_eq, hsi_in] at h
      exact congrArg Prod.snd h
    · rw [hpeq] at hmem
      have hbd := (ringDirectedEdges_append_bands hps_pos hsuf_pos hps_ge hsuf_lt
        (compOff + c₁) (compOff + c₂)).1 (by omega) (by omega)
      obtain ⟨r, hr1, h1, h2⟩ := hbd.mp hmem
      rw [hps_get r (by omega)] at h1; rw [hps_get (r + 1) hr1] at h2
      obtain ⟨_, f, hf, e, he, f', e', hsi, hst, hc1, hc2⟩ :=
        hwc.2.2.2.2.1 r (by rw [← hps_len]; exact hr1)
      have hc1' : cc.compId[f]! = cs[r]! := hc1
      have hc2' : cc.compId[f']! = cs[r + 1]! := hc2
      exact ⟨f, e, f', e', hf, he, hsi, hst, by omega, by omega⟩
  · by_cases hl_ex : ∃ j < q, hc.lower[j]!.u = i
    · obtain ⟨jl, hjl, hjl_u⟩ := hl_ex
      have hel := hhc.2.2.2.2.2.2.2.2.2.2.2.1 jl hjl
      have hidx_jl := hD.2.2.2.2.1 jl hjl
      have hob : bt.1[i]! = some (hc.lower[jl]!.face, hc.lower[jl]!.edge, 6 + p + hyp.2[jl]!) := by
        rw [← hjl_u]; exact (hbt.2.2.2.2.1 jl hjl).1
      have hv_in_ex : ∃ v_in < compOff, bt.2[i]! = some v_in := by
        by_cases h0 : jl = 0
        · refine ⟨6 + (p - 1), by omega, ?_⟩
          have h := (hbt.2.2.2.1 (p - 1) (by omega)).2
          rw [hhc.2.2.2.2.1, ← hhc.2.2.2.2.2.2.2.2.2.1, ← h0, hjl_u] at h; exact h
        · have hr_ok := hD.2.2.2.2.1 (jl - 1) (by omega)
          refine ⟨6 + p + hyp.2[jl - 1]!, by have := hr_ok.1; omega, ?_⟩
          have hadj := hhc.2.2.2.2.2.2.2.2.2.2.2.2.1 (jl - 1) (by omega)
          rw [show jl - 1 + 1 = jl by omega, hjl_u] at hadj
          have h := (hbt.2.2.2.2.1 (jl - 1) (by omega)).2; rw [hadj] at h; exact h
      obtain ⟨v_in, hv_in_lt, hib⟩ := hv_in_ex
      have huniq_sl : ∀ sl ∈ starSlots fplus i, twins[3 * sl.1.1 + sl.2.1]! = none →
          sl = (⟨hc.lower[jl]!.face, hel.2.2.1⟩, ⟨hc.lower[jl]!.edge, hel.2.2.2.1⟩) := by
        intro sl hsl hnone
        rcases hhc.2.2.2.2.2.2.2.2.2.2.2.2.2.1 sl.1.1 sl.1.2 sl.2.1 sl.2.2 hnone with
          ⟨j', hj', hf', he'⟩ | ⟨j', hj', hf', he'⟩
        · have hsrc := (Finset.mem_filter.mp hsl).2
          have hed := (hhc.2.2.2.2.2.1 j' hj').2.2.2.2.1; rw [hf', he'] at hed
          have hu_eq : hc.upper[j']!.u = hc.lower[jl]!.u := by
            have h := congrArg Prod.fst hed; rw [hsrc, ← hjl_u] at h; exact h.symm
          exact (hbt_val.2.2.1 j' hj' jl hjl hu_eq).elim
        · have hsrc := (Finset.mem_filter.mp hsl).2
          have hed := (hhc.2.2.2.2.2.2.2.2.2.2.2.1 j' hj').2.2.2.2.1; rw [hf', he'] at hed
          have hu_eq : hc.lower[j']!.u = hc.lower[jl]!.u := by
            have h := congrArg Prod.fst hed; rw [hsrc, ← hjl_u] at h; exact h.symm
          have hjj : j' = jl := by
            by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact absurd hu_eq (ne_of_lt (hbt_val.2.1 j' jl hlt hjl).1)
            · exact absurd hu_eq (ne_of_gt (hbt_val.2.1 jl j' hgt hj').1)
          subst hjj; exact Prod.ext (Fin.ext hf'.symm) (Fin.ext he'.symm)
      have hwc := walkCellCompsM_spec hHull hf_in hf_pos hf_mem hf_nodup htw hi
        hel.2.2.1 hel.2.2.2.1 (by rw [hel.2.2.2.2.1]; exact hjl_u) le_rfl true
        ⟨hel.2.2.2.2.2, huniq_sl⟩
      set cs := (walkCellCompsM twins cc.compId true hc.lower[jl]!.face hc.lower[jl]!.edge
        fplus.size).ret
      have hsh := shiftCompsM_spec compOff cs
      set ps := (shiftCompsM compOff cs).ret
      have hps_eq : ps = cs.toList.map (fun c ↦ compOff + c) := hsh.2
      have hps_len : ps.length = cs.size := by rw [hps_eq, List.length_map]; rfl
      have hps_pos : 0 < ps.length := by rw [hps_len]; exact hwc.2.2.1
      have hps_ge : ∀ v ∈ ps, compOff ≤ v := fun v hv ↦ by
        rw [hps_eq] at hv; obtain ⟨c, _, rfl⟩ := List.mem_map.mp hv; omega
      have hps_get : ∀ r (hr : r < ps.length), ps[r]! = compOff + cs[r]! := fun r hr ↦ by
        rw [getElem!_pos ps r hr]
        simp only [hps_eq, List.getElem_map, Array.getElem_toList, getElem!_pos cs r (by omega)]
      obtain ⟨hcs0, f_in, hf_in_lt, e_in, he_in_lt, hsi_in, hst_none, hcs_last⟩ :=
        hwc.2.2.2.2.2.1 rfl
      have hbp := buildCellPolyM_some R.size fplus.size compOff twins cc.compId hc.anyFace
        bt.1 bt.2 hob hib
      have hv_out_lt : 6 + p + hyp.2[jl]! < compOff := by have := hidx_jl.1; omega
      set suf : List ℕ := if i = 0 then [v_in, 4, 6 + p + hyp.2[jl]!]
          else if i = R.size - 1 then [v_in, 5, 3, 6 + p + hyp.2[jl]!]
          else if v_in = 6 + p + hyp.2[jl]! then [v_in] else [v_in, 6 + p + hyp.2[jl]!]
      have hpeq : polys[i]! = ps ++ suf := by
        rw [hall.2.2 i hi, hbp.2]; dsimp only [suf, ps, cs]; split_ifs <;> rfl
      have hsuf_pos : 0 < suf.length := by dsimp only [suf]; split_ifs <;> simp
      have hsuf_lt : ∀ v ∈ suf, v < compOff := fun v hv ↦ by
        dsimp only [suf] at hv
        split_ifs at hv <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv <;>
          rcases hv with rfl | rfl | rfl | rfl <;> omega
      right
      refine ⟨hc.lower[jl]!.face, hc.lower[jl]!.edge, 6 + p + hyp.2[jl]!, v_in, hob, hib,
        hpeq, hps_pos, hsuf_pos, hps_ge, hsuf_lt,
        by rw [hps_get 0 hps_pos, hcs0],
        ⟨f_in, e_in, hf_in_lt, he_in_lt, ?_, hst_none,
          by rw [hps_get (ps.length - 1) (by omega), hps_len, hcs_last]⟩,
        fun c₁ c₂ hne hmem ↦ ?_⟩
      · have h := (starTri_geom R fplus f_in he_in_lt).2.2.1; simp only [starTri_eq, hsi_in] at h
        exact congrArg Prod.snd h
      · rw [hpeq] at hmem
        have hbd := (ringDirectedEdges_append_bands hps_pos hsuf_pos hps_ge hsuf_lt
          (compOff + c₁) (compOff + c₂)).1 (by omega) (by omega)
        obtain ⟨r, hr1, h1, h2⟩ := hbd.mp hmem
        rw [hps_get r (by omega)] at h1; rw [hps_get (r + 1) hr1] at h2
        obtain ⟨_, f, hf, e, he, f', e', hsi, hst, hc1, hc2⟩ :=
          hwc.2.2.2.2.1 r (by rw [← hps_len]; exact hr1)
        have hc1' : cc.compId[f]! = cs[r]! := hc1
        have hc2' : cc.compId[f']! = cs[r + 1]! := hc2
        exact ⟨f, e, f', e', hf, he, hsi, hst, by omega, by omega⟩
    · have hob : bt.1[i]! = none :=
        hbt.2.2.2.2.2.1 i hi (fun j hj h ↦ hu_ex ⟨j, hj, h⟩) (fun j hj h ↦ hl_ex ⟨j, hj, h⟩)
      have hall_tw : ∀ sl ∈ starSlots fplus i, twins[3 * sl.1.1 + sl.2.1]! ≠ none := by
        intro sl hsl hnone
        rcases hhc.2.2.2.2.2.2.2.2.2.2.2.2.2.1 sl.1.1 sl.1.2 sl.2.1 sl.2.2 hnone with
          ⟨j', hj', hf', he'⟩ | ⟨j', hj', hf', he'⟩
        · have hsrc := (Finset.mem_filter.mp hsl).2
          have hed := (hhc.2.2.2.2.2.1 j' hj').2.2.2.2.1; rw [hf', he'] at hed
          exact hu_ex ⟨j', hj', by
            have h := congrArg Prod.fst hed; rw [hsrc] at h; exact h.symm⟩
        · have hsrc := (Finset.mem_filter.mp hsl).2
          have hed := (hhc.2.2.2.2.2.2.2.2.2.2.2.1 j' hj').2.2.2.2.1; rw [hf', he'] at hed
          exact hl_ex ⟨j', hj', by
            have h := congrArg Prod.fst hed; rw [hsrc] at h; exact h.symm⟩
      have hno_uv : ∀ j < p, hc.upper[j]!.v ≠ i := fun j hj heq ↦ by
        by_cases hlast : j + 1 < p
        · exact hu_ex ⟨j + 1, hlast, (hhc.2.2.2.2.2.2.1 j hlast).symm.trans heq⟩
        · have hjeq : j = p - 1 := by omega
          subst hjeq; rw [hhc.2.2.2.2.1] at heq
          exact hl_ex ⟨0, hq_pos, hhc.2.2.2.2.2.2.2.2.2.1.trans heq⟩
      have hno_lv : ∀ j < q, hc.lower[j]!.v ≠ i := fun j hj heq ↦ by
        by_cases hlast : j + 1 < q
        · exact hl_ex ⟨j + 1, hlast, (hhc.2.2.2.2.2.2.2.2.2.2.2.2.1 j hlast).symm.trans heq⟩
        · have hjeq : j = q - 1 := by omega
          subst hjeq; rw [hhc.2.2.2.2.2.2.2.2.2.2.1] at heq
          exact hu_ex ⟨0, hp_pos, hhc.2.2.2.1.trans heq⟩
      have haf := hhc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i hi
      have hwc := walkCellCompsM_spec hHull hf_in hf_pos hf_mem hf_nodup htw hi
        haf.1 haf.2.1 haf.2.2 le_rfl false hall_tw
      set cs := (walkCellCompsM twins cc.compId false (hc.anyFace[i]!).1 (hc.anyFace[i]!).2
        fplus.size).ret
      have hsh := shiftCompsM_spec compOff cs
      have hbp := buildCellPolyM_none R.size fplus.size compOff twins cc.compId hc.anyFace
        bt.1 bt.2 hob
      have hpeq : polys[i]! = cs.toList.map (fun c ↦ compOff + c) := by
        rw [hall.2.2 i hi, hbp.2]; exact hsh.2
      left
      refine ⟨hob, fun j hj h ↦ hu_ex ⟨j, hj, h⟩, fun j hj h ↦ hl_ex ⟨j, hj, h⟩, hno_uv, hno_lv,
        fun v hv ↦ by
          rw [hpeq] at hv; obtain ⟨c, _, rfl⟩ := List.mem_map.mp hv; exact Nat.le_add_right _ _,
        fun c₁ c₂ hne hmem ↦ ?_⟩
      rw [ringDirectedEdges_mem_iff] at hmem
      obtain ⟨r, hr, h1, h2⟩ := hmem
      have hr_cs : r < cs.size := by rw [hpeq, List.length_map] at hr; exact hr
      have hp_get : ∀ s (hs : s < cs.size), (polys[i]!)[s]! = compOff + cs[s]! := fun s hs ↦ by
        rw [getElem!_pos polys[i]! s (by rw [hpeq, List.length_map]; exact hs)]
        simp only [hpeq, List.getElem_map, Array.getElem_toList, getElem!_pos cs s hs]
      rw [hp_get r hr_cs] at h1
      by_cases hlast : r + 1 < cs.size
      · rw [Nat.mod_eq_of_lt (by rw [hpeq, List.length_map]; exact hlast),
          hp_get (r + 1) hlast] at h2
        obtain ⟨_, f, hf, e, he, f', e', hsi, hst, hc1, hc2⟩ := hwc.2.2.2.2.1 r hlast
        have hc1' : cc.compId[f]! = cs[r]! := hc1
        have hc2' : cc.compId[f']! = cs[r + 1]! := hc2
        exact ⟨f, e, f', e', hf, he, hsi, hst,
          hc1'.trans (Nat.add_left_cancel h1), hc2'.trans (Nat.add_left_cancel h2)⟩
      · have hreq : r = cs.size - 1 := by omega
        rw [show r + 1 = polys[i]!.length by
          rw [hpeq, List.length_map, Array.length_toList]; omega,
          Nat.mod_self, hp_get 0 (by omega)] at h2
        obtain ⟨_, _, f, hf, e, he, f', e', hsi, hst, hc1, hc2⟩ := hwc.2.2.2.2.2.2 rfl
        rw [hreq] at h1
        have hc1' : cc.compId[f]! = cs[cs.size - 1]! := hc1
        have hc2' : cc.compId[f']! = cs[0]! := hc2
        exact ⟨f, e, f', e', hf, he, hsi, hst,
          hc1'.trans (Nat.add_left_cancel h1), hc2'.trans (Nat.add_left_cancel h2)⟩

private noncomputable abbrev compOffOf (R : Array Point2D) (fplus : Array (ℕ × ℕ × ℕ))
    (twins : Array (Option (ℕ × ℕ))) : ℕ :=
  let hc := (extractHullChainsM R.size fplus twins).ret
  6 + hc.upper.size + (dedupLowerHypM R hc.lower).ret.1.size

private noncomputable abbrev allPolysOf (R : Array Point2D) (fplus : Array (ℕ × ℕ × ℕ))
    (twins : Array (Option (ℕ × ℕ))) : Array (List ℕ) :=
  let cc := (buildCoplanarCompsM R fplus twins).ret
  let hc := (extractHullChainsM R.size fplus twins).ret
  let hyp := (dedupLowerHypM R hc.lower).ret
  let bt := (buildBdyTablesM R.size hc.upper hc.lower hyp.2).ret
  (buildAllCellPolysM R.size fplus.size (compOffOf R fplus twins) twins cc.compId hc.anyFace
    bt.1 bt.2).ret

private theorem cellPolys_spec (k nf compOff : ℕ) (twins : Array (Option (ℕ × ℕ)))
    (compId : Array ℕ) (anyFace : Array (ℕ × ℕ))
    (bt : Array (Option (ℕ × ℕ × ℕ)) × Array (Option ℕ)) :
    (buildAllCellPolysM k nf compOff twins compId anyFace bt.1 bt.2).time =
      ((List.range k).map fun i ↦
        (buildCellPolyM k nf compOff twins compId anyFace bt.1 bt.2 i).time).sum ∧
    (buildAllCellPolysM k nf compOff twins compId anyFace bt.1 bt.2).ret.size = k ∧
    ∀ i < k, (buildAllCellPolysM k nf compOff twins compId anyFace bt.1 bt.2).ret[i]! =
      (buildCellPolyM k nf compOff twins compId anyFace bt.1 bt.2 i).ret :=
  buildAllCellPolysM_time_ret k nf compOff twins compId anyFace bt.1 bt.2

/-- **Band 1**: exact cancellation of all interior bisector edges (`compOff ≤ u ∧ compOff ≤ v`). -/
private theorem band1_balance {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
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
    ∀ u v, compOffOf R fplus twins ≤ u → compOffOf R fplus twins ≤ v →
      ((List.range R.size).map fun i ↦
        (ringDirectedEdges (allPolysOf R fplus twins)[i]!).count (u, v)).sum =
      ((List.range R.size).map fun i ↦
        (ringDirectedEdges (allPolysOf R fplus twins)[i]!).count (v, u)).sum := by
  classical
  have htw_fwd : ∀ f < fplus.size, ∀ e < 3, ∀ f' e', twins[3 * f + e]! = some (f', e') →
      f' < fplus.size ∧ e' < 3 ∧
      triEdge fplus[f']! e' = ((triEdge fplus[f]! e).2, (triEdge fplus[f]! e).1) :=
    fun f hf e he f' e' h ↦ (htw f hf e he).1 f' e' |>.mp h
  have htw_symm : ∀ f < fplus.size, ∀ e < 3, ∀ f' e', twins[3 * f + e]! = some (f', e') →
      twins[3 * f' + e']! = some (f, e) := by
    intro f hf e he f' e' h
    have h1 := htw_fwd f hf e he f' e' h
    exact (htw f' h1.1 e' h1.2.1).1 f e |>.mpr ⟨hf, he, by rw [h1.2.2]⟩
  have hcc := buildCoplanarCompsM_spec R fplus twins hf_pos htw_fwd htw_symm
  have hhc := extractHullChainsM_spec hHull hnoncol hf_in hf_pos hf_mem hf_nodup htw
  have hbt_val := hullChains_bdy_tables_valid hHull hnoncol hf_in hf_pos hf_mem hf_nodup htw
  have hPV := projVerts_valid hHull hnoncol hf_in hf_pos hf_mem hf_nodup htw
  have hCG := cellPoly_geom_valid hHull hnoncol hf_in hf_pos hf_mem hf_nodup htw
  have hbis := bisector_edge_unique_and_paired hHull hf_in hf_pos hf_mem hf_nodup htw
  have hdesc := cellPoly_desc hHull hnoncol hf_in hf_pos hf_mem hf_nodup htw
  dsimp only [compOffOf, allPolysOf] at hPV hCG hbis hdesc ⊢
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
      (hhc.2.2.2.2.2.2.2.2.2.2.2.1 j hj).2.1⟩) hbt_val.2.2.2.2
  set hyp := (dedupLowerHypM R hc.lower).ret
  have hV := assembleVertsM_spec A_top B_top R hc.upper hyp.1 cc.compVerts
  set V := (assembleVertsM A_top B_top R hc.upper hyp.1 cc.compVerts).ret
  set p := hc.upper.size
  set q' := hyp.1.size
  set compOff := 6 + p + q'
  set bt := (buildBdyTablesM R.size hc.upper hc.lower hyp.2).ret
  set polys := (buildAllCellPolysM R.size fplus.size compOff twins cc.compId hc.anyFace
    bt.1 bt.2).ret
  have hall := cellPolys_spec R.size fplus.size compOff twins cc.compId hc.anyFace bt
  intro u v hu hv
  by_cases huv : u = v
  · rw [huv]
  · set c₁ := u - compOff; set c₂ := v - compOff
    have hu_eq : u = compOff + c₁ := by omega
    have hv_eq : v = compOff + c₂ := by omega
    have hcne : c₁ ≠ c₂ := by omega
    rw [hu_eq, hv_eq]
    have hbis_iff : ∀ a b, a ≠ b → ∀ i < R.size,
        (compOff + a, compOff + b) ∈ ringDirectedEdges polys[i]! ↔
          ∃ f e f' e', f < fplus.size ∧ e < 3 ∧ (triEdge fplus[f]! e).1 = i ∧
            starStep twins f e = some (f', e') ∧ cc.compId[f]! = a ∧ cc.compId[f']! = b := by
      intro a b hab i hi
      constructor
      · intro hmem
        rcases hdesc i hi with hA' | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hstep⟩
        · exact hA'.2.2.2.2.2.2 a b hab hmem
        · exact hstep a b hab hmem
      · rintro ⟨f, e, f', e', hf, he, hsi, hst, hc1, hc2⟩
        have h1' := htw_fwd f hf ((e + 2) % 3) (by omega) f' e' hst
        have hcf := hcc.2.2.2.1 f hf; rw [hc1] at hcf
        have hcf' := hcc.2.2.2.1 f' h1'.1; rw [hc2] at hcf'
        have hcgi := hCG i hi
        rw [← hall.2.2 i hi] at hcgi
        have hm1 : compOff + a ∈ polys[i]! :=
          hcgi.2.2.2.2.2.2.2.1 a hcf.1 ⟨(⟨f, hf⟩, ⟨e, he⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsi⟩, hc1⟩
        have hsi' : (triEdge fplus[f']! e').1 = i := by
          have h1 := (starTri_geom R fplus f he).2.2.1
          have hfst := congrArg Prod.fst h1'.2.2
          rw [h1] at hfst; simp only [starTri_eq, hsi] at hfst; exact hfst
        have hm2 : compOff + b ∈ polys[i]! :=
          hcgi.2.2.2.2.2.2.2.1 b hcf'.1 ⟨(⟨f', h1'.1⟩, ⟨e', h1'.2.1⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsi'⟩, hc2⟩
        have hq1A : (triDualVert R fplus[f]!).1 < A_top + 1 := by
          rw [← hcf.2]; exact hA.2.2.1 a hcf.1
        have hq1B : (triDualVert R fplus[f]!).2 < B_top + 1 := by
          rw [← hcf.2]; exact hB.2.2 a hcf.1
        have hq2A : (triDualVert R fplus[f']!).1 < A_top + 1 := by
          rw [← hcf'.2]; exact hA.2.2.1 b hcf'.1
        have hq2B : (triDualVert R fplus[f']!).2 < B_top + 1 := by
          rw [← hcf'.2]; exact hB.2.2 b hcf'.1
        have hne_q : triDualVert R fplus[f']! ≠ triDualVert R fplus[f]! := by
          intro hq; rw [← hcf.2, ← hcf'.2] at hq
          exact hab
            (compVerts_injective hHull hf_in hf_pos hf_mem hf_nodup htw b hcf'.1 a hcf.1 hq).symm
        have hve : IsValidCellEdge R A_top B_top i V[compOff + a]! V[compOff + b]! := by
          rw [hV.2.2.2.2.2.2.2.2.2.2 a hcf.1, hcf.2, hV.2.2.2.2.2.2.2.2.2.2 b hcf'.1, hcf'.2]
          exact validCellEdge_bisector hHull hf_in hf_pos htw_fwd hf he hsi hst hne_q
            hq1A hq1B hq2A hq2B
        have ho1 : V[compOff + a]! ∈ OpenTri (0, 0) (1, 0) (0, 1) := by
          rw [hV.2.2.2.2.2.2.2.2.2.2 a hcf.1, hcf.2]; exact projQ_mem_openDelta_lt hq1A hq1B
        have ho2 : V[compOff + b]! ∈ OpenTri (0, 0) (1, 0) (0, 1) := by
          rw [hV.2.2.2.2.2.2.2.2.2.2 b hcf'.1, hcf'.2]; exact projQ_mem_openDelta_lt hq2A hq2B
        have hint_dv : ∀ w ∈ polys[i]!, V[w]! ∈ OpenTri (0, 0) (1, 0) (0, 1) →
            ∃ f0 < fplus.size, projDenom A_top B_top (triDualVert R fplus[f0]!) ≠ 0 ∧
              V[w]! = projQ A_top B_top (triDualVert R fplus[f0]!) ∧
              diagramFn R[i]! (triDualVert R fplus[f0]!) =
                diagramFn R[fplus[f0]!.1]! (triDualVert R fplus[f0]!) := by
          intro w hw hwo
          have hw_ge : compOff ≤ w := by
            by_contra hlt; push Not at hlt
            have hx0 : 0 < (V[w]!).1 := by have := hwo.2.2; simp only [cross2D_eq] at this; linarith
            have hy0 : 0 < (V[w]!).2 := by have := hwo.1; simp only [cross2D_eq] at this; linarith
            have hxy : (V[w]!).1 + (V[w]!).2 < 1 := by
              have := hwo.2.1; simp only [cross2D_eq] at this; linarith
            by_cases h6 : w < 6
            · rcases (show w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 by omega) with
                rfl | rfl | rfl | rfl | rfl | rfl
              · rw [hV.2.2.1] at hx0; norm_num at hx0
              · rw [hV.2.2.2.1] at hy0; norm_num at hy0
              · rw [hV.2.2.2.2.1] at hx0; norm_num at hx0
              · rw [hV.2.2.2.2.2.1] at hx0; norm_num at hx0
              · rw [hV.2.2.2.2.2.2.1] at hy0; norm_num at hy0
              · rw [hV.2.2.2.2.2.2.2.1] at hx0; norm_num at hx0
            · by_cases hB' : w < 6 + p
              · have heq : 6 + (w - 6) = w := by omega
                have ha : upperHitA R[hc.upper[w - 6]!.u]! R[hc.upper[w - 6]!.v]! B_top <
                    A_top + 1 := by
                  have h1 := hA.2.2.2 (w - 6) (by rw [hH.2.1]; omega)
                  rwa [hH.2.2 (w - 6) (by omega)] at h1
                have hy : (V[w]!).2 = 0 := by
                  rw [← heq, hV.2.2.2.2.2.2.2.2.1 (w - 6) (by omega)]
                  exact (upperBdyPt_coords (B := B_top) ha).1
                linarith
              · have heq : 6 + p + (w - (6 + p)) = w := by omega
                have hs : (V[w]!).1 + (V[w]!).2 = 1 := by
                  rw [← heq, hV.2.2.2.2.2.2.2.2.2.1 (w - (6 + p)) (by omega)]
                  exact (hD.2.2.2.2.2.2.2.2.2.2 (w - (6 + p)) (by omega)).2.2
                linarith
          set cw := w - compOff
          have hcw_lt : cw < cc.compVerts.size := by
            have := (hcgi.2.2.2.1 w hw).1; rw [hV.2.1] at this; omega
          obtain ⟨f0, hf0, hcf0⟩ := hcc.2.2.2.2.1 cw hcw_lt
          have hcf0_sp := hcc.2.2.2.1 f0 hf0; rw [hcf0] at hcf0_sp
          have hqA0 : (triDualVert R fplus[f0]!).1 < A_top + 1 := by
            rw [← hcf0_sp.2]; exact hA.2.2.1 cw hcw_lt
          have hqB0 : (triDualVert R fplus[f0]!).2 < B_top + 1 := by
            rw [← hcf0_sp.2]; exact hB.2.2 cw hcw_lt
          have hd0 := projDenom_pos hqA0 hqB0.le
          have hVw : V[w]! = projQ A_top B_top (triDualVert R fplus[f0]!) := by
            rw [show w = compOff + cw by omega, hV.2.2.2.2.2.2.2.2.2.2 cw hcw_lt, hcf0_sp.2]
          have hdm1 : diagramFn R[i]! (triDualVert R fplus[f0]!) ≤
              diagramFn R[fplus[f0]!.1]! (triDualVert R fplus[f0]!) :=
            dualVert_global_max hHull (hf_in f0 hf0) (hf_pos f0 hf0) i hi
          have hdm2 : diagramFn R[fplus[f0]!.1]! (triDualVert R fplus[f0]!) ≤
              diagramFn R[i]! (triDualVert R fplus[f0]!) := by
            have htf := hHull.2.2.2.2.2.1 fplus[f0]! (hf_in f0 hf0)
            have hel := (hcgi.2.2.2.1 w hw).2.2 fplus[f0]!.1 htf.1
            rw [hVw] at hel
            have hsub := ellMax_sub_eq_diagramFn_sub (A := A_top) (B := B_top)
              R[fplus[f0]!.1]! R[i]! (triDualVert R fplus[f0]!) hd0.ne'
            nlinarith
          exact ⟨f0, hf0, hd0.ne', hVw, le_antisymm hdm1 hdm2⟩
        exact bisector_mem_ringDirectedEdges hHull hf_in hf_pos hPV.1 hcgi.2.1 hcgi.2.2.1
          hcgi.2.2.2.1 hint_dv hcgi.2.2.2.2.2.2.2.2 hm1 hm2 (by omega) ho1 ho2 hve
    have hstep_sum : ∀ a b, a ≠ b →
        ((List.range R.size).map fun i ↦
          (ringDirectedEdges polys[i]!).count (compOff + a, compOff + b)).sum =
        if ∃ i < R.size, ∃ f e f' e', f < fplus.size ∧ e < 3 ∧
          (triEdge fplus[f]! e).1 = i ∧ starStep twins f e = some (f', e') ∧
          cc.compId[f]! = a ∧ cc.compId[f']! = b then 1 else 0 := by
      intro a b hab
      have hcongr : (List.range R.size).map (fun i ↦
            (ringDirectedEdges polys[i]!).count (compOff + a, compOff + b)) =
          (List.range R.size).map (fun i ↦
            if ∃ f e f' e', f < fplus.size ∧ e < 3 ∧ (triEdge fplus[f]! e).1 = i ∧
              starStep twins f e = some (f', e') ∧ cc.compId[f]! = a ∧ cc.compId[f']! = b
            then (1 : ℕ) else 0) := by
        apply List.map_congr_left
        intro i hi
        have hi' := List.mem_range.mp hi
        have hnd_i : polys[i]!.Nodup := by
          have h := (hCG i hi').2.2.1; rwa [← hall.2.2 i hi'] at h
        rw [ringDirectedEdges_count_eq_ite hnd_i]
        simp only [hbis_iff a b hab i hi']
      rw [hcongr]
      exact list_sum_range_ite_unique R.size
        (fun i ↦ ∃ f e f' e', f < fplus.size ∧ e < 3 ∧ (triEdge fplus[f]! e).1 = i ∧
          starStep twins f e = some (f', e') ∧ cc.compId[f]! = a ∧ cc.compId[f']! = b)
        (fun i₁ h1 i₂ h2 p1 p2 ↦ by
          obtain ⟨f₁, e₁, f₁', e₁', hf₁, he₁, hsi₁, hst₁, ha₁, hb₁⟩ := p1
          obtain ⟨f₂, e₂, f₂', e₂', hf₂, he₂, hsi₂, hst₂, ha₂, hb₂⟩ := p2
          exact (hbis a b hab).1 i₁ i₂ f₁ e₁ f₁' e₁' f₂ e₂ f₂' e₂' h1 h2
            hf₁ he₁ hsi₁ hst₁ ha₁ hb₁ hf₂ he₂ hsi₂ hst₂ ha₂ hb₂)
    rw [hstep_sum c₁ c₂ hcne, hstep_sum c₂ c₁ hcne.symm]
    have hiff : (∃ i < R.size, ∃ f e f' e', f < fplus.size ∧ e < 3 ∧
        (triEdge fplus[f]! e).1 = i ∧ starStep twins f e = some (f', e') ∧
        cc.compId[f]! = c₁ ∧ cc.compId[f']! = c₂) ↔
      (∃ i < R.size, ∃ f e f' e', f < fplus.size ∧ e < 3 ∧
        (triEdge fplus[f]! e).1 = i ∧ starStep twins f e = some (f', e') ∧
        cc.compId[f]! = c₂ ∧ cc.compId[f']! = c₁) := by
      constructor
      · rintro ⟨i, hi, f, e, f', e', hf, he, hsi, hst, ha, hb⟩
        exact (hbis c₁ c₂ hcne).2 i f e f' e' hi hf he hsi hst ha hb
      · rintro ⟨i, hi, f, e, f', e', hf, he, hsi, hst, ha, hb⟩
        exact (hbis c₂ c₁ hcne.symm).2 i f e f' e' hi hf he hsi hst ha hb
    simp only [hiff]

/-- **Band 2**: exact cancellation of all boundary ray edges (`compOff ≤ u ∧ v < compOff`). -/
private theorem band2_balance {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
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
    ∀ u v, compOffOf R fplus twins ≤ u → v < compOffOf R fplus twins →
      ((List.range R.size).map fun i ↦
        (ringDirectedEdges (allPolysOf R fplus twins)[i]!).count (u, v)).sum =
      ((List.range R.size).map fun i ↦
        (ringDirectedEdges (allPolysOf R fplus twins)[i]!).count (v, u)).sum := by
  have hhc := extractHullChainsM_spec hHull hnoncol hf_in hf_pos hf_mem hf_nodup htw
  have hbt_val := hullChains_bdy_tables_valid hHull hnoncol hf_in hf_pos hf_mem hf_nodup htw
  have hCG := cellPoly_geom_valid hHull hnoncol hf_in hf_pos hf_mem hf_nodup htw
  have hdesc := cellPoly_desc hHull hnoncol hf_in hf_pos hf_mem hf_nodup htw
  have hbt := bdyTables_spec_of_hull hHull hnoncol hf_in hf_pos hf_mem hf_nodup htw
  dsimp only [compOffOf, allPolysOf] at hCG hdesc hbt ⊢
  set cc := (buildCoplanarCompsM R fplus twins).ret
  set hc := (extractHullChainsM R.size fplus twins).ret
  set hyp := (dedupLowerHypM R hc.lower).ret
  set p := hc.upper.size
  set q := hc.lower.size
  set compOff := 6 + p + hyp.1.size
  set bt := (buildBdyTablesM R.size hc.upper hc.lower hyp.2).ret
  set polys := (buildAllCellPolysM R.size fplus.size compOff twins cc.compId hc.anyFace
    bt.1 bt.2).ret
  have hall := cellPolys_spec R.size fplus.size compOff twins cc.compId hc.anyFace bt
  have hsuf_last : ∀ (idx vi vo : ℕ),
      let S := if idx = 0 then [vi, 4, vo]
               else if idx = R.size - 1 then [vi, 5, 3, vo]
               else if vi = vo then [vi] else [vi, vo]
      S[S.length - 1]! = vo := by
    intro idx vi vo; dsimp only
    split_ifs with _ _ heq
    · rfl
    · rfl
    · simpa using heq
    · rfl
  intro u v hu hv
  have hLHS := list_sum_range_eq_sum_two_inj
    (fun i ↦ (ringDirectedEdges polys[i]!).count (u, v))
    (fun j ↦ hc.upper[j]!.v) (fun j ↦ hc.lower[j]!.v)
    (fun j hj ↦ by have := hhc.2.2.2.2.2.1 j hj; omega)
    (fun j hj ↦ (hhc.2.2.2.2.2.2.2.2.2.2.2.1 j hj).2.1)
    (fun j₁ h1 j₂ h2 h ↦ by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd h (ne_of_gt (hbt_val.1 j₁ j₂ hlt h2).2)
      · exact absurd h (ne_of_lt (hbt_val.1 j₂ j₁ hgt h1).2))
    (fun j₁ h1 j₂ h2 h ↦ by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd h (ne_of_lt (hbt_val.2.1 j₁ j₂ hlt h2).2)
      · exact absurd h (ne_of_gt (hbt_val.2.1 j₂ j₁ hgt h1).2))
    hbt_val.2.2.2.1
    (fun i hi hnu hnl ↦ by
      have hnd_i : polys[i]!.Nodup := by
        have h := (hCG i hi).2.2.1; rwa [← hall.2.2 i hi] at h
      rw [ringDirectedEdges_count_eq_ite hnd_i]
      have hnot : (u, v) ∉ ringDirectedEdges polys[i]! := by
        intro hmem
        rcases hdesc i hi with hA | ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨fi, ei, hfi, hei,
            htgt, hnone, _⟩, _⟩
        · rw [ringDirectedEdges_mem_iff] at hmem
          obtain ⟨r, hr, _, h2⟩ := hmem
          have := hA.2.2.2.2.2.1 (polys[i]!)[(r + 1) % polys[i]!.length]!
            (by rw [getElem!_pos polys[i]! _ (Nat.mod_lt _ (by omega))]; exact List.getElem_mem _)
          omega
        · rcases hhc.2.2.2.2.2.2.2.2.2.2.2.2.2.1 fi hfi ((ei + 2) % 3) (by omega) hnone with
            ⟨j', hj', hf', he'⟩ | ⟨j', hj', hf', he'⟩
          · have hed := (hhc.2.2.2.2.2.1 j' hj').2.2.2.2.1; rw [hf', he'] at hed
            exact hnu j' hj' (by have := congrArg Prod.snd hed; rw [htgt] at this; exact this.symm)
          · have hed := (hhc.2.2.2.2.2.2.2.2.2.2.2.1 j' hj').2.2.2.2.1; rw [hf', he'] at hed
            exact hnl j' hj' (by have := congrArg Prod.snd hed; rw [htgt] at this; exact this.symm)
      simp only [hnot, ↓reduceIte])
  have hRHS := list_sum_range_eq_sum_two_inj
    (fun i ↦ (ringDirectedEdges polys[i]!).count (v, u))
    (fun j ↦ hc.upper[j]!.u) (fun j ↦ hc.lower[j]!.u)
    (fun j hj ↦ (hhc.2.2.2.2.2.1 j hj).2.1)
    (fun j hj ↦ by have := hhc.2.2.2.2.2.2.2.2.2.2.2.1 j hj; omega)
    (fun j₁ h1 j₂ h2 h ↦ by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd h (ne_of_gt (hbt_val.1 j₁ j₂ hlt h2).1)
      · exact absurd h (ne_of_lt (hbt_val.1 j₂ j₁ hgt h1).1))
    (fun j₁ h1 j₂ h2 h ↦ by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd h (ne_of_lt (hbt_val.2.1 j₁ j₂ hlt h2).1)
      · exact absurd h (ne_of_gt (hbt_val.2.1 j₂ j₁ hgt h1).1))
    hbt_val.2.2.1
    (fun i hi hnu hnl ↦ by
      have hnd_i : polys[i]!.Nodup := by
        have h := (hCG i hi).2.2.1; rwa [← hall.2.2 i hi] at h
      rw [ringDirectedEdges_count_eq_ite hnd_i]
      have hnot : (v, u) ∉ ringDirectedEdges polys[i]! := by
        intro hmem
        rcases hdesc i hi with hA | ⟨sf, se, _, _, hob, _, _, _, _, _, _, _, _, _⟩
        · rw [ringDirectedEdges_mem_iff] at hmem
          obtain ⟨r, hr, h1, _⟩ := hmem
          have := hA.2.2.2.2.2.1 (polys[i]!)[r]!
            (by rw [getElem!_pos polys[i]! r hr]; exact List.getElem_mem _)
          omega
        · have hn := hbt.2.2.2.2.2.1 i hi hnu hnl; rw [hob] at hn; simp at hn
      simp only [hnot, ↓reduceIte])
  rw [hLHS, hRHS]
  congr 1
  · apply congrArg List.sum; apply List.map_congr_left; intro j hj
    have hj' := List.mem_range.mp hj
    have heu := hhc.2.2.2.2.2.1 j hj'
    have hi_v : hc.upper[j]!.v < R.size := by omega
    have hi_u : hc.upper[j]!.u < R.size := heu.2.1
    have hnd_v : polys[hc.upper[j]!.v]!.Nodup := by
      have h := (hCG _ hi_v).2.2.1; rwa [← hall.2.2 _ hi_v] at h
    have hnd_u : polys[hc.upper[j]!.u]!.Nodup := by
      have h := (hCG _ hi_u).2.2.1; rwa [← hall.2.2 _ hi_u] at h
    rw [ringDirectedEdges_count_eq_ite hnd_v, ringDirectedEdges_count_eq_ite hnd_u]
    have hmem_v : (u, v) ∈ ringDirectedEdges polys[hc.upper[j]!.v]! ↔
        compOff + cc.compId[hc.upper[j]!.face]! = u ∧ 6 + j = v := by
      rcases hdesc _ hi_v with hA | ⟨sf, se, vo, vi, hob, hib, hpeq, hpsp, hsufp, hpsge,
          hsuflt, _, ⟨fi, ei, hfi, hei, htgt, hnone, hlast⟩, _⟩
      · exact (hA.2.2.2.1 j hj' rfl).elim
      · have hvi : vi = 6 + j := by
          have h := (hbt.2.2.2.1 j hj').2; rw [hib] at h; exact Option.some.inj h
        have hfi_eq : fi = hc.upper[j]!.face := by
          rcases hhc.2.2.2.2.2.2.2.2.2.2.2.2.2.1 fi hfi ((ei + 2) % 3) (by omega) hnone with
            ⟨j', hj'', hf', he'⟩ | ⟨j', hj'', hf', he'⟩
          · have hed := (hhc.2.2.2.2.2.1 j' hj'').2.2.2.2.1; rw [hf', he'] at hed
            have hv_eq : hc.upper[j']!.v = hc.upper[j]!.v := by
              have h := congrArg Prod.snd hed; rw [htgt] at h; exact h.symm
            have hjj : j' = j := by
              by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
              · exact absurd hv_eq (ne_of_gt (hbt_val.1 j' j hlt hj').2)
              · exact absurd hv_eq (ne_of_lt (hbt_val.1 j j' hgt hj'').2)
            subst hjj; exact hf'.symm
          · have hed := (hhc.2.2.2.2.2.2.2.2.2.2.2.1 j' hj'').2.2.2.2.1; rw [hf', he'] at hed
            have hv_eq : hc.upper[j]!.v = hc.lower[j']!.v := by
              have h := congrArg Prod.snd hed; rw [htgt] at h; exact h
            exact (hbt_val.2.2.2.1 j hj' j' hj'' hv_eq).elim
        rw [hpeq, (ringDirectedEdges_append_bands hpsp hsufp hpsge hsuflt u v).2.1 hu hv,
          hlast, hfi_eq]
        have hs0 : (if hc.upper[j]!.v = 0 then [vi, 4, vo]
            else if hc.upper[j]!.v = R.size - 1 then [vi, 5, 3, vo]
            else if vi = vo then [vi] else [vi, vo])[0]! = vi := by split_ifs <;> rfl
        rw [hs0, hvi]
    have hmem_u : (v, u) ∈ ringDirectedEdges polys[hc.upper[j]!.u]! ↔
        6 + j = v ∧ compOff + cc.compId[hc.upper[j]!.face]! = u := by
      rcases hdesc _ hi_u with hA | ⟨sf, se, vo, vi, hob, _, hpeq, hpsp, hsufp, hpsge,
          hsuflt, h0, _, _⟩
      · exact (hA.2.1 j hj' rfl).elim
      · have hsf : sf = hc.upper[j]!.face ∧ vo = 6 + j := by
          have h := (hbt.2.2.2.1 j hj').1; rw [hob] at h
          have hinj := Option.some.inj h
          exact ⟨congrArg Prod.fst hinj, congrArg (fun t ↦ t.2.2) hinj⟩
        rw [hpeq, (ringDirectedEdges_append_bands hpsp hsufp hpsge hsuflt v u).2.2.1 hv hu,
          h0, hsf.1, hsuf_last hc.upper[j]!.u vi vo, hsf.2]
    have heq_iff : ((u, v) ∈ ringDirectedEdges polys[hc.upper[j]!.v]!) ↔
        ((v, u) ∈ ringDirectedEdges polys[hc.upper[j]!.u]!) := by
      rw [hmem_v, hmem_u]; exact and_comm
    simp only [heq_iff]
  · apply congrArg List.sum; apply List.map_congr_left; intro j hj
    have hj' := List.mem_range.mp hj
    have hel := hhc.2.2.2.2.2.2.2.2.2.2.2.1 j hj'
    have hi_v : hc.lower[j]!.v < R.size := hel.2.1
    have hi_u : hc.lower[j]!.u < R.size := by omega
    have hnd_v : polys[hc.lower[j]!.v]!.Nodup := by
      have h := (hCG _ hi_v).2.2.1; rwa [← hall.2.2 _ hi_v] at h
    have hnd_u : polys[hc.lower[j]!.u]!.Nodup := by
      have h := (hCG _ hi_u).2.2.1; rwa [← hall.2.2 _ hi_u] at h
    rw [ringDirectedEdges_count_eq_ite hnd_v, ringDirectedEdges_count_eq_ite hnd_u]
    have hmem_v : (u, v) ∈ ringDirectedEdges polys[hc.lower[j]!.v]! ↔
        compOff + cc.compId[hc.lower[j]!.face]! = u ∧ 6 + p + hyp.2[j]! = v := by
      rcases hdesc _ hi_v with hA | ⟨sf, se, vo, vi, hob, hib, hpeq, hpsp, hsufp, hpsge,
          hsuflt, _, ⟨fi, ei, hfi, hei, htgt, hnone, hlast⟩, _⟩
      · exact (hA.2.2.2.2.1 j hj' rfl).elim
      · have hvi : vi = 6 + p + hyp.2[j]! := by
          have h := (hbt.2.2.2.2.1 j hj').2; rw [hib] at h; exact Option.some.inj h
        have hfi_eq : fi = hc.lower[j]!.face := by
          rcases hhc.2.2.2.2.2.2.2.2.2.2.2.2.2.1 fi hfi ((ei + 2) % 3) (by omega) hnone with
            ⟨j', hj'', hf', he'⟩ | ⟨j', hj'', hf', he'⟩
          · have hed := (hhc.2.2.2.2.2.1 j' hj'').2.2.2.2.1; rw [hf', he'] at hed
            have hv_eq : hc.upper[j']!.v = hc.lower[j]!.v := by
              have h := congrArg Prod.snd hed; rw [htgt] at h; exact h.symm
            exact (hbt_val.2.2.2.1 j' hj'' j hj' hv_eq).elim
          · have hed := (hhc.2.2.2.2.2.2.2.2.2.2.2.1 j' hj'').2.2.2.2.1; rw [hf', he'] at hed
            have hv_eq : hc.lower[j']!.v = hc.lower[j]!.v := by
              have h := congrArg Prod.snd hed; rw [htgt] at h; exact h.symm
            have hjj : j' = j := by
              by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
              · exact absurd hv_eq (ne_of_lt (hbt_val.2.1 j' j hlt hj').2)
              · exact absurd hv_eq (ne_of_gt (hbt_val.2.1 j j' hgt hj'').2)
            subst hjj; exact hf'.symm
        rw [hpeq, (ringDirectedEdges_append_bands hpsp hsufp hpsge hsuflt u v).2.1 hu hv,
          hlast, hfi_eq]
        have hs0 : (if hc.lower[j]!.v = 0 then [vi, 4, vo]
            else if hc.lower[j]!.v = R.size - 1 then [vi, 5, 3, vo]
            else if vi = vo then [vi] else [vi, vo])[0]! = vi := by split_ifs <;> rfl
        rw [hs0, hvi]
    have hmem_u : (v, u) ∈ ringDirectedEdges polys[hc.lower[j]!.u]! ↔
        6 + p + hyp.2[j]! = v ∧ compOff + cc.compId[hc.lower[j]!.face]! = u := by
      rcases hdesc _ hi_u with hA | ⟨sf, se, vo, vi, hob, _, hpeq, hpsp, hsufp, hpsge,
          hsuflt, h0, _, _⟩
      · exact (hA.2.2.1 j hj' rfl).elim
      · have hsf : sf = hc.lower[j]!.face ∧ vo = 6 + p + hyp.2[j]! := by
          have h := (hbt.2.2.2.2.1 j hj').1; rw [hob] at h
          have hinj := Option.some.inj h
          exact ⟨congrArg Prod.fst hinj, congrArg (fun t ↦ t.2.2) hinj⟩
        rw [hpeq, (ringDirectedEdges_append_bands hpsp hsufp hpsge hsuflt v u).2.2.1 hv hu,
          h0, hsf.1, hsuf_last hc.lower[j]!.u vi vo, hsf.2]
    have heq_iff : ((u, v) ∈ ringDirectedEdges polys[hc.lower[j]!.v]!) ↔
        ((v, u) ∈ ringDirectedEdges polys[hc.lower[j]!.u]!) := by
      rw [hmem_v, hmem_u]; exact and_comm
    simp only [heq_iff]

/-- **Band 3**: exact match between boundary-edge counts across all cell polygons and `∂Δ₁`. -/
private theorem band3_count_eq {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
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
    let hyp := (dedupLowerHypM R hc.lower).ret
    let p := hc.upper.size
    let q' := hyp.1.size
    let compOff := 6 + p + q'
    let bt := (buildBdyTablesM R.size hc.upper hc.lower hyp.2).ret
    let polys := (buildAllCellPolysM R.size fplus.size compOff twins cc.compId hc.anyFace
      bt.1 bt.2).ret
    let bdyEdges := (projBotChain p).zip (projBotChain p).tail ++
      (projHypChain p q').zip (projHypChain p q').tail ++ [(5, 3)]
    ∀ x y, x < compOff → y < compOff →
      ((List.range R.size).map fun i ↦ (ringDirectedEdges polys[i]!).count (x, y)).sum =
      bdyEdges.count (x, y) := by
  have hhc := extractHullChainsM_spec hHull hnoncol hf_in hf_pos hf_mem hf_nodup htw
  have hbt_val := hullChains_bdy_tables_valid hHull hnoncol hf_in hf_pos hf_mem hf_nodup htw
  have hCG := cellPoly_geom_valid hHull hnoncol hf_in hf_pos hf_mem hf_nodup htw
  have hdesc := cellPoly_desc hHull hnoncol hf_in hf_pos hf_mem hf_nodup htw
  have hbt := bdyTables_spec_of_hull hHull hnoncol hf_in hf_pos hf_mem hf_nodup htw
  dsimp only at hCG hdesc hbt ⊢
  set cc := (buildCoplanarCompsM R fplus twins).ret
  set hc := (extractHullChainsM R.size fplus twins).ret
  have hD := dedupLowerHypM_spec hHull.2.1 hhc.2.2.2.2.2.2.2.1
    (fun j hj ↦ ⟨(hhc.2.2.2.2.2.2.2.2.2.2.2.1 j hj).1,
      (hhc.2.2.2.2.2.2.2.2.2.2.2.1 j hj).2.1⟩) hbt_val.2.2.2.2
  set hyp := (dedupLowerHypM R hc.lower).ret
  set p := hc.upper.size
  set q := hc.lower.size
  set q' := hyp.1.size
  set compOff := 6 + p + q'
  set bt := (buildBdyTablesM R.size hc.upper hc.lower hyp.2).ret
  set polys := (buildAllCellPolysM R.size fplus.size compOff twins cc.compId hc.anyFace
    bt.1 bt.2).ret
  have hall := cellPolys_spec R.size fplus.size compOff twins cc.compId hc.anyFace bt
  set bdyEdges := (projBotChain p).zip (projBotChain p).tail ++
    (projHypChain p q').zip (projHypChain p q').tail ++ [(5, 3)]
  have hk3 : 3 ≤ R.size := hHull.1
  have hp_pos : 0 < p := hhc.2.1
  have hq_pos : 0 < q := hhc.2.2.2.2.2.2.2.1
  have hq'_pos : 0 < q' := hD.2.2.1
  intro x y hx hy
  have hsum := list_sum_range_eq_sum_two_inj
    (fun i ↦ (ringDirectedEdges polys[i]!).count (x, y))
    (fun j ↦ hc.upper[j]!.u) (fun j ↦ hc.lower[j]!.u)
    (fun j hj ↦ (hhc.2.2.2.2.2.1 j hj).2.1)
    (fun j hj ↦ by have := hhc.2.2.2.2.2.2.2.2.2.2.2.1 j hj; omega)
    (fun j₁ h1 j₂ h2 h ↦ by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd h (ne_of_gt (hbt_val.1 j₁ j₂ hlt h2).1)
      · exact absurd h (ne_of_lt (hbt_val.1 j₂ j₁ hgt h1).1))
    (fun j₁ h1 j₂ h2 h ↦ by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd h (ne_of_lt (hbt_val.2.1 j₁ j₂ hlt h2).1)
      · exact absurd h (ne_of_gt (hbt_val.2.1 j₂ j₁ hgt h1).1))
    hbt_val.2.2.1
    (fun i hi hnu hnl ↦ by
      have hnd_i : polys[i]!.Nodup := by
        have h := (hCG i hi).2.2.1; rwa [← hall.2.2 i hi] at h
      rw [ringDirectedEdges_count_eq_ite hnd_i]
      have hnot : (x, y) ∉ ringDirectedEdges polys[i]! := by
        intro hmem
        rcases hdesc i hi with hA | ⟨_, _, _, _, hob, _, _, _, _, _, _, _, _, _⟩
        · rw [ringDirectedEdges_mem_iff] at hmem
          obtain ⟨r, hr, h1, _⟩ := hmem
          have := hA.2.2.2.2.2.1 (polys[i]!)[r]!
            (by rw [getElem!_pos polys[i]! r hr]; exact List.getElem_mem _)
          omega
        · have hn := hbt.2.2.2.2.2.1 i hi hnu hnl; rw [hob] at hn; simp at hn
      simp only [hnot, ↓reduceIte])
  rw [hsum]
  have hcount_suf : ∀ i < R.size, ∀ sf se vo vi,
      bt.1[i]! = some (sf, se, vo) → bt.2[i]! = some vi →
      (ringDirectedEdges polys[i]!).count (x, y) =
        let suf := if i = 0 then [vi, 4, vo]
                   else if i = R.size - 1 then [vi, 5, 3, vo]
                   else if vi = vo then [vi] else [vi, vo]
        (suf.zip suf.tail).count (x, y) := by
    intro i hi sf se vo vi hob hib
    rcases hdesc i hi with hA | ⟨sf', se', vo', vi', hob', hib', hpeq, hpsp, hsufp,
        hpsge, hsuflt, _, _, _⟩
    · rw [hA.1] at hob; simp at hob
    · rw [hob] at hob'; rw [hib] at hib'
      have h1 := Option.some.inj hob'; have h2 := Option.some.inj hib'
      have hvo : vo' = vo := (congrArg (fun t ↦ t.2.2) h1).symm
      have hvi : vi' = vi := h2.symm
      subst hvo; subst hvi
      have hnd_i : polys[i]!.Nodup := by
        have h := (hCG i hi).2.2.1; rwa [← hall.2.2 i hi] at h
      rw [hpeq] at hnd_i
      set S : List ℕ := if i = 0 then [vi', 4, vo']
          else if i = R.size - 1 then [vi', 5, 3, vo']
          else if vi' = vo' then [vi'] else [vi', vo']
      have hsuf_nd : S.Nodup := (List.nodup_append.mp hnd_i).2.1
      have hzip_nd : (S.zip S.tail).Nodup := by
        apply List.Nodup.of_map Prod.fst
        have hsub : ∀ L : List ℕ, List.Sublist ((L.zip L.tail).map Prod.fst) L := by
          intro L; induction L with
          | nil => simp
          | cons a tl ih =>
            cases tl with
            | nil => simp
            | cons b rest => exact List.Sublist.cons_cons a ih
        exact hsuf_nd.sublist (hsub S)
      rw [hpeq, ringDirectedEdges_count_eq_ite hnd_i]
      have hband := (ringDirectedEdges_append_bands hpsp hsufp hpsge hsuflt x y).2.2.2 hx hy
      dsimp only
      simp only [hband]
      by_cases hm : (x, y) ∈ S.zip S.tail
      · simp only [hm, ↓reduceIte]; exact (List.count_eq_one_of_mem hzip_nd hm).symm
      · simp only [hm, ↓reduceIte]; exact (List.count_eq_zero_of_not_mem hm).symm
  have hU_sum : ((List.range p).map fun j ↦
        (ringDirectedEdges polys[hc.upper[j]!.u]!).count (x, y)).sum =
      (if (6 + p + (q' - 1), 5) = (x, y) then 1 else 0) +
      (if (5, 3) = (x, y) then 1 else 0) +
      (if (3, 6) = (x, y) then 1 else 0) +
      ((List.range (p - 1)).map fun j ↦
        if (6 + j, 6 + (j + 1)) = (x, y) then 1 else 0).sum := by
    have hp1 : p = (p - 1) + 1 := by omega
    conv_lhs => rw [hp1]
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    have h0 : (ringDirectedEdges polys[hc.upper[0]!.u]!).count (x, y) =
        (if (6 + p + (q' - 1), 5) = (x, y) then 1 else 0) +
        (if (5, 3) = (x, y) then 1 else 0) + (if (3, 6) = (x, y) then 1 else 0) := by
      have hob0 := (hbt.2.2.2.1 0 hp_pos).1
      have hib0 : bt.2[hc.upper[0]!.u]! = some (6 + p + (q' - 1)) := by
        have h := (hbt.2.2.2.2.1 (q - 1) (by omega)).2
        rw [hhc.2.2.2.2.2.2.2.2.2.2.1, ← hhc.2.2.2.1, hD.2.2.2.2.2.2.1] at h; exact h
      rw [hcount_suf _ (hhc.2.2.2.2.2.1 0 hp_pos).2.1 _ _ _ _ hob0 hib0]
      dsimp only
      have hne0 : R.size - 1 ≠ 0 := by omega
      simp only [hhc.2.2.2.1, hne0, ↓reduceIte, Nat.add_zero, List.tail_cons,
        List.zip_cons_cons, List.zip_nil_right, List.count_cons, List.count_nil, beq_iff_eq]
      omega
    rw [h0]
    have hrest : (List.range (p - 1)).map
          ((fun j ↦ (ringDirectedEdges polys[hc.upper[j]!.u]!).count (x, y)) ∘ Nat.succ) =
        (List.range (p - 1)).map fun j ↦ if (6 + j, 6 + (j + 1)) = (x, y) then 1 else 0 := by
      apply List.map_congr_left; intro j hj
      have hj' : j < p - 1 := List.mem_range.mp hj
      dsimp only [Function.comp_def]
      have heu := hhc.2.2.2.2.2.1 (j + 1) (by omega)
      have hob := (hbt.2.2.2.1 (j + 1) (by omega)).1
      have hib : bt.2[hc.upper[j + 1]!.u]! = some (6 + j) := by
        have h := (hbt.2.2.2.1 j (by omega)).2
        rw [hhc.2.2.2.2.2.2.1 j (by omega)] at h; exact h
      rw [hcount_suf _ heu.2.1 _ _ _ _ hob hib]
      dsimp only
      have hne0 : hc.upper[j + 1]!.u ≠ 0 := by omega
      have hnel : hc.upper[j + 1]!.u ≠ R.size - 1 := by
        have := (hbt_val.1 0 (j + 1) (by omega) (by omega)).1
        rw [hhc.2.2.2.1] at this; omega
      have hnev : 6 + j ≠ 6 + (j + 1) := by omega
      simp only [hne0, hnel, hnev, ↓reduceIte, List.tail_cons, List.zip_cons_cons,
        List.zip_nil_right, List.count_cons, List.count_nil, beq_iff_eq, zero_add]
    rw [hrest]
  have hL_sum : ((List.range q).map fun j ↦
        (ringDirectedEdges polys[hc.lower[j]!.u]!).count (x, y)).sum =
      (if (6 + (p - 1), 4) = (x, y) then 1 else 0) +
      (if (4, 6 + p) = (x, y) then 1 else 0) +
      ((List.range (q' - 1)).map fun m ↦
        if (6 + p + m, 6 + p + (m + 1)) = (x, y) then 1 else 0).sum := by
    have hq1 : q = (q - 1) + 1 := by omega
    conv_lhs => rw [hq1]
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    have h0 : (ringDirectedEdges polys[hc.lower[0]!.u]!).count (x, y) =
        (if (6 + (p - 1), 4) = (x, y) then 1 else 0) +
        (if (4, 6 + p) = (x, y) then 1 else 0) := by
      have hob0 : bt.1[hc.lower[0]!.u]! =
          some (hc.lower[0]!.face, hc.lower[0]!.edge, 6 + p + hyp.2[0]!) :=
        (hbt.2.2.2.2.1 0 hq_pos).1
      have hib0 : bt.2[hc.lower[0]!.u]! = some (6 + (p - 1)) := by
        have h := (hbt.2.2.2.1 (p - 1) (by omega)).2
        rw [hhc.2.2.2.2.1, ← hhc.2.2.2.2.2.2.2.2.2.1] at h; exact h
      rw [hcount_suf _ (by have := hhc.2.2.2.2.2.2.2.2.2.2.2.1 0 hq_pos; omega)
        _ _ _ _ hob0 hib0]
      dsimp only
      simp only [hhc.2.2.2.2.2.2.2.2.2.1, hD.2.2.2.2.2.1, Nat.add_zero, ↓reduceIte,
        List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.count_cons,
        List.count_nil, beq_iff_eq]
      omega
    rw [h0]
    have hrest : (List.range (q - 1)).map
          ((fun j ↦ (ringDirectedEdges polys[hc.lower[j]!.u]!).count (x, y)) ∘ Nat.succ) =
        (List.range (q - 1)).map fun j ↦
          if hyp.2[j]! = hyp.2[j + 1]! then (0 : ℕ)
          else if (6 + p + hyp.2[j]!, 6 + p + hyp.2[j + 1]!) = (x, y) then 1 else 0 := by
      apply List.map_congr_left; intro j hj
      have hj' : j < q - 1 := List.mem_range.mp hj
      dsimp only [Function.comp_def]
      have hel := hhc.2.2.2.2.2.2.2.2.2.2.2.1 (j + 1) (by omega)
      have hob : bt.1[hc.lower[j + 1]!.u]! =
          some (hc.lower[j + 1]!.face, hc.lower[j + 1]!.edge, 6 + p + hyp.2[j + 1]!) :=
        (hbt.2.2.2.2.1 (j + 1) (by omega)).1
      have hib : bt.2[hc.lower[j + 1]!.u]! = some (6 + p + hyp.2[j]!) := by
        have h := (hbt.2.2.2.2.1 j (by omega)).2
        rw [hhc.2.2.2.2.2.2.2.2.2.2.2.2.1 j (by omega)] at h; exact h
      rw [hcount_suf _ (by omega) _ _ _ _ hob hib]
      dsimp only
      have hne0 : hc.lower[j + 1]!.u ≠ 0 := by
        have := (hbt_val.2.1 0 (j + 1) (by omega) (by omega)).1
        rw [hhc.2.2.2.2.2.2.2.2.2.1] at this; omega
      have hnel : hc.lower[j + 1]!.u ≠ R.size - 1 := by omega
      simp only [hne0, hnel, ↓reduceIte]
      by_cases heq : hyp.2[j]! = hyp.2[j + 1]!
      · simp only [heq, ↓reduceIte, List.tail_cons, List.zip_nil_right, List.count_nil]
      · have h1 : 6 + p + hyp.2[j]! ≠ 6 + p + hyp.2[j + 1]! := by omega
        simp only [heq, h1, ↓reduceIte, List.tail_cons, List.zip_cons_cons,
          List.zip_nil_right, List.count_cons, List.count_nil, beq_iff_eq, zero_add]
    rw [hrest]
    have hjump := unitStep_jump_sum (idx := hyp.2) (a := 6 + p) (len := q) hq_pos
      hD.2.2.2.2.2.1 (fun j hj ↦ by
        rcases hD.2.2.2.2.2.2.2.1 j hj with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact Or.inl h1
        · exact Or.inr h2) (x, y)
    rw [hD.2.2.2.2.2.2.1] at hjump
    rw [hjump]
  rw [hU_sum, hL_sum]
  simp only [bdyEdges, List.count_append, List.count_singleton, beq_iff_eq]
  rw [projBotChain_zip_count hp_pos (x, y), projHypChain_zip_count hq'_pos (x, y)]
  omega

/-- **Three-Band Edge Balance of All Cell Polygons**: across all `k = R.size` cell polygons
produced by `buildAllCellPolysM`, every interior bisector edge and every boundary ray edge cancels
symmetrically, leaving precisely the CCW boundary `∂Δ₁` matching `outerAnnulusTris`. -/
theorem allCellPolys_edge_balance {R : Array Point2D} {tris fplus : Array (ℕ × ℕ × ℕ)}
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
    let hyp := (dedupLowerHypM R hc.lower).ret
    let p := hc.upper.size
    let q' := hyp.1.size
    let compOff := 6 + p + q'
    let bt := (buildBdyTablesM R.size hc.upper hc.lower hyp.2).ret
    let polys := (buildAllCellPolysM R.size fplus.size compOff twins cc.compId hc.anyFace
      bt.1 bt.2).ret
    let allCellEdges := polys.toList.flatMap ringDirectedEdges
    let bdyEdges := (projBotChain p).zip (projBotChain p).tail ++
      (projHypChain p q').zip (projHypChain p q').tail ++ [(5, 3)]
    ∀ u v : ℕ,
      allCellEdges.count (u, v) + bdyEdges.count (v, u) =
      allCellEdges.count (v, u) + bdyEdges.count (u, v) := by
  have hb1 := band1_balance hHull hnoncol hf_in hf_pos hf_mem hf_nodup htw
  have hb2 := band2_balance hHull hnoncol hf_in hf_pos hf_mem hf_nodup htw
  have hb3 := band3_count_eq hHull hnoncol hf_in hf_pos hf_mem hf_nodup htw
  dsimp only [compOffOf, allPolysOf] at hb1 hb2 hb3 ⊢
  set cc := (buildCoplanarCompsM R fplus twins).ret
  set hc := (extractHullChainsM R.size fplus twins).ret
  set hyp := (dedupLowerHypM R hc.lower).ret
  set p := hc.upper.size
  set q' := hyp.1.size
  set compOff := 6 + p + q'
  set bt := (buildBdyTablesM R.size hc.upper hc.lower hyp.2).ret
  have hall := cellPolys_spec R.size fplus.size compOff twins cc.compId hc.anyFace bt
  set polys := (buildAllCellPolysM R.size fplus.size compOff twins cc.compId hc.anyFace
    bt.1 bt.2).ret
  set bdyEdges := (projBotChain p).zip (projBotChain p).tail ++
    (projHypChain p q').zip (projHypChain p q').tail ++ [(5, 3)]
  have hcount_sum : ∀ e : ℕ × ℕ,
      (polys.toList.flatMap ringDirectedEdges).count e =
        ((List.range R.size).map fun i ↦ (ringDirectedEdges polys[i]!).count e).sum := by
    intro e
    rw [list_count_flatMap_eq_sum]
    have hlist : polys.toList = (List.range R.size).map (fun i ↦ polys[i]!) := by
      apply List.ext_getElem (by simp [hall.2.1])
      intro i hi _
      simp only [List.getElem_map, List.getElem_range, Array.getElem_toList]
      rw [getElem!_pos polys i (by simpa [hall.2.1] using hi)]
    rw [hlist, List.map_map]; rfl
  have hbdy_lt : ∀ e ∈ bdyEdges, e.1 < compOff ∧ e.2 < compOff := by
    intro e he
    simp only [bdyEdges, List.mem_append, List.mem_singleton] at he
    rcases he with (h | h) | rfl
    · have h1 := List.of_mem_zip h
      have h2 := List.mem_of_mem_tail h1.2
      have hlt_b : ∀ x ∈ projBotChain p, x < compOff := fun x hx ↦ by
        simp only [projBotChain_eq, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
          List.not_mem_nil, or_false] at hx
        rcases hx with h | ⟨j, hj, h⟩ | h <;> omega
      exact ⟨hlt_b e.1 h1.1, hlt_b e.2 h2⟩
    · have h1 := List.of_mem_zip h
      have h2 := List.mem_of_mem_tail h1.2
      have hlt_h : ∀ x ∈ projHypChain p q', x < compOff := fun x hx ↦ by
        simp only [projHypChain_eq, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
          List.not_mem_nil, or_false] at hx
        rcases hx with h | ⟨m, hm, h⟩ | h <;> omega
      exact ⟨hlt_h e.1 h1.1, hlt_h e.2 h2⟩
    · omega
  intro u v
  rw [hcount_sum (u, v), hcount_sum (v, u)]
  by_cases hu : compOff ≤ u
  · by_cases hv : compOff ≤ v
    · have h01 : bdyEdges.count (u, v) = 0 :=
        List.count_eq_zero_of_not_mem (fun h ↦ by have := hbdy_lt _ h; omega)
      have h02 : bdyEdges.count (v, u) = 0 :=
        List.count_eq_zero_of_not_mem (fun h ↦ by have := hbdy_lt _ h; omega)
      rw [h01, h02, add_zero, add_zero]
      exact hb1 u v hu hv
    · push Not at hv
      have h01 : bdyEdges.count (u, v) = 0 :=
        List.count_eq_zero_of_not_mem (fun h ↦ by have := hbdy_lt _ h; omega)
      have h02 : bdyEdges.count (v, u) = 0 :=
        List.count_eq_zero_of_not_mem (fun h ↦ by have := hbdy_lt _ h; omega)
      rw [h01, h02, add_zero, add_zero]
      exact hb2 u v hu hv
  · push Not at hu
    by_cases hv : compOff ≤ v
    · have h01 : bdyEdges.count (u, v) = 0 :=
        List.count_eq_zero_of_not_mem (fun h ↦ by have := hbdy_lt _ h; omega)
      have h02 : bdyEdges.count (v, u) = 0 :=
        List.count_eq_zero_of_not_mem (fun h ↦ by have := hbdy_lt _ h; omega)
      rw [h01, h02, add_zero, add_zero]
      exact (hb2 v u hv hu).symm
    · push Not at hv
      rw [hb3 u v hu hv, hb3 v u hv hu]
      exact Nat.add_comm _ _

end

end Papers.arxiv_2007_08123
